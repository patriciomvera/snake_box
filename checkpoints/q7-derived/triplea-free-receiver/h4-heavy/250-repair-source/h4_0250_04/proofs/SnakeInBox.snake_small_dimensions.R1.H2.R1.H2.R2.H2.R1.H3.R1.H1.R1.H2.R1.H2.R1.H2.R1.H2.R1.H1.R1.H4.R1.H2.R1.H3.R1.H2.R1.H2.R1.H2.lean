import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x105e04406)) (leaf 0x1101a1)) (.fork (leaf 0xc21642b849) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1776e72a2)) (leaf 0x19a31442845)) (.fork (leaf 0x1fa2043e87b) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12f6574ac)) (leaf 0x1762d459833)) (.fork (leaf 0xf61ac3182b) (leaf 0x60040))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x11b62f26e)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x10815f) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x14624c42883) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1468dc)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1d2394648a9)) (.fork (leaf 0x1b22644b895) (leaf 0xf15db3b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1348b8)) (leaf 0x15229c51827)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x18ff182b0)) (leaf 0x1ba3346584d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x13b66f280)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x108a0f) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2644a885) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x126645488)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xd219c31827) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f236464899)) (.fork (leaf 0x15222443885) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x161ebc296)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xf21dc34839) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1da394668ad)) (.fork (leaf 0x11419b) (leaf 0xfadee25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 36 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 30 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 63 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 39 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 33 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x10a60d418)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1b21e42c849) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x181efc5f6)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13466127c)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1c2374688a1)) (.fork (leaf 0x1622844888f) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x139842)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18a25442805) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x156ea6290)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21dc33837) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x114e2226a)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xc217c2b84f) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc30841) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x145683286)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe21b434831) (leaf 0x620b414825))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13225c49817) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13c848)) (leaf 0x1622b454831)) (.fork (leaf 0xe21a432829) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x115189) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x16ced229c)) (leaf 0x1822f4588a1)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1822f45c8b5))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(prev h 25 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 44 [36, 60, 108] (by decide)),(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 59 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 37 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 47 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 28 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 42 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x108609264)) (leaf 0x1c62cc558a3)) (.fork (leaf 0xc21642a819) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17d6f32a6)) (leaf 0x1ce32463847)) (.fork (leaf 0x1021f43685d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13165b4b4)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xfa1c43684d) (leaf 0x7f07e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11e635270)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1c21842e859) (leaf 0x1fa3745e87d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18a22442883) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15369f28e)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x108175) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1422644a819) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1358ba)) (leaf 0x1ce2a453827)) (.fork (leaf 0xfa1742681d) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2bf)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3e879) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1428d4)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe21bc34851) (leaf 0x14226410819))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2744a885) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x128e4a276)) (leaf 0x1622bc568a9)) (.fork (leaf 0xf21c434867) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f636c698cb)) (.fork (leaf 0x15222442809) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x14d8ea)) (leaf 0x1171bf)) (.fork (leaf 0x1021e42c839) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 25 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 58 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 36 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 31 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 46 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 34 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x10ce12266)) (leaf 0x16a2b452885)) (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x188f0a612)) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1ec3785f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x13766727e)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xfe1c43782f) (leaf 0xd212414809))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x202384688a1)) (.fork (leaf 0x1a62cc4b893) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a8c4)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xea1b432863) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0x1721e420839) (leaf 0x1b235464899)) (.fork (leaf 0x14e23c44887) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14a864)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x15229444885))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d81b) (leaf 0xf85e925a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x117e2826c)) (leaf 0x1d22c454889)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1e2384688c9)) (.fork (leaf 0x1021e438861) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x149e8c288)) (leaf 0x1722d44c839)) (.fork (leaf 0x1021c428831) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0xb212423845) (leaf 0x1f23c4748e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12ce524a2)) (leaf 0x1e230458831)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x118201))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15626c4788b) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1508f0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x104a07) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23bc74871)) (.fork (leaf 0x1c23045089d) (leaf 0x1035ff260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 26 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 61 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 38 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [32, 60, 92] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 43 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 35 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(bitC h 63 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x106e0640a)) (leaf 0x1c62cc528a3)) (.fork (leaf 0xb215c24819) (leaf 0x2023c458871))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x17a6ed2a4)) (leaf 0x1131c5)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1306594b0)) (leaf 0x1762dc59833)) (.fork (leaf 0xda1ac2682d) (leaf 0x6604c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x19a2b446885) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1388c0)) (leaf 0x15e2b45582b)) (.fork (leaf 0xc217c2e821) (leaf 0x2023f45e87d))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x150e9a28c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1e43a855) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1b22644b889) (leaf 0x12c828)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x110e1a268)) (leaf 0x16e2a453887)) (.fork (leaf 0xc21742681d) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2b7)) (leaf 0x1da3746684d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13e6754e8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21bc36851) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d639471863)) (.fork (leaf 0x16a2644a885) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x13b8c6)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xee19c31847) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15226444885) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0x164ec2298)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1f21e43a869) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1422744681d) (leaf 0xfbdf025c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 24 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 57 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 36 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 45 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 27 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(start h 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 40 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(inc h 51 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1338b6)) (leaf 0x16a2a452885)) (.fork (leaf 0x10c159) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1857032aa)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13f84e)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe21bc3384f) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1c2364688a1)) (.fork (leaf 0x1a625449883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x12263d272)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1c61ac31823) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1f23646b899)) (.fork (leaf 0x3105208c11021441004) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x157ea854e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1dc33837) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a26c4988b) (leaf 0xf75e725a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13683c)) (leaf 0x1d22a453889)) (.fork (leaf 0xfe1842f84f) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f438861) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1448d8)) (leaf 0x1722d454899)) (.fork (leaf 0x1e21c436831) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1de39c718c7)) (.fork (leaf 0x16e2644b817) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x12be5049e)) (leaf 0x1e2304588a9)) (.fork (leaf 0xf21c434829) (leaf 0x20238460881))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19623c4688b) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x16fed829e)) (leaf 0x2023045e841)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114a27)) (.fork (leaf 0x1c23045089f) (leaf 0x1015fb260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 47 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 35 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x10960b414)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xf21842c849) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1548f8)) (leaf 0x1d2324638c5)) (.fork (leaf 0x1fa1f43685d) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x13365f27c)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfa1b43282d) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023846f8a1)) (.fork (leaf 0x1422444788d) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x11f637270)) (leaf 0x1d62b45582b)) (.fork (leaf 0x1c21842c821) (leaf 0x2023fc7b87f))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x14a23444885) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1546a128e)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xfe1e43b857) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0x10714b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x113e2026a)) (leaf 0x16e29c43827)) (.fork (leaf 0x10315d) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021fc3c871) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x142e7e284)) (leaf 0x1722dc54899)) (.fork (leaf 0x1021c437831) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10f195) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x129e4c276)) (leaf 0x1e2304588af)) (.fork (leaf 0xf21a433829) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14e86c)) (leaf 0x2023045f8bd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1be2844f88f) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 25 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 31 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 46 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 41 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 34 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x10de14266)) (leaf 0x1ca2d452885)) (.fork (leaf 0xf616c2981b) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x18c7112ae)) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1dc3785f) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1408d0)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1de1fc3786b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x13225449885) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x125643274)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1c236464859)) (.fork (leaf 0x18e23c43883) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x15eeb6294)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x106a0b) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17626c4981b) (leaf 0xf95eb3d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1378be)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b635469853)) (.fork (leaf 0x14621c42883) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14c69128a)) (leaf 0x1722a44c839)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23c4748e5)) (.fork (leaf 0x110197) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x12de544a6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xda1ac3182b) (leaf 0x54028))) (.fork (.fork (leaf 0x17a1f41e81d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x173ee05be)) (leaf 0x19231442845)) (.fork (leaf 0x10c17b) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c230450899) (leaf 0x104e02262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(inc h 26 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 33 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 49 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 35 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 30 [14, 62, 94] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(prev h 55 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x106605408)) (leaf 0x1141a1)) (.fork (leaf 0xc21642b819) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1528f4)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12fe584ae)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe21b43582d) (leaf 0xc3))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x116a2b)) (.fork (leaf 0x19a27446885) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11c63126e)) (leaf 0x15e2b4558a3)) (.fork (leaf 0x10aa13) (leaf 0x1fa3ec5e87d))) (.fork (.fork (leaf 0x105133) (leaf 0x1ba354698c5)) (.fork (leaf 0x14621441803) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14fe9828c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xa213424845))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22844c897) (leaf 0xf1ddc3b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x10fe18268)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0xc21742a81d) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2b3)) (leaf 0x1a23346288d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x13be704de)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe21bc36869) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1aa2744c895) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x126e4648a)) (leaf 0x1622bc5388f)) (.fork (leaf 0xde19c31847) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x13224444885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x14c868)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1f21e43b839) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744d88d) (leaf 0xfb5ef25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 24 5 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 36 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 126 [125, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 45 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 27 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(start h 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(prev h 39 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 33 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x10ae0e41a)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x1b21e42c819) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1558fa)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x134e6227c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1de1c43786b) (leaf 0x11221404805))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x2023846e861)) (.fork (leaf 0x1a625c4a893) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x12163b272)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c23646b899)) (.fork (leaf 0x3105209411821441004) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1576a754c)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2744d893) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11562326a)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xc217c2b81f) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021f43c861) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x146685286)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xe21b428831) (leaf 0x15229c14827))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1d239c718c7)) (.fork (leaf 0x16e2644b887) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x12b64f278)) (leaf 0x1822c456831)) (.fork (leaf 0xd219424829) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x14f8ee)) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1fa3d45e8b5))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x130830)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(prev h 25 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 44 [60, 12, 108] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 32 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 47 6 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 42 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 35 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x108e0a412)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb215424819) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x17e6f52a6)) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfa1d43685d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x13e8cc)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1da1f43886d) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c237c688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x11ee36270)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1c21842e821) (leaf 0x2023fc7d87f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c69897)) (.fork (leaf 0x18a29442883) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x153ea028e)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x10c175) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1161e9)) (.fork (leaf 0x13225444819) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x11361f26a)) (leaf 0x16e29c51827)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc3e861) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x141e7c284)) (leaf 0x1822e45b899)) (.fork (leaf 0x1e21c437869) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x12964b276)) (leaf 0x1822c4578a9)) (.fork (leaf 0xe21a433829) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1922a448889) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x168eca29a)) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x1f21e434839) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14227c4b88f) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 25 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 58 7 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 31 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 46 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 41 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 34 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 52 6 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10d613266)) (leaf 0x1ca2b452885)) (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1578fe)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13866927e)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1de1c43784f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1c234450861)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x124e42274)) (leaf 0x1622b44682d)) (.fork (leaf 0xea19431825) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1f23846c8c9)) (.fork (leaf 0x12e23c43883) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x15deb4294)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x104177) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x17627c4d81b) (leaf 0xf8dea25a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x118e2a26c)) (leaf 0x1d22c454829)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e238468851)) (.fork (leaf 0x20220438841) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1458da)) (leaf 0x1f23045c8a9)) (.fork (leaf 0x1e220438831) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x12d6534a4)) (leaf 0x1131b1)) (.fork (leaf 0xde1b435863) (leaf 0x4c018))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1736df2a0)) (leaf 0x19a32462885)) (.fork (leaf 0x10817b) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023c477871)) (.fork (leaf 0x1c22844e821) (leaf 0x131832)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 26 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 38 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 33 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 49 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 29 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(prev h 35 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 55 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 120 [119, 128, 56] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x10760740c)) (leaf 0x1c62cc538a3)) (.fork (leaf 0xc21642a849) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x153876)) (leaf 0x19e32463847)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x130e5a4b2)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xe21b43284d) (leaf 0xf3))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11de34270)) (leaf 0x15a2ac5188b)) (.fork (leaf 0x1c21842f821) (leaf 0x1fa3d45e87d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea35469895)) (.fork (leaf 0x110a1f) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1478de)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1d432855) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644a889) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x111e1c268)) (leaf 0x16e2a453827)) (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2bb)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13f6774ec)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e21c43786d) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1d639c71863)) (.fork (leaf 0x13225442815) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x128649276)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xce18c23827) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13222442809) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x165ec4298)) (leaf 0x10d1bf)) (.fork (leaf 0x1f21e43a859) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x10c151) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ba2f44e88d) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 24 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 36 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(start h 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 40 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 34 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 51 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10c611266)) (leaf 0x16a2a452825)) (.fork (leaf 0xf61742d853) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1887092ac)) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x13666527e)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1de1c437867) (leaf 0x720a40c809))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x2023846c861)) (.fork (leaf 0x1a626c4b893) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x12363f272)) (leaf 0x17a2b45582d)) (.fork (leaf 0xd219431845) (leaf 0x1fe3dc6f87f))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3105209411822042882) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x15aeae55a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xf7de825a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x116e2626c)) (leaf 0x1d22a452889)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1c234466891)) (.fork (leaf 0x2022043e871) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x148e8a288)) (leaf 0x1722d454839)) (.fork (leaf 0x1e220438869) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e25c49887) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12c6514a0)) (leaf 0x1e22c454891)) (.fork (leaf 0xe21a424829) (leaf 0x10e201))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15623c45883) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x1706d929e)) (leaf 0x20230450841)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x1025fd260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 26 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 38 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 32 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 48 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 29 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 43 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 35 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(bitC h 63 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c03803) (leaf 0x109e0c416)) (leaf 0x15229451885)) (.fork (leaf 0xf21842c819) (leaf 0x1111f5))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1816fb5f4)) (leaf 0x1d232462849)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x133e6027c)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xfa1b42682d) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1c23746c8a1)) (.fork (leaf 0x14224447889) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11fe38270)) (leaf 0x1762ac5188b)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ae34c63897)) (.fork (leaf 0x12a22442805) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x148860)) (leaf 0x1822f45683d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11462126a)) (leaf 0x1622a4538a5)) (.fork (leaf 0xc217c2d81f) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021fc38861) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1438d6)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1e21c437851) (leaf 0x1c228430821))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225c49887) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x12a64d276)) (leaf 0x1622b454891)) (.fork (leaf 0xf21c434865) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a444809) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x16bed029c)) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 65] (by decide)),(prev h 25 5 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(bitC h 57 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(prev h 59 6 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 31 7 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 28 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 34 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 53 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x10e615266)) (leaf 0x15e2a4538a3)) (.fork (leaf 0xc21742d81d) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x158880)) (leaf 0x1da344668cb)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x13a66d280)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1de1fc37867) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x18220420821) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a2744a893) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x125e44486)) (leaf 0x17a2b44682d)) (.fork (leaf 0xee1a433863) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23846c859)) (.fork (leaf 0x18e29c47887) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x14b8e6)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21dc3a839) (leaf 0x1422744c895))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12e8ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11a62d26e)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x1141fb))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c42883) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14d69328a)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422644b895) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13d8ca)) (leaf 0x16e2d459893)) (.fork (leaf 0xde1ac3182b) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6785f)) (.fork (leaf 0x19a24446885) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1766e52a2)) (leaf 0x1aa33462885)) (.fork (leaf 0x1021f43d86d) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1e23b474871)) (.fork (leaf 0x1c230450891) (leaf 0x105603404)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 39 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 33 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 30 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(inc h 56 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x106605262)) (leaf 0x1121a1)) (.fork (leaf 0xf21842c857) (leaf 0x2023c474871))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x152874)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12fe5827a)) (leaf 0x16a2cc51893)) (.fork (leaf 0xfa1c43686b) (leaf 0x43))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x15a27446885) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x11be3026e)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0x10915f) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0x103133) (leaf 0x1b235469895)) (.fork (leaf 0x12621441803) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x14f69728c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1422644b889) (leaf 0xf1ddc256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x10f617268)) (leaf 0x16e2bc548a7)) (.fork (leaf 0xfa1842e855) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18ff1862e)) (leaf 0x1da344668c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x13be70280)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x10a16f) (leaf 0x420740c815))) (.fork (.fork (leaf 0xca13424845) (leaf 0x400708de1b836068060)) (.fork (leaf 0x16a2744c895) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x126e46274)) (leaf 0x1622bc5588f)) (.fork (leaf 0xee1bc33863) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15226444887) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1626bd296)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1f21e43b859) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744d895) (leaf 0xfadee3da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 30 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 45 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 27 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 39 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 33 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10ae0e264)) (leaf 0x15a2a452885)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x15587a)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1346614c0)) (leaf 0x1722dc53897)) (.fork (leaf 0xe21bc3582f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023846e8a1)) (.fork (leaf 0x340580a012223044010) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x120e3a272)) (leaf 0x1762ac4582b)) (.fork (leaf 0x1c619431823) (leaf 0x1fe3ec778df))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3105209411822042804) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1576a7290)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x114e22442)) (leaf 0x1622a453889)) (.fork (leaf 0xfe1842f857) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43c871) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x145e84286)) (leaf 0x1822e45a899)) (.fork (leaf 0x1e21c436869) (leaf 0x720dc14827))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13c8c8)) (leaf 0x1e2304588ad)) (.fork (leaf 0xf21a432849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x14f86e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 25 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 32 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 47 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 28 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 42 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x108e0a264)) (leaf 0x1c62ac51883)) (.fork (leaf 0xf21642a849) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17def42a6)) (leaf 0x19231c43847)) (.fork (leaf 0x1fa2043e86d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x13e84c)) (leaf 0x17a2d459895)) (.fork (leaf 0xfa1c43682d) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c237c6c861)) (.fork (leaf 0x11318d) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11e635468)) (leaf 0x1762b45582b)) (.fork (leaf 0xc217428821) (leaf 0x2023fc7d8f7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x11221441805) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x15369f53c)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x10a175) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1101e9)) (.fork (leaf 0x1b22644a889) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x112e1e26a)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1ba1f42e84d) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x63e)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc3e871) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x14167b284)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe21bc34831) (leaf 0xf21641c819))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a25442815) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x128e4a492)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe21a433849) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x15226448889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1686c929a)) (leaf 0x118a2f)) (.fork (leaf 0x1f22043c839) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x14227c4d88f) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 25 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 58 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 31 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 66 [65, 68, 2] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 46 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 28 2 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(finish h)⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 41 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 34 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 52 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x10ce12422)) (leaf 0x16a2b452825)) (.fork (leaf 0xf617c2d853) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x15787e)) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1ec3783f) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x137e6827e)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1de1fc3886f) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x820e418821) (leaf 0x20238468861)) (.fork (leaf 0x1a62cc49883) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x124641274)) (leaf 0x17a2c45682d)) (.fork (leaf 0xea19431845) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1f23646a899)) (.fork (leaf 0x18e23c44887) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14a8e4)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x19231444885))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0xf85e93d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11862926c)) (leaf 0x1622a444829)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1c234464851)) (.fork (leaf 0x1021e438841) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x14585a)) (leaf 0x1822e454899)) (.fork (leaf 0x1e220438851) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x12d653278)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0x107169) (leaf 0x42004))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1962ac4788b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x172ede2a0)) (leaf 0x1ca334648c5)) (.fork (leaf 0x10617b) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e821) (leaf 0x103e00260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 26 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 38 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 33 2 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 35 6 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 55 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x107607262)) (leaf 0x1c62ac538a3)) (.fork (leaf 0xf21642b819) (leaf 0x1e234458871))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x17aeee2a4)) (leaf 0x1151c5)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x130e5a27a)) (leaf 0x16e2cc51893)) (.fork (leaf 0xfa1c436865) (leaf 0x73))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1c237c6e861)) (.fork (leaf 0x15a2344280d) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x11d633270)) (leaf 0x1762b4558a3)) (.fork (leaf 0xc217c2c821) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea354698c5)) (.fork (leaf 0x10ea1b) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x14785e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1f23a464869)) (.fork (leaf 0x13225c44819) (leaf 0x12c8a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x11161b268)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2b9)) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x13ee764ea)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe21bc36831) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1ca38c51863)) (.fork (leaf 0x1aa2644a885) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x127e48276)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xee19c31827) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1be36c698cb)) (.fork (leaf 0x19226444885) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1656c3298)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (leaf 0xf21d42c839) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x107151) (leaf 0x10f1ed)) (.fork (leaf 0x17a2844e81d) (leaf 0xfbdf03de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 24 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 36 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 31 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 27 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(start h 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 40 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 34 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x10be10266)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xbe1742d853) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1568fc)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13f8ce)) (leaf 0x16e2cc53897)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1c236468861)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x122e3e272)) (leaf 0x1da2f4568ab)) (.fork (leaf 0xea1a432863) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1721041c829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15a6ad558)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4981b) (leaf 0xf75e73cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11662526c)) (leaf 0x1d22a453829)) (.fork (leaf 0xfe1842f81f) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1e2384688cd)) (.fork (leaf 0x1021f438841) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x148689288)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021c434831) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2644b817) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x12c651278)) (leaf 0x1822c454831)) (.fork (leaf 0x1d21e438869) (leaf 0x4004047f0fc1f03c060080))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x16fed85ae)) (leaf 0x1822c450841)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1822844e899) (leaf 0x101dfc260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 26 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 32 6 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 48 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 29 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 43 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 35 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(low h 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 54 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x109e0c264)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1b21842c849) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1816fb2a8)) (leaf 0x1d2344648c5)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x13365f4bc)) (leaf 0x17a2d452895)) (.fork (leaf 0xda1942682d) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1c237c50861)) (.fork (leaf 0x1622444788d) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11f63746c)) (leaf 0x1762bc5582b)) (.fork (leaf 0x1c218428821) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c69897)) (.fork (leaf 0x18a25444885) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1546a1540)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0xfe1e43b837) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x113e2043e)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xfe1842f85b) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021fc3c841) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x143856)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21bc28831) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x107145) (leaf 0x1da394718c5)) (.fork (leaf 0x111195) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x129e4c496)) (leaf 0x1822c4568a9)) (.fork (leaf 0xd219c24829) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x14e8ec)) (leaf 0x1822fc5e841)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 31 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(prev h 46 7 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 34 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x10de14426)) (leaf 0x16a29442825)) (.fork (leaf 0xfa1842e85b) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x18c711620)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x139e6c280)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x18210418821) (leaf 0x400708de1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x125e44274)) (leaf 0x17a2b45282d)) (.fork (leaf 0xde1a433863) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23846c899)) (.fork (leaf 0x14e25c47887) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14b866)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21dc3a869) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12e82c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x119e2c26e)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x110a1f))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1aa34c49853)) (.fork (leaf 0x10e21441803) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14ce9228a)) (leaf 0x1f22e44c839)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x114197) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x13d84a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf61bc35863) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x151872)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021f43d875) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1822844c821) (leaf 0x105603262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 82 [90, 66, 18] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 39 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 33 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 30 2 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x106e06262)) (leaf 0x1c629c528a3)) (.fork (leaf 0xf21642b849) (leaf 0x1e23a458871))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x179eec2a4)) (leaf 0x10e1c5)) (.fork (leaf 0xfa1ec3685d) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x13065927a)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1b43582d) (leaf 0x64048))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13a2344280d) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x138840)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xc217c2e859) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x14624c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15069928c)) (leaf 0x1822f45d83d)) (.fork (leaf 0xfa1e43a865) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1422644b819) (leaf 0xf25dd3b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x110619268)) (leaf 0x15e2a453827)) (.fork (leaf 0xfa1842e84d) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2b5)) (leaf 0x1da3346284d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13de744e6)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021c43786d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2644a815) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13b846)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xde19c31827) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15224444885) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x14c8e8)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xf21d434839) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1da3345686d)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfb5ef3dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 24 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 57 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(inc h 36 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 45 6 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 27 4 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(start h 2 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 40 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x133836)) (leaf 0x15a2a452825)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x184f022aa)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x134e624c2)) (leaf 0x17e2dc59897)) (.fork (leaf 0xfe1c437867) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1c237450861)) (.fork (leaf 0x1a626c4a893) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x121e3c272)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1c619c31823) (leaf 0x1fe3dc778df))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1b235c64899)) (.fork (leaf 0x3105209411021441004) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x157ea8290)) (leaf 0x10f1bd)) (.fork (leaf 0xfe1dc33857) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf6de625a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x115623444)) (leaf 0x1622a453829)) (.fork (leaf 0x1be1842f857) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021f43c841) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x144858)) (leaf 0x1822e45a839)) (.fork (leaf 0x1e21c436851) (leaf 0x820e418829))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x12be50278)) (leaf 0x1822c454891)) (.fork (leaf 0xf21c434849) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x16f6d729e)) (leaf 0x1822f450841)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x1308b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 60 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 32 4 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 47 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x10960b264)) (leaf 0x2c8550a614828c41022)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x154878)) (leaf 0x1131c7)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x132e5e27c)) (leaf 0x1ea2d459895)) (.fork (leaf 0xe21b42682d) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c237c68861)) (.fork (leaf 0x12223c46889) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11ee3646a)) (leaf 0x15a2ac4582b)) (.fork (leaf 0x1c21842c851) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be35c698c7)) (.fork (leaf 0x12a23444885) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x153ea053e)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x10614b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x11361f43c)) (leaf 0x16e2bc53827)) (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3e841) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x14267d284)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1021c437851) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1d2394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x12964b494)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf21a433849) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1922a44c889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1696cb29a)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1f21e42c839) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 25 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 37 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 31 5 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 46 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 28 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 41 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(prev h 34 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 52 7 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10d613424)) (leaf 0x15a29442825)) (.fork (leaf 0xb614c2581b) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18bf102ae)) (leaf 0x1d63346584b)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x140850)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1de1c43782f) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238450861)) (.fork (leaf 0x13a2644a893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x124e42482)) (leaf 0x1da2c45682d)) (.fork (leaf 0xca18c22825) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1c236464899)) (.fork (leaf 0x14e23c43883) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x15e6b5294)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x105177) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17626c4988b) (leaf 0xf8dea3d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x13783e)) (leaf 0x1d22a444829)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ae35469853)) (.fork (leaf 0x12621c42883) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x14be9028a)) (leaf 0x1f22e454899)) (.fork (leaf 0x1e21c428831) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1d239c648a9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12de54278)) (leaf 0x1171b1)) (.fork (leaf 0xf61b435863) (leaf 0x4e01c))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x173ee02a0)) (leaf 0x19a32462845)) (.fork (leaf 0x10a17b) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1e23bc58871)) (.fork (leaf 0x1c22844c891) (leaf 0x1318b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 26 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 33 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 49 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 44 4 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(inc h 55 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x132834)) (leaf 0x1c629c51883)) (.fork (leaf 0xf21842c855) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1538f6)) (leaf 0x1ae32463847)) (.fork (leaf 0x1021f43a85d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13165b27a)) (leaf 0x10f1b3)) (.fork (leaf 0xe21b43282d) (leaf 0x7c078))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11de34466)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xc21742c821) (leaf 0x1fa3b45e87d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12a22442883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x152e9e28e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1b22844c895) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x13583a)) (leaf 0x1ce2a453887)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2bd)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x142854)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021c437869) (leaf 0x820e410819))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x128649490)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1922a444885) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14d86a)) (leaf 0x1101bf)) (.fork (leaf 0x1f21e43a839) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 31 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 46 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(start h 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 34 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 52 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10c611420)) (leaf 0x1ca2a452885)) (.fork (leaf 0xba16c2981b) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x188f0a2ac)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x136e6627e)) (leaf 0x16e2cc53837)) (.fork (leaf 0xfe1c43784f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1c236450861)) (.fork (leaf 0x1a625c49883) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x13a844)) (leaf 0x17a2c45688d)) (.fork (leaf 0xd219431825) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x1721041c819) (leaf 0x1c23646a899)) (.fork (leaf 0x12e23c44887) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15b6af55c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xee19c2b837) (leaf 0x13225444885))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf7de83ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x11762726c)) (leaf 0x1d22e4588a9)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1c234466851)) (.fork (leaf 0x1021f430841) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14968b288)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1e21c434831) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xa212423845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e25c49817) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12ce52278)) (leaf 0x1e230458891)) (.fork (leaf 0x1d21c434849) (leaf 0x112201))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414827) (leaf 0x1706d95b0)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x10317b) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1422744c821) (leaf 0x102dfe260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 26 3 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 38 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 92] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 48 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 29 4 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 35 5 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(bitC h 63 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 84] (by decide)),(prev h 54 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x10a60d264)) (leaf 0x16a29451885)) (.fork (leaf 0xf216424819) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x181efc2a8)) (leaf 0x1d234464849)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x133e604be)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xfe1c43786b) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x10413f) (leaf 0x1c23746c861)) (.fork (leaf 0x16224447889) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x11fe3846e)) (leaf 0x1762ac5182b)) (.fork (leaf 0x1c619c32863) (leaf 0x2023fc5f87f))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1ee35c69897)) (.fork (leaf 0x18a29444885) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1566a5290)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21dc33857) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3605009912c25044018) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x114621440)) (leaf 0x15229c52889)) (.fork (leaf 0x1be1842f85b) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021fc38841) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x144e82286)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1e21c437831) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12a64d498)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xe21a432849) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3103205409812022443008) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x16c6d129c)) (leaf 0x2023045f841)) (.fork (leaf 0xfe1f43d83b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be27c4b88f) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 25 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 37 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(prev h 31 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 47 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 42 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 34 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 53 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x10e615428)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xba16c2681d) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x158900)) (leaf 0x19a32c6284d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x13ae6e280)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x400708de1b836050060)) (.fork (leaf 0x16a25449885) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x126645274)) (leaf 0x1da2f45682d)) (.fork (leaf 0xd219c31847) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23644c859)) (.fork (leaf 0x13222443885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1616bb296)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1f22043c877) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0xfa5ed25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x11ae2e26e)) (leaf 0x3a0580a914c29044028)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1b634c49853)) (.fork (leaf 0x14622c42883) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14685c)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x12f65727a)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61ac3184b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19a2744888d) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x176ee62a2)) (leaf 0x1ca33462885)) (.fork (leaf 0x1021f43d85d) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023c4768b1)) (.fork (leaf 0x3403005089e13826048020) (leaf 0x105e04262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 39 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 33 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 30 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 36 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 56 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x56679b81599e1a05666ad8f0e828f04f40a3c141028f03f40a3c13f028f3ce40a3cf37028f3c140a3cf07028f3bcc0a3cef5028f3b9c0a3cecf028f05240a3ce6f028f3a040a3ce91028f3a840a3ceb1028f3aa40a3ceab028f051c0acc7c319ed052677a81499de6052679c81499e6e052673381499cd205260a481598f8a33da008c14d0023004479a414d9e4e05360818f28802300440a6c145029b004c0a6cf23029b3c940a6cf0d029b3c3c0a6c14d02b33acc0acced302b304ec0accf0502af3bcc0abcd571de904ee09d8eea829b3c3c0a6cf0d029b3aa40a6cd471d55004e0a2801380263ae20a2c145029b04fc7514145828a053607e8e92828b05040a2c1451d05004609e8010828304f40a0c1411ce104f609e814d8286397209ec13d029b054c0a6c12d029b391c0a6ce49029b38f40a6ce3f029b38bc0a6ce1b029b38540a6cd251c2d0046008814d828205360a2814d8026053609f814d81fa0536785814d82760536775814d9e12053677a814d9de60536738814d9d060536749814d9d46053675c814d9da60536759814d9d6a0536754814d9d560536750814d9d220536740814d9cde0536733814d9cd205360a681578f8e33da09dc013027704f409dc1430277050409dc145027703f409dc13f0277008c09dc13b02af053c0abceb702af391c0abced102af39740abceed02af39c40abcecd02af3a0c0abceb302af3a4c75140138026055e09f8ea48027004c0abc0fd1d29004e0a2801380263a120a2c141028b051473a41418282055e0a18e5e828304f40a0c1411c9904f60a9813d827a38c20a9ce2902a703d4715414f829e3b62008c01102a704fc0a9c0fd02a7004c0a9c14502a7050c0a9c14102a73bbc0a9cef102a73b640a9c02302a73b440a9c13b02a73adc0a9cea502a73a540a9ce8502a739d40a9ce5f02a7392c0a7ce3d029f34bc71f413b9db204ee754813b9a8a3aaa011ced900473afc011cd4b1d8100460118011828a00460098011827e004607e80118286004609e80119daa004676b80119d7e004676080118276004672f80119cea004674280119d2a004675280119d6e004675c80119d56004675180119d26004674180119ce2004672e80118022053e718814f9c8e053e71f877e802338a4008c0111c5504ee0a0813b827a04ee725813b9c9a04ee71f813b9c6204ee0448e2a804704ec011c13f004703f4011c01300470514011c14300470504011c13d004704b4011cebb00473af4011cea900473a94011ce9500473a14011ce73004739d4011ce670047397c011ce4b00473934011ce3d004738cc011c023029f385470d4145828605160a28e60828739540a1c0f91cad04ee09f813b82763a9a09fce99027f000c74d413b81fa04ee09d8e9681fb3a2407ec0fd1d1504ee009813b82763a1a009c15300270514009ce77002739e4009ce6700273984009ce550027004c72b413b827604fe0a98e7a827704fc09dc13b1cc904fe0a1813f827e394a0a1c14f0287050c71d414f82ae053e0a78e2682af49440abd24f1c25054e09d8153828a398a09dc13f027704ec728413f828604fe09f8e388287053c0a1c1431c49053e927814fa49a38420a2c13b028b0504727413b827e04ee09d8e36827f050c09fc13f1c45050e9268143a496383a0a0c13b028304f471a413b827e04ee09d8e20827f492c09fd2491c1904f609d813d825a387a09dd2490277491c705412da48e04b69228e08824f049c9004129a3fe049e68591fa8017002c8564125801642aa090c00b2151046e00590a6822f002c8524113a146002e68190a080130024005cd9f0015043e004810f9b3a002a003c009000f366c0054005800a001e6cb800682170014085cd95000d042600281099b26001a083c009020f357c0054003800a000e6a0800680030004001cd3d0005041600081059a76000a081c001020734e400140fd800203f669b800281f3000407ccd33000503d600080f59a56000a079cd0d01e7341468e40f19a1603c66818d1a81df3414077cd0d1a3103ae68180eb9a16345a073cb9f001503965cd800a81c72e5c00540e196de002a06dcb6300150366567800681af2b3400340d19596001a067cac7000d0316562800681872b0c00340c1953e001a05fca9b000d02f654c800681772a5c00340b99522001a05bca89000d02d654280068167203400540b19012002a057c807001502b63ef800281571f7400140a98e66001a053c731000d0296397800681471cb400340a18e56001a04fc725000d023e38f800281171ad400140898d5e000a043c5010011020e27e8008810313ec004407f899a002203ec4c7001101ee262800880f3130c00440778976002203ac4b7001101ce25a800880e312cc004406f895e0022035c4ab001101a60048069894e002a02ec00900bb1294005405980120166251800a80af002402bc49f0015015621b8004809f0fd4002404d87e60012024c3ed0009011e1ef8004808b0f6c0024043800a010e1eb800680830014020c3cf000d00fe1d98000807b0914000403b835e002201cc1ad001100d60d3800880670694004403183460022014c1a10011009e0618004804b0304002401d816e001200dc0ad0001006600080198142000a00ac07f0001004e03a80008023011c000400f808a0002006c03b0001) (q (ReplayFast.packedGroup 6 0x17e02f83998db6341a1cbcad9072f2bc459e431b86360e564da8cfc82c7026c0b140b9967a02e605c8b38872733fc1c9c2e705b50e4667b839182ca0e466a1816686f30de41c8cc3519f90e2667b8389812605921c3ca6b070f29d41c2c3a31a1107ae0f580f0870702441c1c44b02c50dfe1be837f8bd634421becc7306fb179c67f437b98c6343a1bcc21f06f31694687416d82da33da1bbcc5b1a1d0dd64108cf886e723e41b9c8ff06e30b6c67f436f91c60dbe474836f91e20dbe67d836f99f20d660dc823686af11541abc44b06af11441abcb3906ab29ac68443518d9221e21a4cd11069333241a4cc27069326cc65d433f85e60cfe225861a867b162c19ecc151a1d0cde67d833783720cce0488304865f3424197c3bb06530d141d143279a1e0c9e5c18c5a864b058c67b40cd99f6033628b8236818f0334063c0c701d50c861bf8d06863f2f4c18fcbcd01e50c765f0831d97c603ca116c83f04590c66538831994e615e214accd905290c5e59c83179bf62d02188cd730c410c3e1de8578837b06f4187c82d19f10c36131830d8a260c36335857883eb06cc0fac1f506170a3c2c043099a1e0c26607830999a6316a182c2f1060b098c182c513046d0576687815d998e057217fc28f0b050bf668382fd93ea0bf636782fd97120bf65338a20859f0b3c8b042c5858a4702172c2cf22c50b4e167916485a30b148e142cfa2b60b3e085915c858b46ec162c10f237909b61369178857b09b48bd42bb84da45f215ad18b056b11b48c642b1a3c60ac629991e4855f15e4157c57d055f01ac14742ab8bba187a14bc15f1a210a56174829599d20a5666782959a220a5628982958bbe188a149c00709710a3e293828f8a3e03c2143c2e9050f144c143428d95d20a362298d0884cb3444132c64504cb0994146c52701e10a2e288861e8513303c144cc150c350a1e66a828799920a1e67282879a220a162ef861e85070e1468342818fe20a06670828195c60a065338b3884ff341c13fc38304ff36241c3427d8706341a139c41504e710240754271981e09c660a861c83c721340f1c1e319f909b68b9826d800a45d2132c64504cb0204324426198c2343a12fcaf901dd096e12f825b91d633e212bccb91a2105ce47c817399fe05ce180817284a70354129c74904a71d0c128c163049f0244679424d998e093655d8c608497162430d42499a22092665a824981ae32ea03ec07d01e1091e67e82479292091e4a1824791fa091605f80ee847b2bb4077423599fa08d647d823590aa2522119ccfd04672acc119caa9045f03bc117c8fd045f1d7c4a3422d909603ca114c76f128d088e5ba822396fe03ca110c513044309742bc421f985e087e614821f99fa087e2d68d10843b115410ec451043b2ce410dca671a110866274821989d6086667c82178dae21e20e2ccfb038b071411b42158196058a109c5e1042731cc688421199f6084611f8207840a081e10680f083ff035449041fd8ebe07f639d879c80db192c688405f80be01b603681fd99e607e63a4879683ef192468841f399fa07ce41f81f391f625220f7cd0f03df31840f7cdfd18bd07b61c48d0683d3343c0f4cabb03d3331c0f4cc6103d330940f4c73b03d31d3c0f4c0b703d303bc0f4caed167d0796921925283bf49049294001800244d20eec0012265075e000913083a700048974105820a3f8a0e7c1051fc1072e0828fde839304147ee41bf820a3f6a0dac1051fb100460088f6e828f051c7ad41b1828e3d620d7c1471ead06b60a38f548357051c7a9414d829a3cca0d4c14d1e61069e0a68f2e834b053479641a3829a3caa009c0131e4106860098f1e82830504781419f82823c0209ec13d1d95067609e8ec882930524757419b82923ab209fc13f1d3d066609f8e9c81fb03f4747419781fa3a3204ec09d1cfd026604c8e6c832b026473541438286396a0c9c1431cb1054e0a98e2e8323054c716412d825a38720c5c12d1c3506269228e068303343461b417d9a16163a0bbcd0306a902de05b817795b203ba0bacb3902eb2cec0bac0b702eb37e40774037806e33ca0b9ccff02e7177c0b9c20502e709f416e417189ce05c61e181718a2605c6131857882c32dfc631415f9a1e057e4ae815d984e31720a2c841028b2144079413b8a4a04ee29680f0800344a4000c001225504167ea8105820a3f5a009c14100273c1c009c0130275050609e8141828a0502009c1450027004c769413d829204f609e8eb0828b04f40a2c1451d69052675481499d56035606a814999ee1d1a06ac0d5029333cc3a641419d9e050677381419dd205060118ec8827b04f40a0c13f1d4104f609e814181fa3a4209ec09d027b0504740409d8132027609e8e6e8133399c04cce69012b025404cccf701331c1c04cc70f013333cc04cc09919f5025604a809d813a052667981498e1633ea008c147002300447ae41479e9e051e0838f50802300440a3c013028f05140a3cf4b028f3ce40a3c15b028f051c0a4ceeb02933b440a4ced302933b040a4ceb302933aac3be4147829a051e0088147827a051e0a0814781fa051e0a28147827e051e7a5814782b6051e7a681479e66051e0ac81479e3e051e78281478292051e73781479d02051e0a3815d9d2205767508eb482b73ce40adcf3702b73b646a841599e72) (ReplayFast.packedGroup 6 0x191c68842d785ae33fa261c6431a2113063268d108303087c0c04241848233ea11bc23719f512fe4408cf8897b176468744bb90f633e225cc88319f112de43c8cf8896b21f467c44b38d5633ca0b3c16719ed05a60b48cf682d705ac67b43a7874e34220b2c16519ed00b60168cf28963288c68344af9442341a037ccfb00df08ec037c23700df0834037c20500df01bc07844ad99ee12b62288390895719a4254c3c10af1129e68784a79822129e5bc837a86ff2934684421386fe084e1098cfe81db2e04076cb7701e5037e06f80ed81da03aa1f6c109151d087e10f83ec825b04b4721426f84de3fa2252c26f1fd5128e1378fec885b10b482244a1885a411a24fc42d20850bde17b906c892b0bdc837449385ee41aa215c42b20f91246215907e891f10ac83d442988524552213c4272309108e21191b6882f105c8e54415882a47521f2c3e524110f9e1f392128827104c913448d84de3fba245c26f1fe112262169048890f10b48254485885a4132241c2f720e1120617b907288ff0bdc83a447d8856420223dc42b210511e6214915688ef10a48ac446d884e461a235c427231111a621191b888cf105c8e64463882a475a22fc26f1fe5116e215908488b3104c914401380263db222bc3e52415114e1f39214802300447c3421799f2085e4b48216889b1d54077421f8b3a087e10f8d0e8887177c221c5130887194c311443f9a1e10fe55d843f92ba318221eccfb087b026c21ec51d046d0b6e1cd82da838b20a40e2c821038b33cc0e2ccfb038b02440e2443b905233ca21cccfb087320b421cc8290873093c182443799f210de43d8437815e21e221accf9086b2e14219c8e910f110c6613837a885f1b4c217c6c31a2908ee11d8cfa870f2e141c3cb8d0af10de6414837990420de6416837999e60de667d8379812208e2183c09119f5068647d8920831734440c5c5df19fd056e1bc815b8c5e32f20acca6b02b334240acc09302b329ac0acc38702b30d1468441539056054e40d831e829f1a9c679414d860e05364e38cfc828f29bc0a3ca6b0619050e09c80ea8133053477140118022004e0a380138026026609e80998292026609f809981fa026604e80998132050e0a1814f825a053e721814f9c7e053e0a7815399f2054e0a9815999e605660308e3c82a7004c0a9c13d02a705240a9c13f02a703f40a9c09d02a702640a9c14302a704b40a9ce4302a738fc0a9c6cd1c79053e009814f827a053e0a4814f827e053e07e814f813a053e04c814f8286053e096814f9c86053e71f814f9c7a1b62009c14f00270504009c01302a73d1c0a9c15b1dc5053e009814f9e92053e0d4814f9e8e053e0ac8f1a829b05340a7c023029f0674772414d829e0536096814d9c8605360a1814d8132053604e814d81fa053609f814d829205360118ec4825b054c096c12d029b06240a6ce05029b380c0a6c18b029b38540a6cd211c2d004e0a68013802606860cf81a19dea068677981a1834210be786842f9aae3c3a137c42f04df33e4137cfe504df09bc7f3442f885e10c667d84319fce10c64708fe4885f3f94217c25b1fcd10b64b3904085ef10b417bccfb05ef0bdc834442da0d210b6216842f932233fa216c2eb20d110ae83c842b862a41da214d14f085304248a84427884e10a667b8429a2fe10a622a9180884f4604213c28d22fd108e8d88423800e46ca20bd1c7082f0f848e24415a39e105600491d08827104c20accff082b489420ac2132445104e912841386fe488a1f3d20d07cf483c1f3c3e707db0de468843e787ce0fb61f68d0e88231ce4077440b851e01b21b4c09b06d10fc619e83f0880b087c202cc2703ed0ff685783fd93ee42c21fdd0c707f743241fdca1307f7283468a43f9984e09821bac37504310fde6bd85d887eb251c67e43f38d9e33ca1f8cc8b0c350fbe00280ee84f323fc13cc27919f90fb690683ed8b3a483a1f5c1b707d7070c14743e9a46a48e21f3d20d07cf087c90743e5a4060f9619e920485bb0b7467f43698a3a08ea0f0c3691a2507560ea81e183c203c21d6cb8907590f761ee8d1087c73afc1f1c7691d8101de2be807780ee15e21d2cf71074b21347b9423f99f608fe1d2823e87c313ac1f0c4ef07c3343c1f0cb8b1a0d0f7e3518cf286070c04181c2fb06070c0c1efcd1107bf33f41eecc27079d0f6e68883db86f20f3a1eccc43079d0f5e1c083d79a4607b21aec35d07ab0d9468943d3828602621e8c36301e10f3e65d8d10876b1b24351436da15e0db650090b086c3431c1b0d0c906c30d841b6c36d1a250bae17583b599f626721d7c3b5075d0f3622583cd8a26187a1e5c75f07971d9c07743c984720f266b88240877f10041dfc40d073509a667d826984d20efe289823a876b34241dacdb514ad0ece1528d0e876334441d8ccb7076337a465e43af94a234221caccb71a210c5618a8394875b1b3c43c43ab8afa0eae2bc83ab81020eae03b80f0875329c459c43a599f60e96694823a87472e341d1cb850b010e8622d83a188c603aa1cfc091073f06dc11b439d99f20e7636b839d971221e210cc4e704330864683439b825e0e6e09a80ea83b3343c0eccabb03b3087c630402599fe009616c8025804a0b720e8c1d903a307440784315862a0e6e4d88cfe873334241ccc0c30733034452b405f8f2e))) (q (q (ReplayFast.packedGroup 6 0x14361a682928a03140c280c0810b0513fe87e84ff946643ea27cd0db09f3435c27cc49509f113f6611837a89f70f0c27dc4ed0af103260648cf289f343cc27cd0ef09f3442c27cd10709f311ec27cc47909f3450427cd13f09f3128427cc48709f3468c24044f7935213de4d9818a89eb1bdc68a44f38bb613ce2f184c99a2213264d78cfe894b0b340b344a3936e128e4d5818a88db01ec0784439859a0902215c5df08573444215c31f079d10a667c84299ad60802030c06108531b3467944278192109e06980ea81cb1324072c0e506fd108659d8421817a05d21fbc42107ef2af4687431986320f9e1e38d0687cb439c88243d3a1ce43fa15bd0b5219903f607e90d2834742d486941138346044a0f8d0130871066e809819a832306447fd41ad9f1e3ea20d5cf651eed05267b28f7c827f04fc0a4411788da03f607e8117822e06ae0d581938856064e2148193884e064e0c981ad87ee06b61f3812d87ca04b609683d2834b06ec0f8412d825a06b209ec967056d04b609e81a4813b04b404e419d825a067204cc12d01311226096848888db04b423640fd825a03f208bc12d022d06ae09681aa885704b42154429825a10a2213c12d084d064e096819287ef04b41fb43e7825a0f9a1f2c12d07c90f4e09683d2835b04b40d641a5825a0692168c12d05a10b4e09682d2827b04b409e435b93a630fa191c3230b2905062a0835a813302640a0448981323bf20cec19d09110b461688ef885a70b4c77c409d813a3be2244c09d1dfd04f604e813c88b311649174127a3da049a241d1ed09050af615e91e0890312048f0426f84de122223fc47f091112861379198893f11fc8cc4001a222000223ed11108f91256887847c8927437c87b4491a1ba43da233d0df21f1002e00590c28397119c0e5446b88ce11aa231c46308d5123e80590228847402c81241059f72041217bcfb9084500460088fa0835300447cf419f833e06a20a0c14105ed0b461688ede813b027476f42d3813a0b4a246d2332471062670a81888917385c0c442c59c2a0b12242ce1705890aee15d91de84db09b4242448984da466a243c26d2329073e0e79190890b073c8cb409d813a3b1204cc09d01310b4604e82d088b3487c22c4413a436104a093d1f9024d120e8fb8126825347d409442bda3520af2240d1a7057909be8a2826e88ff450c1374001a24e000223ed1250001077689181dc88f744840ee41d7a23e075a23cd11d03ad074e88d81d288ef44640e9446d88da433a07ec0fd216d11b607e90b2801742740054125a1320492090d0950241046e848811a822f11b408b4113a11a045a07ec0fd022511b607e908e8397419c0e5446ba0ca072a0e4d061039106fe82f81be88d341740df41b5a0b206d20d5c4690355068e82a81aa81fb03f40d1446981fa415a233d03f0909118e81e848488bf40ec243445ba072121a22bd0370911114e81a8488887340cc250442da0621282215c42b0859066e816842c81fb03f40cd442ba05e03f607e90108853405407ec0fd1ff1109e07e8ffc820b3f4408244239fa604120cccfcf0331106e7e68198832f3f2c0cb44179f92065a0cacfc7032910567e28194832710540c941919f82064a07ec0fd032110567e180fd81fa3e9a1fbcfab01fb03f47c643e79f2203f607e8f7487cb3de407ec0fd1ec50f4e07e8f6683633d0c0d841af9e8206ba0d6c3d30359052679e81ac81fb03f40a443d381fa3cfa0d4cf1d03510bde78d81a8834f3c640d342e59e2e069a0d2c2e5034904fe78981a481fb03f409f42e59e2a03f607e8ef6827b03f477d4099827a02620cec19d013103f607e8edc85a73b8407ec0fd1d850b4607e8ec6825b04b41e941dfa47a077a167d23f03bd06267018188858b38140c44127824e114a094c12907cd049e0938456825304a41f242bd857a118a15dc2bb08290af615e846685770aec20b42bd857a0b4215dc2bb05890af68d78468857746b4211426f84de11aa136c26d08d9073e0e7842684df0b3c15d426d84de0af20e7c1cf04d90b3e167917084df09bc8b741cf839e45b2167c2f705a509be13782e4839f073c16742f7a29a11da137d14b08f1073e8a484288227422c08941cb88fe116a0e4c48108f506fe241847c836b125424841ab85ee10aa0d1c48f0347414c249419ba056127a082c10508bd06660e7848a832f072c24641958392128a0c9c1bf0949064613781919f7e06d20a4cf3b035504fe78881a2813b02740a440fd81fa066a04ec09d027d03f60c88198813b027407e4191832e064673e8191832a06467208192831306440c4c1891c310bc620d82eb9572341a0f2d23b03cb0794175d23705d748d4175d23305d7077c175d23f05d736b491e41f585d607d667f898683e307c40fa41e99b7e07a20b9c2f102e508ce6e38232843b112c10e43c9904210e21cfc39f19f509361268d0e82e3199c0b8437d87ee343a0adc37d02b50c161e48cfa81eb0c1467d404b81ea012a16fc2df19fd0b6616c8cfe85ab0b5467f4299853233f211cc23919f50e061c08d0689e332d468844ef99663442017c02f19e508061008cf889d7250c67e44e598ba343a26dcc651a1d133e4a58cfc899b252467e44cb928a33f207cc0f90de9132652a8d08898f00245d54179944a341a081c10302f10ffe08583fe898b) (ReplayFast.packedGroup 6 0x7ca32fca671681196e049865b88a20c92259c21f0967309c03643df99e60f7e57683df95ea0f7e20883df89660f7e1ef865b8f46196e4fe865b814a08f2041cd110107309c278407d810601f2326c28f0c31192e293864b89aa1602324c34f0c9327dc68346478372191e2ab8cf28a1b43f4286ca3721f5137e26f850c83f31b240fc45ad836616b60dd80f087a727c41f6421b88ee086e0e981a98bd20f4a0cfc213033f321430f415788a2086a04bc5ad012d00460098011835200467c580119f12004600881579ee2055e6b28f728133159c04cc09902af3c3c0abcf0d02af055c0cf45e9a22617a62f491148bc3459c2f0c5e10c8f341c323c3f722d117868b385e1957245a22e6d1db0b9b14548ec4013802607062f081c199e607062e681c199f207067b081c183823d7a2f0c5e10c8f33ec323cf610c8f20dc7af45cd9ebe17362e68f608bc33d7c2f0c1bd1ec1159e71f85679c7a159e2b385e18db233e2008cf830021067e244819e868f0d1c2f0c5e11a0d191636b87968c8730942724641984e10fa31fcdaf0f3918f6136863d857a18f68d2863d8b72073a31dcebf0c7703dc76046398426188a31bcd090c6f1144194c3bd06530ca46844635a15e18d61a790b08b17341c2c5c6d90b171b242c5c58b0c6b0d1467942db85b633fa194c09306510f1e1e183c7878e2ce221dc3b9087518ce228861a8c630e6c16c440b88163442317c44f01d518b63fc8b388c57186c315c7f906ad15f63fc831880ef01dc2bec4b50af918a62738627878615e230cc57d0c3336242c04319863215e22dbc4e71a0d13ae68884eb89d616da30bc37b0c2f37c41304613810a184e105823a829b0c6c0a6460f8882183e22780de8c1b261467f4425883e1096212860b843a341a303c3e10c0d182621e8d0882c711440b14607870e181e2aa831986322ce2284ccfb0a131424300c20d0475091e06b82479942091e65282468bb333e42ecc5d9097d17e603b85f98afa17e626e84b48b6333fc2d8c2750b6117de0f083d68beb0ef42fac5170af117ce31e918a820f4794083d1e3020f041c09d422b84563ef22f8d0c90be3361c8634353a15e0d4e1a990b08bdf08f41d845ed9ffe405a2f5cf730bd705147b84475a31611d68c6846f88ea11be23780ea8bd343f42f4cd8d21f5179e11e8b3c858b0b142f3c6830311178685785e193f242c21c7c381071f361413e41779a1205de6798177940205da1c5d0fd071743ec1c5c38f07170e2c68945db847a0e521b3d0c906cf0d9c86345d99b7612e22eac2c50bab1a140c445cd837a17364138cfa896b020c078443b8a42160a0f6c4b903db375425a40e9810a03a6099816c80cb20ac032c81b01e5011e47e843a801f03a4007c00f008f03ac023c04704fd014e0328052807f341c01fc3b9007f15fc01fc521007f00fc0f6c07503d9170e55a85c28b83405c2e045b59a1216d653385b48b872e240ae4145828a170e00481e28b8310b42e0c1b502350e361c68d0e89b70ddc26dcde709b50c3e276830e8b73462c2dccb01231916de11e8256871b09841c6cdd709b505360a68d108097079c025435ba1fa0d6e1c690fa830327440c0c35b030103667b980d983aa3dc2051c0d9014516d64fa837e8b67299c2d9cab5167114a62c78529954603ba290c5290a431484078405380a6344a21dc73f124107fe0ff843b819610ea128c73f04a116c610282dc8b5b145c68444eb89d616b605384cc89433424250d115094312841a3d0af068f0d1c85845a79f4a169e1078fa28a732e2429c40a18142169e04f83f48b4b0f842d2c319070d128685c84a188f6128686b84a1a282128687784a18942169688385a58902169623c85a5a346169689f848684b7239412dc25b19f5168667b85a1873605a2129c2530b431d0c67b459d851e167609d83488b2b2aec1ab43d787ae341a04bcd09012f0ef404b45939826164e56f859393fa0fb22c7c23d0a99163611e8b3e80930a0c024c049064102fe05f81748b17341c2c5c3bd064115ce30185738bf616022b7c4ed1a0d15a63a185698e9215a61278cf68acf38f42b3c0611c7d15967fa856584f23fda2b1c6690ac70f0c03b4561a3ca158609d91e28abf43f42afd0fb0abf153c2afca2d1a29062e4d6818b9372062a0edcf7303b7076c7b8455d9ac608022adccff0ab708142adc27505bd0d7e679835f812a0d7e04d835f87be0d7e5008d0883c30d7c0f0454b99f6152e105854a8aaf1d242abc6cb0f2d08f657a823c8a8b33f42a2c11d0a8b0a64080c79d01ef040407bc0f701d507ae19e854483c7078c0f54107820e0c7203cc07901e115565c485558a720e1a2a9c22705bd025e6848097812e0ca22a8cd0f0aa330442a8cb7f06ed04de77a8137826e3bca2a7d0fd0a9f28e487d436ba1920dae1b590c68a9b2cfc2a6cdf316750ca61948d08848b1e8c122c0a50a9102c60588245815e1332051c0a3048902ce05984ea8a97021411c454999e615260a785499b6a12ca2a3cc2707e910463a584108a8b323430d43d997de0f622a1c4d10a871374078454199f215065c382168a7f2eb4079453da3ca14f618e91e28a77025429dc09b0a77024429d40db86ee036e06d82608a770f7c29dc9f51a110c9e687832795820c9a29cc3c31a0d14d68f2853597b6478a299c2cd0471)) (q (ReplayFast.packedGroup 6 0x1ae62cc84bc8d6f105c35bc1970d6f3eec35bc5a71f5917c686d85f1a1e617c687a85f1a1c217c62f890d48d6b150c2c0448b890e122e0e7848ba346122a03ec7fb00f91ace09a86b387421ace07586b38b3207da358c92d0d63249422a46af85521abe35786b199ee1ac667c86b187921ac62a088e880fb063c03ecab700f91abe15486af99f21abe15685cd956e173228dc51b040d1ab617a8cfa85ef0c2417bc1a305ef450417bd0f105ef05e417bd10705ef440c17bc47905ef11dc17b4309a2720c261f3913682bb341c0aecab502bb2e240aecce102bb25ac0aec30902bb0ddc0aec33d02bb19ac0aec51302bb186c0aec28d02bb0574356c3310c5905764b5815d9a0e057655a815d86120576335815d8a2605765c4815d99c205761bb815d867a0576311815d82ba1ab668886ad8bbe1ab667f898482bb25ac0aecab502bb2e240aec15d0d5b0a7467e425199ee094606a82508203343c080c957020106f60de86ad906633ea355d0d10d5711e4355d0f1220d0b8e2ef82e385c6188a15ac96305690cce1998cfa8d531fec354ccdb0d5329ac59c46a78a0e1a9e2f1861e8863331421840c19a1e030655480c18f3a030606081ee8d4b331c2c746a39a1e1a8e67086a195760dda104c20901e11a764cb869d8ace33da01bc0370d3b348c01743b98772344a30bc6171a1d1a6e289861884b3096c12cc25913dd1a5e33483cc8d2b054411c469384b627ba080cd0f0203309c080ccc904c1037e06f81008c8332ac2a645d1957619021e9c74f07a50f9e53983e68b9733ec2e5c09b0199013e147804f8816013e02784c489df1744277c5cb0c35106620c84ef9a0e1b5a22acd1108ab095c22acdff09dd0a36146845588aa33da348c3cb0f391a3e28a86228d1b438c346c5f121c119be2888632888f1474223c4470c350f762ef83dc89931774264c5e50991039e0738256899b310c266c86509990cfe337833e8ccf2aa4333c7670f3915163fd85448027004c7ce40dd80263e6a04cc0990ccd003e06e800e8c9b195c32643d9989a0f6215bc2b71a2114e61f085388cf719ec687435385520d4a32dc65b19ed162e36b858a82c70bd40b1435f81220d7a2c9caad0b2513e619e84f8833f07d40cf41eb83ea07aa2aec55d19f117562ea8cf28d17304c1f6464d84c61936289864c8d1309e416e41ed83da33e2343c92b0971051e5338147828e341a29fcbb70a7d051e273814682f343ac0bcd0ed02f305e487146719a1e19c690b8671981e19c69158458856f0c4c15b46298ce218a212fcaf104bd12a633884a887fb0d1c1fec3fd1a111a163f8868595c62ce2341cd0f0d072e24341c97506ed19063fc87968b9b1b5c2e6c9690b99151e6888547863607da261c6411a1d12c668884b183ee12c66d284c2856f166c036416b82d633da0bcd0e102f317c415b414382f2050e6f684b0816733f4059cc27016702cc2a341318262050a340c1dd0d0318f4340d13f0cff11e433fc1d70cff17a4881467d89da33e20b5c16b0cfb3554192467b984a19ee55482608a8f151c67e467399ee19ce192867382da19ce227839a857b002407842b5956e0ad63fc807c84df1254137d10b04df11ec137d14104df441c137c47904df44fc137c26f056b440c15ac477056b44f415ac193056b0af415ad1a3056b469415ad19d056b0ad40e742f7a27e0bde89e82f784de0bda094c1290917468415dc2bb23d1005e67980178916005e00b8484835f06bc33941cd8646073233ccf7b1f2519de7d2867791263e8a31ed1410c7b09bc31ec4870c7919d65518675955a03ba1a9cd0f06a70a6c1a9ccfd0c810d1e1a98347868e33ca32ec26f0cbb064c31ed1a30901189611e8d1080fb1e5c03ec07d0f3115967fa85659fee15962b28625920233fa26dc4db1a1d132e67e84cb899e132e6f484ca85df2084177c1c505df0bbc67d45f9a3e217e615884828bc3078c7b843099a1e0c265c48308848706dc121c205048517363a185cd8fda1e5a198c7f906610fbe3b083ee8a77024429dccf30a7720a429d444581aa11163a1844584a611162b48445888a05b2198c3310b9b26542e6ccfb0b9b0ce42e6c9730b9b1b5c2e6c5cd0bc337bc3cb45cd8e86173612985cd82ae33da222c44507350fbe3b583ef87de03da2e4cd0f0b932e242e4cac106ed02fe4d98cfc813f033404fc23b013f00a42fc407d813e01f605f8b3a806b00d403e44ab8a2212aa29ccb890a7314e4190456783ea159e32e8567930a159e4cc8567932a159e67f856799f6159e2ef83cc860f265c183c995060f0c1c67b44f987c213e62e4837686230c4431244a191b612862748cf885ef178417bc5cd0c7909b62e6826d8bc213e20e0c5cd0383178425041938bc209b208bc1c1022f159c08b412d838204b62b38192820b0704082c56702590046008810485a7004417b409d8ace02720cec56703390b462b382d08363159c16941498382052204cc099036112262b3848888ff178423f40fd838203f62b380fc84df178413742bd8b9a0af20d5c1c1035512062e684808577173415d449f8bc2127a243c5e1090d073e2f081ce8ce707047b4466783823daa009c0131f090bf655a82fc8bf317e42bc45038a06199e27986228b7f087c2dfc5bf09c901e60408078845308a467e466192d6198667e8661984e) (ReplayFast.packedGroup 6 0x1b44328c28d0ca31fec192463d8c7a1b0224ad0ef092b434424ad10d092918f639d863d8e9e18f606a863d8e8618f631e8651864a19463fd86518ca21a3e688868f87321a3e2ef868f99fe2612328cccb0da118f6673863d851a18f6535863d873218f63a7863d8e7618f6355863d9a2218f62ef863d99fe2612271c4070d71135e2ef86b488433bd4210c1370d750d362cb834d89ae12f2149c5870527138c149c34d05271464149c1c305250e5e1cb842184be10860778421954a2cea1ccc3990843108431ec9950c7b266431ec69719f51086687842199ba10866df84218e76108653584218ff2108655d8421884218f648f81ee8733339c1ccc3990c7b266431ec9950c7b1a5c67d43998ca20e663a783998e760e6653583998ff20e6636883998daa0e664ca839999f60e6636083998e860e6606a8399930a0e664cc839999fe0e6633983998c7a0e664c2839999fe0e664cc83999a220e663fc83999b7e0e663a183998e9e0e6639d83998e920e6606a8399851a0e661ab8399889e0e66220839982960e6659e839981720e6655b83998f020e66075839987260e6612f839981de0e66683839984ee0e660fb8399843e0e662de83998b2e0e6634783988dab344436ac10b0dab166436ac0ef0dab0e5c0fb46d194d61b4636885e68d5f2a9405b46518e9e194639d86518cca194632886af8ff21abe35786d59a221b5667386d1816e1b46552858e8d9b0d8c1eb44359a1e10d667c8435886a1b365c286cd8f260dda359cd110d6704bc35946c79d7e027225ac587096b162425ac39b096b03ac25ac371096b0b6425ac27b09690e666798399932a0e661838399873233ea06bcb3d01af02e406bc0d701dd0e6635a83998ce60e661cc863d862218f631e8164873333f41ccc6b5073300141ccccf30733052c1ccc4510733113c1ccc37307330e64363c0eb0d8f0fd4363c34f0d8f26a4363c3930d8f0b64363c0270d8f081c363c1c3005d1b063a486c1860e33ca35ac98519fd1abe67386af8ff21abe53586af8c5a1abe2f386af95761abe68886af8ca2343a355c23d0d57179c355c78f16851a0e2c386228d0300a4340c03105b918f62c4839a8bcf332c2f3438988a20e22136c30904db436c136d0d704db43d4136d10b04db11ec136c00104db18f4136c26d0d0344fc340c68d0d55037668380dd84e6037602980dc8cef1a0c33bcab51a1d0a163298284886710cc67c4635849203ba312c31513dd17be58889ee8bdb46742f6c5b9071d17862f08f728b9b2abc11e4495a1d60e3e184838e87fb33ec1fec09b0475086e1f2821a876f02641dbc209076f15941dbc27d076f0c241dbcf7f076f3e5c1dbcfb1076f105c1dbd003076f406c1dbc453076f06741dbc2e5076f06bc1dbcf7b076f3e4c1dbcfad076f10541dbcfff076f405c1dbc42d076f06fc1dbc121076f42ec1dbccff076f41441dbc137076f06d41dbc09d076f046c1dbc13f076f42e41dbc1ab076f435c1dbc1ad076f43bc1dbc191076f44341dbc19b076f00041dbc113076f068c1dbd0eb071f4424340438399fe0e0e097837086db08f41b6ccb101410d1e1f183478c7633f2169cd990c9d03761c78d068023004c008c2d300230374008ccff002300441a3c6771f79037600980dd85a6037600880dd8b4e3eea009c0990027004c06ecf7f01bb0d1c06eccfd01bb03741b6c1db1f110d1e04c834780260d1e7bf834781ba0d161d28f8a84fb0ff413ecd0704fb0d1c13ec27d1a110b4e7da82d2866b21cc19ac0610ab90cc632a828480ef08dc03bc23b00ef00a403b40998132082679c82098ff63cda0cbc309032f438c0cbd0db032f43cc0cbcd07032f15940cbd00f032f12540cbc26d032f42e40cbd10b032f046c0cbc47b032f06d40cbc63d032f10b40cbd13f032f405c0cbc479032f3ffc0cbd107032f10540cbd0ef032f3eb40cbd0d5032f3e940cbcfa3032f0dac1044195861206562b28195a01e06567d68195832e06568018195a0360656229819588d206560908195a17606561368195a172065608d8195836a06560d68195885a06560ca85ec84fb0db413ec63519e501466838051868a014626b805183c201461eb805184fa01461db805180a2344a15accf7056b032c1c14253867a094e607862280fb0aa403ec2ad00fb33e403ec5cd00fb0cd403ec99500fb0ab403ecd7d00fb0a7c03eccfd00fb0aa403eccf900fb1b5c03ec6af00fb27a403ec96700fb266403eccf700fb0cc403ec07d04a70ad4129c5ef04a71d24129ccf304a71d3c129c73b04a707d4129ccfb04a70ccc129c51304a7094c312c6c10c4b188c312c28d0c4b171c312cab70c4b1604312cb430c4b0fac31245ef8e9217be67985ef99ee17be0fa85ef842617be4ca85ef99f617be19985ef8a2617be0db85ef847e17be2f786b5810e1ad22f7c7490bdf33cc2f7ccfb0bdf0ccc2f7c39f0bdf1d242f7ccf30bdf1d3c2f7c73b0bdf070c2f7c3eb0bdf04ec2f7c5ef1a210ad615a86c799fe261215ac2a9056b33e415ac2ad056b259c15ac9e9056b0cc415ac999056b07d415ac2b5132912962fc8458856b1b5c15accf7056b01f415accfb056b098c15ac513056b14ec15ac23b056b0ad4252c44b094b129434b4639990218e2360c2f30d83063c360c44b04a51af68c586bd84be463235dc7bd19fd)))) (q (q (ReplayFast.packedGroup 6 0x36fc028c74300a30354028c44b00a319a4028c67d00a31b7c028c6e300a307d4028c61f00a3186c028c7f900a30cf4028c43900a327bc028c30700a32654028c98500a313cc028c42100a30c94028ccfb00a333fc028c13300a304ac028c18d00a30b34028c23b00a30c14028c25500a306dc028c1c300a303c4028c051016f172405bcd07016f0f0c05bc3bf0bed0146843805183ea014613e80518cd2014622580519332014636f80518c3e01463fc80519b7e014633e805181aa01463a180518e92014667980518dc6014621c8051930a0146828805193de014627b8051a052014630d8051a01e01464ca80519f7a014667d805199fe01462d380518026014620d80518d72014680f805188b601460e48051824a01463478051860e01461ac80519f1201467878051826e0146244805185ca01460d78051813201467cb80519f620146279805199fa01462108051859a01461828051838601462f080519ef601467c980518d6e014635d8051a0360146229805188d2014609080518d56014686d80519f5a014620a80518db2014680b8051885a01460da80518236014636a8051a1ae014687a8051802201462318051801601462338051836e01462b0805181e2014611d805184aa01461928051830e014676c80518e9e014639d80518d3a01466888051831a01460958051826601460ef8051891a01462648051a45601468f88051849601462018051873601461a380518216014604e805181de014609f805189fe01460d58051a21601460d68051800201460c88051833601460898051834601468788051a20e01460ee80518b9e014690c805188b201462418051841201468898051847a014605b80518aca014221cc25b0873236c21cccfb087308fc21cc0910873261421cc43908411b8e36f86e38e921b8e67986e399f21b8e0fa86e3932a1b72370c44b0dc30bb419846df8a261b7e4ca8cfa8613096c184c8db06111b7667d86dd81220d6236dc1a30db743c436dc1790ca34434328467d8d3a19f66678d108ca300041c7463d85b618f601c82d88253468c094449f8cfa341a184ccfb06130244184c309093d0d6667d835984ba0d62308c4770da1129625283e88953145c25445db82421aaa2b2cab70acb299c5a241319dea04c60988ef28a0b105436c44a19d7e12863b58ec0893f0e7c185444582361b52043c23f010f0e7c043c0870a8510d66c084c086eb13a41bac4a106e9108621a816c881f081c207c421081f06dc18244038e92100e67984038122100e3a1840381aa100e201840f881e1116222849f873610d66ac81648843081c210c0f10843141411d41cb825605b20cad00f032b06740cac2e5032b06bc0cac099032b3e5c0cac6c1032b3dec0cacf93032b3ecc0cac199032b1ae40cad01f032b00440cac45b032b072c0cac00b032b33fc0cad051032b04dc0cac5a7032b07240cac09d032b04940cac13f032b1a3c0cac1ab032b124c0ca40bd817a2d021e8c4211de50e660d68190806f00dc6794309838608da17bc25f0a9904ee0e1813b87d604ee09d82f78bb6344213ec1f504f90afe2a08d0684fb0afc13ec27d05ef1d2417bc74305ef035417bccf305ef0c1c17bc99905ef265417bc98505ef33ec17bccff05ef112c17bc16505ef0b0c34b42bf99ce0afe15f82f799f6265215fc27d057f1d2415fccf3057f36fc15fc743057f1d3c15fc73b057f035415fc091057f194415fcd11057f0c6c15fc091057f1fe415fc995057f261415fccff057f0c0415fc9ef057f096c15fc8e9057f0dbc15fccf9057f146415fc1b9057f090415fc2bf05ef081c17bc16505ef165417bc35705ef184417bc61505ef343c17bcab705ef2afc17bc34d1a0d09f61e8827d9a1e09f666d827d8c7a09f61e8827d873209f613e82f799f6265213ecdbf04fb247c13ec91b04fb112c13ec74304fb1d2413eccf304fb035413ec09104fb059413ec99504fb10d413ec98504fb06e413eccff04fb0b34182419784fa065a0cac27d0329082613e82f682f309f40bc41af841206ba137c30904dd070618481c0822f159408bc209022f09f408b412d8aca04b6104812c820b0824082413f841204fa23fc30908fd03f62b280fd841203f20d1c27d0345123e184849e801709f400541918aca0642008c011091f159424744238aca108e00884228db315947ff46d584fa42e2368c3092279004e0098fb4813302647c046c180263eda35dc56520051ae62b290068d5709f485d468f84fa42fa2b4c309227d126e1849140893302647bf43d187a212661cc8499999a126668884998bbe12664c28cfe87a30f4424cc569093333ec4ca4439859a33fa1e8cdbf07a318f41e8c0d507a31d0c1e8c44b07a30c941e8c99507a333ec1e8c18f07a31fec1e8c16507a319941e8c39907a31d241e8ccf307a3126c1e8c49907a30f4421cccf9087306e421cc2a3087333f421cc985087313dc21cccff0873096421c43d199f60f4606a83d18e860f4619283d18ff60f460b283d18e920f4667983d19b7e0f4647483d192360f464cc83d1930a0f464f783d199fe0f4627b83d189e60f4616683d199fa0f4615183d18a820f4668383d185260f4628983d19a0e0f4667d83d18c360f4612583d184720f462e383d187360f460db83d187a20f5a328ca6b0ca30354328c6ab0ca3) (q (ReplayFast.packedGroup 6 0x11440a1ccf30287024c0a1ccf9028707d40a1c985028726540a1c99902870e240a1ccff028733ec0a1c51d028735840a1c5330c3d027e684809f99e6027e049809f8286027e0ae809f813e05d6474817582ea06364ca8cfa82eb34240bac45102eb024c0bac2f502eb14740bac1c502eb0cbc15f409f8cca027e255809f8782027e288809f86ea027e356809e82bb0a8c67e41439a12050e679814399f2050e4ca814399f6050e17a8143837210f205ecebf017b0fbc7604005800a1fe2043ccff010f02f416d402f8d36341a002c749000b33cc002c27d000b0014017c02f010f021c0a1c73b02871d3c0a1cd0f028703840a1cd110287050c4ca402d80e200b20a1cd0f02870bcc0a1ccfb02870cdc0a1c333028733e40a1c1b70287070c0a1c64d02b904ee03d8282810f021c09dc0050671038655d86a481af1b6406bc5c10da9021e3a4808799e6021e06a80878e86021e04380d7800a035e17980d7864a0c1a05ec27701d5021e0028087810e02f613180bd99f6265205dc1950905021e4c2808784fa021e00280878e92021e679808780fa021e6838087851a021e01780878e9e021e39d808799fe021e335808785e6021e1838087932a021e3fc808793d2021e4ed808799f6021e1998087898a021e0a380878d36021e06b813a8077046c01dd0d500771b5401dd0ef0077434401dd10d007500e616c803980720dc2028cccf0b1d00ee87585ec805f0354017c743005f112c017c005005f0bcc017c18f005f0c94017c749005f0c1c67940058e9e001639d8005800a00263348402800b0014004c3e100132664004c749001333cc004cdbf00131d3c004c73b00130354004c05100131fe4004c1f500130024017c995005f33ec017c513005f1b74017ccf9005f00bc01dc4e70077247c351402f9a0e00be55b802f8dae00be533802f8a9a00be0a1802f817605d2004c7f900130f84004ccf30013333c004cce10013343c004c4e90013139c004c375001333e4004cd07001333ec004cab700131b5c004ca6700130244004c5130013050c004c4af001327cc004c9f70013021c004c25b0013085c004c437001312ec004c1bd00130de4004c0e1001300bc004c0f3001300ec004c0090a85021e27380879a0e021e26e80879a22021e04380bd873e02f630f80bd8c4602f614780bd851a02f62dd80bd898202f612f820880a30014028c99900a31d24028ccf300a336fc028c44b00a307d4028c051017b265405eccfb017b024405ec513017b1b7405ec61b017b261405eccf9017b0cf405ec06b017b33fc05ec4c5017b1a9c05ec0f1017b150c05ec4d3017b172468340518ace0146688805183ea0146002805187c201464cc80518e92014667980519b7e014666480519a1e0146274805189ce01461ba80519a0e014667d8051879a01462898051810e014612d80519236085a002c999000b421c002c27d000b1d0c002cf0f000b1d24002ccf3000b36fc002c74f000b1cec002c051000b1fe4002c1f5000b100c002c5f7000b244c002c91f000b0c1c002c995000b2614002d00f000b33ec002cfbd000b33fc002d051000b144c002c137000b1b74002c489000b3e24002c2e5000b06bc002c4c5000b02f4002c18d000b3444002c58f000b0d64002c1e9000b2afc002caa5000b2adc002c3e7000b03bc002cd07000b15e4002c583000b0f5c002c00505ef0a4c17bc43b05ef096c17bc25505ef099c17bc07b05ef27bc17bc0f105ef081c17bc31505ef178c17bc50305ef0b6417bc4b505ef04cc17bc12b07a9063639d818d8e9e06366df818d84fa0636843818d93320636028818d83ea06362fb818d92260636807818d932a063667d818d9f7a06364c2818d99fe0636828818d8e920636679818d8a26063636e818d9f1206363a1818d9e1e063609b818d89120636172818d835e0636183818d898a063605e818d923e0636201818d8ff20636184818d850a0636221818d93de0636220818d862a06360c682f786b20bde0f482f787ce0bde2c382fe831b33fc0c6c5df031b063417bcd0f05ef076417bcabb05ef0bdc2a3418d8b0e06360c68397851e0e5e1cb83f587ce160a05ec5a7017b004c05ec41b017b1ae405ed01f017b026405ecf97017b3ec405ec417017b1aec05ed01b017b117c05ec1c9017b049405ec68f017b004405ec46b017b002c05ec513017b100c05ec1df017b1fe405ec6bd017b467405ed22b017b333c05ecce1017b276405ec295017b344405ec3e9017b343c05ed219017b161c05ec285017b177c05ec459017b0a3405ec451017b17e405ed113017b0a3c05ec583017b0adc05ec3e7017b33f405ed027017b0e9405ec453017b3dec05ec469017b3e4c05ec121017b3eb405ec6ab017b105405ed0db017b1b6405ec467017b405c05ec42d017b06d405ec11b017b1b5405ec26d017b13fc05ec0ef017b0f2c05ecaa5017b02f41fa44c599f613160db84c5840a0c120c6ccff031b34440c6c5df031b07dc0c6c4c5031b165c0c6463d8b2e18f62cc863d840e18c22fbc1f50bef1d242fbccf30bef33e42fbc995087333ec21cc5130db9100e3fc84038cc6100e329840399d2100e68784039a22100e55d858e86b308f41acc58f06b31abc59e4209956e197a0c6c599096902de67f80b7873618f2028c99900a31d24028ccf300a3) (ReplayFast.packedGroup 6 0x6c63b081b1847a06c608481b195be070205ed051017b004c05ec41b017b1ae405ed01f017b33fc05ec137017b122405ec2e5017b06bc05ec099017b3dec05ecf99017b3ec405ec417017b1aec05ed01b017b117c05ec1c9017b049405ec68f017b114c05ec469017b048405ec6ab017b436c05ed0f3017b004405ec46b017b002c05ec493017b032c05ec0d3017b3b6405ec0bd076d053e03e81ac80470b44011c023036102d667980b587d202d659c80b5967602d657d80b59a2a02d635f80b58f3e02d604580b58eba02d60a780b5816a08f21f4caff07d31f9c59d43d592a60fe2000c47d000300041eac5e922150f3633a826087833eb4282435b83460d6e0bc835ba1e20d6e884835ba2060d6e33f835b88ee0d6e2b4835b8da2122a0e0d051038300440e0c0130383106c0e0c6b90383407c0e0c46b0383002c0e0ccff038304dc0e0c48903830b940e0c1af038302640e0cf7b03833e640e0cfb10383105c0e0c6bb0383406c0e0c45f038307240e0c12503831a3c0e0c493038344540e0cf9303833eb40e0c41503831b640e0d0170383115c0e0c469038304840e0c6ab0383436c0e0d0f3038311f40e0cd09038310b40e0c3b7038306d40e0c63b0383046c0e0c35b0383442c0e043a995b20ea656f80ee8733265467d43979a1e0e5e5548642871712241c5c2e5071706bc1c5cf7b071705241c5cf71071704fc1c5c2910d8d0e2659f83898a9a0e26146813486eb1434136432d8ff20cb21b7c3e716790da60798369844613f21accb8906b32ad463343398386137a0e5c17b039506060c089c8866f0ef41c2432f88f60cbe0ee832f8bd2441a10dc49b0437045c10dc0fd043743b410dd109043719fc10dc21b065f15a4197c6d10cb90cb66f589ee86532a942084309956e0ea2137cd0904df4454137c38b04d907a617281ae83cb343c0f2c95703d104a61378129a20604a62fc812988ee04a622c81298da204a60f2812987d204a60c98129a45a04a62dc812885ff0c5417fc32d13dd0bde6d787988253073c094c1290825009e0138382857f3eb415fc505202d0a1e471828799f60a1e048836e84fb13fc136421799f6085e17a836883f7055c0ea41e9984e185a0eac28d03ab112c5a141ab88ea06ae00186bc831b33fc0c6c313010d05d60a882d681773c3c05d415d8122131206ac11301ab0e640cd40c588f215a203ec13f0355001648f800583ea001603e80059a1e00163a4800599e6001600280c59a1203166df80c5930a03164ca80c599fe031667d80c588a2031628e80c5850e031667d80c5812e031636e80c59a0e03162e48cf881270754214407d80fa024e3a4809399e6024e00280939a12024e3a1809381aa024e22880938a22024e4cc809383ea024e1c480938286024e1618093930a33fa03ec00500fb342403ec99900fb114403ec07d01271d24049ccf30127024c062cdbf018b1d0c062c0d5018b1444062c663018b04d4062cd07018b07d4062c389018b187c062c91b018b2614062c995018b33fc062c6dd018b0b34062c2690739027e3448cfe80fb027c03ec74900fb33cc03ec00500fb342403ec45100fb144403ec13500fb01f4683409f8e92027e679809f800a027e684809f8126027e6df809f8e86027e06a809f88a2027e04f80c583ea03164c280c5932a03164cc80c5871203163fc80c599fe031667d80c58a3a03160a180c58bbe031627b80c5859a031668880c58476031612d80c5999e27ba04fc005013f342404fc451013f421c04fd219013f1d2404fccf3013f024c04fd115013f1d0c04fcf0f013f1d3c04fc73b013f035404fccfd013f40a404fc09f018b4674062c6bd018b1fe4062c1f5018b246c062c985018b2654062c999018b196c062c389018b403c062ccff018b4144062ccfb018b3ef4062d22b018b0044062c137018b169c062c51d018b118c062c489018b004c062c00b018b0b94062c41b018b06bc062c6b9018b0264062d01f018b116c062c1c9018b0494062c68f018b050c062c5df018b178c062c2cd018b3444062c23b018b08e4062cccf018b096c062c1b9018b06dc062c1c3018b0b3c062ccf9018b3e24062c5e1018b3e5c062c11d018b3dec062cfb1018b3b64062cf93018b105c062cfad018b1aec062c415018b406c062c6d9018b114c062d017018b11a4062c42d018b0484062c1b5018b1aac062c11b018b436c062c6d5018b119c062d0d7018b43d4062c15d018b09b4062c6db018b43f4062c113018b066c062c191018b06b4062c1ab018b04fc062c09d018b3b04062c4a1018b1e04062c0ef018b03142c6415d891a057622c815d812e05762b0815d9a0e0576241815d8a8247c20a1c61d0287369c30f41358652342204fccfd013f001404fcd09013f114404fc749013f33cc04fc093013f36fc04fc743013f1d3c04fc0d5013f199404fc09f026b096c09ac143026b057409ac1f5026b246c09ac985026b265409ac999026b196c09ac389026b1fe409accff026b33ec09ac447026b061c09ac6a7026b04bc09ac13502eb14740bac58702eb16240bac0eb02eb0cbc0bac61f02eb168c0bacd0702eb0b2c0bac6d702eb17640bac1e302eb0a640bac3ef02eb2adc3cc415d81aa05763a4815d8e8605766df815d800a05760a1815d83f6027a0a1c09f028719940a1cd090287))) (q (q (ReplayFast.packedGroup 6 0x14ec037c4dd00df1344037c2e700df081c037c06f04330de410cc25b0431053e216814f83e2053e814814f8322053e1d2814e852333ec148c2e709290416008810588c604160058105891204161c5810583d2041604c81059f26041620b81059f66041680f8105835e041622d8105a03604160e4810588a60416201810588d204162ed8105a1b604162338105804604167d681058a0a041680b8105885a04160da8105888a041686b8105a1ea041636d8105822604160cd8105832204160d6810580fa041608282919ee20a461488ebe88330bc420cc4190f2d090667d824185ce090604d82418a1209062d6824086ff1a641bfc69f06fd125667d8495846e12562878420836f06dc24ac1c301e1123e001823c848333ec120c2e7048105be173816f810a05be099816e8483026c120c241091f146c11b448d854a33f2117c22f19f9122e3ce848b9b721e821ecccf907b325841ecc82907b31b3c1ec448184f233fa17dc82905f70bec679447f83761202223c3bd088f33ec223c5f5088f01ac22343cd9a1e0f3647e83cd88fe0f32240c1b30b3911fe616847f91fa03ba219c25d09f5106e55d841b89f215f21a8ccf906a325cc1a843e589ee27ba1ecccf907b32e1c21942cf8a32186a0f2ccc903c900d601a854483bf04040efc3d902bd064e20d81de825304a40ef4131891a077a08bc583022f35c42bd40fd87ca03f63178620802f438c00bd0ef002f0ca400bc0eb002f04c400bc01701fb045c07ec0fd032743b40c9d1090325077e0ef82cf8cda0b3a0cccfb1033111f67bd809887cb11041f2c5dd0c4109f6587827d955e09f6552827da31a09f613e80ee83270f940c9447b8072102a1fbc2eb07ed04d668481358a2204d223cc28d08f32b8430d447381ae03c2081c12b020711cc081432980860ca623a843c85ef1fe417bc9b305ef376c4f740d19a12034619480d185ee03465a280d19b6a034606884798e960fb2194cad906532b7c194c3cb06510bde5a282f785ee0dfa21ac615086911de1358477867e11de30d8435851a10d610e84348557110415544359a0e10d62768318865318fc1944179834605e2214c7f908532554214441b894a34421efc6c907bf1b5c1efccf307bf04d46834139891204e60ce81399dea04e67798139827218ea194c3f506530ca43cc43af87be153217bc9fd01a30ebc068c0d105ef1a4417bc3cb05ed0bee67d82fb81220bee19a842084cb138c68741ed9a1e07b64bb86a083af0bec312414599f2051625b8145828a07b20e9c63d19fd06a668881a9851e06a621a82648327075c0c9c41b0327468c0c9c193035318440d4c1a903a50d761ae83d687ef0f9c1fbc49716710bae1fb82ea84bf11bc12fc00304bd0cae18a832b865627ba224c6290631022e679808b8116112639c86a4886f148421bcd13086f14ac21b444799f6111e04d84478a2e01da210ccfb0843081c182441b88fe1202207c48f0901074e0e986d083331b040cc40138026103a20bc6c1081d026604c8f98882b02647cb414989323e5a09fc13f029107760ee849a83af075c2b4419983321ae2207c41b0d7106be20b86ba834f069c0d7436986d2343a1f8c40f19f5013e0278d10801f21bc266400d801a003a0e5c1cb19ed05760ae8cfa85a70b4c036434d869a343a1e9cab107a5094639e825085c7195c171433985ea1a5a0e3c1bd038d0cd6287833885ff19b417f432f884233da172c25b0669086e33685be82c7058c67b417d8eaa164a092c28d07e1048619e817c8237414408dc0130237106c08dc6b90237407c08dccff023704dc08dc48902370b9408dc1af0237026408dcf7b02373e6408dcfb10237105c08dc6bb0237406c08dc45f0237072408dc12502371a3c08dcf9302373eb408dc41502371b6408dd0170237115c08dc4690237048408dc6ab0237436c08dd0f3023710b408dc1b50237046c10dc6d50437435c10dd0ef0437443410dc32f0437004410dc46b0437002c10dc4930437000410dc3b70437086c223c2c50d7910f6683843da1c610f61b384948783405c1e0cf93078110ee336843b8cc6130a06bc01101af004c06bc41b01af1ae406bd01f01af11ac06bc00b01af026406bcf9701af3ec406bc41701af1aec06bd01b01af117c06bc1c901af049406bc68f01af114c06bc46901af048406bc6ab01af436c06bc46701af43cc06bc00101af017406bc36b01af178406bd0d501af3dec06bd0ef01af3e4c06bd10d01af17b406bcfad01af43ac06bc41501af035c86843ef87ea0fbe3cb83ef955e0fba045cabb01150cde684833781360cde28b8336857b0af411144378a4603c21ddcd09077711241ddcd090777026c1ddc3bb0709022e679808b8f46022e2a4808b8a9a022e045843795fe10de57d843789ea0f7a0a2cb7b028910a61fa84298f2e10a655783ca882743cc209c5f121c50dd66558b3a85631fec158c18513dd04a6883812988f204a62b48129a21604a623d8129893604a61588129a3e204a2073cd1101cf309c073c0e7010504b6162812c81e714f4079c0f306eb0dd4241441188f6126a201c1250d1d0fe68758650858b0b1467943f58f360fd66e287a085a304240e0cebf03833b040e0c4a103831d8407741b18b7206c68ce81b1967606c659c81b18f9e06c678781b1876e06c675f81b19d82) (ReplayFast.packedGroup 6 0x3de0f182988193343c064c96301930014064c7f90193125c064cd070193139c064c99501931624064c58701930cf4064c513019333f4064c1f50193189c064c3c301931064064c0c901ef10cc07bc25b01ef160c07bc0f7021f075c087c145021f01fc087c921021f078c087c279021d0516414814584320516679809780f60f5a03ccd1100f3177c03cc98519fd00d667e80359a1e00d601a8079854633e201ac999006b006c01ac513006b07d401ac61b006b113c01ac441006b112c01ac28d006b33f401ac417006b343c01ac7f9006b258c01ac005006b125c01ac1f9006b341c01accf3006b139c01ac091006b0cd401ac37d006b101c01ac0eb006b109c01ac097006b333c01ac985006b0f1c01ac319006b33fc01ac583006b096c01ac39b006b09dc01ac997006b075c01ac55b006b0b7c01ac673006b01e401a40979a22025e2ef8097930a33fa00dc513003733f400dcd0f0037006c04bc8e9012f0a8c67c401b9a1e006e67e801b930a006e4cb801b99ce006e4ca801ba10e006e3fc801b92c6006e4f7801b82fe006e251801b8316006e67e801b99fe006e687801b85a2006e828801b83ea006e90c801b8546006e814801b9f7a006e2d3801b8026006e4cc801ba01e006e80f801b88b6006e0e4801b8806006e67e801b8272006e787801b83d2006e76c801b826e006e2f2801b8b12006e31d801b813a006e09f801b8132006e7d8801b835e006e80d801b88a6006e234801b8bb6006e86d801b92c6006e002801b8ff2006e24b801ba1c6006e879801b8bc6006e2c3801b8bc2006e03e801b9f2a006e7d6801b8a0a006e80b801b885a006e0da801b888a006e86b801ba1de006e886801b8846006e231801b8016006e233801b8002006e915801b8bbe006e098801b88b2006e7c4801b835a006e0c8801b8336006e089801b92c6006e002801b8ff2006e24b801ba1c6006e877801b82f2006e884801b83ba006e67e801b99ce006e0eb801b9332006e302801b8b12006e2c3801b867a006e2ef801b9a22006e29a801b8b72006e2f2801b8bc6006e037801b8036025e8ce80978bda025e0938097812e0516490814584f205160a282f18d860bc636982f187be0bc62af82f186b60bc688982f189de162a04bcd07012f20a404bc1c5012f0de404bc219012f33cc04bc577012f089c04bc2cd012f059404bc427012f101c366401b92c6006e037801b800a006e3fc801b892e006e683801b99fa006e673801b83ae006e302801b8b12006e2c3801b867a006e2f2801b8bc6006e1e1801b8832006e00d80979242025e13c8097828a025e364809799e6025e048809782ba025e1eb809781e2025e1b180978736025e21381648037258c00dc00500371fe400dc4970037341c00dc6050037339c00dc8290037071400dccf30037006c04b42d199ce0b460fa82d193320b4620b862a85833444160c8fb058323f4160c31f0c69079e67d81e78b5a084202fccf900bf2b0402fc64700bd074610983dc812733e4049c7a10127133c049c061012502c6058831e803b266400ec44b003b344400ec655003b33fc00ec5df003b0c4400ec589003b1b8400ec1d3003b1acc00ec1f7003b0b6400ec371003b265c00ec3a1003b08c400ec01d065d05fe1518cf882a734240a9c341077504e676c8139891204e609c8153833a054e1e882d0828b33f40a2c7a1028b03dc0a2c10f028b07440a2410f8b7a0a6201eccff007b0efc01ec553007901fe2ec807f80fe12e2064c0050193122c064c7a100ff341c03fc6c900ff0f0c03fccf300ff160c03fc3d700ff0574236406580260196211806588c601960058065a03e019622d806583920196201806589260196244806583d2019623e80659f6201960d78065a0360196229806588d201962ed8065a1b601968798065800201967bd8065a226019668480659db2019686a8065a1de01968868065882201961c78065881e01968758065a34601968688065890e01962228065818a01960da8065a20e0196216806589fe019680b8065838201962828065813a01967d6806580fa3e5201ec2f1007b100401ec40d007b0efc01ec1f9007b03ac01ec0c9065d006e414801b99e6006e048801b9036006e0de801b8b0e006e2c4801b800a006e4b1801b8832006e17a801b84b6006e225801b8426006e2ef801b8bca006e301801b9a22006e2a5801b86f2006e0a9801b807a006e103801b841e006e166801b8592006e160801b821e006e197801b82ce006e032801b8a7e006e213801b8676006e0bf801b803601fe263807f8b3e01fe4f7807f87ca01fe515807f946a01fe251807f831601fe67e807f885e01fe3d0807f81ee01fe14c807f83ce01fe03f84a19a26128623083fe87cb1fe41f2438399fe0e0e13b838289370b0414c43fb8a260fee17a861a878b1fa41e2c7fd07f50ee61e283b885230a4424dc2e70c010a4667d82918b5a0a421f8ccfb07e3070c1f843f381220fce1f9853a876b0ed467944998f3a1266053858c892f2adc322405f80be157220bcd0f082f0bac20bcab7082f16dc1be424f99f6093e36e824f8866093e679824f9a0e093e56085568467343c119ccfd04670404119cc27046726cc119421999f608661738219837a08664148219849e1082037c4e700df341c037c6d700df33ec037c00500df)) (q (ReplayFast.packedGroup 6 0x3444049c28f056d01e6146807988a201e61aa8b3c806b006c01ac999006b07d401ac623006b144c01ac99519f5006e843801b83ea006e90c801b9a1e006e3fc801b92c6006e002801b9db2006e4cc801ba456006e109801b803600d61f1803589ee00d60ce803580f200d619e8035930a00d62c380358c0600d6807803599fe00d68288035802200d609b80358bbe00d62f18035813a00d66888035826200d60d38035999e00d622c803587ca00d64cb803585ee00d612d80359e1e00d667d80359f7a00d609f80358b4e00d604c8035802600d67d88035a03e00d60d7803588d600d680d8035801600d622f8035839200d62018035806a024e67c80939f16024e06c809383ce024e7c9809380fa024e034809389b2024e7d68093835a024e28280938322024e80b809383e2024e22b8093837e024e0da80938bb6024e2228093a1b6024e86b809388ce024e87a80938002024e0668093a04e024e0cd80938226024e0bc80938346024e8788093a21a024e04980d1a3e203462b980d18ac2034624180d18a5a03462f680d1872a034631380d18952034657680d19616034658980d19a0e034668480d187a61a42049c5e30127177c049c4f70127084c049c2870127024c67940cd854633e2049c25b01273444049cccf01271fe4049c96301270014049cbf701273004049cc0b01270f3c049c39501272bb4049c42901270514049c0cd01272abc049cb1301272c1c049c7890127179c049c8fd01272484049c1bd0125033667d80cd800a03363ce80cd81a2033649880cd81360336066817f837a24820a2c2a319f100d68438035933200d6002803592c600d600d803580f200d64c28035a0a200d6807803599fe00d62ef80359a2200d6667803585ee00d67de803599f600d62d38035802600d680f80359db200d61f18035833a00d609b8035813a00d60d3803589ee00d64cb80359e1e00d609f8035813200d67d88035835e00d680d803588be00d60e48035880600d6008803588d600d6005803583ea00d61f2803584b600d69158035a43200d6098803588b200d62dc80358bc600d630180359a1e00d62c38035867a00d610980358ff200d624b8035874a00d601a8145838a05166838145a1c6051603e8145a3e205164908145888e05163148145892605167ca814591fa05166848145a22605168ce81459f5a051608781458a0a05162418145a02e051622b814588d205162ed8145a1b605168798145828a05fe813817f876e05fe0cb817f9f1205fe27f817f90e610a20a2cd11028b24cc0a2c935028b1e740a2c5cd04ad01e603c8145932a33ea03cc079028b33e40a2c999028b006c0a2c4f7028b343c0a2c7f9028b258c0a2c14502ff144c0bfc3fb02ff13a40bfc25d02ff15e40bfc28d02ff112c0bfc3e702ff05fc13acd1104eb333c13ac0c9062d05fe2ef86b4828b01e40a2ccf9028b006c0a2c4f7028b084c0a2c963028b339c0a2c985028b0f940a2ccff028b177c0a2cce7028b07d40a2cd0f028b26640a2c513028b13a40a2cbf7028b18ac0a2c3db028b0bac25e407980f205164ca8cfa80f3343c03cc96300f3001403cc7f900f3125c03ccd0700f3266403cc01b00f300d403cc4e700f313dc03cc51300f30fec03cc28d00f3112c03cc079028b34440a2cccf028b0f940a2c25b028b15e40a2c57d028b0f9c064c3f701932abc064c41701932a94064cb3d019312f4064caed0193087c11740798bbe01e64c28cfe806b339c01ac8e907c9006e00d8035932a33ea00dccfd0037343c00dc01b006b0a8c67c401b9332006e01a801ba01e006e008801b9a1e006e2c4801b8b0e006e00d80798a2601e68f8807999fa01e609c8079a05201e6843807983ea01e690c80798ff201e64b18079800a01e676c8079a45601e624b8079932a01e66838079a1c601e67de807980f2032666780c98b7203264c280c999fe032682880c9826e03262d380c98bbe03262f180c98bca032623180c98026032609880c98bc2032631d80c98016032680f80c988b2032604e80c988b603260d380c9839203267bd80c988fa032620180c99f62032624980c9835e032680d80c988a6032623480c98bb6032686d80c9a1e6032600080c9819205168ce814581ee051612d8145888e05166848145932e0516787814580fa05167ca81459f5a05162828145a02e05162168145836a05162228145a1ae05168778145a21a05160878145890605162f68145876e051687581459f120516868814586d6079a087c513021f096c087c1c5021f0014087c107021f1584087c15d021f0814087ccf3021f09a4087c9ff021f02541da40f79a1e03de2c480f799fa03de31d80f78ff203de66780f7930a03de67f80f792c603de4ca80f7a01e03de2c380f7a10e03de0fa80f7932e03de0eb80f79e1e03de15180f7800a03de24b80f7a1c603de82880f7a05203de7de80f799fe03de2d380f7802603de80f80f788b603de0e480f7880603de67e80f78bc203de09c80f79db203de09b80f7813a03de0d380f788fa03de7d880f7835e03de80d80f788a603de23480f78bb603de86d80f7a1e603de00880f788c603de00580f7892603de2dc80f79f1203de1db80f7890603de08380f78ac203de41580f782ba03de13a80f78ab603de67980f7873603de36480f78b4603de1f780f78972) (ReplayFast.packedGroup 6 0x3de4cb8f0e81b333fc06cc40b01b311ec06cc20501b31a0406cc1510609034628980d189d2034612e80d18b0203464ca80d8819b2664066c963019b006c066c1f5019b0314066c513019b188c066c985019b33fc066cd0f019b161c066cd11019b2654066c06f019b0334068cf8901a30974068c0d90b0103364b180cd800a03363fc80cd892e033687180cda10e03364cc80cd806a033600d80cd83ea033606280cd8a26033631180cd930a033682880cd9a1e033680780cd8022033667f80cd8b4e03364ca80cd9f7a033600980cda03e033623580cd801603360a180cd851a03362c380cd8672033668880cd80de033606680d1a04e034622d80d18392034620180d18926034676c80d187c603460ce80d1826e034604e80d1834e03461d280d188fa03467d880d1835e034680d80d188a6034623480d18bb6034686d80d1a1e6034600080d19ef603462c480d1a33a034690c80d1a45603460c980d19f2603467d680d18a0a034680b80d1885a03460da80d1888a034686b80d18652034606880f783a603de05b840a81a3421c068d05101a3004c068d01f01a3116c068c1c901a3100c068ced901a30674068ccff01a304dc068c09d01a3069c068c47d01a33ec4068c1af01a3406c068c45301a311a4068c5db01a3436c068d0f301a30044068c46b01a3002c068c49301a31fe4068c96301a30c54068c99701a327bc068cf0f01a3096c068c3b701a317cc2c040c5932a031667d80c58a26031668780c59332031600d80c59a2203164ca80c599f6031667380c5930a031606280d199f2034606880f78b1203de2c380f7867a03de67f80f783ea03de3fc80f792c603de00280f7828603de37080f7815203de07b80fd8b3203f62cb80fd83a603f61cd80fd840e03f618a80fd85ae03f612c80fd84f203f60bf821081ef339c07bc98501ef265407bccfb01ef33fc07bcd1101ef33e407bc7f901ef258c07bc54701ef130407bc25901b3147c06cc52703cd034667f80d199ce03460fa80d19a1e03463fc80d19332034631080d18c46034614680d18896034622780d186ae034628380d18a32034618480d189d2034617580d19a0e034613280d1869a034607e80d18736034607880d1840e034613d82d6818b339c062c985018b2654062ccfb018b3444062c01b018b07d4062cd0f018b1fe4062c963018b2664062c8e9018b27bc062c315018b024c062c587018b1624062c01d018b074c062c547018b02a4062c5130c3d02a61ab80a980f202a6557825e8127144c31140359a1e00d667e8035806a024e1518cf880bb0a8c6874035933200d667e8035806a0176807805d9a1e01762c3805d867a0176814805d80360176843805d83ea017690c805d8ff201764b1805d800a017676c805da456017624b805d932a0176683805d99f601767de805d812601768f8805d8a26017619c805d89ce01760a1805da33a0176146805d88a20176684805d818a0176667805d8b7201764c2805d99fe0176828805d826e01762d3805d819a0176098805d88b2017602e80a984b602a608780a9838a02a62be80a98af202a624180a9924202a655780a987ce02a64cb80a9967a02a678780a9847a02a605380a98152034615180d187ea03467c480d18d920346242810480bb266402ed22b00bb486402ec7f900bb343c02ec1f500bb006c02eccfd00bb00d402ec58700bb001402ec99500bb33ec02ec09300bb144c02ec33900bb258c02ec49700bb341c02ec4e700bb050c02ec28d00bb031402ecccf00bb261402ec0cd00bb04c402ec45900bb33fc02ec44100bb467402ed1f100bb0cf402ec1d700bb03dc02ec05d01a30834068c21901a3027c49040cd99fe03362cd80cd862603362d880cd851e03362c180cd85a60dba062c995018b33ec062cd0f018b161c062ccfd018b07d4062cd11018b2614062ccff018b0adc062c313018b16c414740939332024e67e8093806a024e4ca809399f6024e4b180938ff2024e68780938b12024e2c38093867a024e81480938036024e843809383ea024e90c809399ce024e4748093930a024e4cb809393de024e7878093862a024e2d88093812603164dc80c5936e031628980c599f603162d880c58126031629a80c58b72031600280c5892e031687180c5a01e031600880c5a0a2031623180c5801603167de80c599fe03162d380c58026031680f80c588b603160e480c58806031624980c5827203160f480c5826e031668380c59db2031691580c58286031622580c58882031622880c586ae031603c80c5a33a031631d80c5810e031668480c5a226031655780c59602031657d80c59962031604e80c586ce031611e80c58262031609f80c5a1b2031622c80c58132031687980c59f62031600080c5835e031680d80c588a6031623480c58bb6031686a80c5800a031624b80c5a1c6031687780c5a21a031620880c5827203160f480c5827e03162d180c59a0e03161b380c585d6031667d80c58b4e03167de80c5a01e031615180c59f1203167c980c59f5a031628280c5a02e03160a780c5836a031622280c5887a031686880c5824e031687580c5a212031606280cd890e03368d180cd857603368d080cd839e033630880cda20603362a780cd885e03361fa80cd87de033605380cd87fe033649080cd86c60862049ccff0127))))) (q (q (q (ReplayFast.packedGroup 6 0x333c01ac017006b07d401acd0f006b1fe401ac963006b001401ac497006b341c01ac03500bb265402eccfb00bb0174049c33d01272614049c60301271814049ccff012702a4049c17101270f24049c4e70127098c049c92101270c34049c4470127265c049c8fd01270f9c049cd090127024c057caaf015f2a94057c23d015f0ea459e40a9800a02a64b180a9806a02a602e80a9867a02a64c280a999fe02a62ef80a98c0a02a630180a99a1e02a600d80a9842602a666780a9802e02a60fa80a991d202a605480af955e02be1e480af924202be47e80af847a02be35880af876202be5f880af855212fa054c96301530014054c7f90153125c054c9950153333c054c9970153341c054c1f9015333cc054c1590125027640d81a0812733ec049c7f90127258c049c1f9012733cc049c09101270014049c7970127098c049c3df012708fc049c0fd01270b34049c18f02cd017600d805d806a01764ca805d99f601764d9805d92c60176002805d8ff2017624b805d9a0e0176667805d802e01760fa805d9a1e01764cc805d80ba024e27380938cde024e684809382e2024e1fd80938a26024e14680939a1e024e1318093861a024e0a3809381920c6202ec03500bb265402eccfb00bb144c02ec8e900bb006c02ec9b300bb333c02ec01700bb07d402ec7f900bb258c02ec00500bb266402ec33f00bb186c02ec63300bb18ac02ec2d100bb01e402ecd0900bb2abc02ecaa500bb2bb402ecb0d00bb08f402ec42900bb0f2c02ec22f00bb23f402ec4cb00bb30c402ecca700bb20fc02ec86900bb14fc6064035802e00d66878035853e33f200dc0170037343c00dc01b006b0aa467c401d9a1e00761548cf88037007400dc01b006b344401ac017006b07d401acd0f006b1fe401ac963006b001401ac999006b125c01ac3c9006b341c01ac03500bb0174049c6230127144c049c99519f5017619e805d8b0e01764ca805d9242017667d805d82e6193201ac0351a210076673801d9a22007600b801d83ea0076687801d8ff200764cc801d806a00764c2801d99fe0076180801d80ba00762c3801d8b1200764ca801d99f600760e9801d803a024e0fb80938152024e289861e80bb344402ec99900bb07d402ec03500bb024c02ec99519f500d62ef860c8037005c00dccfd00370a7c687401783ea005e90c80179a1e005e3fc801792c6005e00280179db2005e4cc8017a456005e84380178036005e01a801787c6005e0ce8017802e0176667805d8b7201764d9805d930a017617b805d932e01764f7805d99fe0176828805d99f601767de805d9e1e017612d805d826e01762d3805d83d2017604e805d8026017609f805d8846017604c805d9f6201760d7805da0420176235805d80160176062805d867a01762c3805da01e017680d805d88be01760e4805d8806017607b805d99f201767c5805d9f2601767d6805d8a0a017680b805d88ae0176234805d8bb6017686d805d88ce017602e80afa3e202be06880af854602be28980af867202be27480af8dba02be09880afa04e02be0a180afa33a02be11080af99e602be22c80af885a02be14680af88a202be21a80af87ce02be0da80af817202be59e80af9a1202be88980af955e02be22280af95da02be11e80af879602be11780af91fa02be26580af986202be49080af815e03ce41c80f280bb258c02ec01700bb333c02ec03500bb0bdc02eccfb00bb144c02e40fd8ff203f64b180fd83fa03f63ce80fd8c5a03f63b383a880bb03dc02eccf900bb343c02ec99900bb031402ec33d00bb258c02ec7f900bb005c02ecccf00bb00d402ec9b300bb27bc02ec01b00bb07d402ec00500bb050c02ec28700bb0a3402ec44b00bb114402ec05d01fb0d5c07ec07901fb33cc07ecd0901fb2abc07ecaa501fb2bb407ecb0d01fb08f407ec42901fb08bc07ec3cb01fb23f407ecc3101fb132c07ec92101fb02bc07ec53f06fd03de4cc80f7818a03de19e80f792c603de3fc80f7802e03de66780f7806a03de4d980f793de03de12d80f785ee03de67d80f7803603de0fa80f79a1e03de00280f7892e03de47480f79a0e03de27380f78a2603de19c80f7828603de2bc80f7838a03de14680f787ce03de1e380d99242036659e80d9955e033647e823c818b005c062c035018b258c062cccf018b0bdc062ccfb018b006c062c1f5018b2664062c5130c45005e00b80c5932a33ea00bd219002f266400bd22b002f031400bc193002f344400bc035002f0f8c00bc01b002f421c00bc1f5002f343c00bc513002f0ce400bc623002f050c00bd19d002f261400bc587002f162400bc451002f403c00bccff002f414400bcd09002f444c00bc5a7002f034400bccf9002f3e2400bc995002f0e9400bc0cd002f005c06cc1d301b1005e4b18017800a005e3fc8017892e005e87180178022005e76c8017833a005e09b8017813a005e0d38017882a005e0cc8017a03e005e23580178016005e7d880179f7a005e0d78017a036005e22f80178392005e20180178926005e7bd80179f26005e7d680178a0a005e80b801788ae005e23480178bb6005e86d8017a1e6005e00080179332005e15580178626005e8138017885a005e0da8017888a005e86b80178652005e877801781d6005e88680178006005e208801784fa005e0fc8017802e) (q (ReplayFast.packedGroup 6 0x261403fccff00ff177c03fc3531a2100764b1801d8ff2007600b801d9576007600e807f83fa01fe27b807f803601fe67c807f842601fe670807f800a01fe4c2807f93de01fe67f807f83ea01fe4ca807f84b601fe2ef807f83a201fe67d807f9a2201fe613807f84ae01fe11e807f982601fe633807f87c201fe5f7807f844201fe1f3807f8a2601fe2c0807f849e01fe23f807f81fa182200ec01b003b33e400eccfd003b0a6c00ec01d00ff265467d407b8592126a03bc2791241007667e801d8036007600e8077932a00f6289803d99f200f612e803d85ea00f64b1803d800a00f600b803d8ba200f6030803d8ff200f655d803d8f3a00f6670803d8dba00f6127803d99e600f62ab803d9a0e00f6276803d861e00f62ae803d8afa00f6684803d837a00f60d2803d824a00f656c803d82fa00f6490803d9a2200f60538528803b266400ec513003b006c00eccf9003b097400ec2f5003b007401ec017007b33f401ec963007b001401ec5d1007b018401ec7f9007b2aec01ec79d007b338401ec595007b18ac01ec289007b13e401ec1d9007b0c9c01ec0c1007b036c01ec6a3007b07bc01ec55d007b341c01ecc07007b301401ecd63007b0cac01ec1bd007b27bc01ec921007b261401ec18b007b128c01ec4c9007b029c01eccff007b060401ec279007b32ac01ec299007b2cec01ecb45007b037c01ec3a902a5007667e801d803600761518cf88037005c00dcabb0037258c00dc0050037174400dcce10037007400dc03d0037014400dc01b00ef144c03bc99519f501464b18051930a01461f2805199fe014643880518bbe0a5a01ec03d00a3006c028c51300a3265467d401b803601464ca8cfa8037265400dc01b00a3258c028c00500a31fe4028c49700a3341c028c26300a31864028c08100a3005c028c5d100a31b24028ccf300a318dc028c3c900a33384028c1f500a32aec028c79d00a30ccc028c39f00a3070c028c3eb00a306dc028c3ab00a33444028c56300a30f1c028c12500a32b7c028c92100a3029c028403d932a00f667d803d8a2600f64b1803d800a00f600b803d8ba200f6364803d99e600f63fc803d892e00f6683803d803600f631b803d803a00f6670803d83ea00f6031803d957600f636e803d80ee00f619e803d89f200f60f6803d84c200f603d803d90e200f6436803d90d200f6688803d932e00f64f7803d865a00f6490803d995600f618a803d89e600f6264803d99fe00f613c803d8a9a00f6313803d878600f601e807f864201fe038807e80ef1fe403bc01700ef338403bc1f500ef258c03bc00500ef174403bc6c900ef33cc03bc01b00ef1b7403bcf8900ef024403bc49700ef341c03bc99900ef18dc03bd08700ef40a403bccfd00ef2aec03bc01d00ef154403bd21700ef47c403bd0e300ef1b4c03bc79d00ef022403bced900ef48ac03bc66f00ef0fec03bc47900ef0cd403bd11300ef112c03bc44100ef113c03bc3c700ef17ac03bd19d00ef153403bc63b00ef01dc049c0ad0127096c049c997012727bc049c32d01273c3c049c4a3012733fc049c55f0127177c049c15d01273444049c13101271584049c5b901271164049c195090500763fc801d802e0076670801d803600764b1801d800a00762e8801d8d920076679801d892e0076683801d9576007600e80938cce024e0fe8093812602a605480af815e02e628980b9932a33ea057c4e7015f18dc057c3a9089102a6131805c81270074049c7f90127005c049cce1012707d4049c01b0127258c049c00501271744049c6c9012733cc049c4970127341c049c21301272614049c3e5012733fc049c25b0127236c049c15d012733ec049c2930127167434d401d99fa007614f801d803a024e2898093932a33ea00ec017003b173c00e407b8bbe01ee4c28cfe803b258c00ec005003b005c00ec5d1003b1b2400eccf3003b1fe400ec497003b341c00ec01b003b18dc00ec4e7003b338400ec1f5003b2aec00ec479003b112400ec3c7003b096c00ec501003b160c00ec32d003b265400ec307003b33fc00eccfb003b131400ec293003b03c400ec07b003b175c1eb401b92c6006e00b801b8ff2006e55d801b99c2006e17c801b8b2a006e5c2801b803600761bb801d85120076289801d932a33ea00dc9990037005c00dcce100370be400dcabb0037006c00ec5cf0c55006e289801b932a33ea00bc0170037006c00e4035889610d200dc093003700d400dc01b0153333c054c017015307d4054cd0f01531fe4054c96301530014054c9990153125c054c3c90153341c054c4e7015302a4057ccfd015f2654057ccfb015f05c4057c513015f098c057c30d015f050c057c623015f0f9c057c28d015f0cf4057c0d9089102a668780a9853e005a049c0170127343c049c09301530aa467c4079889601e2049c0350127006c049cccf0127005c049c1f50127343c049c7f90127258c049c00501272664049c09301532abc054c0a9015f33f4057c995015f33ec057c0af01730cf405cc5130173098c05cc14301730bbc05cc44b017301e405cc0cd124102be28986228153005c054c29f1a1d024e00d80938ff2024e01a8093999e024e0fa80939332024e1ab80938c3e024e4ca80938a2633ea01ac017006b343c01ac03501270aa467c405d932a33ea01ac01b006b) (ReplayFast.packedGroup 6 0x2fbc01ac23d006b304c633401b92c6006e002801b807a006e2e8801b802e006e4cc801b8bfa006e1cc801b85ea006e024801b850e006e679801b8d96006e871801b9a0e006e46c801b811e006e12d801b8ff2006e55d801b8f3a006e044801b803600d667c80359f1600d633680359b5200d66888035930a00d667f80358b4e00d64ca80359f7a00d60098035884600d629a80358bc600d609b8035a0a200d68438035826200d610980359db200d6915803583b600d61728035806a018e0a480638b5a018e90b80639ac6018e7d8806386d6018e807806388b2018e0d78063a03e018e80d806388d6018e22f80638016018e0e480638922018e2018063a1b2018e87980638002018e03f8063a052018e031807b88a601ee234807b8bb601ee86a807ba1de01ee886807b93aa01ee4cb807b9e1e01ee1c5807b9f2601ee7d6807b8a0a01ee80b807b885a01ee0da807b888a01ee868807ba1d601ee2f6807ba21201ee093807b83ba01ee5fb807b980e01ee605807b87b601ee1ca807b86ee01ee1cb807b8c5a01ee1f4807b818601ee609807b810201ee077807b87fa01ee3b0807a80ff344403fc21300ff13dc0ef40638cd2005a024d0870093005c024c66d0093258c024c999009336a4024cd1100931fe4024c98500934144024c39900930bd4024c3e5009340a4024ccff0093169c024c99500933ef4024c0130093006c024cf8b009333e4024ccfd0093076c024c14900933ec4024c1af00934084024c45b00930724024c4030093108c024c4630093002c024c13700931224024c99700933c3c024c1e900933dec024cf9300933eb4024c50500934074024c453009311a4024c5db0093436c024c46700930014024c03d009327bc024c063009301fc024d0e3009343cc024c0010093341c024d22b009304c4024c0490127485c049c4590127128c049c18b01270bfc049c5d101272aec049c79d01270224049c061012714d4049c5e50127178c049c5fd012717fc049ced9012715d4049c6dd01271574049ccf30127358c049c1bd012716b4049c6c50127403c049c36b0127405c049d0d5012710b4049d0ef012706d4049d10d01271114049d0d1012743ac049c5ed01274424049c12701270774049c0810127026c049c3fd01270b34049c20f01270b24049c1670127024c051c33701470d04051c54501470764051c21b014716bc051cc1301472fc4051c0eb0147123c0ad409399e6024e55d8093800a024e53580938a9a024e0be80938d52024e05a8093847a024e05180939482024e5258093814a03e2040ccf301034674040cabb010314d4040c5b901031fe4040cd090103444c040ca6b01031534040c17d0103157c040c35b010318b4040c0c3010308f4040c11301030704096407f99f201fe12e805e80c719a400b40498ba6005a01ec017007b198c6874035854633e200dc017003719b400dc7f90037258c00dc0050037125c00dc8e90037341c00dc9ef0037006c01ac5d1006b2aec01acb85006b1b2401accf3006b36a401acd11006b17f401ac66d006b19a401ac663006b0e2401accab09c9006e00b801b8cc6343a00bc963002f266400bc0170037338400dcabb0037006c01ac03d006b0bcc01ac035009313e4024c6230093144c024c99519f500d64cc8035807a00d61798035803600d63fc8035802e00d655d803599c200d6024803580c600d667c803584d600d601a807f8a2601fe4ca8cfa80c70124031c99900c700f4031c2f300c7006c031c00500c7258c031c7f900c7005c031cabb00c73384031c49700c7341c031c06300ff144c03fc99519f5018e30f8063932a018e146806399f6018e1e3830c809301fc024c99519f500f64cc803d802e00f6670803d930a00f667f803d85da00f63fc803d957600f600d803d809200f601e806399f2018e02e8063806a018e2898063932a33ea01ac623006b00d430f405d84ba017201ec999007b005c01ecce1007b00f4031ccfd00c72614031ccff00c70bb4031c01b00c70014031c96300c71fe4031cabb00c71e74031c5d100c72654031ccfb00c7144c031c33900c7188c031c25300c7187c031c28d00c7106c031c25b00c727bc031c92700c724e40404049932a012603f8cfa807b018c01ec049007b265401ec03d19f5018e00b80638036018e3fc806399c2018e4cc806385f2018e2ca8063932a018e30f80638a2633ea024c01b0093005c024cabb0093258c024c00500931744024cce100931fe4024c9990093125c024c6c9009307d4024c9950093341c024ccf3009333ec024c063009301fc024c51300930ce4024c2530093187c024c623009318dc024c54d00930a34024c4410093113c024c41b00930f1c024c25b009327bc024c32d00930c54024c5b10093021c024c093009313e402440938d92024e679809380e2024e1a78093809e024e1f680939956024e24c808198ce0206436892080ff1fe403fc01700ff338403fc1f500ff006c03fc99900ff165403fc5130c3d006e00d807f8a2601fe4ca8cfa803b08f400ec4d71a21006e4cc801b803a006e179801b802e006e00d807f99f201fe55d807f99c201fe3fc807f80fe020623b8081867a02064c2808199fe02062ef808186a6344203fc01d00ff0bcc03fc01700ff006c03fccf900ff338403fc7f900ff165403fc28900ff))) (q (q (ReplayFast.packedGroup 6 0xf61cc803d930a00f667f803d8b4e00f6009803d884600f64cb803d9e1e00f609b803d891200f60f4803da0a200f6004803d933200f617a803d8cda00f676c803da45600f6334803d9b4600f6329803d80ba00f68ce803d8dba00f6688803d826200f6679803d8b7200f64d9803d88b200f60fc803d8d9600f667e803da05200f67c5803d9a0e00f6871803d8b6200f60ed803d8aba00f6231803d882a00f67bd803d837600f6005803d9f6200f67c9803d8ac200f6807803d835e00f67d6803da03e00f680d803d8a0a00f622d803d88a600f680b803d839200f6234803d885a00f6201803d8bb600f60da803d892600f686d803d888a00f6879803da1ae00f6000803da1de00f6886803d807a01468f88051890601460d88051876e01462f6805187ce014675f8051a1d601462bf805181f6014607f8049a1a201261b58049852201260428049811a10da01ec595007b09c401ec377007b07bc01ecc0506e900ee01a803b8ba6005a01ac017006b198c687401d803a00d64b180358ff200d600b80358cda00d64f78035a10e00d63318035a42e00d6002803592c600d63fc8035957600d63ce8035815600d667c80358ba200d6364803599e600d636980358d8600d624b8035a1c600d668380359f1200d64cb80359e1e00d64c28035801200d64cc8035802e00d61cc803585ea00d633680359db200d691580358cd200d66d180358ca600d61c480358c6e00d68ce80359a2200d60988035995e00d6655803595da00d62dc8035936600d64db803588b200d68f2803589ca00d61268035a05200d62af8035970a00d64348035982600d61388035a3e200d67b98035838200d62288035890600d68898194803b005c00ec6631a1d006e0a8823a8013005c004c66b0013005c004c5fd00130e64004c2f500132614004ccff0013178c004c009003715ac00dc01b003b00f400ecddb003b135400ec4e103cd006e00b801b9332006e00d801d8cc600764b1801d8cda0076687801d95760076004801d87c20076272801d8ad600766d4801d800a00763fc801d803a00d6814803599fa00d69158035826200d690b803588b200d62e880358cd200d68f880359a2200d64c2803599fe00d609b8035891200d62f18035a0a200d684380358bf600d61cc803585ea00d64f78035932a00d64cb8035995600d678780358a9a00d60f480359a1200d601a803b89aa0902004c017001319b4004cda90013198c004c0050013258c004c7f90013343c004c01d001333f4004c5d100130e64004c03b0013096c004c03d001321cc004c2e50013017c004401d9a1e007655d801d9a220076109801d8ff200764b1801d89ee0076613801d83fa0076080801d84ae0076609801c8013341c004c01700130e64004c03d00132664004c963001336a4004cd1100132614004ccff0013178c004c5ad00130dac004d0e30013421c004d0510013169c004c0050013006c004c6630013343c004c5d1001321cc004cf8b0013076c004c14900130664004c4230013403c004d01f001311ac004c00b00131244004d22b001304c4004d21700131164004d1f1001306ec004c1b300131584004c483001306e4004c66900134674004c5e5001304dc004c5b9001317fc004ced9001340a4004c45b00130724004c40300134364004d0f30013265c004c99500133c3c004cfbd00130414004c3b700130b14004c34700130424004c06500130024024c341066d00f612d803d933200f6915803d802e00f66d4803d826200f600d803d8cc600f690b803d88b200f6687803d957600f64b1803d800a00f62e8803d8cd200f68ce803da3e200f61cc803d8cda00f6688803d8ff200f64c2803d99fe00f62d3803da10e00f62dc803d8bfa00f62fd803d8bfe00f617a803d99f200f67c4803d892e00f64ca803d80a200f6364803d90c600f6438803d9a0e00f6871803d9f7a00f667e803da05200f6679803d9ee600f6351803d812200f60ae803d866a00f611f803d982600f64cb803d8ac200f6807803d859a00f6787803d890600f605e81648077266401dd22b0077005c01dcda9007704c401dc01b0077198c01dd2170077116401dcd0f00772aec01dc9630077001401dc5d1007719a401dd1f1007719b401dcd1100771fe401dc985007733fc01dc1370077122401dc3990077169c01dc5e30077414401dd087007717f401dc5fb00770bd401dc3e50077265401dc997007733f401dd02900773ef401dcf0f0077004c01dc1e90077108c01dc4630077002c01dc0350077018401dc1db00771b7401dc05d007711f401dcf7b007733cc01dcfb1007707e401dc6cb007706bc01dcf8b0077157401dcd070077438c01dd02100773e4c01dc5ad007706cc01dc1bb0077116c01dcfad0077403c01dc36b0077158401dc1c90077141401dd01b0077124401dc4830077100c01dd0170077114c01dd0d9007710b401dc469007743cc01dc1b50077176c01dc001007500d67de80358b4e00d6002803599f200d67c48035892e00d636480359a0e00d6871803599e600d60ae8035866a00d62b0803581e200d62418035a01e035a00dc017003715b400dc017003736a400dcd110037084c00dc66d00371fe400dc963003700f400dcabb0037012400dc01b006b33f401ac4f7006b309c01ac349006b07f401ac257006b) (ReplayFast.packedGroup 6 0x30606780c196862aea059ccfd0167254c059c9b30167309c059c0b101673044059c66d016713c4059c31f0167304c059c0b3079502c62e980b18cd602c667e80b1936602c64a980b18cda02c605880c193de030660380c0816333f4058c9b30163309c058c005016319b4058c9530163174c058c0a30163129c058c10101632a8c058cb1101630b04058c4f1016302c449040db94d6036e06880db9a12036e28e827081b333fc4c240d7867a2482061cb390187030c59d407fa1ae01fa06acb2d01ab467413e40d399b61392068c45106a900d601a8cf68147028c68740bd817a33da02bc05701ad00d622e8034802f005c67b40cd9bba0f32020c041065102d605a8cf6815f02bc68740c987e21252062ccad06d9028e66380a2818310c468740bd85ce03a205dc3d51a1d01260248cfe8173079468740ad867a18e204cc9670655020620a8081868a11f201bc743006f001467b402785b2009e013803780ee00de1128037905200da00cc0130033108c00cc13f0033026400ccfb1003306bc00cd021003311ac00cc00b00333e4c00ccfad0033141400cd01d0033117c00cc1c90033100c00cc493003302b400cd017003306d400cc4570033111400cc4690033176c00cd0d7003309bc00cc07f00330064040c361010101de67f807780ee0e4a05ac673016b034c05ac427016b0e6c05ac44102cd02be1f080af89b602be1bd80af956a02be4ad849e811f1584047c361011d02b609f80ad8782053a055c2e9088502a61748284814b142c34140a39826028e55683d48127343c049c95301270f54049caad048d023e0408482811311a4044c1bf0113413c044c42d0113169c15f4081a1b202068688081a1e60fe203fd0f100ff43bc03fc68d21a101ee673807b999e064a032c1750475018e67f8063a0a2018e2d380d480c329ac342405f84563eea02ec6590615014686d841280930dc4024cd6d05a900f658d82568077344401dc193007706ac36d4035830e00d6095803588ca00d60638168803b0e4400ec2cd0475005e06385a08013005c004c66b00130e64004c513001300ec004c03500132aec004c009003b266400ec017003b0e6400ec2f5003b19b400ec7f9003b258c00ec01d007b13e401ec4ed007b182c30e401d802e0076028801d8ca60076688801d8cd2007601e801d806a007655d801d8cda00763fc801d92c60076002801d80920076146801d88820076228801d889e007610e801d967e0076684801d868e0076871801d95da007600e805d99fa0176119805d98261a4200ec999003b005c00ec653003b344400ec7f9003b00d400ecabb003b19a400ec66d003b2cfc00ecaed003b0e6400ec963003b261400eccff003b169c00ed22b003b00f400ed217003b04c400ec459003b467400ed1f1003b001400ec5d1003b007402ec03b00bb21cc02ecf8b00bb018402ed08700bb096c02eced900bb076c02ec55d00bb06cc02ec1b900bb06ec02eccf300bb158402ed00f00bb05f402ec48300bb1a4402ed02900bb265402ec99700bb3ef402ecf0f0235012600b80498cda01264b180498ff201264cc804980a2012632980499a2201264c2804999fe012609b8049891201261cc80498b4e01268288049a456012601e8049a42e0126098804988b201262dc80498cd201268ce8049a3e201260028049806a01262e88049803a012601d804990e601267c5804980c2012655d80498f3a0126843804984b60126004804985ea012676c804984e201266ed80498876012680780499f7a01264cb804999fa012681480498022012600980499e1e01260ed80498aba012602f804988c6012680f804983d201260a480499ef601260d98049837601266838049a1c60126005804988b601267d880499f2601262b08049839201260d780499f5a012624180498806012680d80498a0a0126249804988a6012680b804988d2012621680498bb601260da8049a1b601262228049a1e6012686b8049800201260d88049876e0126877804987ce012675f8049a21a01262bf804981f6012607f80498bda012602490ea80a300f4028c96300a300d4028c01d00a32aec028c00900a3005c028c39900a30bd4028c66d00a31fe4028c59500a309c4028cc0706ed00f633180168077258c01dc005007700d401dc5d100771fe401dcabb00771e7401dc0890077007401dc08f0077421c01dc0090077266401dc01700770e6401dc2f5007719b401dced9007748ac01dccf900773e2401dc497007723a401dc8d50077218c01dc871007707e401dcd070077438c01dd1f100773dcc01dccf3007719a401dc6630077368c01dc65300770e2401dc6370077467401dd21700771a8c01dc4e50077344401dc13100772bfc01dcaed0077304c01dc2710077309c01dcca7007716e401dc9850077116401dc55f0077070401dc451007740a401dc9970077479401dd113017500d600b80358cc6343a00ec017003b19ac00ec009003b266400ec017003b0e6400ec2f5003b19b400ec7f9003b258c00ec01d006b00d401dcabb007700ec01ec4f9007b144c01ec61d007b08742b7403b807600f64b1803d8ff200f600b803d8cda00f64f7803d806a00f600e803da10e00f617f803da42e00f6002803d92c600f63fc803d957600f63ce803d8ba200f6030803d932a00f67de803d802e)) (q (ReplayFast.packedGroup 6 0x14dc2c24095999e025634e8d10807b266401ec1f5007b011401ec997007b002401ec187007b265401eccfb007b0ad401eccf3007b03a401ec985007b33fc01ecde1007b343c01ec3fb007b144c01ec339007b1a7401ec33d007b162401ec19f007b179401ec017007b042c01ec123007b096c01ec25d007b176401ec095007b0c9401ec1ff007b123401ec925007b24b401ec03d13dd02560fa8095812a045604d811482470024091c18702472664091c1f502470114091c985024733fc091c9970247343c091c995024733ec091c3fb02471624091c33902471794091c0170247042c091c51302470ad4091ccf302470074091c0b10247025408ac3f3022b342408ac5b5022b09441d44045808a04562898115932a33ea053c2eb014f09cc053c0030d49011e67980479576011e36483ae808b0024022c11d008b2614022ccff008b0024022c999008b187c022c5df008b3444022ccc9008b1794022c289008b186c022c5cf008b19dc022cd07008b011c022c045014f1024053c997002d011e0048047822a011e4c2804799fe011e0048047808e029e67e80a792d6029e14e80a7814e048e12d8123932e048e4cc81238c3e048e2ef81238c36048e2e781239a22048e66481238512048e1928123825a048e0918139806e04e63fc8139957604e60f68139849a04e64ca813993de04e6183813999f604e6655813999e604e60b181398d9204e6684813986be04e629c854c814f2614053ccff014f0024053c047014f33f4053c999014f187c053c5df014f3444053c289014f186c053c5cf014f0a74053c1c5014f04e4053ccc9014f19dc053cd07014f0e1c053c3bd014f3424053c5a5014f1554053cb85014f0f84053c96b014f00dc053c7f9014f2aec053c67b014f0934053c57d014f035c053cb3b014f0ea4053ccab014f029c0a2c9ef028b21c43d14139930a04e667f8139933204e630f81398bbe04e66888139999204e614481398c3604e62e781ec808f2664023c61f008f13dc023c985008f33fc023c5df008f084c023cd11008f3324023cc27008f095c023c349008f186c023c289008f25ac023c359008f341c023c139008f096c023c8e9008f2654023c1c5008f111c023c619008f33ec023cd09008f14b4023c047028b33cc09fc0910191011e0be8047808e08f209cc9990273187c09cc4f70273261409cccff0273177c09ccd110273332409cc00902730a2409cc96b027304e409fc9ef027f265409fccfb027f0a740614139933204e630f8139930a04e667f81398bbe04e66888139999204e64b58139851204e6613813989ee04e6109813984ae04e630d8139962204e62e78260826b2dfc09ac31d026b331c181412d904204b61bc812d844e33ea093c0f305ad0496068812580f204966e281d482370ab408dc0090237265c67b41138602044e2ef8372821f309c087ccc7021f3044087cb7f18cd04260de810990420bea082c5c31a1d040605581019a22040655d815e81ff0b3400d40fd9a0e03f687180fb80ae120a07cc2630d350186673806081ef0f8407bc4e706ed02d618380b5932e02d2079c901090103be109842a81d32654074ccfb01d32614074ccff01d30024074c99701d320a4074c0c119e5039e18080d881bf342406fc4510269030e4cc80c381b2030e17080c399fa030e4a980c39a22030e33080c3801e030e28980c384c6030e0618aba81b7344406dc66101b733f406dcc2701b7254c06dcc5901b7088c06dc3a301b7039c06dcbe101b72bb406dc23d01b7074406dc0cd01b7028406dc0d70c45030e61380c398ce030e30380c38446030e1d180c3851a030e5f080c383a2187a049c0c301270acc049cd11012733f4049c0a301273444049c661012733f4049cc270127254c049c37b0127088c049c86b0127039c049c09309d5030e67e80c39a22030e26180c3856633e2058ccfb01632664058c1f501631144058c09b01631474058c01d0c3d003e335800f99fa003e329800f9a22003e4a9800f801e02c633680b1936602c64f787f880cf3444033c9b300cf0404033c36900cf2c44073400f99fa003e329800f9a22003e4d9800f8cc6003e336800f80ce003e55d800f82be003e261800f922a003a041cc1102c1019e4ca806784b6019e67e80678ca6019e6888067932e019e33180678732019e28980678012019e06c806785ce019e336806780ce020e684808388a2020e04d8083803a020e13884c280cf02c4033c99500cf0e64033c51300cf0364033c2e700cf33e4033ccfd00cf254c033c65300cf3444033c9b300cf096c033c66300cf028c033cc2700cf0024033c66d00cf030c033c3e700cf299c033cd0700cf019c041c4ed010715fc041c0cf0107020c06dc24901b72bd411740cf99f2033e29680cf8a4a033e0f380cf8b5a033e00380cf8402033e11a831c81872aec061ccfd0187254c061c65301873444061c9b30187198c061c0a30187309c061c669018719b4061c9e10187030c067cb3b019f2bd411740b18162033e3298d1081830244060c0cb02d502ce17380b3812202d2058c653016302cc058ccfd016326cc058c9530163309c058c0b10183304c060caf501832bb411740b3816202ce67e80b3936602ce61380b38cd202ce06c80b3873202ce17380b38cda02ce12b80b3842602ce06d80b38166) (ReplayFast.packedGroup 6 0xd8c006c00d07fd000e06c800399fa000e22780038882000e0fa80038006020647e808181420206114808181d60206490808187fe02061b1810880cf0364033ccfd00cf25ac033c5df00cf3444033cce100cf13dc033c21300cf309c033c25700cf2bd4033caed00cf304c117404d809a019e06c806799fa019e1e48067802e019e289806792d6019e0fa80678236019e040806780ce020e68880838bbe020e1298083930a020e4ca808381060216490803681072664041c51301073444041c2e30107177c041c44f010707d4041c0f30107044c041c17301070b6c041c1510107013c041c07301e9019e06c806799fa019e13180679332019e1e48067802e019e225806799c2019e289806792d6019e146806783ea019e613806780ce020e2ef808385c6020e129808386f6020e2d28083810602164f38b3c810733f4041c0a301072bb4041c0c50107033406b406799fa019e4b58067820a019e68380679366019e613806783e6019e67080678106019e06c8067810a019e03380c2810b26cc042cc27010b07d4042c0ad010b094c042c0850691020606c808199fa020667080818a2602064b5808183ea02060a6808181ce02066888081984e02063308081820a020604180819a0e0206040808d86f60236056808d84a60236181808581de021618e80f881032664040ccfd0103039c040cd110103028c040c14d01031984040c0d90103098c040c3c901033384040c513010307d4040c3a3010304d4040c0ad0103036c05d404d853a0022022cabb0c5900f6090803d839a071a00bc1f5002f011400bcd0f002f046c00bc999002f07d400bc045002f343c00bc995002f261400bccfb002f33fc00bc017007b344401ec5df007b144c0a14017802e00f604a803d9bc200f6667803d936600f64f787f8802f038c00bd087002f266400bc1f5002f011400bc985002f414400bc995002f3ef400bccfb002f33fc00bc5a7002f004c00bd00f002f407c00bc997002f3c3c00bc137002f122400bc1e9002f025400bc081002f3ec400bc1af002f406c00bc45f002f072400bc403002f004400bc46b002f002c00bc09d002f409c00bc453002f11a400bc5db002f436c00bc467002f0e9400bcf7b002f00dc00bcd0f002f00f400bc035002f467400bcde1002f002400bd219002f48ac00bc25b002f278400bc8e9002f278c00bc0b1002f47c400bcd09002f0fec00bc513002f02a400bc33d002f162400bc61f002f071400bc01d002f344400bc131002f248400bc5e5002f023400bc085002f0fcc00bc5b9002f116400bc0f3002f23f400bcd07002f438c00bc4e7002f013400bc579002f3e2400bc3e7002f3e4c00bcfad002f141400bd017002f10b400bc1b5002f111400bc07f002f042c00bccff002f07d400bc39b002f005c047c2df011f05ec047c203011f081404740e39332038e0fa80e3808a038e4c280e3932a038e67d80e399fe038e4cb80e3812a038e01b80e39a1e038e01a80e39bc2038e00480e381d2038e1c880e3860e038e04d80e387e6038e67980e39a12038e68380e39052038e07181118bbe04462f281119a22044666781118222045612d811593c20456474811587f60456289811589ce04562c4811581ae04562bc811591fa04561f381158216045600b811c8217042c08ac3a9022b2ce408acb3d022b08f4557411183ea04460228111930a044667f81119a1e04466f08111932a044667d8111806e04460748111801204464cb811187220446183811199e60446414811181c604462ef81119a220446667811181321fe2074c99901d307d4074c04501d32614074c99501d333ec074ccff01d3343c074c2c301d3144c0a140e39332038e0fa80e38c42038e0a180e381ae038e1188126813b07d404ec045013b002404ec2a51a1d02560fa8095808a02566878095801202561528cfc807b266401ec1f5007b161c167403583ea00d60228035807a00d628a803583d600d601a8095806e02566f08095801202566878095813a02561528cfc806b038c01ac999006b07d401ac045006b002401ac187006b03a401ac03d006b145401ac61b006b378401acd0f006b265401accfb006b265c01ac2b5006b33cc01ac095006b092c01ac19f006b261401accff006b0cc401ac61f006b179401ac037006b035c01ac017006b042c01ac03502231b3c088c111022b0fcc08ac01d022b097408ac48d022b12e408ac4f7022b24b41e741119a2204464c2811199fe04464ca811199f604464cb8111801204460fa811184b604464ea8111803a04461ca811187e60446576811184a21132071c00901c7061c071c99901c707d4071c04501c72614071ccff01c7265c071c03d01c71454071c61f01c72654071ccfb01c70ad4071ccf301c703a4071cde101c7038c088c03502231b3c088c0ed02230134088c4b70223096c088c01d02230fcc01b404d8566343a01ec1f5007b011401ec095007b00f401acd07006b025401acd0f006b002401ac41d006b061c01ac985006b33fc01ac995006b33ec01ac997006b266401ac1f5006b0fec01ac513006b0ce401ac3c3006b1a7401ac4e7006b162401ac19f006b179401ac49d006b344401ac017006b00d4026cb01009b0134088c46102230e04088c2a50223044408accfd022b05bc08ac3b1022b014c08ac255022b)))) (q (q (ReplayFast.packedGroup 6 0xae201802b802200ae235802b801600ae870802b892600ae684802b9a0e00ae4fa802b826e00ae244802b9bc200ae889802b933200ae915802b84b600ae12e802b99f200ae7c4802b87b200ae414802b932e00ae1d2802b80ce00ae367802b8bb200ae787802b829200ae90c802b896e00ae41f802b908600ae0f4802b9f6200ae076802b9ef600ae0d7802b8a1a00ae072802b9f2600ae80d802b8dee00ae7d6802b88a600ae282802b88d200ae80b802b8bb600ae216802b80a200ae0da802b888a00ae03f802b84da00ae094802b80f600ae0c9802ba1d600ae4d9802ba1a200ae1e289ee80430254010c653004301dc010cd0900430024010c02f00430974010c2550043099c010ccf900430084015c067076500864cc80218ca600860fa802180ee008604780218c3e00860468021889e00861558021831a008605080218012008667f80218c1e00860158021812a00861c18021809200864ca80218c46008619e802184e6008604e80219a1e008601080a399c219da050c52f014311c4327402b82f6040a010c1f50043344c010c05300430d94010c27f004301c4010c12100431644010c141004305dc010c091004300ac010c0210143012c210409d854a0022024ccff009307d4024c20b009304cc16c402f801200be0178049905201261508cf8805f00bc024c999009307d4024c6530093023c024c62300933784024c0d7006d006e0fa801b858e006a017c095005f2664017c1f5005f16c4017c653005f01dc017cd09005f023c017c61f005f2654017c08d005f0a34017c623005f03cc017c049005f0544017c237005f01cc017c28f005f102c017c2d3005f333c017c7f9005f0494017c565005d020e3298083854e020e14e80838236020e0418cf8812b265467d408f8a26023e4ca8cfa811b3784046c999011b194c046c1f5011b113c046c995011b33ec046c513011b188c046c33d011b2614046c08d011f343c047cce103b102364cc808d8ca602360fa808d814a074a042c653010b16ac042c5990107000c6874077933201de0fa807788a20a2a030c44b00c33384030c45100c33424030c7f900c3190403240279332009e91580278262009e90b802788b2009e6888027804e01864c2806199fe0186828806180c201de55d8077802e01de22880779a1201de225807799e601de0be8077905201de026807799c201de4b58077851a01de31680778ff201de364807780ee020e536808391aa022a040cb8523e101de67980778c5a01de3fc80778d9201de536807793de01de251808a80cf0bf468340618bc601868148061802e01863028061809a0186004806180060186307806199c20186289806192d601860fa8061812201860658061957601862a8806180c2019e12d806784ba019e4cb806782da019e16180678596019e166806786f2019e03380779a0e01de5c480778bb201de2728077843e01de14c8077932a01de0f18077838608e2033c96b00cf04dc033c48900cf112c033c99700cf3c3c033c1e900cf3e24033c5a700cf421c033cce100cf07d4033c33500cf041c033c7f900cf1654033c39d00cf2654033d1f100cf438c033cfbd00cf0574033d00f00cf11cc24140618012018606580618122018600b80618896018667080618a26018622880619a1201860fa806180c2019e68380678502019e0b68067932a03fa030c1f500c3144c030c09100c3090c030c5e300c31814030c45100c33424030c44b00c30a34030c33500c303c4030c4d300c3019c030c06100ef1fc418c40678012019e06580678122019e0fa806782da019e4ca80fe804f005c013c605004f3444013c985004f26cc013ccff004f0134013c999004f005c013cce1004f144c013c96b004f0404013c3e10019000e670800392d6000e67e800381b2000e0018027804e019e0338077842601de2ef80779a2201de6138077814601de12b807795da01de57a822e80cf005c033cce100cf0134033c02700cf25ac033c00300cf144c033c1f500cf094c033c67700cf341c032cce100cb144c032cabb00cb03dc00640278006009e67e8027802e009e225802799c2009e289802788a2009e6848027889e009e0fa8027862a009e4d9802789ee009e688802784a6009e01380658086019655d80658ff2019621f80658a9a01962378404804f005c013ccfd004f000c013c4f7004f0364013c441004f113c013c315004f26a4013c009004f031c013c0eb004f0e6c013c017004f112c013cce1004f07d4013c513004f094c013c677004f341c013c96b004f0a34013c037004f2aec013c62d004f07b4013c077004f1694013c12d004d000e4cc80038a26000e0fa8003800601962e78622806300c4032400d88960036146800d957600363fc800d8b2a0036349857c8007005c001cce1000725ac001ccfd00070364001c5df00073444001cc270007144c001c06700070d64001cd070007139c001c0090007107c001c213000713dc001c25700072c04001caed00072654001c6610007265c001c3490007178c001c60500071144001cd0900071104001c1f500071714001c003001b08f4006c675001b05f4006c10f001b319c006ccf3001b0c74006c31f001b0244006c0cb001b0a4c006c0b3001b0574006c3a3001b160c006c1cb001b02f4006c0f1001b0954006c3b9001b) (q (ReplayFast.packedGroup 6 0x18c01dc07d0077008c01dc2c50077035401dc03700771b2401dc7a300771a1c06b4039933200e69158039807600e636d80398eaa00e64fe8039a31a00e658783ec80570084015c0e70057421c015c02f00572614015d051005733fc015c3130057409c015c99900572654015ccfb0057403c015cfbd0057169c015c0130057407c015c45b00570724015c40300573e24015c99700573c3c015c13700571224015c1e9005733e4015ccfd00570e94015cf7b00573e4c015c41500573ec4015c1af0057406c015c45300570224015c5db00570144015c0110057118c015c00b0057436c015c46700570004015cfad00571414015d017005710b4015c1b500571114015d0d7005748ac015cce100574864015c07b005707d4015c6530057343c015c0a500573734015cccf005700ac01cc0170073113c01cc44b0073467401cc28d007301dc01ccd09007302d401cc15d0073010c01cc0850073010401cc1a9007311bc104402f99f200be010802f81ce00be6f0802f863600be4ca802f99f600be017803991d200e64f787f8806307d4018c0cb006302440b6402f805e00c64c28cfe805f0084017c02b005f2664017c653005f33e4017c313005f000c017c995005f07d4017c513005f188c017c985005f343c017c0a5005f005c017c5c7005f00b4017c25b005f02643fc402d83ea00b602e802d80d200b6102802d80620842015c11d001100864cc80218ca600860fa8021801200866f08021804200ae679802b819600ae4ca802b930a00ae183802b99f600ae012802b99fe00ae262802b8a2600ae055802b99f200ae30f802b867a00ae015802d807200b6670802d80a600b633b802d9a0e00b602d802d805a00be017804f816a013e027805995760166030824c805f2614017ccff005f2654017ccfb005f014c017c999005f02ac017c1f5005f194c017c513005f187c017c44f005f0084017c009005f33cc017c0cb005f0c1c017c039005f3384017c025005f33e4017c33d005f19dc017cd07005f016c017c02d005f0484017c323005f0ae4017c02b005f052c017c2d9005f081c017c02f00b316a409e402d80e600b2017c985005f2664017c1f5005f194c017c995005f33ec017c513005f187c017c14b005f0b64017c7fb005f00e4017cce1005f0084017ccf3005f0094017ccf9005f1a74017ccff005f02ac017c33d005f014c017c677005f341c017c28d005f00bc02cc20700b30b4c02cc4d300b32cf402cc07900b30f9c08b4053932a014e67d80539332014e01c8053930a014e67f80538b9e02aa01cc995007333ec01cc021007333cc01cc3070073261401cccff0073266401cc1f50073194c01cc5130073187c01ccd0f0073029401cc4c50073113c01cc1d30073102c01cc02f00730b4c01ccccf0073002401cc03900a7096c029c02500a733e4029c02b00a73784029c7f900a70a94029c0bf13dd00e666780399a1e00e667d80398a2600e60fa8039898a00e6064803989a200e602e812480570024015c2ad00570134687402583ea10e2010c98500430254010c00900430084012c1850105008604a8021809200864ca8021933200860fa80218ca6008603b80219a12008604780218c3e00862258021811a008622780218c46008619e80219bc2008600480218042009667e8025804a00ae015803987ce00e6068803982ae00e601c80539a1e014e670805382fa014e03680538a5e014e2988053805e014e02c805380e2014e0358053855e014e110805384b6014e67c80538006014e3fd805382f6014e158805380a601fe4d9807f864201fe258807f85d601fe12f854c80db343c036c11700db12cc0574039933200e6329803983ea00e6052803989ce00e6017858280572654015c09500572664015c1f50057194c015c08f0057187c015c08d005700ac01cc0a5007300bc01cc06d0073333c01cc9990073194c01cc1f50073023c01cc61f0073023401cc0950073265401cc02b0073029401cc02f00730b4c01cc44b00730a3401cc1d500732cf46e2402f99fe00be4cc802f83ea00be329802f8c3e00be293802f851e00be103802f8d0200be34a803880572664015c1f50057194c015c08f0057187c015c44b00570a34015cd0f0057338402240258042009667e8025933200960fa80258ca6009603b80259a12009604780258c3e00962258025811a00962278025851a00963118025867a0096683802582ae0096012802b9a1e00ae05c802b99c200ae0be802b956a00ae258802b84be2d0a012c999004b07d4012c653004b01dc012c08f004b187c012cd07004b055c012c021004b409c012ccfd004b33fc012c995004b3ef4012c095004b112c012d19d004b0234012c44f004b0a34012d00f004b0aac012c009004b0294012c02f004b03ac012c0b7004b0094015c40b00570834015c5b90057150c015c02b00ff017403fc2b307b100be4cc802f83ea00be329802f814a00be03b802f811e00be807802f932a00be7de802f812a00be010802fa04e00be30f802f9a0e00be0ab802f99fa00be227802f889600be8ce802f811a00be146802f808600be23a802f805600be017807f851e01fe205807f85a601fe667807f83f62ada017ccff005f01a4017c681042100ae843802ba0a200ae67f802b8b4e00ae009802ba03e00ae22d802b8392) (ReplayFast.packedGroup 6 0xa63fc8029957600a64f780298a9a00a64db8029995600a6014802f99e600be414802f82fa00be364802f808e00be37e808a80530034014cd1100530a4c014c33500530cf41264019803200a64ca8fbc8047265467d4019a10e0066244801983d200662d38019840e006600a8019936600664f787f8802b3e2400accf9002b33f400ad02900ad001e67c80078042001e01680078012001e84380079f12001e00680078262001e68880079332001e0fa8007a456001e684800788a2001e2888007802e001e1cc80078cc6001e04d80079a1e001e90b8007801e001e22c8007802a001e8148007932e001e4c280079e1e001e256800799fe001e8288007826e001e2d380078912001e0f480078052001e2ba80078ab2001e2b88007a3e2001e8f18007870a001e2418007a01e001e003801980be0066166801984e2006630e80198cee006603880199a0e0066871801980ae081a003cd09000f33e4003c451000f005c003c0070033378400cc6630033343c00cc511003307d400cc37900330064011cd07073900664cc80199a12006622880198a22006667c8019802e00661cc80198136006601480198ae200661c2801983ea00661bc8019932a0066182801980ea00667de80198042006600380199bc2006633180199a1e00664cb8019930a006667f8019a01e00669158019801a00660988019a42e006622c80198ab200668f180198aea00668f8801989060066133801984aa00662d38019826e00660048019895a00660958019a0a200667878019802a00668148019801e006601680199a2200662dc8019a10e006606f801999e6006600c8023875a438a00cccf30033122400cc1e90033467400ccf89003333e400cc0190047015c011c023005f1754017c189005f00cc017c2bd06a100a66848029805200be4ca821680532664014ccf900533424014c4510053005c014c6630053343c014c985005333fc014c3990053026c014c009005307d4014c997005312b4014c51100530814014c2cd005309c4014c61d005319dc014c9950053341c014c5cb0053037c014c337005301cc014c3410079001e4c280078042001e4ca80079a12001e4cc800783ea001e12d80078b96001e67c800788a2001e00b80078732001e04d800784d2001e01480079f7a001e4748007a3e2001e00a8007a052001e9158007801a001e09880078cc6001e90b800788b2001e6878007801e001e2888007805a001e0048007a10e001e7c480079a22001e67f8007a0a2001e09b80078b4e001e2448007932e001e7878007803a001e017800783d2001e1388007800e00d633b8035a01e00d610380358ac203f2017ccff005f04dc017c489005f33e4017c999005f3424017c451005f005c017c399005f169c017d051005f0084017c995005f3ef4017c8e9005f47c4017c1f5005f096c017c5cb005f026c017c269005f0054017d029005f48ac017c00d005f04c4017c663005f485c017c459005f343c017c00f005f1444017c02d005f0024017d087005f3e24017cd11005f3c3c017c01d005f07a4017c271005f1874017c677005f403c017c073005f341c017d0e3005f041c017c0fb040d005667c80159a1200562288015802e005633180159a1e00561cc80158136005628880159bc200560048015801a0056688801583ea00564ca80158b8600564cb80159a0e00562568015877a005619b8015874e00561a080158686005600a802f80aa00be4c2802f99fe00be095802f825e00be1cd802f84e600be017803584b600d6474803584d200d62e58035840600d60148035840e00d6269803586c600d601f80dc805f0084017c00d005f3444017cde1005f26cc017c9ef0ff100b6334802d889600d2015c1f5027d00863358021804200ae08d8d0e804333e4010c04d004333ec4ca401383ea004e0488214801b0034009c5df002733fc4c2400d932a003667d800d930a00364cc800d8ca600360fa800d8a260036016800d8c3e0036009800d86720036006802181a2008614680218012008602280218566343a006ccff001b0084006c0e7001b3784006c31b001b00b4006c995001b2664006c653001b07d4006c513001b187c006c013001b0974006c02b001b343c006c02f001b1384006402f8c9600be0fa802f834a0842015c995005733fc015c999005707d4015c6530057144c015c61f0057004c015c25d005500b667f802d933200b60fa802d8ca600b6289802d8c3e00b6009802d84ba00b6673802d99c200b6687802d932a00ae052802b89d200b2009c0210027039c009cde10027421c009c9990027194c009c0770027444c009cd09002748ac009ccf900273e24009c01700270a34009c44b0027113c009d19d002700bc009cce70027333c009cce10027278c009cdcd00274864009c9950027265c009c985002701ec009ccfb00273ef4009cf0f002733fc009d05100270a54009c13700270c4c009c5a700270cf4009d00f00271224009ccfd0027409c009c01300570044015c1e900570e94015c4630057407c015c41500573dec015c00b0057116c015cfb100573e4c015c1c9005706bc015cfad0057100c015d01b00571414015c4530057405c015c089005710b4015c5db005706d4015c0510057436c015c4450057119c015d0d7005700ac01cccf3007320a401cc0390077))) (q (q (ReplayFast.packedGroup 6 0x4600080118022006e001801b8012006e006801b854a009a005ccf90017000c005c0010017002c00dc0090037003400dc01100370a9401340118042004601980119332004667c80118002004600b8011930a004600c801183ea0046289801186f200466f080118c460046008801b813e006e06b8036802307d4008c5130023094c008cde100230c54032400b99f2002e001800b8012002e000800b802e002e227800b8882002e146800b806a002e1f0800b8066002e018800b8032002e4c2800b99fe002e6f0800b83ea002e3fd800b82aa002e0a5800b932a002e0eb800b860a002e16c800b85be002e2f1800b84ee002e139800b81d6002e005801180b600460db801186c600461c0801195760f1a005ccf90017000c005c985001733fc005cde100171fec005c1d700170064005c1f500170004005c0170017052c005c2df001703cc005c00900170ac4005c03500172e14005d1f10017144c005c3790017001c005c00d001704c4005cd11001733cc005c17d0017002c008ccaf002308f4008d1e500231cfc008c48300232484008cc550ce1002e003800b99f2002e010800b805a002e55d854c800333e4000c0210003001c000c02d00033784000c00900030034000c13100033444000c999000348ac000c6630003485c000c4590003006c000c7fb00030ac4000c001001700bc55d4001804200068438001930a000682880019bc200064cb80019e1e000667f8001826e0006244800183d2000600c80019f46000600680019a22000600480018036000615880019366000667c8001932a00067de8001806600060188001a1c6000601a800187c200060038001805a000600a80018002002e001800b930a002e67f800b9bc2002e3fd800b83ae002e4ca800b8cc6002e002800b83ea002e289800b86f2002e016800b8012002e006800b9a22002e55d800b823e002e08c800b8046002e1c6800b867a002e609800b8052002e19a800b847e002e0ae800b8ae2002e078800b8642002e2f1800b869618c2000c033000300c4000d0e300030084000d08700032614000d05100030044000cf8900033784000c99700033c3c000ccff000304dc000c489000307a4000c41500030064000cfa300030664000d01f000311ac000c00b00030034000cd1100030024000c01b00030ac4000c9b3000340a4000c45b00030724000c4030003124c000cfb1000333e4000c7fb00032654000cfbd000306bc000d01b0003114c000c4690003176c000c0510003000401cc6630073001401cc03500732dfc01cc003007307d401cc51300730de401cc007007300b401cd19d007316e401cc3670073435401cc43d00732aec01cc4450073008c01cc1b500730e3401cc42d00730cf401ccc130073405c01cc0290073141401cc33500733eb401cc5eb0cf1006e006801b800a006e67c801b8042006e004801b8032006e0fa801b8a26006e1bc801b9bc2006e4cb801b800e006e016801b9a22006e00d8039802600e6679803982fa00a63fc80298052038200dc6630037001400dc03500370f8400dccf90037008400dc0030037006400dc1f50037144c00dc379003700cc00dc0310037261400dccff0037001c00dc02d0037378400dc0090037003400dcd1100370a3400dc4410037113c00dc5ff0037265400dc7f900372aec00dc1d70037008c00dc3c700370b7400dc0870037012400dc2d900370e3400dc409003704ac00dc01b0073304c01cc2550073099c01cc0e100730d740144003801e000a01ac021006b001c01accf9006b00b401ac7f9006b2aec01ac00d006b344401acde1006b27bc01ac9b3006b33f401ac009006b008c01ac2a509c900c60108031800e00c667c8031971200c655a803180621fe2019c0210067001c019ccf90067341c019cb8900672ad4019c0310ff10066010801999f200660038019803200ce6838033971200ce55a80338ff200c601680319bc200c600680318062344200cc0210033378400cc007003333e400cc02d0033003400ccd1100330064019cb8900672ad4019c7f900630874018c0230063005c018c66309c9008e32089ee8033008400cccf90033001c00ccde1003300b400cc00d003304c400ccd110033266400cd22b00330064011c0230063198c018d21700631164018c7f9006327bc018cabb005f1534017ccaf005f32ac017d1e5005f1394017c0810905008e01780238032008e010802399f2008e0038023804600c60168031802e00c61468031800600c655d8031806200ce3fd803380661532018c0090063144c018c985006333fc018cde10063265c018c00d00633444018c1f5006300c401ac2a5006b0b3401ac253006b018413040339bc200ce0048033801a00ce09880339a2200ce4cc8033a45600ce15880338d5200ce6578033a3e200ce8f28033890600ce22c8033854a485a001cde100070024001c00d00073444001ccfd0007000c019c9b3056100be55d802f805e00ce67c8033804200ce0038033805a00ce2a687f8805f001c017ccf3005f05f4017ccf9005f20a4017cde1005f0034017cd11005f08f4017c73f005333cc014c7f900532aec014c6c9048900668718019804200664c2801999fe006667c8019800e00660118019826e006682880199bc200664cb80199e1e00660168019801a006668880198032) (ReplayFast.packedGroup 5 0xe0048003801a000e688800383ea000e01b80038ff2000e0378003884a000e001800599fa00164d9800593de001612d800591d2001618c8005838a00162bc8005954a0016557800587ce001659e800595da001611e8005845e001647e8005843e001606b84bc80070a946874001800e000667c80018042000601680019bc200060048001801a0006688800183ea0006000800384b6000e4748003932a000e67d80038a26000e0e280038022000e3fd80038306000e0bd8003930a000e67f8003802a000e01b80039576000e08f80038232000e08680038026000e00280038052000e68380038122000e1cf8003847e000e01580038016000e0018019846e0066101801983c2006600b8019807e006613f8019801e00666898019803e012a00accfb002b07d4309400599f600162898005801200160fa80058502001610e8005802e001600280158cc600561f980158cee005600e8270802733ec009c513002707d4009c17d00272b7c009ccf3002716cc009cb39002708fc009c02b0027341c009c3e70027082c009c2030027134c009c05b00270784009c00500270a0c009c6490d1500460108011800200464ca801199f60046003801199f2004601680118012004600880139a0e004e0338013956a004e140801399e6004e009801593c20872008ccf900230084008c00100232654008ccfb002307d4008c25b0023144c008c1c5002323a4008c007002300b4008cde100230024008c00d00233444008c03700232614008ccff0023002c008c011002b00a400ac997018100464c2801199fe0046004801182fa00466798011932e0302005c00300172aec005c7f9001700dc005ccfb0017144c005c00900170a34005c44100170874005c3c7001715fc005c00b002305f4008c68b002333cc008c34f0023016c008c13b0055002e3fc800b806e002e0fa800b99f6002e289800b838a002e6f0800b8012002e006800b9a22002e014800b814e002e04b802a80072aec001c037000707d4001ccfb0007144c001c1c500073784001c00d00073444001c4d3000703dc001c02b0007304c0144001a01e00060008003932a33ea000c033000300c4000d0e300030064000cfa300030084000cde10003265c000cf0f00032614000ccff000304dc000c489000307a4000d0510003001c000ccf9000300b4000c00d00033444000c0090003421c000c1f50003144c000c3790003000c000c0010017005c005c00b0023004400ac7fb002b0ac400ac155002b052c00ac995002b075c00ac9b3002b3ef400ac305002b0b6400ac0150037178c00dc1b7003733cc00dc17d003700dc014401199f2)) (q (ReplayFast.packedGroup 4 0xacc0044003800600164ca800599f600160fa8005800a001e684800788a2001e28e80078512001a002c995000b33ec002c001000b0974002c009000b0004002c2b3000b000c002c007000b0034002cd11000b33f4002c9b3000b002c002cab5000b0014008ccc70023309c008c95300230364008c995002333ec008c1f50023170c008c4e500230f84008cb830023144c008c25300231604008c0cf03a1002e683800b801600460018011800e004600680119a22004667e8011936600460048011998e0046613801192a6004606c8011932a004667d8011800200460fa80118a2600461298011815a00460e8801188aa00465f8801197ee00461598011854e00462f780d280170014005c00d00173444005ccc70017000c005ccfd0017309c005c95300170364005c995001733ec005c001001707d4005c0250017144c005c25d001713b4005ccf300171864005c17d0017002c008cc11002302b4008c9b300230d24008c4eb0023033c008cbe10459002e0018007801a001e6888007998e001e67e80078002001e00480079366024a002c001000b34b400440038012000e1508001801a00066888001999e000667c80018002000e0108003932a000e67d80038a26000e68780038cc6000e00b8003851a000e4c2800399fe000e01680039bc2) (ReplayFast.packedGroup 1 0x132e000667b80018012000600080038006001600280079a1e001e150800e800b198c001c003000b343c002c001000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000002202000000200000020020000000000000210000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000002202000000200000020020000000000000210000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000002202000000200000020020000000000000210000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 57, 113, 125, 153, 181, 189, 193, 225] 0x200000002202000000200000020020000000000000210000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ false
    have hv : Q7.OrbitH7.ext p d 96 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
