import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x142e7e4fa)) (leaf 0x1c23646a859)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1696cb594)) (leaf 0x1e23bc758af)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1546a128e)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1c619c32863) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x113e2043e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1816fb2a8)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (.fork (leaf 0x1d636c6588b) (leaf 0x13f84e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 41 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 52 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 46 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 59 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 101 [109, 117, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x149e8c516)) (leaf 0x1c23746d8cd)) (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x10de14426)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x151872)) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14b8e6)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1762dc59833) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2b5)) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x121892)) (.fork (leaf 0x1e635469893) (leaf 0x13be70280))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(start h 2 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 105 [106, 121, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x146685508)) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b21642b849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x133836)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x16f6d729e)) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8d6a236)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15aeae292)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1887092ac)) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x120810)) (.fork (leaf 0x1a233c48851) (leaf 0x1386694d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 42 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 54 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 61 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 104 [103, 72, 40] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1468dc)) (leaf 0x1c237c6d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x110e1a268)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17a6ed2a4)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e80c)) (.fork (leaf 0x1d6334658c3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x164ec2298)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d61b43582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd0d9a244)) (.fork (leaf 0x3706c0d51a43104a054) (leaf 0x142854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 57 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 51 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 9 3 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 74, 42] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x145683504)) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x16c6d129c)) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1576a7290)) (leaf 0x1e63ac738e3)) (.fork (leaf 0xd619c31843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc48831) (leaf 0x114e22442)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1857032aa)) (leaf 0x2023f47a8ed)) (.fork (leaf 0x19a2b44688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758723e)) (.fork (leaf 0x1be33c6384f) (leaf 0x1376674cc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 42 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 53 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 60 7 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 103 [99, 111, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14ce92522)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b45282d) (leaf 0x1348b8)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1776e72a2)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee19c2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbfd782ee)) (.fork (leaf 0x1aa334628c3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1626bd296)) (leaf 0x1e23b4758cd)) (.fork (leaf 0xd219c32829) (leaf 0x129822))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x17a2d452895) (leaf 0x1388c0)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2bd)) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xced96242)) (.fork (leaf 0x3d06e0d81aa3104a054) (leaf 0x13de74282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 44 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 56 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 50 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(start h 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 6 (by decide))⟩,⟨(low h 106 [108, 110, 98, 122, 74, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x148e8a512)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x10ce12422)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1508f0)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xea1942a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbbd702de)) (.fork (leaf 0x1822fc5d89f) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15e6b5294)) (leaf 0x1de3b4758e3)) (.fork (leaf 0xea19431845) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x18bf102ae)) (leaf 0x5602c)) (.fork (leaf 0x17627c4d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcad8e240)) (.fork (leaf 0x1e636c6a8d3) (leaf 0x13ae6e280))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 43 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 62 6 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 105 [106, 109, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14785e)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xd619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17def42a6)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (.fork (leaf 0x1d633c658c3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14d86a)) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1722dc4c839) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd259d338)) (.fork (leaf 0x1b235c6a899) (leaf 0x141e7c4f6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 58 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 101 [103, 97, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 108 [107, 106, 76] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x144e82286)) (leaf 0x1f23646a859)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x14e8ec)) (leaf 0x1de3ac738cf)) (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1488e0)) (leaf 0x1d6394718a3)) (.fork (leaf 0xe619431843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457891) (leaf 0x114621440)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1558fa)) (leaf 0x2023e47b8f5)) (.fork (leaf 0x19626c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc658523e)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x136e6627e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 3 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14c69128a)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xba16c2681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2c45688d) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x176ee62a2)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x161ebc296)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2b9)) (leaf 0x79072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcdd94242)) (.fork (leaf 0x1e636c698c3) (leaf 0x141852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 44 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 56 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 50 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(start h 4 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 105 [109, 97, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1448d8)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1b21642a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x10c611266)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1706d929e)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb9d6c236)) (.fork (leaf 0x17a2ec5683d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14a8e4)) (leaf 0x1e63ac71863)) (.fork (leaf 0xe61ac31823) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x15787e)) (leaf 0x87)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc9d8c240)) (.fork (leaf 0x1a233448851) (leaf 0x1408d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 54 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 104 [102, 72, 40] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15069928c)) (leaf 0x1be36c6b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x11161b268)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x153876)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (.fork (leaf 0x1b63346588b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x165ec4298)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1722dc5a839) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c244)) (.fork (leaf 0x1ee37c6b857) (leaf 0x14167b284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 45 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 51 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 107 [111, 123, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x145e84506)) (leaf 0x1b634c6585b)) (.fork (leaf 0xb215c2a819) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14f86e)) (leaf 0x1de33c5786f)) (.fork (leaf 0xea1cc32855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (.fork (leaf 0x1822f45d8ad) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x1d639c718a3)) (.fork (leaf 0xe619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b448831) (leaf 0x115623444)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15687c)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4780f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc7d8830e)) (.fork (leaf 0x1a233c66851) (leaf 0x137e684ce))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 42 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d693524)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720d412815) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x110619268)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x152874)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1d633c668cb) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14c868)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d61b435863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac738e3)) (.fork (leaf 0x17a2d452835) (leaf 0x11ee36270)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x63e)) (leaf 0x640a813024043084)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x122814)) (.fork (leaf 0x3d06c0d51a43104a054) (leaf 0x13ee76282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(finish h)⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(low h 106 [105, 108, 98, 122, 74, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14968b514)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12589a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x10d613424)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1736df2a0)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbcd722e2)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15eeb6294)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca1d436865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762dc59893) (leaf 0x1378be)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x18ff1862e)) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcbd9031e)) (.fork (leaf 0x1b635469853) (leaf 0x13b66f280))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 43 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 55 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 49 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 63 7 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 105 [106, 109, 41] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15369f28e)) (leaf 0x1d639c728e3)) (.fork (leaf 0xce19431843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x13583a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x154878)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4581300)) (.fork (leaf 0x1d633c6588b) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x168eca29a)) (leaf 0x1121ed)) (.fork (leaf 0x1da1b43284d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11a804)) (.fork (leaf 0x1762cc5589b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x123816)) (.fork (leaf 0x1c23646b859) (leaf 0x14267d4f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,⟨(up h 101 [103, 117, 69] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 52 6 (by decide))⟩,(bitC h 53 1 2 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 108 [107, 112, 44] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1438d6)) (leaf 0x1b235464859)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14e86c)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb5563234)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x148860)) (leaf 0x1d6394718c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x11462126a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x181efc2a8)) (leaf 0x112a23)) (.fork (leaf 0x13623445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (.fork (leaf 0x1d636c6584b) (leaf 0x13f8ce))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 59 7 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 101 [109, 117, 37] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14585a)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x10e615266)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1518f2)) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (.fork (leaf 0x17e2ec5783f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1616bb296)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2b7)) (leaf 0x6a054)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcd593242)) (.fork (leaf 0x1e636c6b8d3) (leaf 0x13be704de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 50 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(start h 3 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 105 [107, 109, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x144858)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1b21642b819) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x16fed829e)) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d432835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb956b236)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15b6af292)) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe61ac31843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x11762726c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x188f0a2ac)) (leaf 0x7)) (.fork (leaf 0x16224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x120890)) (.fork (leaf 0x1a233464851) (leaf 0x140850))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 61 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14fe9828c)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xbe16c2781f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17aeee2a4)) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11e88c)) (.fork (leaf 0x1d636c668cb) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1656c3298)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d61ac3184b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb155b2b4)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd159b244)) (.fork (leaf 0x1be35c63857) (leaf 0x1428d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 45 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 57 7 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 51 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 107 [111, 99, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x145e84286)) (leaf 0x1b634c6589b)) (.fork (leaf 0xb215c2a849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x16ced229c)) (leaf 0x1de3ac678af)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11b806)) (.fork (leaf 0x1822f45d8b5) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x157ea8290)) (leaf 0x1d639c718c3)) (.fork (leaf 0xd619c31823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b454831) (leaf 0x11562326a)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x185703604)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc758730c)) (.fork (leaf 0x1de37c6784f) (leaf 0x137e6827e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 42 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 53 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 47 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 60 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 103 [111, 119, 39] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14d69328a)) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1742a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x20230440841)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1776e75cc)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc05792f0)) (.fork (leaf 0x1aa33462845) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1626bd578)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x11e635270)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2bf)) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcf597242)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x13e675282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 50 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(start h 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 7 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14968b288)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b616c2984b) (leaf 0x12581a))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x172ede2a0)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ea1d432855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbc5712e0)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15e6b5568)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ca19431845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x13783e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x18c7112ae)) (leaf 0x5b036)) (.fork (leaf 0x17627c4d88b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcb58f240)) (.fork (leaf 0x1b635469893) (leaf 0x13ae6e4da))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 43 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 55 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 62 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 105 [106, 109, 73] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1478de)) (leaf 0x2023846f8dd)) (.fork (leaf 0xe619c32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e6f52a6)) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (.fork (leaf 0x1d636c678cb) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1686c929a)) (leaf 0x10e1ed)) (.fork (leaf 0xda1942682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb355f2bc)) (.fork (leaf 0x17a2ec5989b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x107607262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd2d9e33a)) (.fork (leaf 0x1b235c6a859) (leaf 0x14267d284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 58 7 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 101 [103, 109, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x145683286)) (leaf 0x1b23544c859)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16bed029c)) (leaf 0x1de3ac738af)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x156ea6290)) (leaf 0x1d639471863)) (.fork (leaf 0xe619431823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c457891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x184f022aa)) (leaf 0x10ea1b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc6d8623e)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x13766727e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 42 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 53 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 47 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 60 6 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 4 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14ce9228a)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xba1542681d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x134838)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x176ee65ca)) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfe1dc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbf57723a)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x161ebc576)) (leaf 0x1e23b4758e5)) (.fork (leaf 0xd219c32849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x138840)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2bb)) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xce595242)) (.fork (leaf 0x1e636c69893) (leaf 0x1418d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 44 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 56 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 50 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(start h 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 105 [109, 121, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x148e8a288)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b61742d84b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xda19416825)) (.fork (leaf 0x1d62bc5582b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x150870)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba56d236)) (.fork (leaf 0x1822fc5d8af) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x15deb4294)) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1b432863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x11862926c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1578fe)) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xca58d240)) (.fork (leaf 0x1b635c6a8d3) (leaf 0x13a66d280))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 43 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 49 5 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 105 [106, 107, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x150e9a28c)) (leaf 0x1be36c6789f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb215c2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x11161b434)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1538f6)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (.fork (leaf 0x1d63346588b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x165ec4586)) (leaf 0x1da3ac5686d)) (.fork (leaf 0xda1ac3282d) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (.fork (leaf 0x1722dc54839) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c336)) (.fork (leaf 0x1b235c6a8c9) (leaf 0x141e7c284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 45 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 51 7 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 108 [107, 106, 100] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x146685286)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b21642b855) (leaf 0x124898))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x14f8ee)) (leaf 0x2023c4768b1)) (.fork (leaf 0xea1cc32835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb8569236)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15a6ad292)) (leaf 0x1e639c718a3)) (.fork (leaf 0xe619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13683c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1568fc)) (leaf 0x5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc8589310)) (.fork (leaf 0x1a233c64851) (leaf 0x13866927e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 42 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 61 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 104 [103, 100, 40] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14685c)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde19c27847)) (.fork (leaf 0x1de2c4578a7) (leaf 0x110619430)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1528f4)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc157b2f4)) (.fork (leaf 0x1b6334658c3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x14c8e8)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d61b43584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1ea2f45a835) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1111a5) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x122894)) (.fork (leaf 0x3d06e0d81aa3484a054) (leaf 0x13f677282))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(low h 106 [105, 108, 110, 122, 74, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x149e8c288)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b616c2581b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x173ee02a0)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbd5732e4)) (.fork (leaf 0x17e2ec5789f) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15eeb656a)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ca1d432845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2b3)) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae15429813) (leaf 0x121812)) (.fork (leaf 0x1e6354698c3) (leaf 0x13b66f4dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 43 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 55 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 49 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(start h 1 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 105 [106, 97, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x153ea028e)) (leaf 0x1ce394718a3)) (.fork (leaf 0xce19431823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd219c32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x113e2026a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1548f8)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4d82302)) (.fork (leaf 0x1d636c658c3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1696cb29a)) (leaf 0x1e23bc758e7)) (.fork (leaf 0xe21bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb4561234)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x123896)) (.fork (leaf 0x1f23646b859) (leaf 0x142e7e284))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 46 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 101 [97, 109, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 108 [107, 124, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d42ff4a7989ca12b41a9849a94ef11842b1845c94eb075c1e684de94e7138c539856707e129ce1f484e2949f07640e9897294a3136c1548a5109b6293c035897294a3136c0708a5094e3204c40a8a2d080a138a537c4e5092a159c24d49b583ce26d2536c45d0aa6118a535c28b09c929a627284bd08921252533c443088a25c2532c4e1046a00f40da4a63823604744b74a61872a055426c4a5f81ca04fa52ec11d00b5296e1dc83bd12e12966133826912e5295e12a825312dd29561e983d512e9294e1f584e294a305240a34a4f827e051449c8a4d829625ca525c47308ee05bc0d44a4980c60282523c403080e25d2522c24108b5290e0998507026d290613e847509bd28fe02182cd09c124de49b8972941f0f9c5074a3d875e25c250dc8ad115e286c25884e2947713741ce835f070928e614c81f4946f11342258970946b06e42704a338dba1bca518c727029a1ca2517c2e905c5262e44b898b113128b6409820f102928ae28580b694531fbc3ff4989908626244224a2591722892513c37309b526364c688c2944b26344604a23896e0e942664a21860e118250fc35505c52876436826b10dd286e456829b115d263645e898d117d28661b3836512e1285e1838460942b12d425c84f094271374183838694230e7c1c14a0f87ca25c2506c4e1141614bc0dc4a0b837a1382504c35f09c9281e0c9818d12dd2816257849694070bd419a4a0192f60b9c18182e293ff0834105897293fb12f427249fb885e10cc27849f787ee27da4fcc425083e13c24fbc3f912e927d617a844f05c527ce06080c312e527c60f881ef12dd27be0f281e312dd27b60e181c712e527ae46e88ec9327264c3be49e993261dea4f3c9930ef127964c98776936726cc35049e393661a7a4f0c9b30d39277e4d9869a93bb26cc34c499b93361a4a4edc99b0d2127664cd868e93af266c34649d593361a2a4cfc99f0ce9274e4cf867293a3267c33849cf933e19ba4e6c99f0cd9272e4d086169393268430a49c79342184a4e2c9a10c21270e4d685f4934f269c2f249c1934e178a4d4c9a90bad26764d485d492bb171c4ae899d0b7126fe4ae85b4937b134417649bb89aa0b3a4dcc073136f08d405949b583d625ba4afc17d036924ce499896e933325e416b83db05a9264e3b9897d0ee926562708039037a245c05b490b8166242c05c49a388a2114c4b8499f8cd225ec335499b8d0e1a244cbc2f901d2136a4d2c6770a3219e24d9c69513061a5a4d5c0af0c8126c64d886510c8226ac4d889af134219444d986070c2e18a44d886530c6218ea4d5c61b0a2618724d9c6410bfa14342ff49b1936226cc4d08619135e182c4d585fb134e17ac4d289971336267c4d18995132623ac474857a9327264c2c44995932a165a4d1c9a30b41267e4cf85ae9337266c2df4997932e173a4d2c9a50bb926ce4d089af135a269c4d4862d0c5e186c30e86170c0e18242fe85f70bca175c4d9899d133216dc2dc85b30b4e257c2d249b38b8e02c42e049b18c6218fa4aec95d0b4625dc2d2495d9332169a4d0c60d1302183a4d7c9ad135617e24d6c9ad135e26844ce89990b92172c2e185b70b7216cc2d3895d0b4926be4d485d8935b269c2f349ab935626a44d285da9357269c2f449a98ba225fc2e949a78bbe25e42f049a5932e26842e649979336265c2de499b933e266c2d6499f9346267c2cf49a39346269447488e70af126964c98586934726542ca49a1932e26742dd49979336265c2d5499b933e266c2ce499f933e268447388e50aed26864c98584933f26542c9499d932e26642d449979336265c2cd499b9336267447288e30ae926764c98582933726542c84999932e16644cc899b11c2237c2b8499b932615fa4ccc9950b19265e4cb899911c623842b94999932616024cbc58f132b134c2c54993899e15f24c8c0090a92002a4c7c0090a8e002a4c6c0090a8a002a4c5c0090a86002a4c4c0090a7a002a4c3c0090a56002a4c2c0050a02001a4c1c00509fe001a4c0c00509fa001a4bfc00509f6001a4bec00109f2000a4bdc00109ee000a4bcc00109ea000a4bbc00109e6000a4bac4d509a213b24b9c4d3099e13aa4b8c4d109aa13a24b7c4cf09a6139a4b6c4c9001525ae262800a92d3123c00549678876002a4b2c2fb000d258e169800692c30b14001495f8586000a4aec2c10005256e00382bf0009256600382bd0009255e00182bb0001255600182b90001254e00182b70001254600182b50001253e00182b30001253600182b10001252e0c480049293061c0024947830a00124a2c1830009250e0c080049283058c000493f82c2000249ec0f1000924ee0778004927303b4002493781d6001249ac0d1000124ce067800092630334000492f81960002496c085000924ae041800492530204002492780fe0012492c07d0009248e03d8004924301e4002491f80ee001248ec0590001246e02b800092330154002491780a6001248ac0510009244e027800492230134002490f80960012486c0490009242e0238004921301140024907804a0002482c0230001240e0028021000d2406002801f000d23fe002801d000d23f6002801b000d23ee0028019000d23e60028017000d23de0008015000523d60008013000523ce0008011000523c6000800f000523be000800d0005) (q (ReplayFast.packedGroup 6 0x1b2a540c9dd15021ae2477c8f111de25dc01e8a07004d2aae1a181171555287e185843f12f60bd41758a1e950f130c1774a7b898e11ea4edc9db0c8a29ec543865c93bb276c4ee89c30c8d262e4c58a1a966f262c59b4a8995122cda5b0c86b10ed2d7e434887696bb21ac43a4b5b90d221d25acc85310bd2d5e429885c96ab20ac53f4b53902220825a8c80f10412d3e408881e969b203c40f4b4b8fde20025a4c7cf0fc12d1e3e887e0968b1f443f14b4395161ef24c9c74b13252d063a68992967f1c9439c4b3d8e461ce24e9c7250e75274637d870c95232a4437549c795221ba24edc9db138e188a4edc61f0c6d27ae46289ea93c723144644b3b96761b4a4d4cb3b0da12a4659d8a910da9277e4ef86ba96772cec4d489e313b627444e986829677277c35f4b3993be1af24f5c8c713d5263645d898c943722ac50d4b379152286a55fc8a7157d2a3e4528abe931722044c54a8990fe262a4ebc87d13ad276643d89d894ff20dc53f4a8d906a2a324c4c83313122a2441e49899312211a545c789151527863c389e095531e1455449878f06261a4c9c759132527a63ab89e893cf1d544f349e58ea627924dfc72b133b1c544e0c6ff15071bc44e7c6db139b1b1c4eaca810d69277632d8a7a95032a1c54089dd13aa19ec32c89cc95032a043534a878c86270e30f8632938b16cc4e24a858b6227124f5c9eb150a270c4694a85950a236a4f5c9eb150e270c4684a87950a23624c5c98b112a2a1c445498b9316227a4ebc9d711262a1c44449d7931622724ecc9d911222a1c44349d99316226a53fca7f1512210253fc98910952a365468a89107d2a364c4884895172a2c5468a7f0f292a3654687a095172a2c3d649e193c2276453f879293b32a343cf49e195161eaa554caa913c229fc3c849e1951a1e72554ca8b0f51261e4c38aa914fe1e3a554ca8d0f35261e54587a69327264c4c38aa90ec9261e4c3877093d327a44f08aa90ec527864c3876e93cf279c4f08aa90ec127864c3876c93cb27944f08aa90ebd27864c3876a93bf277c4f089d10cfe27624efca810d5529ee53d89df13ae273c33e4a7b95021aa24e2c9c514f62a0c4e0899d137e2a3a52ec831105e297441782291061297621384e292f325e40368a5c9547204c40a8a7115452cd64bc805d00b52cce26e839f153528be4bd8a2e944725e452e49919322288a4fac97b13e9266616f8357133128ae51580ba96630e0c26e4b2f9302021a596c37109b52cae0fa84e2965325f41d3498f931e0aba593c0a509ad2c961c084dc96470fb42714b2187de138a58fc1f309c52c760fb84e2963707e42714b1992f2016a58bc09f09ad2c5605484d69627028426b4b118146135a587c0a709ad2c360d484de961725dc0134b09834e137a583c98503152c164c180f29607042c26c4b01820e136257fc10309b12bf608484d895f725ec1714af98286136a57bc14509b52bd60a084da95e7051c26d4af1836e1382577c1af09bd2bb60d584de95d70cac26c4ae9865a1362573c98f09952b961e384de95c706fc2704ae1836a138256fc49b09c92b7624a84e495b70e1c26e4ad9893a139256bc49909c92b5624b84e495a70e0c26e4a9386fe1372513c149029e289a4d3c037006a137c16584d893a327444d3865f0cae195406484d6934f269c26b86310c6a2a4c30d808f0c392b4626e83810aa20e12567c10509b12b360cd81a112dd2b2e27284bf06be29ba564c097012a25ba563c4130abe1062562c6d7067a1b62561c487158311842b0845a951f2a3c2e24a1b943622ca55fca1b1161269e4d3864a95072a0c2f84a7b94f6180255ec47f08c12aee26d807302ba29f255cc3c509bd2ade4468287111d2ad609a851b02712ace141827f09dd2ac63e981c90fa92abe39383750e512ab640983fb10292aae1a4811912ea26144b94aa98eba26843ad4aa78e6a1cdc39387290e3614a43894aa58fa60f343ea4aa3880213c2550c1ad09bd2a7e26b80a10a22027a54ec39f06fd2a6e16e837e9533137c0d8850303592a5e25484a309e12a562458a5b08b5257626b80a90a0602924d5c303061225c24d0c3a309b926be17b8334935b08541fd84e2936306ec27049c986320c6c4b849cb92ee0b1a4cfc315061a25c249ac935127e25ba4cdc46d088e29b24d9c7d303a21f524d2c4170aca104a548ca91134a26cc4cd89d30d0a267c4e589c9136226b44d789a10cca1954333861b0c6226ac30d86550bda026426b49ab8bea18244d5861b0caa02b42fe49ab8c2e181430a862b0c7626ac32649c9939218943188638939718c44e5863b0c9e26c433349a595021aba548c6c30d822a4435889a50d652a464e9868113b6278c4d4ca810d59274e4e989a9134e193c54889cb0c7926a633189a70c92190433086570a2a19524d3ca910c6218e2549c9c70c412a464e389c90c4d271e4e38a911526269c4d48a8f12b92a4e54185f2952329ec3014a8f8b8228fc2e149878ece261c3b44a8d8f2e26143cc4a8b8f460f0c3d24a89907608dc41c4a87910629044424a1b943622bc14888ac9437286c27249c3919a263c4674a8591aa264446b49cb939218ac4e58a7b135e181a4e4c9c9150a2a0c4e14a8594f61812541c5ed09ae01942f74a818d46137418e86a494ff1e340bf878a94fb04fc26d4a7b8bfa) (ReplayFast.packedGroup 6 0x2622630cc6115252ee65dc84da924f249c4968134924b2494494813498c30d741ad897094c313745308ad30ab22c9253ac7d314ea1f5262fc7d50fa607340ea8c5d89c22a9426f4c5b8fa614d43ea4a7594ea073c2704c5989ba0bf41cd8ada98af0f740ee84e2947b0ed451e4c5585c20b7c51b4c53890e267c22d4c51928e25ca627c4db0e222abc626c71b0e61312e14c80630275277626b863113b929360a48a4c9753135c11184d701262ea2624c02b16192a9e39b8aa70e221c6a5fbc3d917ed311e0ab8a119422137258bc915122e2c5a622c089011625ba621cc1510b1310617082df12e12c6e271816d163530fe059851101692ebe26e82e1175d244e57e8913126d2c6e2718b1b0a122c7261ec16d12e52ebe4a8894d175e137261dcb81082930e601c8a2a986f019426b4c29985213725d7c38f175e2c9261ac359095e127a4bfc97f042225ca619c03901752c3e0188b0e963f137458f8adb06be2bce26d8af30a162be2616c15302612e0e2098b83185930c626e8359071e2b42617c3c1185b0efc50c4c2b93420e6c61584da984f309c26e4c2b80e629f2614c39b16f1309e1cd8b7a924302dc49080b2984b0b845074c238f8213843ec87db154a1ec45b64c21897e2b7260fc0c100d202e2588cb13124a2c4260ec6d70db2045c08c8972983708d403982009833031406384ee976b0e7c5da4b5587762d524cec86116b62a244c6886510e6275c5478a2517dd2ce6133816b04c127765f289dc963f26841cd8af293b3138c4ec8b1e980b138c0318c050532276629b8b2a96ab10dc16e841294230b745084983930625d252eca5d16a92ade55b89d8931329744c44bc997922ce24f2cbc713c92aa65e38aa8950b2f24542899d0e8927865e389e096872f1c5a149a9979226a24efcbc913bd2a065428bc915012cee5e48b3a96cf2f245428b6693832f2454289c093872a145e489c2937f2f2454289be96b32a145e4899d0e7d27365e48a85139927565e48a8513a927765e48a8513b9276e5e48a8513b5273e5e48a85139e1c724e8c9c713a12a2655b8a8893172adc4c54b37956e2cda4ebcab713ad2e1e5c38b5896af2e1c5ab4a8d94ba2a3253fca5d105a29fa60bcb87109d30565c3885096ff2dfc0b984e29827135c061802f1629244e567891315f92a7654e84dc964f135c1128b2694a709c4520845e981b138c4b88c0d0752294a608ca310e69303e591855d164130361ef83e112e12e5e26c803302a62e5a605c4d7044a00ac5894c098e4e05443944c0786be284a602c4e300c60a6458f4c0389ca0d7c2608adc98032edc154835f09b5271627187f3145a27125ffc4db0552039c57a4bfd89ba0d7c26e8a3b073a15341bf4bfb950a2f244ea8ac514652fe64f6817715c52fde2118414961f135c5888507161d2fd6030814b0271292626b8033044e29225e9c29917a52a4655887c70f5e1ed25f6c7d90fb62ac43d78b6c97e726345478a2517dd271e5e489c717e61b145f88bed15212fce4d48a9097e32f6c3584b87974e21325e4c67701ba19e255bcab709c2122c4474a85950a135a5e3cbc71792138a52ec4d714ba2e1c26f4bef919627aa5f6c9df16752fae56286b297d3036c5674be7897e112424f4be58cae032432a4be3807a00a45854be1839625ca5e9c06317a5263e14a898e938b1fdc403881693b718c44ed4a85950a269c4e24bdf8fb22f763da87c692231b5c1a586d8964f2c9c4888b1297b71b5c08a86d897b3204c1098814960313644b98b95005e2c025ebc2a902fa080429d8208935f26bc17b8bc497ab1bf43824bd381b604c2594c45116512f4639383790e51291e4098a4710292f3e22c8ad4979b11cc22e4b2987522ca25e5c19f033225ba5e4c77f02e61e025c3c82f170e20c25e3c77f16fe1e025e2c96306712f0e57d89709783202c40d4bbf807e2e725dec487135d26b64d6897295cb1c1438d4ab989b211cc55c855d15c92aee26d82a901ce2aea5ddc091012625ba5dccaf90a3a2bda5dbc2a105562b725dac38f05fa0e225cfc28d173d2c0626c8b010a2e2c0a5d9c30f061625c25d8c0f912dd2ebe182830112e12eb616489ca975708fc11e896e975300a45244ba788aa09442724b8d83d602445c64aef8622122c22d4aed95da14b45774ba589b6052c0358af897470e3c183838897430a941568adc973f0a6c56a4a4989ae054c5244b3187320e345984b9d8052024c07a8b0a9737049c092896e9733093c126896e972f136413d80db15fe14845674b958222044c4b94b9380c62caa5c8c4df02de09ec5864b8f860e11cc53b4b8d80e201745114b8b89b2054c0698ace97131394255844115a92e1e116842d09c52e160d181a512dd2e0e1e0841297032e04213822909c52e0621584de96ff05c41d584de96fb206c40e8a2d100e1fc43fb4b7b89ba0bf41c78ada96f3137418782e115252dde1e981c909bd2dd626b8b150a122c425b9c7f510112dc63fa880496df1f5c3f44b6d8f661f124c3c7b30f9127964f2898696d71cb439f4b698e5a1d125b3c9cf0e2d2d96380871696c71c0438e49cd939a1bca540ca810d9d286e35b86ce93872a043644a838d6e1b224dfc99d137e1d024cec9c1133a1cba4e0c9cf13821c624e7c9cf15061c0a4e7c9cd139e1bd24e6c9d5139a1b7a4eaca8113aa))) (q (ReplayFast.packedGroup 6 0x80a4bac4e102ea070c50549818dae1b6460e898112e933fe3838711189e1c6c67f4d2b8e862cea694ca4d02752cde4eb8b369a4f29042304ccb8776332a692c29709dd2f7e5ef8d0a937f26fc4f24d2393420e6c61584db0a4e01cc57a4bef8ff2201c6478bef102d34860ad80b699a30b941788cd097cf12bc5f34d1f92fa3102477c02b11dd34760398c3e98ff0bd463f4d1b873e2a742aa8ad29a332ac43d74c9d96da327268bc4df044a2c3263bc4e5095e31da500c2f51401316626e835f18b1345626e830706b22c9256cc4b315b1344e1b18afb85e62bea624c2251891344626e830716492dbe3628b6e928f250c4a34bdf8f86138426f87b115622f7a5b7c9c316dd343e5ec89731a1b204c108881496df28cc5f58cea97db1f0c27087b70f8e2fb24bfc813102a2f644bf8a46928f251c101497586860d244ba4c63855a0a8c56c4ced8e4e33b43944b0581c22c1266dc3cf12e92fbe51687f0951f2a3c5124cef99de2fba675cceb19b6318a4ceccef13392fee6758cdb17f5327664e8b6e950b336c6758a84969732745a54a29993a28a2540ccdb15012d9e66d8ceb16cd270666d8ceb1381270e66d89c2937f336c67589be96b3336c6758b58939b336c67589cc93ab336c4ea49db99b6276a519cceb1465273e6758cdb139d274667589d0938f33ac4e386fb0e1d2636677898c944b33bc5124d0b993a1faa684cceb0df1341e67586f69a0b32743f64d03853a0a3c56a4ad199d22b425f9c02d16152cde6778b3717e53406518871099ff1ccc37e8b64997333ec65c4cfd88de0c1c22e4cfb8956018c2714b8989ca0f645c44ac388922b0a5b4cb69167533e64cb8334959f13640198ace959711245654cf794821172628c4e5095a31da567c4d901aa09ec567491788da110422e4ba3873a0d3c5d1492b9256245c6284cf589be0ecc5364cf389be09ec5844cbb81b632ea678c7c118b61f0a677c8b5055622da553c721154d33b60a8814f12e533ae3768ce90ddd304626d87130e3e3042674c4dd06c2048426d4a6b89ca07a41528a6a96ef1f4c5bb87d494d729ac2724ce7949a2ad2672cc4310c9338e1888ac2976303ec5d84ce196d6279266fc2050a1e081a5fac0db02a62fd2583c227160d337666d864117ca27524eec9dd19b7186c634861c99671c1c38d8cb299b3320c3e5497187620edc4b84cd781b6326a66ac96f00e20802535c54114d5334e1aa835712e1334618c8afa960f138c0b78c04930708442018982921b1364017890d15fd2dd626b80c316e930f661e89ff160e25ca60dc17d0552306a583ca59160d293e3e98a4f0fa9333e03989e6999b2cec398874299972bbc26e49e7840214dc1014cc7998e2b7259dcb3b13cd279659d89e493d32cec4f44b4196762d024c9cb3b1325332614c80db0a7e0982663c55715b1260e4c189729617025c01d8b0a96eb135c0178b74998b07841ee84e299870a841558ade940b13941ec8a04998313941f18adc997f048c0f8806f16692fbe3fb880d16a629745ad8a89131a2fbc5128a8f13ae21cc4328c4318e6206c5be8cbd955a200a5eac735154e2abc5ea4cbb853204c265cc29d095a04c265bc6d7069a1b6265ac7d307a21f52659ca310e612f861a78c2693671f4c3ea89b317c126164c28974976b0d645da4cb1829204da657c06712512bce26d814901c22bca4d8c4e115c614144d84cad87160e5c56d4cab88d212042324a558fa629543ea4ca989c20a140208ae0994f135c060895c97ef0ecc5fb4c65948209ec632845c994b0b7c4e44be786a62f9a651c4e5191a2b72650c4e508822aa259dc751133e1d3a5c3cb871676327c3664b3b96761b9264fc6d70db214943624c9d8fce1f940f083dd09c5326e031815302623266293812e921324344848b029877088c61d4b2f89ba0e6c1898a92923f03ec5f14a9f89ae089c0198a9e924f1384020823315c124964928927123e2cba64bc4630a9e116a485c23112153256142817d192714fc1324c918d66286c26c86e10dc62f6c3628a829643138c2138b20991f205c40c8aad10062dc2646c1e107b2138a554c3d91551322e1f184350825274e393814f0e512aa62558aa8967f2cfc4e987270e521c7c38985290e21322621183d90839321e1e0845c951723cc47b89b502f608bc1004aa989ca2b542ad8ad8982b0b6416d89a294ff29fc60a4b5794fe2d5a4f3c9e7155126a64d486e4970f2cec3734c15982a2e1a5e3cc1510b527864f08bc715161efa642c9e10f75320e4f087b8951b20a45464aa3945a138c5238347068a2a8a640c287091a13824cfc15709ad299e533899e98a725444a683c118a530d61ec8c349727138c14c8b92980f301c26e4be381162f8a594c3b116512cc659884dc9447077c1af8a2300e2136a511c35f09b6017c5114c0f981e138a4a4c9431292099263fc35505ce0c0457d4aed95da137a50dcbc9143531f61e083bf12e131ee2608ad698f30924125896e98ef0d6456a4c7589561392639c827151931be01f8b0a933f25c44cf82f306a231ba638c9a315b931be1758afa98db11242724c6b848a091c4b74c69811e135a52eca5d16ad319e26e839b07820c446304c658766137a631c9d5139a28cc5ed86c4925302e428280bc923f247c491813492bb135c030895c9313205c60bcc17104a) (q (ReplayFast.packedGroup 6 0x13826b3cd6709b935566aa84dc9b3f367c26e49f5861627d24c7c159131d2efe0cf8bbe9ac7358c26e491f8342247a4d6c9ad102523f647e88f9183924ce48188ff1839241e0198b8a932310e4241899095af2a5c56b4cad995a13724cdc2730786266c26f818f09ba138424583111489266e4cd84dc927f24fc483893293370c4410c821d0436087c1e18ba7133629145778bcd14da338c64084e109b229040cf8bab0a7e0aa40be8a6b00e20994100820917ae03841f1897907c601c41888b1919d204f4599890a96332c6461b890f1446138c6078423053a036c6d38a7292f327fc271842312f2036c61b8c0f14e60a746d3cb7f04c1243e1888b331872135a571cae3121e2b82485c073121531462208c5096572cac2714da593821392581c08d09ad334e66984dc991f323c5464d37990211825b7cb6f1a6d35f66be84e49acb35942724915922a2c0a65dc0db0532326465d49ad902a2f644d64da389c605bc5c94b2b82ca2caa6d0c44911e5353e2428c551a9d367e56985551525367626c815301b62fa42908afe9b0b361422f4a4998d229226c3c4e1050a01046c38ca89b372eec605896e958f08dc1178ac699fb110467e4c7b89ca0f8c63d856b180536662558d7e979b0c1c5e648f3890a0eec64b48f791ee23cc4f882a50401365e2368a6c9b2b35045628c909a6f1b1426c86b1158a34da6c9c30709b12fbe1fe83ff09e1360e21e8d8293eb0d944fa49cf939e34aa5adcb5b17dd364640c8c169b1f05746574937923224da5aacb551b1b0c6418d8a0e9a4303046904d8b80de2c626c4cbe109b52f0e17a8bc29b0f14c4578498f8456263a6c2c56d08b9360e243846097ab1c14608872117a936064cb82f714f9282e4cf8ce916492c1652c8973149a2c1257eca4108e62bf24e7c9dd17921b346a08707139e282c5194d7f89ca0f6456a4b6988de117249ac06d12692c2e02e8c2c970b25bc5c28b0a9a0319045f289c2950b13945078ad4983b307456284d8984313941af8c2093830d7c56e4a6989ca0f8c5344d4989ca12f46604be997d213624c7c279131d2a7e26b806302a62a7a5acc63109ae19045f28b58978f21845e34a3393ba2f243668d41150628cc6a486fd13822a146808b68924b35a44924c2d81b630b2521c0d714852dc666d8b70928728d44a18ae097470b745d14d7d94322b526bcc1c31af135ee5148b4c934b08dc11989a49af305d45714d6d93ba35b26bbc4e506b228126bac4e506b212bc6b24925949a24944b94d7382ba136a63dc4e506be31ea593ca4d02562c9a6b5c0ff1ad535c6020815d1315249603089249adf267c5894cd3871e334c5924c4d8e0a31346954d6d94362b146a04caf818232ba6b4c1491ad1262e11a8d1c97df200c5f78b7d182e2a344c54d6b81fa25ba6b4c0d91485249e0208233124e0f340e04d6786b20e3c6b14d6595ae15bc56a4d63964a152c56d4d618e6227a26afcba708b527ae40387b713d5337626b863119b92c0647d88f911fa2c026aec7dd1a0934fe55287b094cf299c69f4aab97a230245554d5b923608026acc4e10f862ac46a54be982a62fa2697c7b51a5d27ae3e38d2c931b26344f54d578766117a690c0690175279640b8a8c969732143e54bc397662f0a4f0cc69194d313e6278d2a91e30cfc1a084f0930328fc19b492b93b62a0a5bbc7dd1a112d8636286b309b234ec5b08b77125626026a4c6fd0e0a2d8c6a44b37901a206a5b0c9871a76342c55287c316d926064c089c119c12d6637e89c119c234045ac4aab95561b5a5e3cbc710ca28744398b61166d23d647a88f117313346226835519a12d065a089e09327264c4f04b4396822d0a4f1c993168526364c689e29a0b34145a54cff9a0a1ff2684cd050ff526a64d48d08970f2e1c68449e98e9227a2683c6e31a0d2cee59d84dc95372a6c26e4d1b9a3613725dac2dd17692aa655484e491df022c4774cbf811232fa5f0cbe109b92ca61ef8b28937728fc4dd49bd81ba26f2505ca0b19fd2fbe5f789c496cf2d9c4f24c19983234842774d5586222cea61cc0c31871354e4cf8b2497e7065c5f94d5180be25e25accb5913c92fce07a8bf29a9f0eec22d4b3b87360d3c5494cb38e622da2505ca0b19652a165428b3a96d728cc5b14b6796ce28c45b54d4d88460ecc20d498b9886215c432886310e621c44eb898a992332446834d0b8fb6342a512c4e5134631da55fcba7047631da55bc2df18f9282e5058730925b24b4101498b93162adc4c68abf13c628944f54d3d846a34f2533c3c1077e299a505caaf0e25308e61189e49a1f343c40b493582ba02ca535c4e514d6049c49a4a9b873a2a6a66acbc710c9308e57c8b6a99b71ec426f84e10f862ac464e4cb58fa61f5465a8cda98b7342c62d8c22951701cc11882a909c205f45458cd5159200f40cf8a0b1455352e3e38d3a9a9333fc51887309a8f108c1d984149a6b08c469a4d458e8e27a26a1c11715fd319e1df841118cd35063708d069a7f117c2b4845a99ab26d466a4d3d83e234d2555caab0db134ee3ec8d0a9a7301840974d37950628ca69ac06f040134ce2938af49a6328cc3834af994662d924c1c813102a2f644c14acb959613924c1c407130533e667c8af89a5f1f1c4038d2d8fb2342c3fb492b8fa6072c3ea4bed97da342a505ca0b1256) (ReplayFast.packedGroup 6 0x7a427281db09c6079c5f989b709be249c1d684d7173a2ae426c8d6b17fa30545c749b7846a01040f681e902fa039c0f5895f03ce038c56482851796070426d89b5136e01a405f80c109ad26de61089b703f6248464a80df174e08e44f68c9e924313645df84d697e70d7c564804117e627b426c8921060e358c4cf8b7e9573137c5ce89a71571327e5c784de9a0f33a44d08a9293bb27746a08d07193e2a0a677c7f109c621846774dd580622bb26e9cce1183a2be26e8cb6b199a34ac6e7ca31184d2e4e1118b9298c335045f889da9af313840c78d7899370a6464d4d43954233e269ec2a102fa34f252fc12514bd34864ed8beb1a8125d65b18c1096332a0c57c49b7808226da613c71115f128ee26e82dd1475255638d8d6093270f646a6492b86222a4a4edc9db1a82341c64f892a92c325b43668d071b861acc4954a11943634c456286b29b8327446e049bd938e2d8c59f8aaf13792a064b68a809a131f7c6844cff8fbe33fa682c7df1a092d163ee8cfe990b32145a24c91990a1f32641cc831689259664187cc93d31ccc4f44d2b8e6634aa4d4c9a90e112f0e4d4870a970f2e1c3844b63970e1c2a4e3cb87138d2fee5fd8b6296cb2fec5b24a1b97f61c1a4eec9dd14352f264ee8bc893b7276c50d4bf997f213824afc51f09c2257c0718bca92af255c5e14a3d85fa0e5c1c6838898cb09dc6324cc587c633126cccd9909c92cae1128b2a929f253c51e4c5198a21392610cc2109c9345668a84dc998f331c2724bd7974e2f5a6cac6311b2a27744b28c91071e0bf4508496593ba2f245c3873d12ca0d3c1888a9a9b2b1cf44ee8bc9170e190458e8be51b2a25844b28993069e35144aa8bfb184e1aca4b2c96112c9370659f8dc092cb264c4b28d4491ef0eb457749bd9a8a264a6e0cdc1132530d617f8a8788e60ecc22e49658e163042487c4db0e2628c459e496d93b62f224aac70b0e0e2a9a59ac73d13c62cd44e3896112aa2cfc38486fd12da27744878c9092db19044ed8be119212cd65c389dd1791352e26d87131462352a635c0e719292abe26d8711155e352a6cec16b1531255638984db138e28c459e4961938e1c2c59f4c218892308258ec64117ca2a02550c44918a534561c78d14926b08cc49a494789be05ac4a38aa0928b05b44a28b1c9b170f0c5038bcd09bd24d60208934957b11ac55e495192a2362c27082430892135c4b082df188225ec65f895513920ecc6c2845d09b229046ce802918d5255626f8a07195125464a8895512ae090c67c4b1b9636138a6c5c243089236aa58dc20b163525862248a7312c20f0c6718487062211846c58c6905be33e41df840b06ca2f0c17a849f166a25b422b832112d225945c284d908fa2e4454384e3186a26f26c5cd8b09ad2cd619c8337147e2eb26c5cd8b05be0b841218cf89b1725ec4ab8953097a12fc26d84930ade31a418c8d8b09b22cd41218d4f09c223dc4b78bc3163200f41938bad15b52cd6039812703e22cd26c5c24318d212fc16e831912f6255c4a984db092615bc6a784e11ae208d461c8bc314e6338c58c82f5090e037419483c30512137c5208d8b09c208d401e8029175a25d46908adb067225cc4cf8d429b1731ac4f8805d1b15316e27289a3140935666ac8c5b1a75315e62b8b6d991a1392685cd3b1a1633c45b64da389c6089c6d1494d92aa25344a984dd062231046304a3989c6017c51c4dcd98d22a4a6e5c9ff12e605e41034dc986ee053426d4dc79026100440a4dc58f8613845a28b491a32320a52fc4db0546297a4afc4e1045e257a66fc0c3005e02aa6dec323063e1172662ccc507b236f466f4b33966613726e1c6c5158a36ca6e0cbd51a8936fe12e825f1a2d2dbe5b78b649b7b082c2714dbb9392116a6dcc311090e11926dbc3c3148209bc5364db591ee2e6a5f7cbef10252d1e1f18c8d18352d165a28b4719e21f2a47bc23500e605ec47b4a8393ba2a0a693c4870622349a599c311166536ce3668d4099f331f451b8a7297732ee467c4db18892338a57ac9a107362bd26a5c71f0e69365e1d98d96954b13843e08aa51a9535e61178d78937f1bf451889be9b5f0f0c1dd8ca89657089c2718b8107b2106250bc46f142d27be4f78b2a99ef2e9c1368cf69b5b120423384609b570eec5774d4989ca0d946a44da989ca0d9c5344bef97de2052658c0d9196129ce1888da7890e116a6c2c4731b092e4626f822700662e4248ac855188528061aa844d140124264848a0d12322452511c3b3122d2c1e58384e2975b0e7c4d0839b1372136a630c39b18c1241e48384d8947b253451e8bac9b0b0ecc6c249d9813a026c4ec490f89ba0d3c4874d85860e3612487c4dd060e2a6a4d5c3e507ce283c4d58c8692170bfc58cc449090e118253ec9a309c932a6270823502fa32a25fccbf912e534ce6998a7c97af33a45eb4979982e28b440b4bd785122b72535cce906b22f4a5d6c305175929e6272844114f1252e4d18bcc928b25144a58260939f0574020810e99d7283c2724bd382a62f4a5b7c9dd16dd2fee5fd8ceb09b12dfe26b8c45194d2c865908b7f16192f465188bd109b526a64d486d7170e277c35986b10a461b625c2ca4108f12706272820719be0aac4e084da9787253c5e14b27825a2c9a6cdcd9b09ad35ae6b58b84939b27344e74d799af2)))) (q (q (ReplayFast.packedGroup 6 0x103c4e4836f1649353626b84d9199635346798a2d143a1acc4ef89dd16c62abc39e8d45137a2f6c26d835910f2200c4118b551a8e33743f98d31189e321447a8a2919222d34405881b18e629fc11d88a1133a310c42a8c511b1a245a6a6cd4d09c5257e4af84d9177e05f469a8baa96530f6455f4d4d87b22afa6a3c3d90776351c6a682df05c20f241e589a3165236ea5aacb551535332e66584e109be0eb426d835916f30e6c5bc894d136935663db87c71ab1332e2708ccb09ae114c2288c411a2a2e5a52accf309c537263948dc90e4d24064818901136525664ac895b14a923e647c88fb1365301e4d08c069a7f2ddc69f894898f731ec2728d8709be05f411a84ad06b23144650844107ca0f9c2718cc31392279c511806f123e31e247ac7b5153e1eba4c2c985183934f62708d3d11e933ce26f8033044e05bc5c8853119e52bce210841a98b3286c359838f18b12dae5b58d8892e3342c3fb4c618d9a318249ac35909c92d663898b5909b5375626f818f038e3752564cac9126a25ba48bc3ad122d26b669d8cfe95770c1c239845e94b7362450d871a921f2d2c54849498f6a32425accd3116b12c7e6988b6a92ab1c144aa4c6b855231aa47ac8f509c12f9e1ec8be691eb32a447a8bca9923324458f4d8789c205f411a8d86928b25142714d0998d234425c0cb810446106a527cc810502293a611c4db0e2628c46114a9196ee2a446844c4d946231325acc71b1b1328c46664b6789b22b1439e86b116ce36245ac4c5d955a200c4034d1b89ba0b7468d4af793420e6c57b4a4f8622116a65ac3c31702085c20a49658f6a25925b3c4d717ca18c4320873d09b22b143588b5916ce2f843894b939726138a4c3c7b7130d295652a8cb509be2ac427049b39366293c62e4d5d9aba25246824bd384d22f4a58ec2dd163a1fc41af83590dfa2744487873d14b61ebc4f18abb0d8a26a46a58d45190628a426d89ad09be0df456182a906ce0d944b8891710aa200c518871319d221e43208af312c21c1438d8ccd0f6a324452487c30f8e34244058b53174e2f3435984d914621bf432089610e0a1c6c66687b50f861f1c2708a1d10c2200c26b863117ca2fd45b08b6513662df4670823f16ae3274545882316b5292652d84df06ce0d944b882e113692aee1af8ce9157534864ee8dc30d65296e1b38a5b05c2268a52dc365156e296a6eac2251ba9296e52d84e115621f0c1be845b19022c743f889ad0e7a0d7c1ac86fd13a2243c26d8a310e260d946748d210d8a29cc4d48d4b1a8a2d046e28a29149213840be835f09b60aa4674822f031e2fe447f8ba501ca0b745454a4990460b74612864112c208ec38288a10e3633345a58b7714922f345b487b110aa33ba524c4d906b229243f8835f09b628c439e87130dfa1acc16e864113b61c1438d8ccd09ae2f943188b6519c20d9c17089a306ca0df4411880310162d4c54a823b11422fb43fb8b7d100e31cc53f8bc709b22924271836706ca21e424884ab114221546218d4318012f1e26b836705c2268c16e837d18d20d7c26d836519d2208c43c8a951a8613845e3823518c6305c61c8af31a1d2fe65718bf914b22f4e07082649a430d7c6748aba94b70df41b3836515292c761b28367163a138452d82e113692c764d6835f09b6333e0be82a9046a333a677ca1d0e2621e46778d3b0f8e1ed4666871b0e0a2aec4b0c6c512c12c7e5bb8d09129333c43e34915922a26724d8c233187126b61af82dd06ca0d9c1be82e11346135c26d8a9509c226b46b886c4935b135c31882dd1a020d9c1b28d4306fa0b844d18a9509c231f422d8c81188225f426b82dd06f631a41af84db19d205f411a82a9187226b44cd8b8d136229944b780e51292293458f49ad86b20d9c1b28d4306be0b7467484db05522bcc634837d05c2268c54a84e109ae08d461c89ad0e7a1bf4320896d170e352c6a287c314621c4c3188b1d1a421c1438d8ccd169627444878b411b8a31f443c882317a62f345b48ac509be1ec45ef885515f22ac450e8ce11aba2d1464e8b4f0ff22974406881b18e6310c4ce823b11412f4e411835906ce0d946a1835f05ba33a426d837d05c2268c54a84d70e7a1bf4320896d170e352c6a287c314621c4c3188b1d1a421c1438d8ccd169627444878b411b8a2f9443c84d90d662d946708bed0f6e1f1c6828cff17a60d641b383651a860d7c16e8ce909b60aa45798c6906fa0b844d18a9509c2135c11a8c39135a1cf437e864112da2e1c6a58d450f8628c43898631163a3484382871b199a2d2c4e8890f168237145f286b316ca33843db87c71a0a2fb467f8b4f09b2054c4118c7d08b632046208879149227845fc84e30fe21fdc406881b18e629fc65f88a1178e305c40b8b7319b6264c1f98b2897a7137c511885517a62874677823b114132fe0c98cbf1731300650e899c99170b7464549b9807a26e26cec4df038636724dac9a315dd34961498d2497ff136c0398abb0a4e2ffa4afc4dd03b6138c0f481ed12be26d45d384e51802325456584db00e634ca4dac95f03d213940f6815d09b6308464a8ba71801257e142817d03b6138c0f581e70082038c4af8bcb136a2b245f9810d18de249c47784d6924f010426f8927075a2ae426b4bf383d6038c5e5804112be039c26d89b502fa0a1411a81c101be) (q (ReplayFast.packedGroup 6 0xf0c2088d451b3a208c66c89cd16ee2f744c44ad1871e28045688d1f1735346668c8c3109ba306c1eb8abe91fb13741eb8abe939b13744de86c517ca190439e89cd11fa34a460e4c3189c208e426e8ba71b5535065ee88031a81297e26e839b134201cc5d68a5e981f13746078c30975b137401e808b175934666d184de997b32f468c8d2c93cb24445ab89e519c92a3e5478a1d13ad279627187f31a5a27924a4cd7b129229745e08bd8950b2a141868d129a8335044ad88f897b331cc6724b3d90062f0459e8bd91a1a201c60e8b5899cb218450e8ce494bf297c4b74c7f85c20b7c62a8c7e996b00cc13d8d9d02d632d24c4cd2d100e2624403885514522cfc52e895691f3200c3f884e317822cf447c8982986b2e9c61a4d418fe225245ee87f109c62f0459e8d41148d303e16f82e11345317659b8c5d167d27de4fb8c0e9ba71fc42718bc1167a374c4f54bc398c22f0a6c4cb1f1b12309c69549e596e624444f24d2f8f86200c3d884db14621c4c6668d2f100626246c88dd316e131fe63f8cf896bb2f0452e8c7319c934fe69f8b5d143a2e1265ec98712e12d665ac8d2c92af31cc4ab4b4f969e32f46824ce599ca310c5c249579a7e2d744ab8d8b131935663e08d58970b2a244eb8b84946f118422f83c1146d362e6c58a1d13ad27565168b4e94231bf450889d49927121c6494bf197922fc46904c6192c225b463049d790e6275a4abc87912ad2a2643c8a889a0b34145a84a2994522d425a7cd05169d286e50d8aa69a17342c67f4d3b9a761fe2592c99f164928465088aaa981f303c5904bd197a2136256ccad909c933d613b8cf49b5336a42724dd19ba2137268bcd1709bd28465408a1095ef2bdc5dc4b2196422c8a540ca811a41356e48e8d5a97d7068463c49e9900628b45e0497f8882365a4f2ca2d13c9331e27289a3198d372650d871a96b32d645ee497996e625e2488ca2d166d2f463598a1b0dfa2aaa604cc0917a128e6271816f147137461b283191649275637e86b113ba1c1426c8bfb13aa333460486fd1ba233345e8cbd1122123e640388f91a5933160ba8cc4985f13746178b32992732046494d49990229945d54a39844228e256cc4a115b12a465bb8a91120223e46768ccc96331b1458c4cb5996a2c226d4c4491b5229cc6a48c7c99eb09ec5208cf49aaf0c4423484811aad374e37e8bd91a1a374c6e489d312fd373e6b08dcf13d12c6626c86b1158a2c626accd590fed2dae15582a514dd371e1558d2295572aac6e38b6b17d62fea6e3cd89155528e627181e514712aae388871b09b633345558dd09a432f246904c3d987a25ca608cbc3182130160b68c0496d311045b44cc789ca13046634c3d82f230f2663ccc709c92a963208be517f535666ac8aa4998f0f8c6634b85951e26325f8cbf113b9275e43c89d694f70b4453d8b84936302344d849bd937a371c1eb8abe9b8f26f46e3823b09ca0d645344dc79a36371c26c84e3137a2e9c11d853f047e08f42728c4507c60d6456a8c03198e12a425184db055612e40738bb5050a33cc6c7826507660c440bb8cab172a273c07a8cad15922a5c4fd8af2976b2e9c11c8dab09c1371e6e38bb5175d285650a8ad6975f08e46e38baf1b6635c46d584e09b67371c4de83e3175e136c11d8c02975f0d645d78d1505be268a5f8cbf11b65371e11d84e49a83201c4ac8d2c9503276c5f88a8096bb28746214d3f90ae34fa621cc4316b934fe6218866967f203440e4b5190162d4259ec80b103927464e88b3c938f271c59f4a8991422a22547c8a1151d255e4518a889b17228c54749678826259c20a4acd959a362a4a9c95312ad346e68d84dc94bf297c26d4bfb94362fea4a7c2e1129d243e4878d3e9437277450d4a5b8c821ac44ed863114b534a60a980db00c2047c1478d2895032a046a0498594522d3a552c4df0f5e2a9265bc4f113f6108420d49bd847226f25ffc06f13cd2a963da8aa49ae735cc5ff4911922232dc4c24d1b8622346a538ca711b8e23c45514d17832a345a69fc7c109c22d2c69f49bd937a08ec2724d17806609ec0b38d16937b26f45d18a4506b22cca522cd7109ad2e8e27083bb17460c1c2458a4497472e8c26f84e1075a13845d38aee97472e8c54f84d89747138c1ec8abe937b26f426d8ba3137a36bc66584db09ae0d646038d15175e0b7c4a58b0709bd301e1c78c0709ae010411a8c3f00ea08ec2578359175e35fc4cc89a2937b136c4de8be709c6112426b84d91996338c67949bd974e0d6466589bd09b6135c59484e318b2076c11d822f02fa136454d8a3b06320c6c07b899f141e2c045db89c113fe037c64a49bd9652138c51688030d66277c4ee873d137a35345b18aaf1a8a37143f98a29169a31643e184d709b22f6c66584db19ba34f46548d871a621ebc6278cd90f6a2a443e3880b10362284046804109c608bc26c8879100628744af82ab054e0a7c53c885516ae26746218a8d138a087469d898f18be29d460c4c5986b22ccc6a687c30d66277c31889dd16c62abc39e8d451b0e1ebc66c8ccb09ae2f944de8dc51046136426d88030c82316462787b51aba31ec1ec8abe98f7138c3f98a2d15222d34405881b18e629fc11d8a1d10f2228463d89149a9b136c66584d71a9a257c661845308a231046aa4cc386b2330c5db83e707ca) (ReplayFast.packedGroup 6 0x2d746df8924942b28542724afd89ca110449d4ca3844e25fc26f4903948211cc48184de91ff0f8c2724c05980a138a4a1c94313e5240e0c78d9c98132c7c604493b89ca34d46d249db89b628c438986fd12da2e1c6a589da98530d7c1cd83111a6a30a426b806305322e9c1af839b09ae34e449d8311120623fc47d8d35194629bc6d28afd09ae0ecc6d184de95fb117406c8da3160a04bc26f814f15fa2cb459782f3184930a6614894d15b6268c1b78ade964b0c1c16f82e113462a1c26f84d706be34d46518a6f1b4526f64de84d69b27054c6c98b24927724ec49e4d359a6a1cf4411892d16f21f0c270823b098212fc26b855b19521b1451284dd19520e6c25f8d35155224b42608b790476200c25d855b0556281426e84e102fa0ecc5278bff14ca2eaa502c4e30fe21b1426e8a050dfa26a427082351b3221546bf84a7143a1cf4411817d0f86135c4308b3306220ecc3208631149e2f9463089c314222b845ea8dc1147e35146e2890f04722b046bd8c9314e22a12512c4df0f6228945a48ab10dfa2c1c4d48d9904722ccc320863117ca31844e18a1117aa35146824a85932e0cea654caa916f232a25a4c4df0f622ac459a8b48955308e41e18aa9150a1bf425f8b7909c224b426e8a4f0e7a2fac69a8823098205f43e1823b09ae156c1558c8d07360c445998db71a0618c469c845b15b619045e48c9317ca08d45c3899715022f546e08d451b8a248c0c985311b0e2bc451f833b1b7a13645858baa97d72a1437e8aa9078634d4411892d097e13045bc84e102fa1f0c11d84d70ab60aac26e873d191a340c5f58b331b6e0c441cd864108b618c469c8be5046a25b46498a81170e24c45ea8dc11a8a37144918d5b140d2a162ad8c2909ba0e6c496823b06222b6c1b6836f1509248e37e864112da2e1c26b8be50c622a045ea8d45046a0f0c0be84df0f5e2f3426c86b301b633744918bd11a0a24044d98913127224fc02e812e97d705f45f5891b123a08d41004c8d87b2138c14c84d700c60f9c1f28c8d09ba24b42608b7909c205f42ad82ab18520e6c5d98a0f15b637344bd8afb05e608d45ff899f01ba279c4918acd025e01d426c8a2716ea372a554c92d04762aa42718b7909c2307c0d084c102fa0aac63c8bff846a2ffa60fc92d04762aa426b8d97160e137a69cc99f02a6284c26c4923924634e269ac2ab09822de4270817d1a6a307c140819d14ca31e260fc2ab16f21304270817d1a6a24b426b823f17562f2c60f8d4918ce116a6a4c4e102fa352260fc2ff062e2f8c26c4d3583d634d2496c4dd08a2114c2ad8c4112a9248e491892c932b138411a8995183e25ca4aac4dd073624aa4edc9db12a9335666a8b5f15122a3c4c64d0590aa33644018d049627138c0b48b9297032e04589493d927a04ba604c6fd1ac230246e74d0597ba26b46828a5d13d23392495c92b09b92de611c84dd0ab60eec5bc49bd937a1372607c4dd0766303c5e64cf1921e33c45bb4b5d89ba137c5ae83111a3228946ba84dd137a28942438c5709b60e6c18882f706722ef44d7834f1a362f84614894d15b62cec1c88a6709ba0c4426f8c5709b62f8426c834f07362b6c4cf8d1916ba247c0f881ef13e22ec45674a6794ce28dc6a7896914f626ea6bac4e506b232342248d751aca3084271829d09b6089c679816f09b20e3c5008d6716f6334c68489a114e636e40398929032227645254c5789ba26f451284871a320c445ae8c571006077427187f11a3608d452b895114ae13744de8b5d18ae346c039853903de07c426f8a5f0066289468c89a1175a262c6da896f147e30ac497827b1a222d7452b84dd0a72289463f8b9a9a2334445c549519b3e31a44a88d4f05be0b8461c87c319f22f0c17a8a03178a260a52bcd1916ba07c452f891f14ad315e26f8a5f0066289426e89bd06222d7462b89a5048631546798d1898ab07f413d8b9b1b3e315416f82e114e633e41e18cd09737137c52f827b16ba07bc0f88d1909ba2eb44b78b9b185624bc4834cd189c6121c26e831106aa0bd4668895314062b6c19c836906d6258c4fb49a589ba26f468d8a5f144a34641888b5d140233cc2718cd3048631fc6cf89a503fe07f44d08bad1a3a28fc6884cd389ba0f041df8ab719a5297e5128d1909ba0c445ae84d903e207bc1218c7f14be367a512c4dd04762d742728c8d06b2346451284dd1a32258411d84e516ba32346678abf09c5289626d8be11852253426c8a2514a9258626e89bd1a3619044b08be504762d742728c8d18a2215426f8d19156236543d886c50e7a331c60882391a8a320c52d8cf311fa138a52dccc70e26136c2728d1b09ba1ec439e84d916ce296c607898712ca35dc6d589ad09c61fcc66d89d512e22792663c4dd09ca0d64614894d198d346626e84e109160c4411c83bb1abd2d765ae84dd1a32136c1a78be109b230a44a6823b18b633cc27149e998e627a46a04b5d89c21374245831116ba0f0c6af8d1909b62f8426f84d900662d74299827517d12d7668c84dd09b60d3c614894d17c213645c884e30476316a6bdcd7b16b9344626e83111b3e2684243838f1402344456883571b0228dc63e8cf9066e0c944e54bc389ba137c6ca8ab1169226f43628d1b0c822f0c5f287b10e7a31fc16f82e118aa13643598cf90c6229cc6938a1f1436))) (q (q (ReplayFast.packedGroup 6 0x30d426c8cb5076613644cd84e1045e2e9c11e823f19ee293c5708b8d12de00a44828be8986b30d426f8ba71af12cbe26d8311165d2bb611c8db109ae31b45438d5f09c2137c6ea818f044a0c445838b311b422b2c26c84db02a632d4019827b01b629345768aff14e62a841df8b2d011a01cc6538ba1152624dc57a4a8784722fde4b384d9060e135c5fb8a871ada259c26c88ff16d231b450e886110aa2fdc3f984e309ae345437e86b113be2e1c6e18bd5158a1b144e388231abe1f0c5418c09168237145a58cf1160e28b426f87af1af626141d98bdd100629746458ce518e62cdc5b38cbc950f2a1c58384de9adb259c26c8d150dfa1ac447f8ac51ad92da64b384d909ae2fdc2718063060e2b645b4846f142e328c1e083bf165a28f44d58a2f05d20cbc1988ae915d637344d34a3d92ce136447f830716d20f041df8b2d147a345426b8d5f09c2288c26f8ab108de360c4308ad9142e12243e18b490f622fdc2718dad0fe61bf435889df170e370c5ea8ac50d8a208c57e8d7d09b61c4c4c88a3115ca358466c8b77153a19045f28ccf14662fbc5ee89850c6234b44df891119b631cc4bc8a7e934f269c6b74a7f94fe33525fbc96709b20c1c5988bf715b22da463a8d8897ef2fdc26f8d5f0f86259c26c8d150dfa23fc3d884e116922ac458f88231b4234141838b2e9a0b1ac44ef8b8709b2370c5ea84db0e2628c45728d611a0a2c646594b1f97ee1ec46af87c312ce136468a88ff158a1ac44ef8dc30dfa2e1c5ea86c51506302466c8b1f155a36841838823165e2be642a84e109be2ac43e18b490f621bf426d871314622be46598bdd135a2d3c52e8ce518e62cdc69d8cdb0e7a338247fcd5f09c201046af88ff1b0e137a47fc8ff100608e44b384d91a2a1bf418386b11abe13841d98bf7144636145438abb10aa2af463584db0e2229845638ceb0666253a563c4d7160e1ebc2708d8502fa138c5168063157632043f989df170e271c4118ac71876301457889dd162e2f545728ced168635846e289490e7a333247fc8ff09b6259c26c8307165d23fe47f84d71abe13845348b83086a35c2534cd5f09c229a4635496792ce33cc26b84df17ee138c6af8a6b12aa135c2708b331ae125564aa84da99e733cc26d84d712ce357c27089bd01b62e5c64d84e31b4231aa679c311165d259e6af84e109ae259c67984e3166208e44b38d531abe24ac4ba89f918fa105439e84e109be2ac43f887b10f862d7451886c50dfa26a45048d4b0e26138c5f88ae51ac233645bb831112ea27e463e8da71692208c6668bdd1a5a2d3c62e8c7314fe135c019827b19ca2c2412d885492571fc4271896716ba08e46a98a310d8a1bf44d48d5f09c2137c55887c316921ec418888231712215439e8d21165e24ac5ea87131a8a2b9466c8ccd15222f746968b4f18ba29746398ce518da098c6e38a6e9aa70c4459784da92cf08e426b831107662fdc6ab84e312ce357c2708b4706222cbc26d496792ce10542148d53165e136a6a9c31114d6354c03183111abe138465d8cad1b3e0e8450a8cce980b138c61d8c049abf0eec11c83110916357a6acc93516652c36183815309b132d626f81c319692c2621384231612137c2988b0c9a5f2d746974d498916352269fc23b1a7d2c3e58784d69947135c65184e499ab08ec66a4da59a6a369265eccbd1ab1345668a84e49aef08ec6bb4c098dfa30225aecb5d09ad36866d084e49b4f369c2724b25964a1392614cc2909c92cbe59784e49a6b34d42724b6996d213924bfc97f09c936c66d884e4998b33142724dd19ba21392617cc2f09c933f667e84e4963b2c74272499393261392645cc8b09c926d64da84e494d729ac2724aa1954213925a3cb4709c9288e51184e496572cac2724bd797ae13924d5c9ab09c9252e4a584e495872b0c2724c5387b2139267dccfb09c932e665c84e497ef2fdc2724c89991213925c1cb8309c9303660684e4952f2a5c272490b88a21392479c3e509c92b9e25484e493f30d9c2724b3187b2139256cc44109c9264625284e4957b114c272497586ca13925e4cbc912ea352c6908b87137a1bf26d0c239047636842248307157a0f644c882dd15b22cc44fc8ae709e210c4617841c95cf129c238839315cd35e627089031a6e35e26d0c23b1596136c26b8da107b2112447984e1060e35c44858da7090e314c1df8a191b9a34245d089a11a460c8c4c58997130136866d084e1046a08ec26b8449060e121c5608acb192e0f0c5108a4109c2367426d8a2b0476135c2248487192e0f0c5108a41060e2b042708d9d1596136c61c8a4d147e2bdc26f84e1007a08ec6748a6314de059c15584bd153206cc039894104012bde26d807315ee2dac1b3836518f928ae5158a35018e27cc062898b134235a46748d0714260c9c4fa8ab69ad311241838ac10476135c2708b5d1596136c6b4829705262aca51ac449060e121c56084df09c208ec26b8b5d1596136c5108c97078628ac51a8943018e03140e2898b1342057c6928d6919d2341c509832713ea2ada6c4c3c1077e35f24cac9a11329369e2248da69adb35b4362873d15063622519c6b10d8a18c45194b2f89ba0d7c1cd8a929287250c5154b2d94321392647c23b1269290e08d8a42961f030c5874b7396e6323a619c0c3186531c663884e49b7f) (ReplayFast.packedGroup 6 0x32cc26f87b112ca2ce460e8af898731b1461c88031a0235ec514898314ba2564672873d1ba631ca626cbe515021cf46264c0f9712215464c8b6d09ae13643588c0f0dfa2f3426f87b1166a23ec4d98b97047633146178c69164a190431884db0e262f944ed8aa516ca28c46418cb312ca2c3c41189ed0476242c6d549ed89c21f0c4f68bdd185a26b452e8ce518e6317469682350fe230e461e4b0f89b22f3426b84df047633144858c6911f60c1c64c822508222c3c22e8973120636ac27048fb972e2e2464c88fb09b2303c06c89d31266135c5e684df0f622cd437e83070d6221545b6823b14b233144858b31185e2c7459282e105be340c3208cdd0c6231c426d89db17ca2fec59782ab1906259439e8c23130e342c5a78d37148209840b787f112e231745ab8ce516e636ac66d4d379a6e29dc5e9817d09c12f3611d8bcc971308ec5b68cc5163a2e2264cc23b1932242c6d54c9999322fdc26b80c1126a13642708a0909b632bc4d08cc5179a2c7426f8d3912b928265b68a091a6a242c5374bf789ae02346348bf6993308ec6174935847624d263bcb6d12162cc463b8c98926b135c49a8ce917ea018464ccb6d09ae242c598893b1a06326426d4bf596da242c6bb49359216135c49a8b6d14de34d426d8d7717e924d649a8a0917ea136a616c9ad169d326606d8153193230b25cbc23b09ba2e5c5508c5319d22db46368d990d8a2b2c5508c5309ba36c43d884d709be2cd439e8b5d0dfa2db46d086b313be2e1c6a58d45190633a46368a6f13fa200c53983c309b21c4c42a8b910fe22ac426e8c6d1b552ac627087c3156233645bb8a29198a34842088a8315ca2cf44118d2f16ae34fa550cb6d09ae13746d0815309b1314e63684dd18a636ac2704b979b62137c26b8b6d1b422e5a617c2dd1989314e26e8db116ba31b453983c309be135c5b68da109b200cc13d8acb09b6314c6178aa1077e33146d48b2d1afa31a44f08ba1053a01cc11a8cb1128e30cc4b94c2f89ba31b46178a729a7f31cc69f4acb96da08ec56584dc989b136c3898c4c96db135c5b68b0709bd2f361d9890b17992db61d98b6d09b211cc5d38a6c981f2d7411d8c0f09c92db611d8b6d09ae138c0318153162a036c4bf822316262e4c0b68a6309ba242c6d14a6389b6298c6258a4d011a337a485c90b157a2a1a6d1c97f09ba24ec2078cc492ff135c5b6897f1b461ebc27184dd14d60a6406d88550e7a2c540a98063153e1fcc4118967076631a416e82e105be252c3208a7d0c621acc5f28c1312da2a045b189c71436278c6a28c83188213744b38c6909ae138c031815318260b7c1708a7d12fe0a6406d8b1516da25f44798da509b6298c6258a4d19ea2512620cc41194a25ec632894519da37246a8896f02d233226e4c4db0e2234d46e48cc1199a200c5168ac3129125fe4bf8a9e962b2a7c26b8b6d09c60a64014815300c613746628c69162a25dc58d89f292ef135c0148063198a25dc1d982df14fa31a45358153185229b447b83111aae136c2708ac119762d1c60d8bcf091232b454b842f17012db65b68a9f09ae138c26e8a6b15aa076c2714ad58766259c16f82e118e229f469a8ad5173e136c4b58cd715ce0c446568d57136a2b042708489196e333a543cc4119892a7e2718a9f09bd2cbe39e8ccc998b331459784d7150e357c2708dd5133e2c345058a6115a6268426b8a51188e26c26eaccc5165e135c5438dd51472136406d8aed09b2374459784d7150e357c27089b1062200bc6ac8c9b09c6322411b817d13362b8c4848c8114a6243448c8afe95db29345768ba919d2323c4ba89f909c604dc6738423053a30dc02e8c0d12ee2eaa576cd5f09c22bb46e88ba7149d246648c8a0c9753036c11e8c4b1752298a576ccc5165e2bb45438d5f16660c4426b808d09c205f4154899b15262f4c4ca4a399baa374411c8ba7179937566e88cc5165e2bb426b8a871abe138426f8b5d1baa293451c8b31124a2a1c59784df156a046c08e8129047a366a55acd5f09c22a1c26b8b2f09be2d746628dd5149a063c55a805d1756096412b8c48924b24946cb806112e629640708ba717ae293c155817d04c937466e883b316ba2cac26b84d9150e345c1e083bf165a364c6af84e1165e33146ea8a4d0622290c4928bbb1a0e298c59989b89657135c1d984df16ba0f041df8b2d1b262a1c2048b2b1abe13846ea83c3198a2cbc5818dd1124a2b6401980db1a2e2c445318b0502022f8a56cc3b316ba1bf435889df170e2a1c6af84e115da135c5978ad909be33146ea8a4d07820efc5968d93147228c455887c316921ec4206885504721cf44ee8bd51a8a33646cb806100c630743f88b77174e24ec3898ae5199a2f746968b4f18ba2d5c6728b7319b6308c5998cdc9ba30f041df8b2d150e10345d38d029b2f135c492811d149a290c11e8d9a9473138c51c8063053208f45218d9a95b33314597823909ae2a1c56c8d9709be2d741128dd119fa357c2708a8709ae2cbc66282391b2e37446df4cfd89b20c1c67e846f1606321c1df840d1afa0a7463a8cfb181632e459381349817138c08d8c0b13de298a6dfc4df0066063c6ea8b911b7e138c6748b889b2f2b646cb4dd18472135c4cf8d9302a637444fc84d918fa33f2662cd5f09c205dc597823909ae2a1c1178cc50622)) (q (ReplayFast.packedGroup 2 0x33143188b3112762f2426d8a310dfa1c4c4e882dd0c82135c5f28a8115ca35845a08b89181e2c7463b80630fe2036c6bf829d15ba2e5c50e8c6910c2208c42a8c9909c21f0c6e28cf5189a243c6b9823518722db455684db14622f2437e87130c82135c5f28a8115ca35844118d7307ea1b145b789931a02) (ReplayFast.packedGroup 1 0x26e82390476242c6d5823b1216331426b8c0f163a31dc02e8b6d08221384188845b047e2f2c6a44b6d921636ac5b6890b1aee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000800010000000000000a8008000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000800010000000000000a8008000000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000800010000000000000a8008000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 87, 99, 101, 103, 156, 175, 219, 235, 250] 0x4000800080000000000800010000000000000a8008000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
