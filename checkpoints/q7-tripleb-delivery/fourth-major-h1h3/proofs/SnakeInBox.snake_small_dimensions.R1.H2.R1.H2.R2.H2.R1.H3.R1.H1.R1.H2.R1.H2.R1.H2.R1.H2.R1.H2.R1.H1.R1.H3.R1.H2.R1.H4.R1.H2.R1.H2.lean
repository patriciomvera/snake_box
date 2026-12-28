import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc5588f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e891) (leaf 0x139842))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x11b806)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e6354698c3)) (.fork (leaf 0x12622c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xc758730c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3646a855)) (.fork (leaf 0x15623c45883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xcf597242)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2fc588af) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c63897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e635c69853)) (.fork (leaf 0x19224444809) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239462865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ae2644b893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0xcb58f240)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x13625c49883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xc3d802fe)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d459893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1c22844f899) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45a899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd2d9e33a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1762744d88b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16629451883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb956b236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c69893)) (.fork (leaf 0x18624c41803) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822c4578ad) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da394668c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6989b)) (.fork (leaf 0x16a2744a815) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x120890)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233464851)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x17a2844e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x340580a012223846010) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d452825) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11e88c)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x129822))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de39c71867)) (.fork (leaf 0x1822844f89d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xb155b2b4)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1722644b889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a899) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd159b244)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e434859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11d80a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c457831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45b899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc568ab) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xcd593242)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043e841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x17a2844e895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x16a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11f88e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744680d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c48821) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xb5563234)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce19431823) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2ec5589b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd4da2246)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc5582f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1762744d893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e821) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb8569236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18622c41803) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf61d439853) (leaf 0xc8589310)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2d452895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10c16d) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0x15626c45883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14227c4e899) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45b839) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122894)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43b869) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x12223c46889) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d459895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c69893)) (.fork (leaf 0x19226444809) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc54831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea39452865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x121812)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x13a26c4681d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45689d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xc4d82302)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44888d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb4561234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e638c59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x123896)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xba56d236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x13224444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13e2644b893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xca58d240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639471863)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4e821) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb255d2b8)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422644a889) (leaf 0x131832))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2b45588d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd1d9c336)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224446889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10d1fb)) (.fork (leaf 0x1622bc48831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xce595242)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x20220438861) (leaf 0x12781e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744681d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c69897)) (.fork (leaf 0x19a2b44680d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4e01c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xb6565234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd5da4246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2444788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x5a034)) (.fork (leaf 0x1762dc598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb7d68236)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1e635469893)) (.fork (leaf 0x14622c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2744c895) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16228448889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128649276))) (.fork (.fork (leaf 0x10a16d) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235462855)) (.fork (leaf 0x19623c45883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b45582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x122814)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c698c3)) (.fork (leaf 0x15226444809) (leaf 0x128820))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea39462865)) (.fork (leaf 0x13e26c4b81f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e27c4c897) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xcbd9031e)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17a2744d88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45a89d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a625c49883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744888d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x14227c4c821) (leaf 0x138840))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11a804)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d44c839) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x140850))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x123816)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62744d88b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15e27c4788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c629451883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb9d6c236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc56891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca38c52865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc9d8c240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744d81d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0x12e25449883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15222414809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1622b448831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644b889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x20230440841)) (.fork (leaf 0x1822e45a839) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd1d9c244)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2e45a895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11d88a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x109145) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1e22c457891) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45b839) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15e2b45588b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xcdd94242)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043c841) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239471865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16a2744a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc59897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xc658523e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2744680d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xb5d64234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2744d893) (leaf 0x107607262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xd55a3246)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1b62744d893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4888f) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6604c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14e29451883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb8d6a236)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc568a9) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba354668c5)) (.fork (leaf 0x10e1bd) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x120810)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16a2b452825) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11e80c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1822c456891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d239c71867)) (.fork (leaf 0x14227c4e891) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd0d9a244)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b859) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14224447889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2cc52895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbdd742e6)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x121892)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2d45689d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f80e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12a824))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f891) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b22e44c889) (leaf 0x106605262))) (.fork (.fork (leaf 0xce19431843) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd45a1246)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d81b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x15224444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc56831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4d897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x16e2644b893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778ed)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0xcad8e240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17a2744d895) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1a625449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc357f2fc)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f899) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb2d5e2ba)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1722644a889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xde19c27847)) (.fork (leaf 0x1722d454839) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45688d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd259d338)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2ac5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13623c45883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c457831) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc54839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xced96242)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0x20220438841) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13e2444788b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x4f01e)) (.fork (leaf 0x16a2cc51833) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744c821) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xb6d66234)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x132834))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec5983b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc558a7) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a72281c8a50a0514a65468a290f4226444bb451d89de21bc281c8a9079513ee2a68a7c89f316e4498859289ef190c598863c881f103420786c489eb034c06a83c889e720cc41b83c489e30c044968a8a89df2a2443582ed10dd13b615382a5078113ae79c8f4888b311646c644e988b2362a273c4591b11139622c8d86886f10dc65044e1886e327a266c4371939132621b8c9a898710dc64c443b8876324a25ec43b192112de21d8c8e896710ec64644b18876322a21fc43f18e912be21f8c72895b10fc63844ab887e31ba254c43f18d9129e0058c64894b113c60644a3889e302a250c44f1811127e2278c06893b11045f54447888e2f6a24dc44717b111262248bcc88a711245e5443d977a114c21e8bae8933114c5d5426794f2099a020ca750081125e46c8b5511b912565468a330f5625d2241c8471202235a232c643162a1902231c6470b3e17e2230c5750aee2a7222fca8b0f22261c4ae445d8f22261c3e1445b819629fa22ccd810002360a22bcc770b4e31e2228c6cd0d9e1b4436983cb105620b454e444b80de01a2222cbe317ca110e2648a82887f31a41f08c6a8877321c2df8c88887331dc5678c78886f325420a8c96817731546298c27159230a205acc3d016a30fa005c00b189e30f461f8433001611342278c4f01762ff46068c1f0016113c2208c4f0176314461a8c37184e30a460d8c0b08ae2fea219cc11158e304a05dcc3f187a2fcc55e8bf48017116405d844f181e1134600844b17e2111c5f08439086e10ec21f84430866002c7a38f4516e1002e0058b7e886710cc5c6444388862e5a21fc43f174910ee21d8bb4886f10dc5e24439888a2f4a05dc44f089a11042238449184630946088c13181a2ff45ff8bf317ea2fb45ed8bcd017610f421c8bad175e2ea45ce81d5173502ee5de8bb7177202ec2284459889e11342208c391876309c6148455183e30345ff845797d62f8c55c8be488ab30a46138c111586304a229c45317320f545cd445388722e72228c55114fd113e60183fd18091136220844b17dd1106226844f088210f421c8bbf17822ee45d68baf17522e740e68b9a889f11245e7444d888e2f72225c44b089211145e8444b888e2f7a224cbc700062f22223cbd507b22f5a222c43708822f0a21bc43b086e2eca21dc43f08762e8a21fc443087e2e52221c443088a3d147a18b6e888b002c5be444388662e2a220c437087a2ec221bc43b086e2e8221dc43f08762e4a21fc43f08823d0c7a08b6c8883002c5bd443f88662e2221ec43708722e7a21bc43b086e2e4221dc43b087a3d0479f8b6a887b002c5bc443b88662e1a21cc437171e10e421d8f3d1e762d9a21dc00b16e910e62198b82886f10dc21c8f3f1e7a2da221cc00b16ed10de5c2843394f22e02005ca7516e500260048b09001510c60048b07001510a60048b05001510660048b030015105e0048af70015001e0048aeb001500160028aad000d10560028aab000d0ff60028aa9000d000e0028aa7000d00060008aa500050f860008aa300050f660008aa100050f560008a9f00050f2e53d8a7715310f2653c8a75152d0f1653b8a7b15290f0653a8a7915250efe0058a6d00110ee6530800a874b290c00543a393aa002a1d0c9d300150d9e4e7800a8697245c005433d8f82001a18bc7bf000d0c3e3de800685df1eec00342ed8f72001a16cc7b7000d0b163da8006856b1ecc00342b18f62001a156c7af000d0a4e3c1800285071e0400142758efe000a139c77d000509c63bc800284df1ddc001426d8ee6000a135c5d3000d096e2e8800684ab173c003424d8b9a001a123c5cb000d09162e480068487171400342418b86001a11fc5c1000d08f62c78002847713dc003423989ea001a11ac4f3000d08ce2788006846313bc003422f89da001a112c4eb000d08862748006843b139c003421389ca001a108c4b300050816257800283f712b400141f9894e001a0fbc4a5000d07d6251800683e7128400341f1893e001a0f2c49d000d078e24d800683bf126400341dd892e001a0ecc4630005075622d8002839b116400141bf800e115c00241bd800e115400241b7800e114c00241a7800e114400241a5800e113c002418f800e1134002416d8006112c00041678006112400041558006111c000414980061114000413f8006110c000413780061104000412d88320022095c417001104a61e08008824f0bbc004412584ea0012091c273000904361388004821709bc00240fb84da001207cc26b000903de122800081df090c00040ed847e0002073c23b0001037611c8000818b08d400440c184660022051c12d000902860958004813704a40024095824e0012042c1250009020e07d8000810303e4000407f81ee000203ec085000901ee041800480db0204002406780fe0012032c07d0009018e03d800480bf0194000405d80c6000202dc05f0009016602e800480af016c002405580b20012029c0570009014602a800480630144002402f80620002016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x27241c18a8a8b1f1eec3d383c489e316c42c7429984560a641ea800309e117062db86be89e3244c3af84df0c410a66115858b006e2a045438055000600a40158025004e0f5453f80d10ec60a644dc8589151e0e141c38a8d09e227242de8a3512fa25d416283cb09ae1bd42bb4299845600a402a8027004a00d453e80390b160f540158003150e29fc0688763151e24442e0862109ae0f2c29e879d05321f1c39a46f58f4e1aca344c8ed0efd0a66543829911da1cca310c7bf0dea1a222e0c62109ba17023e1c979169a25f23e0c2c507951efe51b82b5113622541e587a304761acc36246f794fe087c06846a795021a9c37b86c687072a3c1c18af9070d1dae54783ad0ed51ef61c18a8e8f772a34519853f12f11ee677884191de517ae4e187a10f7e2a72115c027005200d453e8037150218542c58055007200ac01283d50f722a045438a7d000608ac48985eb0b1217722f5c5ed150217ac2cf8a828bd7244c2ee8a81151e1f042f5873d05e62a2c2d28a828bd7244c2ee8a87151e12443de8afd0bd61cca115ca7d150229fc3dd80d10456176428686ba8f83130454147bf9166227a109c213045e158a3dec3cb0f3a171414c83828bbb177426d85c08f7729fc10d80d08f7300dc5408a87006a00e42e145898b122a3a2e0ca8d0bba27143d58a330a7e17044bf85b90b661a5444f85c9844a17223dbc2fb07dd1ed63e388de8f673b04761899713320f2a3d8c22701a11ea60688a7e8f370f2c3c788728b17162c01b802900aa009c01280350072138c2e58a81150e000c01583d50f62162c01b8a81150e00e401a8003005200ac1ea879b0cfe2a445418027004a01542e580cb092200ac0148a87006e2a041ea8003006a00e42c5879b151e162454689b9070e27344d88a8b070a0c0453e801109761ddc1e287c510a61e943c2890b0f511ec63d8867f151e2a442c487af0c411ec653e8a810d0217bc54147af8ebe1d8c22d47a98fbe2042065ca7f1576032a3cdca8114fa185453e8a830bdf2a1c47684c10bdd1d3e53e8a8711da2a0439785d90ece1d3a2c5c03500722a1c01b8a810b1519fe33f8a8e8c432a342de86208f33385c71647979d0a105c743477d9e261df23c3ca7f043e032a3c1caf507d91e0617d83e68eff143452987c711b51cc63988f1c8efb1cc478d477b8856140442388dc8b9b17345444779930a260c54e47778bae16e42ba4775949e29a23b9c3f907dd1dbe4bd8a8c8edb2a1c17783170fdd17be25d85ee8ed32a1c15682b10fdd06ce0d9876d1505094e12987688edb1b3c36447338e662a1c1e5879115161dae17983828ed31e5c5454767950217d412285f28def095412385f08d4f1bdc54046898d4e1a242bb474794fa23b434085428b9700dc01a8039005200ac00183d50b961d1c5478a91150e29f43b3842711da241c28687c711b51d9e5488a81150e29f433f88ed0d0217b454184bb098216642cf83cb078a1e1c3994765950e2a04548867f14fa1cbc2ec85ed0bea091453e872f150e1d3e28687c70a8e1fcc117853c8e9b19dc2c94747806e2a0454380350072170a373ca3f0dcd172e01b8029006a00e4271802b07aa1d1c5478a8714fa172c4768a570d2d172e53e85eb0b951d1e01a8039150e00dc54085c28d27143452988dc8b9b0b3457682ce8b972a1c54089110bba16243998a7d00061cbc2ec85ed0bea09142e685cb0f3a0f2c117850d0a8d173611985cc8bd723b454345dd951a17ac3d58a330bba1a4a3a2c6490c9a2a723a1cec106aa3b0a3a0cf0708023c2239ec9cd07051cd64078b1510191cce54387f116a21fba398cf1708523c622c5c58b14f91a9e34a8a370d4d1bde11f82410be11bd62db86948de723b434646ef8f8e1a32375c59f0be2095435846918d221a3c1e246e78b7a1afa34ac84f0d291aee38c8b450e3d1ade4238577146e0ad4362824307951ace34586890789150e2a18a7c8d4f1afc44a868b0d121e8c1e241c18b7e07042c746a58bb2166a350c42b0d2f1f1c2d6458b8e5e162a34ac84d07891a4e2dc8a330f560f1442688948d1b140448588da8d031cdc541467f936226e454582fb0709189611a82470795188e40a8817153918865468a35138a1afc34586890a7e0f143d289748a87151458f85428c2b1cdc541460f84720f2a2f7ca81150e17b42cc859f078a0f2c3e587870fe117b654085f3166a17c22f5ca8d138a1eac51985c10bbb213c44a45d3944a28bc54e45d18f4620122e7c32915da0caa2c4c9b90b122bf41c245cd85da0f2a2e5c89d16ba225a2e4c33d0795171e09083af030517164038b511009170e53e872f0b1516264d889b90b122a2a28ec51d15111706546853f092916b6423890111c1166e343871c8b2f1a1c51a86be8b23214c1e2458f8d0e15da2c6c3e91521162e53e88ed0a1a15122c4c2f30711161e1e5853d0f3a2032265c07309962a222c2ca8b064a0cb40508351079115f61d783b10c7115ee54084750c9617ea15ac895056a226a2bbca370d7d15d61f0867d0b32164a2afc121067d15662dc86388aab175c27c4553949228244db8a648aa32a0c40a88170d521ac45048a07153a1ba42a6c6e70a7915264048b4d101914fe4978931078914f640c8813079514e6543847510321fd2299c54914f914be183852d881a0f92295c8fd1206)) (q (ReplayFast.packedGroup 6 0x127c2c184450936114c4208499174e2ac45d448c1894230f44478a7d185230b445f84488867309c6168433089122fe608808f182522f6722858b1c8d22be38b8b390e3505ce0b98a80915709e413d83c0914b29f439484c70a65228646b8b5311b91fbe547838b071229643f7489d99ae193c66c45c785fe0f0202dc009084610d2029c05b00a6171a066c0cd14fd119e1ea87c9091e119a420c841177512862508c4687f70fec786489387f63c2a447c4a1189111162228be68b07160c5fb486b95121e4c47b886a8fe71fcc543488795061b4435648859a521b546954883951e0e5c1d882f3071521ce54186cf0b3e1ac2434ce451156391a36dcd290db634aa433c90514fd21963e988d890c719740d083cb000a0f22430cd670eb6359242ccd371a522ba469548579be6206c6fa484f94fa029c55f80a490871d5c38a48398a361c523f7c7d311ad0ec64e383b11519153e09083468a5b14f43f783ca8a4f28245038a9c894f229c4518a9c894714b4548449d876e04d41c7445588de1fc2227c1b1035e0f02226c4df0aad11062de8638887f0b6c4558a8886870d0c546443b87aa119a21cca830d622cb43564437951a0d1c19f810b0f5a099a151ca83141a167435440b5907a20e41e240b19be60a8c6fa409d91b62d6446b400b8872210c21b843b088e321421f84a3093a002c220844d089e31946298c67182211540588c13182231546298be317ca02742938a7c81632fac5ff80b51826304462a8c5317e62fd4058854f14fd02d66068bfb1816308461a80b51895127624e8c1b094e02ec61844a3894e02ec2518c35189a002c6334843828632ba21cccc31982210c65884391965210e2238c81097a1384257c1431959111e25788430942313422384a3186d210e63184a1188e30f461f8c6118aa2b2c62944a1888e30cc6188455089310f460b4447887a127460e443d8942210c42784470892210421e484f888a2fa2421c58317f121065db8493177120fe6b980071ae920be6d680051b5d20b66dd87d31b7920ae73d89071cf1150e543854315163b7c4d98edc8a873b741cc8ede87f70fec784877b1e0d0fee54585431e120fec78345438a862a42414cf2908623caa252cf3100123cca251c49d184212942c1844d17f912762518829088a1272414c58317f511165f18a8317ca11142658a7c8287328c0a18ca30bc632920a1ca81194a050c54748219b3e1eb46d0481f804e0f143e788d6900f2a0c50685a50d51200e2de87510d8d160e5f984e317e915fe6298c550b0615fc1e548019bda38047018df31bea379c5798dde8b2f16f43a885968ffb2a1c3e688ed08da1fc2359ca9113fe280442986b28ff70ff41e442c595160b1415689568fdf1e3c3fc47eb87f6276c1f747df8da21b3c29e47db8d5e2a0a3ebca8d05ea0d541a1435b9d820d6c76147d58c7a1eec0fc83ca8dd31bb437486228f7f21a454441a383462a6a3ddc639048218f2376c6ed0de214f21fdc3fb0ef62a2a1f5c3eb15211ebe53f851b0eff1d5c2ab45f58bea2a0211fc23f048a18ea3bdca1f15051dce53f855b043a159e2b383ca8ecb1eac44f454b8a9629f23b1ca8b072e0bf4192474f864e1d1e1a8835307911d06048809307811bd618a831307811b861c9839b15351aee414882f0795087653f855b043a155a352c86b15111a861fc82fb07e11a064ac8a8a8b93227c2e488948cd33b044c58ec28ccf237c59388e087330e6454745cb820e173a13ec27d07111646547838b15e20e12213ca8b06a6041c195422b91fe242454e403781a20f2c00284f4806b294c42a852111ad00a633486671539009e42a8590804b00d4014822b004a2a445438427151d00961158a91005200dc540803514fa00943408a8e804b29fc02a8025004e116c2e580d0884f29f421388ed0a02242c3e388da8d03109c212850d0e5e17643ad87188c2b1f2c1e245ef90a617ba137ca8704de17be3e588d88bbb141c42a88d88a873c1c784874114222a22115ca8f006a29f401b8a810052009c012805504561ebc2a18a8711da1a822a1c72f14ae1a92115c029150e00d453e8a8f0bba244c1158035006e2a042ee8a7d0e5e150a2eeca8f005200d42ee842b150e29f447686968bbb009c0128055006a29f401b8a810b9629fc068872f0bb21d6c28686ba8b1722ec45a83ca8a87176427f87570d7508ae476877a80731b8454e4029806e2a04543803514fa015401c8003005200ac012802707aa162c11580cf0a862a4433f86810e8e29f42f78a828b1333746794543806a00e4013802500aa162c11580cf005629f454388ed005200dc54086150a8617742c4874e8bbb009c01280550b1608ac067800307aa243c2ee40cf819e29fa115c037006a00e4014802b04561bd2399c5d90e3d1bd65438a7d11da1bd43b28a8e8deb2a042e18a868d4f2a3c18383ad0f7918864398a888b1f1eac4e285c48aab0bd43b944f1951e0c1c141c3af0f7909be543826f05061fc214cc89f163a2272115c299045615543af84df09e115562aa8673150515561158299146e009c0158029007200dc01a8a7d150e0154012858b14fe03443b184f109ba2a042aa85890d4e1cba2aaca370b6200a401583d5151a14fc2aa86b30f4e1eec4ba89890c4115565468a370b620f5400786c7048e09ac2aa858e8c43) (ReplayFast.packedGroup 6 0x1e5454349dd9512239c35247398bb21c9c38e45538bce148c38a443191d610c439c855293b329f40578ab70151275e03880aa93ab388471d49d39c4238d24e8cdf91c1d273e6e78de28967373c6f4449b893612ca4e6cd2f1a8927266978d4a929f1d3468c48639a0a346241fcd051a3d130e2618cf28287050c667482f996e333a416c143199120a665b8cc89043208441f8d4690431ee44178d308f731d344168d1a8e9b1d344148d068e9b130c4108cf4898712c42618cde80c3006c00e800314fe13d402480cf050e0182258c1430962332a225c3d9002613b422541438952050c65c45a98caa066c43145438bce1d5c28b8714885b179449283e10b7216743a641c189c61d6c0e04259885a0962021c42d008510f621e894e88a710f462184530f72316a254c43d095216a462243fb8a860fea415c82b07f5224e2a18892938f20ac44949c19d7e3b3a4dccebd1d9d26de75f8ecc93473af4766499d9d363ab24cdce9b1d55264673484e6931b390c72c497f9c8239624bece431cad25ee7208e5692f3385c71749779c3238b24bacdef1c0925ce6f88e0492cf37bc70349659be2381a4b0c4cd1bb511666a8845892bf354c22c495d9a4e34ea4adcd251a7525666938d3c92af33ec688400b801633aa4a8c00b19d1253e62184a8887b253c21e8c18929f305461744a59e421292270cf1f094912f67908f24895f3c7c79244338866334a24cc43319a1002e219800b19a9111e24c8cba8867253c25784e1097a10cc2238c82929f126465f4927893232f2252cf2309491cc678a873087f73c141fd48939e060fea430cf011125210677f88928a873b6c2a1482b9db2150a2c1ced50b0513a676984e889cf39dc27344e59cea13923cbce730f2e20ac73f47978f2e3a2a266cd9d099913266cd84c8896f366425b44b39b2a12ca22ccd6308b112ae6b084aa893f357c24f449b9ab6126a41fcd2d105f345c416cd03105333c4410ccdb0987331c258c143196912a662c845282871ee40a184c3096231ec62b84a88287050c65347b9988216a660a8c2a888b2ea422244eb974e1112252c4eb094a20a479744a5894a3cda275c4eb0b5220a479645a9894a3cd22a1c5a91dde150c77245a98f723be22c1c5831dda150c77145838f723bda274c4e91dd6150c77044e98f723bd2273c4e710563a0a273c7971d1d1396272882b1d0113963cb8e8c899b133427288211b5513964178db8899b20b46e344c9899213344108da8899b20bc6db44c9905a371225bc4b7099220846d344c9905e36d225bc82d1b8512ce25984b71042369225bc82f1b6512ce4168dc088b3116425988611ae112ce41f8d7e895713a425588611add12ae41f8d7c893f139c24f88611ad9127e41f8d7a8937139424d88611ad5126e41f8d7889331264266843318fe12da24cc1431955114e22984c9096612ac63e4453828632a2222c49f0b06111424d84530932210223cc5a915050c3623c803f14f90c061868a8d0602249c545494d9dce0ec4774467d9256167433e85928bd726f42f5403789be29fc27184d7006d03f61f08147023603f23c2c0010f9e1e943c247b78eae20e217cc3e105f2040c07e406987b2022403c80688eeb2a441fc87b68b972a2c1a985ca8d630f840a2811d01f906ce0d481b2801300243ba446388c62a0222ec00508b91abe5488a0d125227e227cc3e109f114be2978a9081a329fc02c805101a10fbe54186b116321aba1f4ca9107de2b9c1f440cb8196033a2e7c5cf15151dde4988776810f0ff404343ed87da2a421f2c3e5152124fe1f78a90867f0cfc54646ad8d5a2a0a355c6ab150524f63588a828ee3001c3b845fb8bf62a02164c2c9151124b60008784883310644ec491f92b62a2a48ec9771519246e4bf8a8c923325e454649178852291a48ac9751519244e4be8a8c885f10c421740ab815629f22a2c54514f9151e2a38a7c90e321c4544486d90da2a22124c001049121be4378a889213105c48f47f98ff22a1a3fbc7f7150d0c961928a8a920f0f8407e42c7858e2a22165c2cb15110b361668a8885a30b4454442f1882e0bc2167c2cf1511175620a85d491ff0f6403440a5814a29f2057c0af14f9029e0538a7c815302a453e40ad815a29f2019c3d5006509de0028276865b0cb4545432986522a2a193c32715150cae1958a8a86830d04546434986922a321a3c34715190d161a28a8c878710641e1417b82f62a020bac175150123ce001806082ef05dc540417982f22a021c5c38b151d0e161c28a8e87130e245474387870e2a3a2c9c3e10b2508de0038236871b0e3454748f192ba2a2a469c95f151517de2fb8a808be317c454045f98bf22a022f9c5f3150123364b08a8a8fe31fc454348c7886229923fac7f5150d23064ff8a90917f0024534488f93ee2a42354c6a9150515864ab8a8a8abb2804548455b93fa2a422abc9f9152103260648a7e818f031c53f43e787ce2a4225ac55d14fd12b61ec84b48943158453f447d8aae29fa224c55b14fd10d6004843486af0d5c1ae8a9a807f00fc543847d150110ce256843318ba317c62a8c53017612842198c5d0176314c62a8c5f0ada30fc6218c2d089230442878c12894329f406d8a7f187a310c61684491822147c6094433911e128461f8c3d0866128461e88c1111e22fc2248c2f182a))) (q (q (ReplayFast.packedGroup 6 0x19b4368843897432a04101813d02e52d1e0568aaf015521be4368b4710dd2cae54085fb165617d25cfca8f076e05343de4b9d8922271440244cb89962a0a5cdca910d0e28dc447456d98aa15b46294b999d923b2c3348eb11d6911ae540846b172f1cdc2f94b959d8226a47614b93933e26942954b91888a115c258889d0b11238e48088e2971f379c6e48dd297171cc4420877d17192cee3608b3b0d7d2bde3e287c9078919d633a8a8295e3262c1b28a8c92a31c9c541400b88ae25445788cc5129a2e2c0054af18932002a4a6cb29196113ae5478e9106023a4a22bcc7709d631dc63c894d08ae2a0a4a6c109150113ae545847918f111ee4a68a8e888b2a1c2228b4514fa11ec2754aa995522a2457b8a868ae339bc736857115e22a1a2b8c57114f92e3679384a49717111c219478f8f1e2a225c4c3ad071d146628c848b14612e1e53e8093040600ec0534b85913a32ca5c1c3ad067d04ee09d8b72935326a44d383ca97030b8c1728a9a94bf297c5454b7f8a32122c21d4b7d98aa036c629431795162a1c3c887f9062e15825bdc78b0d012de628a8519078901360268b7285db0bb4156889e96ef28dc520893e96eb0c3c158889e96e700ec0194b1791de237a54cc4b503ba11f22b5c4d3153115a62b4856b15391aae5b78b170d552dc61d7838e8d572a0c36786aa96df2a0c36785a30fb52db63d58980936726cc5b44b6b950226c42d285ec96d30e645454b67849e23ea16cc7f305b21fc2123c6a9048e1ab247dc263049115c647d8a868adf15c42b78a9c96cb2a3c09e839707092d7e543853d07961e443fc4add95ba1fe214ec29d07912d5620683f096a72a04323859f08c62c3c2fd4b5187222a6a561c6470795089644a8ac3113e08941e54b4d9d7627045558b4b9d923b2c3a18eaf1d691b7e75a8ec488a734a436f8d2a887b0ffc21740bb887a02ec22940f1840603c45414b4589d600fc2224b439ba6379a332ccd70cca336259acec113523b0a02ac0ab00aa029a594ccd7031a3362592ca81079227ac01e817a95df2a341a18aef068d29d67518eb484af2a243ca8a7504ad077e22085bd03bd2c7e66b865d19b12c4e6808d08962316c432082550d911b8e2d886c704aa1902352c0d514fd08ee69486e31a5508c611d823110dd090e36282430d7d08ce31082330d492c2e10a8223069d2c2603b8086928f251c3544b0790122d2c4054b05890e2022581cb150b0d2bf666b865519b12be65468eb10e86268c75c8ec915552bde6c782531b21104e519841315192bd627a80ac95e339b447b8e6e9553363c3ca8d90869f0d3c5544aed913e089444a4aeb840e080454d4ae389ea02a22cac5950b25077e0ef8640959f1b345674add961e1fda56dc49114fd16d636785b481e3169454040eb98aa314c07580f107912b662c983c495ab09343ed4ad195a229fa2f1c5e315012b4610f80c6959f1b4c54e48ff9c7a394a0fcc1f903c6190a035c06b11fd2b2e7298e64959313741e24ac7875a0e32132c26504912b0e3ce889f061e203a44dc50311352af629e83cb0f3a203a55dc5f303e217e255ccea715633ae47644aad887e0f22555c9c70b061cc442084af0efa1382554c34d153506ce0d48a93163a06ca553c6d10795175e2eb85db07892a966848d1c8b8f171c5474aa38fe62d1c3fa44bf897e12b2550c7dd0e692a7e248858e8c1f29fc26f889b056a183c25a4a998da21b12262c4c510e92a5e36884d70d89152e53f890f14fe137c248847c83ef29f454384730fe629b40fb8b170a952a5625d84ac88d311a421d4a938b621b3c363479b8f2607ce3f881f30ff11476544851d0a0613143cd478f8a060f2c3c78870950b2a3c09e8a7b951e0e5c2c844d594fe159426a84b4893b0e5c24e4a7995121e4c50e86a494df29bc5474a77950e11dc4d887f094e7136c2564a7194fa23d423b8a7d098e1cdc2a24a6f82960edc3de41b38b6206ca510c5bd09be28fc35f472f8e5e1b72200ca2108022a22536c1f703e6151a535c6a904621f6a534ca7d0aca13042994a1f951627f450f486b951228744354a678e4e1cca532c3b1076e2012531c3c5149210ea530c6c70d8a16c4269853c94bf168c4d485608b6b16d43634a5d8e4e1b762ec872082f72a040ba8acd02f50a0e09a82828daf0ec41d6880481eb14f436e86d681e703d40798a9a94b71c5459b871a94af134c2b2856294ab27142204a4f88da10ea524c5e70bca0f12523c5e90709291609c83c08f871f0c54647d5900a202415887d4948717842ef83c4946311bc21d4a2d823a241a4eeca89097e28744ee4a278a3629f43948565098223b429949dd95121e4c4ee4a23879614f43cf880e943f2a2c46688d30f22168c1e542ef91a60bbc3404a1b91ca23ac3bc46ab8b461aaa50bc923124a0f12508c78b125914b62968a869413052c09a8a810e4e178c38f4a0188020fe42ad49ff80ae016405649fd930e26241e549fb86020bcc1838a8b141a155a039c0730887110c53e49f98eb6086438d45c7870a2b6c1c642fd85fa171a2aac555152127de0d681ab078127c6127824893df080c107871a93db046c48349eb830a06241e4477b8432080c09881fc88031dec2008a8a91ef0b9c47b8a8893cf24a449583c48daf188c36b853c93cb24a44efc7a3125923be4778a868f2b) (ReplayFast.packedGroup 6 0xb2a5f6ca5907c22fb401388a1150d2fd620b8a9c97db29641f08bec86e7052409b837297e71d4c35f4bf18ea2154a5f7c8ef11b12466546891b166224625f6c137103d2fae02480ca97cf167c1e54af58e522a0a3e0c729098e1512265c8e7150d110e26584428b3726a400183c886e71c9c5218716866319ec5078a02857b1a1c51a8a02820b1e2454340fb8f962a1a040c049019d00c60188a59150e2a24473869680e7283c354405980060f2a018c42514b20f1c1ed83d307be01641b9807306fa2fac543852307c214841e2851f006201fc3e580810f961e2c4f24081864a0cac1298331151a14fc5f44031920e020429183e10a420f143e5851b14fe1494286851f0d4a00c41f0851f0a4614841e287cb0006143453e80fb07c20f145418103020a083c33d8a8b13ce1e2c57c8a0d14d61f6c48f826b0f8103ee54085d917ce2bd2018c2bd175601540188a81169a17645f3845b0eb6166a040c0fb15022a0c33d808097d729645438847120222825f4c7a712592f8e5068a02903f120c48087d1103d01ce1b98059084a29641e383db07a60f7c5f1838100e52f9e3938a8297bb24042c7407380e62a0c540867b17a12f164948be095eb1d44343871c81031d4439c407397c601cc541867b17a101ce3e98bdd0a1a149428d8a7d14fe2a0c5e2890700e60204192832b155e0ae4086809515e92f7642387d311b2235c4778905150e29fc4768a7d150619ec5ee80fb007a22bc396884e97bb2a0c33d890717ba22ba5f2c5250d4a2d1a5e2c67b0a460f8429083c5108e01fc0818a8b141a279c5e28a87067e1eb457c4be397c62a0409c838897c72f8c5e88a8297c719ec5414be18f962842375c67b0e4e22ba040c08100fe1baa5eec08100fe2a0c393872d0dd72e9c0bc80850dd50dce02c842514b20f6c1e983df06f20dca5e5c75b0d0e296a1b9ca8306e62f2c5404bd9938a12523b2c9010ec92dee54583c513ce2dea5e7c8ef11ce0b225e5c67b17a1278e1e2853f0f4e201e3e5892c8dd701fc1e4810d024a01cc1934373872e2a2c1b98a87072e2a0c375807315151bae483816502d20af4423890111410dce54180fb00e6241a07dca830cf603ea15ec50d0a4a1a9405740738b7e283433d8847146e280c4908a8d0ea2047c2bb84dd0aa6279a02cc42514b20f6c1e983df057a01641bc8073072e2a1c5458bcb17ba0dcc5418bdf108e2404450437397962a0c07d8a0d17b228dc4238a0280e701641b9837914b20f1c1ed83d307be2a1c5408951058201cc4d98bcb100e211c48087c700060f8445080350cce148c1e28a370f461bac44f89e1048e162a375ca8315021e8c496889f0fd21bac2c54807900e2f3c4038a8b1506040403f85a706360f24354834705b6278c4ed89010ec92f3e4838327024a2f3a5efc7290a4a1a945e64bdd872e2a2c1f08a83141a22bc28f85230a42279c51b8a0297a717642fc4bcf812a0f225e4c51b14fd01661608073084a29641e383db07a60f7c5e58bdd084a296454382bd078e0f6c5e48951150204e4541872914fa00f45e38059179a023c423890111412f261f08bcb058201cc5e98bc9064a201c45785230a42147c5e74bd397962f4c5404bdd97be2f2c1608bdd15052f7e5408951100e2a2c192832d02022ee22e1ca7d08ee170a5eec13901f60c945068bd9146e211c5014bdb8ea2154a5ecc9070b7e0f844f4892912422a343a88ba90d7e13742a983c481f703fc03f810307922a2c07d8125141a211c1a18bd792422f565198a028d4b143428d86a514f92f4e54187510e712f463a88738979f2a0c160807315022f241928a0d13ce28dc5014bc9950604140818bc8979b29f4393872d150200f40544bcb8cf62a0a5e4c6a9141a2a2a5e3c7270e5a05d2089c1130272241a031c45b00c6031a084c10908f22a2a28fc523004d023e047851f14fd2f165198695140529ce6ef8dfd1bfe215c6e589ce861f1fe40f9830f0795145628a8a728acf2a4420988470ab50d7627a835d177901b6053806d0151066e66b8cd9033606841e445658aca159a5e1c173013605d25e0c7c711da236a5dfc5bf0b7a0d0a5dec0d701b22a6a5ddc113120d2ee609283c88f032a441fc878085cf0b9c33387c7150d2ede05d84a916fa30f25dac5170bc212345184bb39216146c46b4b4d91de24444704b458e3a2c9c38f4af993ce2842555c9bf102e2c1a416c50d14a622ba23dc82d08f62d32416ca8b08f63aec4e08b991555130e27f871e88af115c6628a7d168a30a44168589170a130a4c8c47b15f1258623d8aaa905711ec41545718ae22642274c47b09d11e5e2b88796924f115c493449b9552126a25bcaa9096d132655484c889332aa44b0444788ae1262222c457088d050e2228457028510ce22b8432929f115c222894e8f73115c22287b89763111422b882c9043115c2228820938f115c22284c28963115c22284b08953115c22284a88177115c22280ba8e9b115c222874d1a3d255e0058956933b11ec4e343fb88f60fea449c47b1125160e23d858289d713ac4ce499b89d6266a272c57109c9139e2b88e6b09cd2ebe2758e96975b13ac74c48f98a0a14241e2479591f2231a129c79504a62a225d5ca7d01aa00f40574ba9823e241a5d3c17300ae05e25d2c15102a60f023b9ca7f034e12143b94ba39506)) (q (ReplayFast.packedGroup 6 0x2a345c183ad18cf02541a44c6581420cb2631c2931141318626d847c8d23294c3488bd697072e0c54642bd94a60af257aca5315e9317e48087b498bb01dc55a4c5b8e461d2c38e46bb9be61aec6fa46478b3e1b3c32385d498b32a341de855e98af10041fc88c09553355c1078d5488672aa42198ae1199910ce2198ce495c3335c66c8ae11989016676080591d8531462848a4e8d032a2c2d287930ac315845b0868083eb07d41e545798ae615e41e54bf789be2fda627c7510bd21c52086c8e711de2ff408682c884bf097c1244c4d8f5a098c402455f951a10342af4c4b8f9a11a2563c307158d01360a0804c9893132c22548d39516247c5a488d28a27144c28b83c48317062c0c38a9a987b113c1818906979b38f475c8e5309ca0d8a5e5ccb3105e2a046708ce3165233144144a3b947622fa5d6c08f004e235a220c4910881168654086470b4217e2574ca870f1629da220c75f08812576423890511ad25664ae89591a5234ac6908ae91a2915c65458a0d0d0113ae5418a0d14d508be2a3822f0a890e9634083a511e10e661cc8a8a89cf15c427544b789ce13aa24fc49f096d111e2238ce4955310cc67344eb975a13aa266cbad1d5113262648aa9099a377239fc4c91bb11cee2648dd6841f1cec541873f041e29f239dca810e762a0a584c02116112f1653e80d5099602b257cc16715f106ce33a81b290eb20ec61e477391ea21d22edc7291799159e20685668227087c5e540ff81fe044a261c757098514662ed8518841306943b9404d81160132078c203041203c42f946ab8d562a0a17bc2f716cd0a0e1418a8e93cb21344f2454f951a10342a7444b801a112a47dc27911f504ce02581328a2b212428a48c790a62f121b0c46f118d0d6e7608ec306b60d8202cc37100b128b61858a2c90df21bc544413b812604ea267c6710972133c2564aa395462a1a417c927105d275e4eb8a7c819b29fc03b80cc8abb28cc2ae4ac594fe033c56280c8988f283c2ad4c45946e156a621c67b0aad31065248720987b294c1984875898e21d261dc4730fed21d63c98a1d10e930e628687510d0e1cba61bc793150d23ee18488fa89cb39942724c358b6e19bc6184c338b6e30c62ce85928c7f192c31f4c2f83ea07743214c2d947e30b45464399864e0cb408483990be52d560d48b54958302b456080a486070c0c18283c0985b290451b83e905ea2a42615ca7f00961bda287c09701320f02047c08f0a1e29f2559ca7f019a2acc067499b8ae2266a099c08b02662dca612c6691519308e25889c70b122ca46624b99973221a45444ab594fe033455a87a8975f393c3cbcbaf1cc21e5a610c99f1d85307e6018864983b29fc02787869587192c56146838d0a1a0c1e24b999c8a0b8472340df8042007c62a8c5301d6037c53e856d14fd2e365458e9d1d463aec4e0899d0e622e343be88411732160a60dc84b12022282565ce3d1596139260cc7430f662a3260bc1e30795305642b8a8695e737cc5798df4981f212c46b46158f9a1852606c90b09222022605ca7f121611f2590c71516421c72597c6c5165e1b0a200c40115052ede546835302322bba288cbb70a22304c05d8c3f187a15b40468c2709512ede53e8c29011e304c5db45078a0e12ec33886e4968f2d1c53e4c099a2a221468e8d32972f2a0423b8b96980f29f46148bb695732eb455c4c059d92160a591c483164616b2601c8e7150d30064708b2311ad2c2627a8b0882170cfc085834697ef2a64121860e8d171374345857697ab211442483c48dcb212426e84ac8db734a469586db0dca2a7205cca7d011a02e44ec4ba794a60f1434885210e292dd606b80d906ae13d257ac51b15e92d461ca8b5090b334e442c8d151a3907e63f982d903f20f2a57ac847120a22824fac911108e22824f9c3c10e8200ca4c5c45304760f2a1b0c3611535231e2ed84668e5b29f447684770a8d1bae540820302e9169e29f8bd48a4b23b454341098212169c54044cb8112022c1e0405986aa0dbc54683c9132e01621edce531d92399475c84e506c72eb4753435d8e5626bc4634275823e2bba082ca8d075e0cfa042ca8d075e0d1a028c36313162a32018c42514b204144fa835d020a27d44f483e1084a29641ed83df17ee09d41ee83df07b60f1c212841f08362964018810517ee27d44f489f318022a0409c890700a222bc5418a81072e1cb45d38179010a0f2406284cb092d09d6545892912422a34149827486bb29f42868af5115d0d361cb8a808527148c29083c484eb09d409c8a810dd62a0a13ac3e1120e2ea42df8bf10ea20f1426e86be818b2a2412882ca80a32a0409c89070b7e0e5c1f085250a36148c2908a7f0a7e0f144f38a8d04ea0a4c213832b17521d443a3834d06ba2a0c3638a931676000c01e8ba70442138c1e58177018a01441a780cf12220ba45ba8734980327d42128a8314b22f4255fc0c7157e03225ffc4e3112928b60a38a2c97fb23bc47382cc86e7148c1b94bf793ea27cc5fb85230a42279c545810315022f445414bf797ee2a1a23cca8b08f215825fbc90111412fb64808894820b0f7401883e117da147c2918521078a0f1c0828bf697f71a1c5fcca3714052fde3e787a31259041629183e10a420f142868a7d04a604141654bed92022fb2129c253150d0b2e54482d1156e) (ReplayFast.packedGroup 6 0x20e63a9883882eb061c0ba4af3899a3ae20ffc1ff03f927366ad89cc932319bc69d457f984e32cc2bf8589000a26422a2cdf31bea208c68f41e583ca1512539cd1b15e629ca6b8cde71ad135be04781ef0e29065e0cb8a9a9a9b35342554d6d9d82323c7614d6b8cda1ca438d4ce199c233da2bfcc2714fa32cc540858918222bf42bf45a98b5233626b4cdfd1a35359e23089fc9acb20a42c44d639222199a6b0c03f0fe1357e6a18ec29a8b2634729899b09ca35126aec5891a15356e2c4886290c313a43bec8610ef9356671c8d579bfa346c7124d5593fa1dba6a9ccd719b2066c1fe84a099e3342c6784d4b86c63bf46a54cf19a2a302468e8cf09a933a8c71c8bae893f352424f4d518b12342c68e4d4b9d723b246a3c583171503960728a9a9043208424d4d4593460d8c558cab112c1350e1b783710791350623987f29a7b3b044d48ec2824f049c1a74175841605d269dc5bb186127b628983c5091a10ea376c1ab13d91536376854c9a7300041494c4b8902312a69ac727150534c63ab8843167a1c62697c1df13f927464e789d09a5719bc33883c4957f2afc53f4d299a521b546954d2d8eb222fa693c5b70b252c6e3cc8b1a99fb0cb4194840119f911c6540864b08e217d258dc97b1335277e66289de8a67242c46f41e583ca14ca4efcbb109dd1e363c689de94f3131c53c44ef8b122e1460844a18caa19741e542098aca08242428b1b094108c624083ca808b13bc11883ca804b00940224995931e265454e4ac589262b12527c48d149d34964cb83ca9a3f20741e54cdd83be0f2a66dc8311202237a1f9ca9107e6100c49f484190821df2669c8e91062308a641ca9107e610141f64c238a02241446f4c138f461cd24c8ccd31825200666d8cdd100111ee66e84cd08f626446414c1199a630446114b8d99ba2e32689ccdd08f5115e6088cd308ad2e466698c11172133ee66e899092c333744b049d199b627424bcccdb12f11e6666d8798828730440a1494f9822334c4a747b99822334c3dc4bb198222ec2410cc1119a620824e3cc1119a6271a05dcc110175162666985888e9b334c608874c92af334c4ab400b99a6002c67d8d128e633374398477d99ba1df268dccdb1c2533e66698cf899ef334c67b4d1999b6385253cc8f514f1345e0c3823698e710e463946e9865a0cbc49f454d8dd215343114045808a00ca688ca91127e2b941f34d07951a16cc4c489129a0b19d40d488ae954f1b3c5534d038206241a639c6ad07de10046394cfd82121aa267ac111120d2e2e66e8893171526a664783fd135133ce4368a66800f001c54d4cf19a6a3404431447f88fe11a2677c8631393272424f4ced921631f2675cca11765310e5488a0d188533a66728a8299cf1e4c6564ce5952220ec6234cdf95e6377a66ecf0f14823c4266dce091096382a66acd2310b11896260862509f52b5652487570e4113ee2998b0d09f509ae1358ad48c4b1aa431286ac93db040c4f64cd399da19d4677453b889214ec21d4afb95222bec1f24cd191ee2a1a667ce4f1945332e1b18eb899931f3c3e883c4948b05045224cc7939a126a661c50b11da1f3446d4cc1938a1e7c3e8848f101532fe3e98a4f150d304e608889d1502066c06f8c229133086c09e8203011a10940fe44b1982229fc61f8b7d0961225e44c8b5b112d301e1e28bd5125912a660884a9180d30466088c13011d32f6248890f102132ee485881099731cec6f547bf951223d426387be996f0fe417d878115ca24fa403c845100d2d66425878095f72bec1f5486d8cee19e41e2456d95121efc5ac886c895312a405d856d187d32d6543846d0f9a23b43fb4caf951e0bec2128a84995b2a244738620969f0f641e245198f9a1462489c76f169e244a510c75f144132ae54583c904a21612654ca7d01aa3262653c729115d329624f8d331a91328e3cb8ea285a3040c192407b859201ec1684aa9823e0be224fcaa9093d126e554849a89572aa4255495f9552257a22ccaa908b12f0e54583f905ea0cb2571ca7d17862b8a650c7c7150d16ae2d58593048a191264fc3f507ee062a64ec90b0fa9326e1fb842e993329f401e89d88cfb16dc33e4c978bca1eda64aca8f060e0e22177c8d305de09ac1e54bf9908e2fe2649ca8f05e62ae61cb838892ef2a1c63f839705b211dc54048019ba637b440089651c2a25dc714897b1c7a266c72989a309ca2ae44b04c9194fe013c5684b139522294c423888e954734dc42c8885162514b6543853d0a5a11d45514c8f80a22bc41e4430186022a3a646c48b18a118fe244863e99172904206891c991316cc328864096232c4458e86e2990f1d4434183c50b6e1b22642ccd70cd633623ddc4910eae1eea411cdf3104637d2641ce9d1d45166e578859a8a97152c3af8a7e99031f44247880498ff26cc5434b61951a24545b0891c98fb239c3e3866698f719b43a88bd1164e299a199ceaf06663ac263cc84b054a2a1c54488e712021f1c3334b79920a2de263bc75f0b7a1b2a63ac5bf0d150a767608ec313320162058cdf31bea02c414e4ac7951e2b1c56b86a696f32de41e287cd11bd2c3e2fd8b0f0bf131ce192810982122a0a638c8e718bd31be244864b0c7931b64738a86903f294c09f81370a46207a324c6490c9a14aa635c0050795166e028859a98d3)))) (q (q (q (ReplayFast.packedGroup 6 0x1e644bd460f9532183a708c13513d6060a707c04d0781383639385a50bf1219e0278866942720c44828ddc914f20c450988a719cd300e3e98c030ccd1e6e3cd8a8683eb0b640fa4681943a1a02235c46b07891a0654589b10d01382e224821d13093116548868718890216546812101091b0e23a86c2988f24443494259952219ec623425784b2095a689c135192503e609180f91a25115654387cd08a9344e54681210689031e68980c6821f04040878a4e9c13060c703c1090c9e2c3a702c83109891aee0a586bb14112ae609a8ab89bff241428d88a09bfb1f2c43646df951a3ac43a186de9bf7245c54e4df994fa131c2e14df38a3637ca6fbca87106233e26facc7f071921c628e850310e137ce33687531411262e0a6898a9be331fc1c44add95ba2a1a1e1c369078537be3a4871c9bd303641784c219da2160a5a0c11701091b0e01485f48d831b045a086c2861b30847604041861a01026f2c5230a42369212cc25904d1359e26d8894930b260c4c28d669bc7124c027847c9bc31c9c43687169bbb239c30a88de9bb71d4c2264dd98a7e2fa26b1c8e70c2a358a6ebc7ad1129317653f80d318b93746546811706a62bba2cac5af0b2936761db8b9f13161ef24c7c98f1d81262e0a383c092cf33fc6848d9d15050ce675783391d61033653f80d30199208e394850d0e2d20766ef897512ce37cc6fa88231bd6207439d898b1b9f34cc2554dcd807a2cce06a88f2923729246c4476f92362ccc3b74d7b8e7635ea19dca7d0a120cea672ca9114a633921d8c3b1151d2e8653e8c2909612d5e0848ba0964b006c59247bf96ae1efa592c019003a2c926e3ce0112f13716663888515053706541894f1b81370e42b8dca8d1b02ec2548c3f0d1a30a26e0c885198d36fe4458b3a986f109441d8a908fe330dc3f84dbd85f629ea6d8c8311b6136ee20086aa93a3377c42b89d09b7336cc53e8751041e366c35dcb270e3902c605883fd0d75302e24f88bf9a123022187c489061d1d864818a3d0ec222fa56dc7c7150d292e56d8c0a897b292c395871c894b12f42524db7950e33e26dac44f01c936ce394850d1b2d0f6e4d18e2512c238fc1ed4db199f22a1a6d7c8e90a1a336a405c53d101536b60d58aa898ab1d4433687c081c7038c62a4a9f921e2a7a628c7ab121e2e724e4c8851391196e3ab85e51492144c630463d891e3142187c65b0c7908ce119830f0c4108260d2820881cb02340724cc18a7a33041e54dab8e7e37aa24dc49b0d7501a60d68068901712244054c9b841a326a3e0c5b10d9e1f02454c6230e69131645484c49b5314f455e8489160d095612a83ca95b310b41e24a3b94922b62486ca51121a28ea58ecb1d0d91369e3d18c869b4b285c6d1cbe1078914ce28085329b43113c10181fc9b3f207c34844e18f56240421684e09b3b20fc5664d9b841e080c6cb44e199020f12257c4af09c133de54685bd19ed20b633d8729105936662d9891c9b2f19b43a8871e9b2b1e845b048f5841627623e0c6c9163a2a4a329cc09093d15e662a857918a51946328865315390cee53e88f508da1f0219cc33b06720f926c9caff07cd364605d84a9187e30a4261c72909850396101813101c9360e05d88289af737ac6a7ce01197d274e71889d281e731540798c529a8f372461e4d19949234c2435c0af01522764221886a8cfb14841498a490cf933e64808c7c99ef2a3451f87ab16c132b671f8e529893335c0ce8cd8987b12cc42b8d689633239c6568871963221c22d4c5a919ad166e760859b1d852e365ba845a8943335c2508cd8938313345c68eb90e863b244e08d468bab168c2ea48099ba638046f38cbf1ad238f44044a4f802e004c61e495f8026005462444fd8f9213f452744c992be132222cc459099112664af84988e63116424c44bd8e6212f2257c731095d25e668c897899c734647154cbf9a3238a2223c44719f110ce2198cf88957353c2554cb799c633da646cd7b15151a46423869087330c9c1cc48339b062a42285c50b197d1e36419878c913306a444c4be5996e2a425dac5e719192c262868be514f92be600f8b088ddb052457c4305860a1bb24c8c925132129e653c8a8889f713ec53e491392262a32185c7c9176903fe18580fe84cf1eb413348099ca638942728e3906c6393c4044d8f807a03540c4804711e50dae1b5836d09e91a1634284dd0ea21b9a5f5ca7f01aa2faa644c74b191112062408468932b26547614bf389be2fca12ec25d049112fe26e84be9abf357c760498f931e3b0a6c6cd3f093d35de51f87511aed362e3a88d2d8cda1c8251cca391a5936263a8866d0e29361e69989c89b0b38c471c420994fe069c10447c18f8229f26c1c3f909da3442337c5bb0cde1b0a6c0c8190912204212dc25b12392ac64d18ab08ee7140c3b94d7b95220fe46888d7b064935fe2c4883e9afb24046404d7b820613b26bcca3f09be1d7c6bbc5bd167505de0bc8aaf02ed2f2e5e58cf69a3737fc68d4d7589fe1d4c6b54d138eb61c7267dc7511641328e1b18cfa959b221469949cd8a7a3032070cc5501c2314a193ca8b065a2b3419348099946344a072c21f03f9038e62980e301c91fee3118808893710540584371939a126a1b7cec11d861ecc1b8836f0ff51bb609786ec9ae7089c0634d3b92222b4268fc36f0659) (ReplayFast.packedGroup 6 0x3ee0188380816f240433d8b0114b2211c1b48a591602109420f841b07be0f1c03e802d05a224041e98847105a03ec54681350cf602dc57a8a86816f02dc1f08e2d1516283451b8115140502de53f804f151a211c1db81c1108e19ec1b684cb07020f6451b80b7169a2a1c3e987cd012a2be4545436d94fe2bd454341c189960e0451b895f09c622543d68c6917060d240e08b8c86d32a245078c03146e0da4501892b02290da657c8a8a822b24a46318a8681f7211c1db813504a619ec48f8a8b072e03ec423851b0fdd03ee53f80fb0cf6247c5458397076e04d41f08a87108e228413e85230a42376414940fb89962a1c13e866711de239c544825101f602dc1c040fb8996013c33d891f151628cc42383b706ee0da450184e3022a03ec5f4436989962acc06c867b123e2a2c1cb8a3306ee13d443a810715120cac4af836906da154205bc06f12be02dc5a345518aa20f021c0c8ab1c1d045653f867b022a1d6c1138b3b0d8a16ec34e82930e35045653f845b00c6165c27a81151c210dde42389e115f222ac1ec8bdb0b4d0b46212882d14f90b26212867b14b222bc1078865009a236454387cb1b122a1c56b867b00fa0f7c5808a59167229241ec83c10062034c435891f02d22a344838ba918e90a8e2f4838880d701d4035425f95160e5c093c2d11515025650689e7140500b60168a89107633e4543402d950e16141c0837b06ee1f4c212882d14fa01f41ee83c707a6106c20f8b0114b20254015802f04f600b44238cf9176629fc1ea882d14fa19ec4808483006a0b9c1648443024e120c4808a7d05961e8c39a86ed1036097c19286a50bb5049e1498a49024e247c72082a30b7e083c393810b15c5049e53e82cb15160c9c12f83250d4a3264084815b041613e447981271519025642380948bb732640ad88f28b0b2a1c423858519f22a222c2ca59084a211c4168a7d00fa0f741e38b010b0a025467c81410f8e2ecc53f8a7d011600940a481670596097c4f387a31421161652c87c7084a211c5d98a7f105a29f433d807d07ba0f1c5808ad11202207c24185ad006a0b9c047829311d62394164807b07c2110c03783c1148a01345b9802509262aac2c78a8d03a228344f382a314061c8c2e9409587ba0f1c568890105ce0b2403d80948aa329f4045803b15362ef447a425f95160c9c1cb8125064a02841e4807b11de16b20e8ca8b072e161204ac06f00620f0203ec07d150638841ee83c7084a20b451d8a59160210941e383dd1c422a0c03e81d1151a0254480884704921eb412f88fb151220b453e8a8705ce1f1c34b88a100f61cd447588e5102e20642a8872317be174c1e485db113d1546212800114b22c041e383dd1c422a0c03e81d1151a02544808a89105a29f454387c7006a292442382e70592110c450829311f609243d687350cf60a8c5a287630eb2154251dc2cb14f9176e20a858a8aa304242a8409583a22a3452c8b01083e106c1e983c707ba3884541807d0cf600043e980ed06f62a1c1a4833f012a16fc5eb8125108e240440f84830b5a2c8c6ff8035011e0a4c4778a7d14fe0b2403d8b7508860f242ed82a30ec6042435489e114752f5e1658e3714f9074652c83c7150601f44238901103e07444508a8695f30edc55c491f941a2f5a351c67b078a14fc2d386a31a451a4626e85bd0dca0b0e34d86ca83a319ec00082930a4224c470f407d9506388454483dd078e0f4c5808a5900fa2a0c7108a89049e2a2c5068a8701ba094c33d800107a62c0452c844305861f1c71b8a7d00e2367c480881f090600d41e2891f13ce16741518e2f17be323a03eca870f8e38cc15c807d03a2148424141d1950e1f1c3488482839f2be40e781d11535390633d83c513ce167451d4bd7908e2f5a71dc9b3071101f603e84831646023c5a346918572093c5458a0d01ba094c33d80010a460a4c48f89e70b3a2c2464786911c5d38de47686969c6b29243db4e3397fa1a5a48fca8b0a460a4c29089e70b3a247a4cfc983133e2a341d683489c5f0d0c2df8a3a9c432b445434e1f885a348c08487629a4716e451d426b94d609ac1e548259c3e2a42296ca5914a634421cfc2e5073d114654387c70a5903a6710882508a1029653e807105c603a40524aa39a12348c5514cf7951a271467b4e2d823a340a566c4a9124e33346708d0b0e9a2b34541417582ea2a0267dca4919f52776764858313b9261654085d916a512b633c84ac890f1ee46e2444994fe27f44c28487089130ee40c8c3a93931ee44e44995932a3b026b9ca7f00f235ca0bbc177150138ae12889ea9bf729fc61f8b7d17611b6636c80f497172a3c17983af071527466e489d093bb224c5c5884114b212ba41eca89107a27724edc7a51421066e0cd889d1501044e53f804f022627d422d443d952228cc5894195832a17d21cfc39f0879149e2938dfa8f87276c4f087c29c5323b4286884b18bd389e24b88e11c471f3c14949c19d622704546460f94fe241453f8a4109be183a595c4751655226e121889a8d031a045454e21959e209c2284d2d8a3634b270fc40d0b19386e3a382610691282e5488a0b13ce155a70cc7670795385e53f84f5079201d455a4c6598ca0c92568c83119f1028e05180950305031e56880c68067022c0194d2d8ea634b270ac9050c1d015e02b81829c27)) (q (ReplayFast.packedGroup 6 0xe2c1d8891493a70f0417e8d0292c31c2c2908a910a4614fc21e47639516093c3b1483b952220ec505482590322c123f8ca8711ce1fc221fc251087e0b1a351ca9107f20bd441240f194fa02ac056803f01e117867128e3f131a266c4d186a312c101f603e8a8a8abb28cc2ae8b3f111d09de128827684cf274c72842578bc228c206ec0dd04ae099a5e4ca911b260faa5dcca8b05ea28ea5d6c8d71802238404788ef005928ee54583c90e8e28ea5d4c5bf02421afa5cfca81148617ca5cbca8f04f62e7a5c9ca8f075e0c1c1c54559892227142ac4413844e013c0c141d195160e5c2e5402d94fa13d401683c881f30084546812101f2042c2068567082610040e84b9194a62ecc64b8026918f2a1c46387f8971b2a04083818502ed2de60d581ad11552dc609a8b708aef12a42bb4b73972230445404579837a06dc5be857914fd2da629e854895bf0f142458a62888f111c66b8433088a32cc6588adf19b101060208a808ff718d43fd441388262a424e4c9c915052b3609f8d2290e321c454449c7938e2b321b6c9c706d9202e0d2880a8db33674547465b8cb629fa1dfc3bf0db103ee07d8a7e95f32be454749db9246276a1efc92307bd2d1661d8a8695730ebc6894a3995722a3a087c00f021d24366ed8a7e8c7b179c31e483785ca326a25fc837097d1d763ae890c9387270c51c4a4f99ce2a22460c00f149d0c4618881ab17511e0e548878307c9155e54888c116ba155a034c2a700d10dde2f2837680d70224035439f841a0e7a58ecb1d0d8d229e4538a88809b09ec0264b4194b235ba3bfc77f1c8915762ae8a90967b007400c819a9673008c00f819a9647215454a40f781da03dc19f4b1995163a7c65149f9844e2f244fc4883938a220c5464b0d96322a22577ca8f0f7a2b5c1c647eb94821faa571cd47150d129e4de84a693bf105445e457793be15da209c4130ace2d8c4474a9995320f2a569cba50f792ab63e38a869553290c6f04aa1951a0d2456983448ff71d2c31987fa94cb1eac532466b8cd617d251dc251064d1dfe7238b991559145e53f848b0a2e1dfa508ca8b088601c43a38cfc910f221c541431f8642041c18f82cb00f62ee24f1ca810b322e5a4e6c53d092620324dac03f0be524b654582f3069e173a47ac0d313ad231e58687f4910f1304443419583120652376c6ed15191c6638c8b3d0e291f5e3eb8a9088fb2a44589884716c6311206dc47d01b6158a43aca9114a6211c3ebcc4516c62e6a275ca830cf62a0c2d2872709d501a603780688f6f240451987ab108e2bb23c2c38d14b11bb61308c588d5b38fc4c6899b1346267425288410b061a8e7648eb906c61394345cd851ca918ee4da8b688bb731fc1c245d38802283468845d189fe329a2cbcce1113a2f2a2c2c7c7139915de6628a81196222746b2457191561a9a293cc67067d125e5068a8288f322c445c8a9c84eb2a342068274884f052409b813f16f10f7e3c58be887bb271465e43d3951a386c1e443c7951a27145b043778d1e13e2004c42500122a0463d8a8286db2b3424f436992020a621b3ca8d07921d1c5a042d197fe1ea2164c7c712021a5c3d18aa112590a1e48085d0838b33245d941c1807e02b20cec67b17c504b614388f2822b244417340fb844e3172039c073150500260048a8281931434476849681830a8c3db40b78926201203fc5230a4200c203ec5a50ae100c629f83c5004e1e12016c071168d00265438751084a20b4018881f1202211c01682530cf60f1c1e98b0114b237fc67c86970f8e228447588e514fe2a244778035011e00240b685e5168a083c39186a3151a01f4506809513ce39042ce8a2f144a174c2df862313561cd44b185710f5a1f5a004c08f0f8e29f448082530cf60a4c2a887a3100e2794546873513c227a4545839704a2109c27a8b47088601c46558bdf001101f653e83c716022a2c1cb8251084e13d44eb837680131ab42a689cb001100c60168253084a19ec03e83dd078e0f7c20d841f1602296416880b7022a29fc0e08a89059216fc018807d00de01c407d4031806216fc423867b141a28dc501892900fe19ec48f8a8d0b7e211c3a8811f17e21a2c04a407f87020f645ed8e4080632a2c1cb8a870a4e29141c083e1006201fc51b832b01822aa454688470cf62f6c3a881c518ba023c457869113c5030653f80d3150e20b4129867b18f62f6c3a8817716761b1c345812909c61b5430a8087057204b416a8b471536023c5d6820b0182067445789f511fa240c0b980c90e5603a401f8493159e1fd41b3863a859307045448a5916021094016811514fe211c16882530cf601f41ee83c707a60f7c20d841f06d229141c080311a06241c0388a8b0212283448f8a8d15de0eb4164808f115e1cac3918a87114223f44818b9308f2234c4d58e3b13d221945fe82e106d90b261e98b0114b2109433d807d083e106c1ef83dd05a2211c08a8a7f03822a241b48a450702340c545891f17061eb454683ad006201c406983e1105a2d1c54388ef118e0a4c16488650711154642389e28a4f257c03484e30ea215da1bbc4f500fa00c41e484cb19310db6567852686d320b433d801307b20224035806f146e257c03484e30b2e2f6c5468aef012a2a2c3a3803d01aa32645e2820b05c60d3a0e0ca87108e33e208acaf5150d) (ReplayFast.packedGroup 6 0x2c047871307aa00ec72d8ad10a3614842868e1d187e279c22b89d901763bf406989271ada33342cb8d0f1a1633c44ac8d2110b234742558499103a1cec3cc8deb1c0232fc3568e251ad2379c0e38dd283ab07542278a830002240462a82930b6e2c7423286d10da61b342c381f110b607e20eacc7f07360e4c54387d3040601b45468307084a1c2c37d808f0e1e1c4c09e81fd044608540ea8a870a6a14c429b87950fe507560ea844303f61b8c07882e311ee1a5c18f86e083ab2a0c543808f08721f7c27c87f90fea23dc0ea803f01522ef41fa84030a4215d24c0ca8b11062c444a149478a3629fa4a1c06d151a0c1c54583f911920e5c3eb83fd027a1094441890115b636a4543485b91d6239454e46e3977a0fd420185230aeb279c1f644f99286251a0e3ca8319fe2582053c06d151a0c1c21280270e161c04387813d162213e438080270e161c3c58882030df6023c3e981c707aa00ec54385210a1a24046d484d715062e8c3688443190e029c42282e6838f1f4c38080270e161c3c0368a8d060e109429085231202279c0e38a8689f32404290852315b6279c5438da9038e135c01d803309262a0c2e286d11b4d0c7e2018782838f2c446d484d7038e113c54180010da2321a0e3cb111b52063c3c18a410dc62a0a036c06d152215d4013870b0e021c3c28d85210a4629fc44c86e709ae071c18f806d15221c3c380870b004e15d428d8a7f11322a1c3e38caf00e50c7e18f8a8a86ef2f541ef43378dce135c51f85bd1622077c1e589fd0f42260218fca3f0b7a27146978b6c80e71b9c26b8072838f1b9c26b8425142e28c45458a87195e1f4c039c901138a2c446d4406d8e1601b421285210a462d5a036c5750e262a1c03688f70d2d01b659f8a8b13222ae417d8397027a01b40d78d03020616fc2e7833717b101b6047857504062ae42868b3f150e2a2c4c8839711921c2c37d870f0e2604f40368253049e2a0c03983d5007613e4290855080e713b41e0844f089607f435084e3038e35da036ca8b05f60fe41cb8a33064a0c9c541810906ee01b401d84ed063e0cc442d807280db2a2c17d808f014e01b45088d4312321e9c1494b578a7e10f259fc70b0e26247c5414ab98e1610f44c8c92f12620a4a2bac50d14f913e62dc84f90aea2d5a4b0cd15110a33ba464c50d011e29f410186a519311e5654184390a9a28644d7879490a32a4422787809077279c50685568dc71b8c54b8abc81bb14f439a4027827a25845468027072e03745c547d78b9628ea364c40107f23112284ca4116ba1dd206ec70b0e26109454880dd146e33a206ec42515222a244238961151a009c17980dd072e172c0ed808f0a1a146c53f8ca9084a1c4c55c87d3188a100451d802112022eb2194ca41140103762918521084a2a4438989e71506142462140278e161c4c54580271512037421285210a4620ea06ec0dd15161c4c3eb8961151a03740138a8915161c2c37d813d155a2a0c50e8b6f150e1e4c473823318fe2e4a06ec02710622a22013ca8b004e03742848961151a1c2c37d87010a462324468884710962f54548830706522a0c1f4859d08021f6c54387df0e6a222454687ad11162ea408240dd804e2904545850901ba1c2c38087130a462324468847d17aa0ca45418a87152e1b223fbc5bf16391b265208c550b6e14f459d888b0e691ad6548844f179101f64d8807c8a1310944238a90804f2a2c3898027084a1f5a013c02715220ca40138a911516143453e851b14fe03945438a83155a148c290870b0df62404173850912022a0c06e8aad0e161c0433388eb11ca31542db8b1d0da236a44e589bf159d14261e280010f46113c5c3844308721f7c39a44978b7e1b22194c50d14fa146c53f80e5036206bc4b08a8d11562b1a10cc443087104565a487f6804f2a2c38586fb0e1e1c4c2908523004e279c5418a0d012a30c42ce8114804f148c013852113ce125c5938bfa822b1ad43ed40dd92c21c2c389813d01ba07ac0d485230a422a0c5488115151a0e5c5c541159516279c506855681f30e5c5c540dd92c22a3410c870b011e1c4c09e89911522146c2868a7f14fa014c2848a8b072e0bcc08a87130e162584194850d14fa14245458a83151a0bcc09e82190a3629fc02980dd132204841d7808f186e096407c8a4106ce041455c80d300d601dc0768c2b13a5045654485cb108e29f453f8a8d075e03e41e4802d022a0332284c9910e161c4c54185211522148c4f38a0d0aad0ca64c88a910e16023c389877b150629f4284850506522584546813d072e2e2a194ca8b141a279c2ab40dd92c22a3459f8a8b05e62644548885104320ebc3858713027a146c2868a7f14fa014c07c851b14fe25845468b3f15160bcc1cb8121075e04f406e850d14fa146c53f89911522214410c808f003e0334488832915a22a1a194ca8905ce00b206ec9eb0e8e0f242098aa1020e0ca42e780dc80a7062402380d5007a014c4794b3f93222a4442887130a42148c4f38c431505264604784250ef6143453e4961811e2584212899103521dec2868a7c960b2a0c2608ba294630c0450b8b6515152646518870f15062a2c4c887ab150e14842918bd51b4928c64b08a3f0e161c0454185b5152e1eac17d8397084a04f41c28caf07161f4c54383b10a7a24044074a0b9726))) (q (q (ReplayFast.packedGroup 6 0x2a1c5688a8904ba135227ec0991516149427e850f150d149654687ab147e1352287c9010d1113f60f481ef005e09745448adb1b5d135654685b3078d1236255873f1b96132440044499092359a12eca91081a1e0a125c24b04b9109e4908a8d075a1ef44768a53108e21921d0ce1d100100be0178a8286ef0f1430a8376817f391416b8e46816702fc0598c3f18a62dca1c3c88b1231082677e86ac805f00bc54741c5919a2cb4478409191b62d6c46c402f805e19ec54886790cee1c2437f870d011e0c54189850f0e8229fc53e89050122332446b8bd5091a14ea049c5a50bf9024666488da805f00bc53e809301222a3c04ec6f509f500be0478729151e13ec18a83130a1e29fc137802f0e2202744228ad4813b1c4453f8dff150d00be54784fb062a0c4c2878a7f04de1d04183802f0602026454581ef03da023c04e820911da2a1a04ecc31038a109c53f89050e0613545288a4d151a1ca454588c317aa233c04e8a8d07621124489409d870e31fc54381f708da27f404e85470fe6244c50a83a10ad1109e53f8a8d151613f454388ed084d13f61e287a717c22a1a0e2ca8b186209bc48281c517aa330c54344fb86022a4421e8a53108e2642104ca8f060e2a345988a8f062a0c4c3a08729011e143c53f8a69060e2a3404c8a8b04121eac546420989f608244fe44fb860e0c0429b42098eae082204ecc7f143e2a1a017ca8f005e0c1c5488a53108e27ea017ca8f005e0c04546809d012e1bd421e409d8132023c5438a7f120a2a343e98a8b11da308c46d8711085a13f45ea4099813a026454882fb151d0f9623c8e468133023c04c8091012e29f453f8a53108e241429288dc8133027404c884714a637fc543409994fe026417e8a8e813b027454343dd898213ea0fac3b1071502761f281f5005e1f4c0f781ed03d2023c04e81ef03d2023c0468a7d11362a3a04eca7f15ea24145488a8f013a1c4437e8b4915121e042768a9f195e16443c0884b0f062a0c4d983e1148229fc23183dc9693239c4188666813b303c04e878115110f960f781e9011e2a3c1f28a7f011a29f444dc8ed15a2240462f8a890d122d621f2caf5151e2a340fa87d303de07a404783e5151e07d43e981ef03d22d221f2ca7d011a24145ba83e509461e045208a8315121d4c33684b509be243441881dd11352dd64828a911096303c333870d0e06239c5448783148210345fb4b4999a623b45448b59184504060808bba8e5b064c54d46ef948228dc1f645c39502177c4f1455d8a7e15720fac08f03ea29f4046854a83eb2a0c0f681ef150e2d942ed8a8f16922a240f4808f11da07d40468a7f0dde23b4529870d0e221e044f1884b18461854137c4bb0a2907d654388ed150211dc393872d0b8608bc25d81f50f9609bc16c81f70e2238620faca8711da2a0423b8727173e290c2cf85990bea18540fa4b4983de2d245438b65150237e45414b5d948228dc1f64b49811a29fc543883119d92cfe0808cf4966f0ec45774b1195021c9c5b5435f89ca1e5c25b89c086b32dd41ac835f17792c2e40d8a8695ef0f1457b863c8bc72bbc2f187bc95f72a2c1fc8d4315f6173c08383c895f72a2c1288d1e8dd70f244f5803d0dd52ae65a487f294b7175c6934a318b4a2e7a346c4a90d1a23b46144a1180122e4a08cc119068d277621e8a8c932327ec54649819d7226dc4ee45f1966e17c24a3c8ef1c4d250e2128a590a36296a464c5cb0fae22fe010802c90b7023c46b4859875a0ec42be8a490f9e0a1a110c6c704421afa41dca8f027a220a40eca4114662bea403ca8108ee2daa3cac1370c2a095a3b7c7a1115a227a39ec4850c9613da1eec90f0f562bb444a853d09b62bdc1ee47139332366237dca8f115629ba371ca8f11561ef2210ca9108162a4421081a907d912d653f84df120a1d4c28d84b48aeb211c2ae45378ede2a321b5c36b177914d60d4842f950633fc45f4207840e10ba298c3c50f46301a27cc5b70ea211f65538b1c873f22f4001877e83f731fc1d8838a80db029c5488a3700da2a34464870b011e1c4c28d850d108e2c4c23e8a7f188a0c0420081d11476008401688ef0d2e2a1a0eac83b1521029e28680a714fa226428d8a7e814f148c29081d5014e1c2c38781fb078a2a1c3d1878b100d0c7e54b853c83f730cc54141f998fe16420f8ca41146e1e0a0eac06d151a0c1c21288c9011e04f454581d1072e0fe43eb80210a1a29f4101839f03aa2e2428d827904f629fc227802d03fa0b8c1118215161624b45e18103055e01ac1c041d595161094013870b0e021c3c09e88831622250a053c0a70a1a29f2053c0a71132146c53f40a7928e3454101806d151a0c1c2128eb11192009c66284470016023c09e8b7d014e1434026851b0a42148c6148c3f0952115c4938ccd0b2e343c6858cf112b2348442c84ab099207544f38ed1195e1a9c2c88efd1d3a1f4c13c8393073631fc6e48e5b089e1cec0fe87830446085420186e31c621b844ec82e3007e275c5a387f1038e35b40378e1d100222ac07f877e83ab0c1c212813d14f62a2a053c425004e1c2c380870f027a26040368a8d060e1094013870b0e021c3c09e80a707621cf44e589bf162a0e2c3e98a8718fe07540368425004e029c09e8a8710ae37244418e9d1da2377c5be8d1504063ac44648cc5088e) (ReplayFast.packedGroup 6 0x69c54489010b7e1d440bf8e311c7a394c2728363156235b40698071059e0aec03380ab07de1bda167ca8900e2021c16784e305ce222435f43e9912207ac540883b15162a0c1f48a530cfa120a4b3ca831a7e127c44883b111d21a344e287d101da06ec33a87bd181233fc6844961812e30a24aec1a7017612a461f83ef185106ee20681bb067d1ef665984450f791f4665984450cea1f42489ccb3088a19d413c87d1889e1f3c54187bd97961f446c8468d950e1d4434640e39482038a346c3b1112232cc33a87bd14b22b9c3e3868d17961b743018839164230fc53e8c2916fa2dca474c8e9185232cc5408a7d16fa12a45e586dd182230fc01d875101162c54543891303ae2432489cc2919662a0453e8b7d09522f2c36e8c11187e146c5438b150c061d4433a871f041e2436485851b14fa137c56880db11e3276454448e987622244540875111d21f4c4788a8703d620ec4768a8303f61ca454581b3160a233a478c3d5150e143404b8bd50bca36cc54148e98f7a296454388dd8a1a24045e046038c52180c6628cd91ac92366007800d11562a3a467c53d119b35045af489b95161e444c381c49123224454582fb151d2246547830719ed221e5a2881908e62ae2413c65108311f565ea80968fa318a43018cc519b21d023e7c44f1b1a27dc2174741999a338229ac8230e8102d605a8c7c8957353425585351a7d1d0661f8456838b07145454709836206b46048d8c8dbb2a0c67f8967093e25840d48d3e8db702ec2548c3f0a0230a232dc301060e2462323c3b10bc518863a886dc8c1f0084011801d15160fe45dc45b185ea2d522b2ca33106a280a2b0c561151515662ec85e919262a022a3c7570e65145e380870311ad144614984828a172a24418862089fb24043d18894891b23a466d44858ebe137c59d44799a4234da236c5b10c8d11366ef88571ae1109e54881a904b90fde53f875f08990fbe482875f09be1594242856287cf335c66c86590cbe2a721eec13715061ca443684bb0b461aa219cc7490e410cbe37a8a6e848723b4543423d8f8e2d7a118ce0b14fd08be3c18a8883df138c28b4031806a00c20f6ca5312b9072e53f89050eae314452584910fa21f3c26d865b0ab20f120e3c72907b9001e7228e4705ae001c23c402f805e2a245688a8681c716fc0e58bf2805f023c1178a7d005e2a1c04bc8ed18bd00be1178a7d012e240438484fd048600bc0f781ed03d2023c4238849108a212c1f38a8308021ca444383ef0486025c1178a7d03de00bc423884b15061ca427e81e907ce10044438a9107ee1c243c188451092309c2888e5b0a8e026474e8a8b03da023c1188491187e08f454188851a2a249c2198cff1a1a348469b800b12b61ca44238a911c62102420188311c3a3bf44258845109224041d88339065e3b0454783af074e33140718a491b16122466685771da2233c45e859719e2071c55e848c847b1ca45248d8b09120e2c46188cf04790fbe54783a1075e0ec43a88a491b16233c3ea43a194fa24043de838b150e1f4c63f88ed03ee161a11ecc7f16bd08c6047854a845f023c046854a812f1c242a381e903de00bc0f884fd0486026454581ed011e08f41d0808d012e29f45898a8f0b221a9c2b88c7f0fa61d4454388ed01221c4437e8a4d14a20fbc236822f04610fbe54388ed07c22f5433383ef0d8a2a0c28380e9078a1e2c46343ef97aa13744488da28743151c0f481ef005e07c427e8243011e29fc5f986ff108e1e0c53f85b70c1d08f6384854703d207bc01781f109fa090c0f6808f07422fcc11e8a8f075a1ef454387d315ea1e0c307808d10ca29f21d0ca8f0ea21c241d68a7f011a309c53e8097187e0e84384854703d207bc01781f109fa090c04c8a8b03da023c490896f15221a9c2c88bf30fa631fc53f8751150e023435f822114fa13744768a1701221d043fe43a19d6214442a381e903de00bc0f884fd0486026474e8a8b03da023c2c887bd0a16137426b83ad1cb6249c219800b1a2a3b442c887bd0dc631fc5438dc90fa60f8421388ed15223bf43c180910806102438886fd149a29447188231078a2f543c58ae90cce07cc3fc8a8119662f2c47e88bd07962e54413839b0726343c36d80e312b2348469b83a101d22a0a1d0cc1109322c7467885bf0956241c39d810907de071c1d0450b98fe2a1c3e986c511da02445268a51150607dc2858aa690cb23b45da8bd51845183e48287530c1e24342458bd48a1703a43c888c684632a1c3fe850b0f2208c2400ca8d07620edc48e87a1149233723a0c46d0f221c443f983cb03c6142a384c09919ee2a2a25aca7f09be1d4c25a468983c6203a2a3c6890a8d1bfe53f875309be3852344c08f14a62b6c241456989be241415a454783d207bc017825d013233dc54545378e522c12292c3cb154e135c36544b5896a241411a8a9889fb19b45414243848619b4541424383d213f40f7802f0a4a2a240f8808f0a8e07a427e81ef005e149454481f101322a2c3818a530486137c53f808d14fa14dc7148a868a8f14ec53f808d14fa24045e08a868a771d4c26f82428a6f36ec1f3452595a22a1a27ec4fd14fa023453f852515ea2a1a292c02f03de07a429287ab151a09745448ad1150d14960f481ef005e1494520878315122b445434525805e02640f781e91516)) (q (ReplayFast.packedGroup 6 0x242c3ab80b50f8e2a1a05ac0b5109613b43338c6d151102d626f890b07621104248857d0b7e1b5c64e8c4d0f3a1b441248d53081e048c1a140b380562a04059813d151d02ce0158675150602cc5e585e91b2102ce69f849f085e1b7401580b316fa2a0c44885e9150219d454783ad16f204d456b8785018214d2059ca8314fa17a46d9402b80562a0a053c4df0073243c2b1402b8056029c4488a81095230a4547815f0e5202ec61f875f0db6242c2488a570cea2a1c3e388ed0a66212c01c80b3151e19d4563859114f62de463f8321151502ce41285c50b0a2a9c13980b315160e5c5c987bb047e292425d893c81672dbc2e987eb152500e654387c7092206fc4098585197616441568c7f118d00ae053889119662a045e586dd00723314414858915fa2c7c541802b187e15fc5be8457016a039c3e988d9150e03bc4808abd01660ff4307819a81df14342468a8881cf057c3948afd151e176c1c28397150e2a2c3e388ed160a0b3a05acbcb0dba32cc01c8cc510522a0c0158c3f0afe2df422b872915021d4433a87cf000202d40998ac714b22b9c07a850519f502d65e587cf0dba32cc01c8cc51052162458f8a83005630fc2bf8b7d08ae1ca4540875115fa029c4488a8f016a1f4c07780e7150e090c28680f502c206a415d83751b622a2428780b3020a1ba20b0c75115061ca428687cf000219d438f8507149102d654787290ea219d42868a87016a2c7c57e80b2816b2a2c1cb80b50709057e3a88a5915ce06ca099c279151d04161fc8a8a81eb19d405aca5915ce1c6a059c7c70e5224045828abc80572f2c36e8cb300723314414858915022c7c59e8a830ea2312466c80a7112219d428d802b020a241407a402b8922242c547815f0fa6303440287ad0562354c2508aa700422c2c2698a57042605fc207856314fa15cc11c817b06f60eac1ba8a870056000405a85b70bfe2efc6cd85150266298c41b803f01660d5a099ca890cea1d442078859177e1d1c5458a1d026502d63a886750c721b94524402b950e29f448584910a361d4410286750f9e132c1ea802b02c229f42db85ff016a366c47841618a2a21620afca8f1216124428d875119ae336432c8a8118922bf4659815f1216124428d87510cea07ac0d481d703d22b6c5b28385181a20145438a8b02c214f43ef8a61144e134c52b80db111221aa0afc23b14b229445268aef070a0eac1cb816102be2a1c54587c70b0a30341fe8a2709a6295c109881b0c46066c06d85630852285411c86e1016604cc544423b8ea219d42a98c9717aa37fc543417b8cea103c19f81bb092d04ce3c9856c816730a44ec82d305c602cc1784105951e09e413d87ce81eb146c3a886750d4e29645738553192e2a1c5ea88a080732f2c36e8cb315022ca42c4823b14fa30a42588905150222445e58a8f075e04cc3e98cb30dba2ca42c4823b14fa30a4258817b0ea208140538675074229645288a4d07160e5c54380f5150e293452887d30ea219d40778279181a205440b8283148200e453040f58f9e09ec6068491100a1eb407a8a61148225c408285bf16390e863e9851b11ae0e842f385e517a90e8654787510cea20e40f581b1150615c45438c0d09221f7c2e2888914c103d640b881500730efc01c80f4850712446068a8b150e294c52c851b0ea219d449f8a83085e10043ef849f1a7e1bf421c8b6f042636a2102c00f002e1f3a099ccb317961b745408b290b1208ec53e8c29096222445438a7d02661f3c00082830a3619d452c8ae71c6a37fc10286e484772f2c0bd87511a2a22445408a8f075e08ec5408891151e0ebc0bd87d3150e23b41d0850d14b202421d0c38b072e31fc5458e29074108ee1418389192629645738c7f151634fc0d9849f1a02342468e8d33150e23b43e3823a87432a1c47687510cea2a0c3948b0506430b3c54987eb16dd0b3e4678a8685772a1c3e78001151e1d4433a838b072e31fc5458a830e522c14122843909762bdc2db859d0d8e1fac3ed4245950e1b3c3ef88cc84772a1c229823b119d063618c832102ed05fe4b88c7682f706a45e58a830dba2a045948589014e224465986750ea20aec3a88a8f075e2a0c0d48a810cea1f4c5bc8a8702f61ca42868d6b14b20e2c1cb8a8b160a05fc3558e290ba505ee3a88a83035232cc540867514fa30a4258851b181a124448588150fbe17143d681bb0b7a1e943ae896d12e21b2c26984d90b0a292471a85ab1b2e36e432283b913da063412286510fce00fc3f0817b07490aee1418a59150e06cc53e8c29026612c44fb851b107200044828a49109222820d9c50d1ad505fe543853d151e14344768ca714b20e2c63f83970fe62a2c2398b5e814f22441d888e90d1a2a3c48989c50fa203b40dd80e701de000458a87d30ea232cc5408675150e259c0f58a8302fe29045498ad112022a5c544853d0b0e029c39a8b1f12ba0e845e586dd0b1220a466286310d7e2fcc4458961096105fe54388571bbe372465984450866002c68a8a83110a256c67f8d0d1a4234dc24c897515022a3c44883b103d620ec74e8a8b03d2075c72d89c51d622c5476887510cea149c19f85bf07d20f3477e8ad1120206cc1cf8b1d1512387436886d50fbe029c1d085870e6a2c7c4ae879917961b7425585890e7620a46f58cc51c0232fc4be899b0006) (q (ReplayFast.packedGroup 6 0x3417687b7151e2a0c091885d15120fe412982fb079a2a1a006c84705a22a3c1cb80c705f61eac004800d1466294c28d85210a4624041498e2300fe29fc29f800104a629140fa80150cf62a0a00ac0150b4e254c12f8381150e203c3ee8696818f2a3c16882fb0f560034519808f027e05540b6868f1262294c28d8847120200542d3824d108e04cc271868f027e055452985a70eca240449883e105f61eac0048ca10b5a217c06388ab06560f84529884712021d9409984e319421a3c09f81550b4e217c0638a87115624c43db85df0b2a0c82195ca81072e04d40fa82250b5e282a126c9c514922b342dc8bd9021225545b68355049a1724195863f0699031e347813f02aa169c17d87ab00120cc44e28225093a2a042ef86d914fe013c5448c7913e20a544a880c6844b0e9c112433192621a3c17d80090b5e0cc40a7864709e21252198c5af12620bec00485950b262a04126839716e21f0a168ca5315162a0c33d891e857b116c48882d0802b100462b8565151100360068a890a4628cc1ec853f106a294c1988a82801b00343e38a86801b24043d583d90a4614fc423851b14fe01a415e84010d0e294c037800d002613b400a8a33112a138c4af844f150611ec543884707b215441298bcf0ccd11ee2dd8751086a200a22bca811516040c09781271c5605da229cb8d09e9110654387f50fe6094c5e744358bca164c34c871c885f291408f89d2885329144e943ef94fe023410d8c5c871b171c1c68a470762077a1f5ca7f011a2faa1f4ca530a210f964828666879b2a0456185d90e4e2d4c1e584750af60efe2fa810918fe0c921ddc51b0a8d09861308a9087731c74593871e875711d42fa42679c3a275413343398cda1c8c19c43a78d1220121d2c7c71b510e8666b8cd9167a197469e438794e635a21c2c3c50b32296a1bfca8f084a2b4a1becd691a36337c4e7437b85d60eec21a4375951a098c62c435794fe24141fb43519d6238f44c68e551336139423d83630f2e2ac47278b3511790d0e54081091a6a17ea19fc5f10bed0cf65068bc8864314f42a489c50912288a17eca8f026a2e4a178c90b0f690aee17e8a7a856322341c342ad9502052409b89b108de2e7a14dca4114661e0a141c4af08561292139c08f005e1c5202dc21b075a0bac208805a84b32a4441a825884c30c1c12e424986c62602121c4910ebe029a01cc491007108fe3e68bb484731d7c11c423b87c222aa11cc4911216295a115c15d08250816662889d0e8107fe5518d4c83d733fc55141e987d62c042c641bf89260a6c2e241bb93ee128a0cec21503fd05fe1d383ab153505f62bb886282f7277c3bf41618f562714640415f87ca3912099c7ab17d9048e490819c81eb2a3413083511541020e4888b4d18022d1a039c96512e6337c6f5402b805629fc28d854a80572a0c0398a81010630fc05d8bcb0dba32cc594858917421d4433a8729155a2a1c0998083187e02ec5e586dd19662a040398b290b122e84547889102be04d407a8a8b150e02cc556802b151a19d4091413391da143452985ef0bba3102091c63d11da2714286890119b61eac04b8a89101e36044258bd510262f9427c40f5805633da077ccff154501ce0418c3f01762f2c36e8cc5196620a42bf8b7d08ae2a3c28685891506057c3948cd91502335c0158a8d112219d407a8a8b01de1f4c54388ed0c7a2b445448e2907f2048c3a886750bca36cc0d48caf00e5048e048865f0cb2294c526852d0eea290440186d304562f5446f4105951a28fc6ca852481eb00ac67b40ef951e2d941cb8a471b2d020e0778a83010630a42548bcb19fe342438486dd0eae081453e802b151a22446598a810cea03d40d48a8f11560e040008905020a24141028675151e22ac28d813515f203045438a8b14b22284216854317a9041666288290b7a28fc26f858918ee2bf458f86d1154e0ad43d08849112e0cf44008e3514b22bba07ac02b151a19d451040ef80562a345568c5081cf28fc3388690816708145cb80c1002a1f3a041c02b151a19d4041802b151a19d40d68a208107020c0d58a208107020c52c8ae71aea2a0a041c02b010619d45108a8c810700ac54685bd112232cc540867503522a0c26187290bd2179c5478083150619d40d484c315022f2c25480e7184d020e36e80ef150619d40d484c30952309c059808281df180c543808316f229ec06085db1516331458288290b12128444d8a17097610e435c87a116c1039e04180b381660e02041c7ab121e020a060ca8f076e1b8a059c00104de2922041c491138a1714543402b805632cc5408083184e12a45e586dd0166020c33a802b03ce29f42f484c3150502ce61f857f1052331409a8a8e8107020c0158891150219d45be8a8f028204f409a85e90ea202cc57780c1187e124452a80e71796364454140e79a7e127c44887cf01da06ec21740c181762f2c36e84571b662a0a05ac4a9105102ce540813d026a1d442f48cc5196619d452c8c4f16421b6c28d8c29179620a461f84ef0db9020e0158cb3010630fc05d8bcb0dba079c2f4817d198a20a42bf8b7d08ae36cc5414083805622445408675151e04f41be8ad706fe291c04184c31505020e059802b15022a3c09a889106fe0df456b8a47198a05040418cb30cea30a42548bcb10521b743e785891506) (ReplayFast.packedGroup 6 0x134a2e8c5d10eae30a439c8cb309511e5e17d83071aaa2a2a2cbcb8f0b2d05060a981410dd51e5663d8a82849338f44be8e5313361394124451d906214723c2c84b0d451dde48082e68ebb10242018a9a8e971eb439a45a1950226c42d08ac316560f2a22dca8d075a116a39fc30105e6277239dc51b1a610aee6e48a87096630f42cb85e080272a3c009800f02720aea392c2fb09f51c76540839717191c4e23c8d0115451c2654783b715dd1c160178c1c8afb374c2be42118926084229bc53715051bae5408c7b15050cfe5408ac3079611d419f46e994b2235a2a0c4430a82055a36ec7070e0a235a36dc25307311b5e540872713091b3e63f8b8a8d97135c59746c183622e9207ec00f13ee03f2269c8ed09a51af66ea84b286832a341a08aff06891aee2b68d5b01be16a219ec40106790f0e0cc83c28d731e2c4f2469196fa050c1f68d4d1b9e12ac69f8d1d01ca32c42b2468f9d822694761468d9b8e19c42c946898952081465945af998a16ba343ce531c7a19f66a785970ce3337c6f3407994fe01e402784f501121ec20f6c51b03d919ae4768c228cbb176c540438f884a0bec1c7462b8d8a18ac360451f951a247428f8d24895312a46708cb715c202d2323ce9d1c7a26344cd8a8b1d6238e434586ad09ca3b047618b351382119e57884668c8b2a0c4428ca48c73240411245ff88ea19aa233c797073e393a1f6cce1129a02ea184cd5b129a15b2131c30904c62e0a12bca8d075a2a820ddc25709ba06ec4b689691afa285a108c04f0c7106ee0dd8a891bed06ee2338a83037619b41f641bb950e2a0c490821106021e0c54884030812095c0dd84e30c8e137450b8645151e0eb44b7896b124a25a4491875118aa2924149846f0cda00bc625813d0a4a06741c581f90f221b843fe82e914fa324406c8ac50c71119e5418a8708ce095c4908a9109ba19d450b83d504222a3c5638279089e0fb2233c25709ba285c491846e87db06ec49189250526095c26e8a870c2a285c4b6896b09ba200c5ed8a4914a2293462580e9154e1174440848f0b9106ee1088a8f075a095c4908a91124a248c18081bb15020fb42fd82610cea2de41498a830bc61c9c35e871e87db2a24180892104ae08440dd8a81150e239c3c985fe83772a442068a8f158e2a1c13d827916f206ec12e83ed10962a242008a4f1102300a108c211142e2494491829314b2179c54386150122240424784670fca172232cc071109d084612b8923124a0a4c52c8a8704222404450465195222de4351464794fe191626f825688df2a044d8846e8c7b219c6f146039c1a2a022ffca871362115450b883d150517ee5488425084d17c648b88b711660f2a21dc737100d095e4b589251246095c09985ef10622f546648a4915122a0c480848f0b92248c4928293087624841808d7704ba296446d87e5150d12ee05a8d5a88df11bc25d425792422a444b5896f0cea177454181ab035a248c4928293151e25a4099890110922f546648a4909c2123c45585c908762a1c12b87e515022b1c52c80908bdf212409945df9202212446b43a592020e922eec7510d7d176e543847711da1fca2e4c9c50f5620422e3c3af1c21170600686870e2916ee68e8dce817702ec6708cb715c2360a2d7c49f199a32dc1028cb31b0516ae2d58a888b5b15946ae889d196516ae3c98a1d0f7e29e20ffc95703fd128e2b9857512b211e425145a78ea62432122c6d10489050e24f81428b2f380c65f45959c06338a2c9ce0312f116367008ce280e71cfc03945898e7e37b22bfc73b00e515f639d8dec888f111c6864577888e343a005c447001510ce2198d0c8aeb10cc68745738866002a2b8cb73107d15b65b988628acb2dcc68544a9895220ba2b1c4a9124d02ee05d882e8abb1d643fd44d993621362098c1310dd5053e0a786ba837706ec54845538aba2a421c2cd2b07090aee15d8a8e8aa32d5c548443f887e2a222a3ca59128d14c6664853089f319dc27c45438ae22a3a289c51315bd14d64e389c88a03294c61c43dd8bb21d2c39287208687041c1a142398a0208e217fcdbd151d059e0b383dc82030bfc0a8810089fb211427e453394222a3a0e3c1c714f9149e47a8a7c86bb28641ae407d80fa2a2a28fc7131519145609f87948a2315d454842f9831e202a097c12f05f112fe5608a7c837f0ec40df41e983d22a42224c905089105163e289da821f051408744978f9218f2246c671097d09be137837688b334fc2548927086629fc61f847b16fa165c24684590cda353424b8b7317a232ca282ca7f187e2df43a644ef97aa37fa26cc5a513fa1e4c50e896281271764561809287bf1f2c42283de89a71f1c47144bb95021c9c51841ff92b207fa251cd4d08b107fe0ff8458893f02ec49344979a1e342c66a44799a2a221423c449594a61c9c33686210eee147c5298687146a0a4c006892f111d12360058d0f12b111ee53f8c3f16fa050a19fc33f1501116e54682f301e90d3652c8b9710650cc63a885c085f3047417c432b8f723712176c9d1150d0b4674f897d13362b2c58c424d91da1434048416d961e2a020abca7d19a202aa0aac15902ae02ba006c00d0a1a29f2091c623153a26ec40740c7821215ea03fc5d90bd229ec54040158fb21fa4333400d85a2211c5198765018e01fc52989011c4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2c54681d914c904be0d7812e8753345444285ba872b215c6ef8cb91b8e3ac454587431d3e3bf46e9844d0b1a17844348e3105a10b961c883a90715081e1ca83ff05ca081a41cc8851b9d0ca65468a8b19560ca41e9481397421434310479f8f3e204c22e4837862a03f2404ca4910851ffe186868f08c221aa3fccdc9150e377c42b8d7a88a32a1c47384508f8330a46fd477d8cda1d4c4a1472d94b22e4a35ccba10a1a329a338c81b1032363c4d4435d949a0d72332c39b106d18be336875313dd039e3328c8501cd16362c686710b29138667f853489a30c343478a9c849301cc1f68799049112ce65984450ae6256c24c89750f3225ec4cd8a8114fe30fc34880e5197200ac40443ed9bbe36ac0b143879baa379c1c342ef8e4637ba0d6c18f034a15120b7ca8d1522156c4fd8a410215058e6a78dc30cf905163be8dd481cf31ac0cd409d89220272059c8851a2a357468e8d8719fe356a04ec16f14fa02cc0d68a7f151e19d40738b79013a2a0439385a5150e26c43f3409d951e013404e870881cf039c5408727016605bc0d486750bb218cc1dc40e799ee24046ef816f187e30a453e856308f60fb42ba80b319fe2a8c2558a7f1b922a1c42b82ef1c3a06a469f81ff0afe1f1c54782271da219d4249812105fa217c31b86330c5e189c2478489072e396c0c4816307723a740bd8d3d0056374c6f38d6908d63bf41ed8eb1028a10b4270829301cd11ae01a86b91c810bbe5688a8681672a1c17780b319ed0bbe54087270b4a26c43f340b389a22a3c09a82ff14fa29fc0268c290ac630fc23d83ed0aea11e42b9895902de12ac2648dc90afe2a1c4428b7d1da219d41838ac7048a396c05982791ba6113c67f85890d1a34fc42c8cc715c612cc2ca872d05de05bc5478a7f09a22b1c53e804d04f2113c33a8a53107228dc4958929052611ac45742ef9dfa3a74319862f0c4e2c741dc86d10d321a742448b9505de17840dd8eb08e5b2ab454388e70f261ffc3fc432f951e06c419744d182de2a1c33a862f0c6618dc3e08b1d0da20e9225cc17b0e5a2cca166ca890316327c4f5807105ba0b321aec8eb06b912b626884b90959224671c8e3d0d1626341af86471c9e2c943bf488d8aea03bc255486b9d823b0c1868b95134a15ba1edc7990cfa25f44cd83da90cf0dd44fb48638aca2f44659416f82de2a1a42fc3af026a060a0b7c16f19ed217633684d70da218aa42ccd150ada31ec659483f977a0af22f7ca3f09ba17ba41dccff181520be5ea882e82df2b440b745df8e461d24366877082df05bc54089b10b4a1c9c3f3433d8f8e1ae42ef883882df2a3c09a8245067a12240b745df92560fa22e1c5210bbd0d462548c7b19650cf609a8397171509164d98b9282df2ab4544890102de098440f8839006a279a0b7ce9d15120c1c0f8866d110a396c614856314fa34540b78901155a091440f86b9125600d41e24245837634545448307110a396c614856314fa1e0c201840905fa0e4c1cd849101e629fc61f847b01ca0fb469f857508f21a441a88c7b196505be41c87830806102417e8393073612440798a7f187e11ec0728bbd07da34fc2ba84790d22091419e82a510760d44659816f02e205ac2e189d8848b34fc74e8a89060e07c4442824506a231ec659483b8cda226c5538802848b226c50f8aa704890d4670e8563094637242bf87991da238c477e8d150aca194c33e8dd306a238e47128ae3198e33fc2b648398cda28345298bf888d724ac49482930cda294c2358bdb13cd170e51684ca88d71374372869b165d091626b8b2e83c718cc0ec850d0cda2a1c4768a8f141213c43e98b931366078c283883915a2025c544884b108a09144d9839712ee142454085c308d62a5c5f34245951609143178b1c8ee720c43b94839907618cc0ec8839081a2a3c183850d0e521e0c21386750c4e1c7a41dca8915a22a1a41cc7d9150d07665438ad103b120be26783c4905335fc322482586fa3892400cccd07d916d651f85b48ef72b3c58e471b935a17d212dc24104b5134e1d883b7101d0516422814483b32a1c54686330e52124c28688ed151e134c52c824d03b21f2c436871b005e1094548855115ea211c591869309c634ea269ca8711da1434269884918bd078e0f18d4089a72a342698a8b150e143404b884510011c960d4802f0ef508ae08d822b120d1976034838089a72a1c5478a89151a18cc39484d30cda28fc0a78725152e16d441287ab0f8e240429e880f03ea07ec1cb865c904b2a3c47683b70b2229ec1c189b315021f4c2ed8977182d202e33d8a9089a72a3c28684d3012e201e4258be49003123c56c477d8efa331a3dbc2fb0f6d1ff633d8a53123d1fee50a86f18de217c23f4c8851b9d1f9e540861717a51f86092832689e713cc3c488708fb735a42ca47d98a1a134e52984d28fa3372465c47cf84f20bda38bc08f005e1c5a3e4c07b0fad1f166e883d28f8733fc55147bf929e361a331c6631179165e6d585968f77391416f8e468cfb374c33e472d9c8a391c0bd82df05ae1cb23dccd5d1afd11ae5408a4308d51ede18288328cc7198c0af467d8b1219f23dac59f02d91df667f8d5a8bc338742f046879ba613942c4868689d31df476884e88f5329fc03b80d30f510c0e545830306591ec647788e08f4b1f1435c44d3908e) (ReplayFast.packedGroup 6 0x2c743ea8bd518522e8462f856511ca194c5678145061a162401140659b92221468a8c3f093e15cc4ad8d3f0e6231ec65980bb0aea11e46a6857f0f3229fc5be87510cda2a341568b29150e0d746dc871f1b661c8c6148ba10aca194c0a2858900460aec10b8abf1d8235b415d835900ca345a011ceb1165205aa002ca8d075e0ab45948a8712022b443e38a89000a146c013808f164e148c290850d14fe30fc0ea8c2916fa050c183845919c23b440118121081a153c2af822700d2042c3d68735103619c46c780af0f8e24045468307075e157c3d68735103205ec7618121081a042c53f82270a9e30fc24f85751a7e2b4470e8eb1026a2ca41ae8e5b0c6a18c430c89cb08d6153477e85d50a7a0ff42e387470792012c74e80a106220f0467f80011a122a8c4368e311a9a1ce41248cb30d7220a2057c80509261fca011ca8715a238746ef8857000a2c9c28d82ad004e1434614845912ea1e6461f849f165229fc5be814319c215d47688d3f1cb6345423c88850cda0cf44318bd11a9a3bf43298cb307da1ae40a2844d1c4a38fc345898d06be099c1768cc719fe356a002ca870f8e2404156835d000a170c24186471522008c5468307075e233c2af87190f5a18cc31a85c480473154011866d0ea2238c2488a3d014d008e543800511ba30a42b18573055a2ca423d8ce10aea256461f8a7f151a1f1c2418a91012223bc77e85c30c8e2b4470e8a8910ae377c7588e5b1a2a11e4442866d0ea2366c6c48a5d084a00bc072802b0d22149c65484c907da36ac0398d6d1b8e37246e9844d1c4a008c212813501f1008e74e8ed10d5900165438ad115121f1c48088571bbe2a341d78eb1055a04d41ae8e5b14a6294452c835b15223bf476880f9060e3a746e480050eae029c13087250abe33fc33a8d3f14ce1eb4659802b0e6a17142228dd30c521ef4219844d0e3e07fc44687d10b1a1c8c4ba8dc70bc21a3c3114005951a294c5488307055a04d452c84f1150e2b4454483af14fe00140908261081a089c0d5810b01ee132c4fb804b0fe5001653f82ad14a62a3409a8a591b9203e474e8a870f8e0d6c5558ed11dfa2944758835d18aa19b43a880051092133c62f83a511ca18c43bd40058c8e001410f88da800b221461f849f0ae634544ad8c5514fe0ab45298a91151a04d452c8dc901f23a7454382451da23bf41ad8a5115a22a243e3890110ae377c75886471b3600141568d9b0ea219b44428c551a2a30fc24f8a7f16fa294c5488a8d026a29646e480f91d3a0bf41c98a870f8e0d6c5558ad11512199427882451da23bf45288e1d10ae377c1d78eb106ba396c00d801f0046045c6b685c700961f9c01785bb19fe03dc076843314821024201834108f22a5c1ac8e31000e0b3c4ec8c2902e212ca002c8db0dfa00bc0728cff086611e424c8975000a000c6548b050b0d001662a839f055a2a1c3e386471b361d443368c3f14fe37245688e1d1512396c0578021000a35b41ed84610f160a1c29c863108f9118628a83c509f2063c23a8092814f1d5c3e38aab1202315433680a711c628ac230856f0b0d238e2428a970c620e923f9c7a90b8d0f6e24f8cb3005602ec6e9888d07b502be3e384f507920ff403882cf0a7a055c057803f0fe5236e3368a7f16fa30fc54387c715562b4470e8901055a0d7472d8d970fce1c8c7608ec30d1e19c454e8735160e23943188c5f0bbb222444585dc8fcf221424f85731a2a256c42b8ddf1a7e31ec6cb8db30e6232cc3918c2912ea02ec2b2815f0aea33541d486530fcd236628a8aa8919f109439248c79ba6231a466c51b011e3172463c44d1c4922de521830b1bc10cbe02684250b76039413c832e91671024116837a91370ab45478135076e1b8c0348df7151108be52c8a531bee08ba167c8ed059d21ae70e883b0cf90d6e5298a9114b2027215dc30d0d1e2fd41ad416b9dfa396c67f8d5b198e0aec70e883118e103f654783b7026a1c241c580c104f205ac07e486792021f1c5b447e79ba60f6e22683da855b2a1c54087270b4a0ab443587e716d6176423a816d0c9e183432686190c26219c54087270b4a0ab421683df10da22ca433c8b70bb22a3c6fb8a89150e219c5468307113629fc57a85fb0e75219e1ae866d0ec22c7456780e9154e1f1c43348b79522075433d852114b922ce1498a5c91372a34183837502420edc034898b0825225e51b80948067013c0a6827b00651f9e4358a8f150e2a0439385a5055a26c448087c70b8607545b589850bb21f9c2c7847502da161c5468619037a0ebc1838805050e1eb41e2855f09f10756548867b03a921ae5478a8715021c9c2d282ad13620d745938a5314a229645488b6b0bb21f9c01f847502da193c306864d0c32184c44b889b085a0f7c1e2886d19e60f643428a0910d62a3c1db804f0826046c37d88ab062627ca44dcdf715120d74421866d163a1f1c0748aa710ce2b3a44bca9112022b443e3858f15120a1c5838a8d10da33cc2a683070bf62c72435ca7f120a3182433c79111ca2b72421ca91151e2a341838261172e219a403ca2b152d191e52486270c520a1a0f1ce251c62191a04ec1e3013916ee2128db489ff170c28d8bb3108a2aa20ecca8b1522076454343ff8a1a2374568809714b2201c54441d9920a13fc17d8397026a2f043e38a590e5a)) (q (ReplayFast.packedGroup 6 0xf6e2128c7a84630f6c0018230899b2a2c07c842518f5130e05d8143196230a409a83970e5a09320f1ce3103c512ae00187271c8a22f4155859f161226d40564143817625340a14395934613946a540e78aea0d445458a8d0f86215c6ef8a9105ea2f2468884ab1c62132420d81e3072a39147238b99016622ec07340c59512227c57682bd038a0314259ca8900e20b842e641c180e2034c0e08440818b124c406853d082a0f2416d80c4856f0cbc76482b7095d11f636b8a868833266c3fc89a311fe0d1c2728ccb08310ade2c18314824f0adc159812688f723fc22684e51c4a3524237ce9f15160e745a58583062a12bc235c3fb08c326e41b187431d5d07760ee85de883b3a8c1ce441b9bbe25d46e1857e8457166434f822a87cb3724463435f86ea38e44cd835f134613941a38ccb094a3b241f244199d9212bc1f2c58306790f6e54088bd02d61ed21e1c4cd136d0d8e1b189b6873b0d8c75d439b9c7e39521bace3d12fd0d7e71e8e5486b715cc4ad400b8016256a1a8c57312b10d360058958868f3bec4ce43419df6224a19ecefb10810cbe77e899c863f3bf444943159dfa2102189ca5315210bf63e48a8885e3294c1a640b798ba02da177c3010f2d024e393809285932134164413182622a02176c66d05dd03e609a80f885a3221c54342c385f61cfa158c5ff15010ab609b846e84cf212c2844263846e1d32103c41d040d096620d866484ab0e741e1424984c62a32122c571046f12a42b24231950205ec23a8a8115160bcc7228e47173205ec3bf88b10e8e069401485f5045f0d0c066cc7f0b9d027604e8346816f03343d48911016d08ae34a8c4483c73bf44428d150ae6256c2ba8479093225d43cc82d11a9e32e41d48cff1a11071653f80d5008e0af20c3ca8d077a1f120c2c7e1018905c66e483948053391472388bd117200a20a1c14319c105be3cc897c82d722f4330866282af05b455d825481db152431b880e813b29046eb8aa080a704d4113805280cb2a4451b8258804728fc2da831e800b2a3c543800500ca008c1ef842d05260ab43fe8a91119e027205ec66d0ef5028e1db8305115628e204ec66d0ea228fc2de891b115e1b9426e82c280cb008c543800507be10b414987fd15220ab409a835d14a229641ad8bdd05fe019405189050eae02743d7823109b6185453180ed06020ac405e83e481db0ab400287fd1522008c04e8a8707be10b4149835b014624143d784db14b2284c54486150eae087409a8bdd00ca1c245bc829b0f56172426a853c817b00543f681c4813b028c543800506b62f7401183df085a0a4c3fe8a91055a02740268313062a1bd432e83d914262a22051ca87000a0d6c5ee802307be10b414987fd15220ab453f804d009e027418983150dea197426583d9151235cc41889111bb90276543800506b62f741db8a5900461ff454882ad026a226c2c881ab0455019652c830709e210345bc822e80472a1c00283df085a0a4c3fe8a91055a04d462a8d790d0a35dc3368751147e29fc52483c509ae200c6258cc1079627f419787910f42196c38c871f14b21a7434c81f905fe1582002c2ad150e00140118065013a146c57a8dff1522211442488cf1a3102761568005004602740118a7f044e00140278a87055a01945468121075e2a4433d8a0d108e155c0b786af1256171c149807713ea2afa04eca8d075e048409a8a7f08260614113804f009a0c1c62c86ed06ea171c03c89f700ee0e0455f822b05163252032ca8d075e04d45298a59152203e4278824510860c1c3e98a890a9e28743c9883111ce297c1194023800a0ab454388750cda008c28d809d150e008c5468875060e1d443368005055a04d41ae8a5114b2091455684f100ca179c30f85e50c5218145ea8b1d17e60f940748a4111ca2b3c20c828f133d01965438023151a21d41568a59000a372428d835b06ae0cbc69f88851a2a31ec65984450ae6256c39888b3026a03e474e872d073613c47688a510ea2137c31e866d06ba130c6dc871f18521c8c1a880650aea11e46a6857f0a360d5c556866d18aa04d456882851c3a363c3cc886b051e09e426f851b120a1d4406d83570c7a2bd477e8a8d075e396c0518eb11c6238f40578d4481470bc40768eb1151a02f4265811d1c620d0471e80a3073e3512076c5410dca2b44544828f09be2a3418385a702ae00fc03788ab07c204744f680ed09f902766ff884510922024212809d065e0d5a076ca41170502be723817b02be21e44df8d8080471d443368a8706ba008c5938521015e187c31385e50c52292458e86150ec203a448087a3102103964d58232815f30fc24f82ad0046009c2868c2906a215d453f8b7d0cda2c9c5e88cb30aca33541d48d3f0ca637245438ad11c3a19f46dc833d1dfa11640398dd30b121a347688885026a396c67f8859198e2b8c71281e30e3a38c444840a193961d82011c00514fe0ab443a80a1000a29fc1568a8d10ea04d45298a5114b21cb4768832f01f213c41cd8e9d00450286197866d0ea22a1c5ed87150bca2f5448088a080cb3b0415d8359042e061c11b885f0daa1fda011cdc9110a345461f849f0ae6256c69f873118f632cc05d857508f235342bf887514fe2a34459804f16fa1d4433682ad16522a1c1ae8ad1050a0a4470e8d8f0f3201942f3861f0bca) (ReplayFast.packedGroup 6 0x2a3c05b8a8f029631ea05bc00515160edc1c18279072a31ea014ca87151e2a4453f8a890052077415289011096089c00787ab000a2a2c17d87c701da0b1c05b807701a62a240388a5905361e0c3b282e1036a021a05bc85b138a02da076ca7f001e1eac480802903ba1f1c4258227024a216c0768a3f038903b63e38125001e00145458a91151e00a453f8ed1120230fc5be83ff1852050c42b8e31079e3abc6ef8e5b1c3a3a7c6af81e301da109469f845912ea1e644bd899b13460cbc12084a481db003c480802914fe089c5478a91151201a40ee82a513161f1c0f180051516357c09287271da2212c42d8c0f187e2df41ff8c290286215c17383cf1d5e1eac17d8e5b07f2387474f82e501da0b2c0d482070e16108451f8c83177a2bb43b282bd087e124c221887310cd0b2e7188ddf187e29fc5be8d3f08b225d43cc897b1336268c1978241095d0b1e53f8227035627dc265804b0f51090618a85831d92332c27288ff0ff203bc6a6412594fe00a40028a8b03ba212c48087c71512089c00787ab024a094407680d5008e0b2c3ca4125800a2a2c00787ab14fe00a40ee884b044e049406a804705961e52092ca8f15220014545800f120229fc544802900d20774152898b0f8e212c52c8dc91da230fc24f8b7d07fe30a40a1857506a2215c71883cf1d5e377c72d8e1d1d3e357c0928397196208dc66a81e3093225d4442879912f6266c4d1832f095e0c542c18ec91996139447f87f91b9e33fc122412594b2294459389010f8e199c4758a8905ce1eac548800515162a3c17d83f90e4e319419683250fde07d41e48d430212134c09287e50fc615341638443127a19d4383829b0bfa18e4120891c81db1eac1e4841501da14f451f8aec8597026451f82bc83c71eac0bd881901d907765478a91005200145458a8907f20bec68884250f2903be24f857519aa19b44314029950e003c51f89010f562a24077884b112a138c54787650cda0f3c7578a7f1c3a38a4614802900e2034c17080870daa200a014ca910052109463d4029800a2a2c3d58901147e212c576829d1bbe215c61f849f14fe2df40a1857508f2221468a835b1b9212644ba87990f8e38c43368e5b15223a7c34887f906ea266c4d181e312021f1c33388eb11ca28fc3b28e310f562bb43368e5b14a23b4419784af062a160c7648ccb09ca23fc72288b90696048c2da88bd10ce00a40ee41e3981e31ec380802301d903be5488a8f01de109463d40ef950e0da40028a8b15222a3c17d8ca115121e044428c3f093e34541ad83cf1d5e240400787ab14fe2df472d83f91c3a3a7c0f18019173201c4165836f01de003c2668c7a81df237461481430aea223407784c908361fe43cc897d1336268c768832f094a0c542c18ec91996139471888fe886725343a042cb88ea20641d381fb0881078e0028a8b15222a3c5448781110a30fc24f8d1506b619b41e78eaf001e29fc5be8e5b07f21c9c70e8e9f1b9210cc12782cb1c62078c00784cd18f5078e46e8c29028615d444680ef0992106c3fc879906ea266c63d8cff1a123b440f1846e886700145488a8f001e24045458a891b92215c4428c3f093e34541ad866d079e3abc3d58ddf14fe2df472d87271c3a3a7c63d885119fe0f542198479093225d43cc84cd11ba30a476881430d2234243fc81e3098511be74f8a8b1c720e6c272846f19963a8c4dc8baf065e391c25788bb062a0a7460241e39c4a11346e981e3096232c40368620899b328433689010f561c0c0118734898728fc7188231053a135c3688aed0cde2f521b4ca8f029631ea1a5c7490eaa24043d583690cce0d2c45c8122879f2a440028a8b151e0bec54483cf0bf631ea1edc31509490f3e0078a870f8e19b448087ab01da1d44011400f8bb2003a15bc8ff0f3213944be8ccb09ce0d8c15b4171862a12ba08ec27916cd003e5468a91000a2a2c54782fb1512003c2fd8c7a81cf2a341d781210216089c1b380470e6a060c3f187e50329003e54680e7001e047453f80d315122a3c54882a5054e19b40028a8b0e4e05c42128c7a82e329fc027898b15220bec4598b9705ca1d441dc8099043e113c3c381fd0f060ba42018aea823b2a1c4808ddf001e008400f8019151e2a4454480e7054a0a9c4c5884b1a2a30fc24f888506b62a340028a8b14fe2df472d8e290f8e215c2618c290aea11e46e4849912ea00946588ba1046e078c1d483db02e100961cb872d1759003e5478a911512039c15282a7131619b454683af14fe001454582fb0e4e133c0278a87099a0094007811d0ea20ee410f844f1c121ac2012c2a5054e262c54682fb09da132c2a188ab079e00940c344cf950e30fc24f800515162a445478a7f16fa2a343e384c30aea11e40738e2918523454442835b1cb613346588ba1046e0ea4264841b03c605c42128c7a82e33b440b88a8c83c7345468e888514fe2df461f8d8719fe0c22073c00515162a3c5448a8701ce078c1278c7b072b2a4417d8425172e2142118c3751c72266c1cd839483c72a243938a8f151a2a1c07388fb0cda2a440028a8b03c610943a883b883c72a4417d8781172e113c3a883b881cf215c6ef8005151630fc24f8a890e4e2a445478a8d0cda133465880bb1da2396c1fc8e1d1b92039c5468a891c3a29345288a590462078a073c81301ce))) (q (q (ReplayFast.packedGroup 6 0x19ec529872713f2240453f88470f8e216c3ec82e70586235c38780410846076c0258a8d075e2a2c3a38aa1010a1eb4520840715da28040218391177a02a4055803f05660e62020cc3f093e29fc5be800f0fb230a40a18575151e00cc3e38a53108e24040028a8b0cf60b0c42d80170e4e27e45448207006a235c0138cb1046e33543878e5b151a38c402b8a8d151200241fc80410b61015e3a18eb102960d441738e1d1d3e1b3c67f82451072132420d879900ae1a94255897b1da2106202bca8d075e0014545867b14a61c9c4fc890114fe211c3e3885b05861d1c55080850f5a2904203841115da0b945de847d139a0af2023c5c311ae00342a94035951a2a3c0028a8b151200cc0a5800f0cf6294c393890114fe211c3e3885b0fb20b9c46b870f004e00d41fe807101a6275c25f81db007e1b3c51b8767140214f40e040358f8e003c529884712020014545867b151e0b0c54482e70fb229fc42d80170e4e27e401988d7151a04841d7814b006a108c0ed804b151a0ebc53f8a8915161d1c55080850f5a29042038aed1402031406c80d716a2010a01aca8f00661f1c0078a53108e24040028a8b0cf60b0c54482e714fe216c00b872713f2235c013870f0d2e2a3409083af040e052c3678057008e060c327819502da1f9401a4057951a0ebc3e38a7f15121d1c55080850f5a2904203841114020b945de80c480971a9402380570151010e655841501b900d62cc87350f460fa2019c7c71202003c33d884714a60dcc019804b008600d42a9404b801e19ec218804b144a029a025c00f151e005c0028a8b0e4e19ec1618a5313f200cc02088470ab6281c0514043801a306a020ca8d02420ebc4808a7f108e294c3e3885b0fb22a24173806918f20f5c2af854f13161a5c08584370f5a0d4c13484f5008602dc00c80710f520094056804b008102de2ec80e68067003c33d8431006628940534033801e00cc33d8a53108e156c50380a2814f1f1c48087270bb215741dc40a38cf61c9c48087c7086217642ae83b88067003c529867b0e4e005c4fc8901108e1f1c42d8a8905ce00145458a8f0586235c0068a8d075e157c2a787ad146e02dc0e28746802f30fc53f8b7d001e1f646148901108e294c3e380050cf62a3c70e8a37002e2c4c63d8e5b103e170c46b853f004e32c42588e31093e050c2ba8479196208dc1d48ed11b921fe46ef8857093e050c2ba847906a212644ba8799196208dc68a8d1d15162a343a18eb1110a3a7c1af8e25089a374c6c38cff061100a636d87f4802f31ec0078a8f002e002468a8c3f14fe1f64614849f16fa050c2ba8479110a1a4451b867b1c3a1c3c013870119fe32c454b856d048a361c1f68ed11b92374c2268e251cb62a3c0078017001a2a340028a8b001200a436787431d62387461f849f14fe2df43ec8c29028615d423c83511a2a221434884c908361e6452987271d3e38c41ba899b134638e41cd84e519963b242c1882b094a218436f8ea3175e391472388b518aa2b0c1d5858a8053003c5478a530cf6052c5e84017801e294c3e38482801f2a1c00789050a362a3c548801714b210944508849108a22da00bc033151e00a400789050a362a440028a8b05f61c9c5448be510960a9c1528dff01fa1b645268a5105e2005c3e98b79106e199c12e810911ca17640b687450c26185c30c860d043a14a45614033951e00a4007800515162a246f983b715221df41c1827905f6164463f82ff172e137c3a9866d120a1c9c2ec8d7918f62a341ca844f109613b40f88a2d0ad618ac15a810902ad00a63e3800f0616241428d8a91000a2a2c54782fb15120fe4014803310961ba4051867510da09743d18b9d1519028e007800515162a245488a8f05f61f1c014872718a20eec2fd8a8c80672a44688852d084a13fa014c51b15222a2c54483f90052306c5268a510a361244053402995221df43a9866d15160bec5bb853b11c5003e543866d01822a4453f8a89001e01a45478029076e001454582fb0e4e00cc2ec80a3021e193c30984130772046c21286fa806703040028a8b15121c9c5488a8f14fe00a40078069002e0edc17d83f91a2210942ec88af0e72184c051816d021216641498001106e22ac01983c0821f0a9403483b702da042441b84ed115600ce6f88033007e17d2060ca8f0bd21c9c09a800515122a2c5488a7f001e01a44c5824f05f60fe40a6814710660de4192810902da00a4000814b002e030433b86790526185c46c40c18c26053a00bc227009e0edc17d82f10146005c0a3811b106e060c2ec8e06801f240400740b789660a62007c00f0cda29fc0148a8f15222a2405b884b054e0a944c581b501821d6c10f873881832a3c54880c1084a31ea060c0b710962a3c007802915222a2415382a5131628fc53f804f076e001454581b51142023c33682fb18f6328410385bd0a2e1afc27186f7157e036406b82eb172e0e2c17283830182113c5a8836b05160a040878783025609dc27a41b58cda0edc53f8a91000a2a2c17d8727164e29643f78383018231fc3e988df11ca06d43ad821f0e6506d65488c7b000a2a2c52c82ff14a2293451f866d009e1c9c04c87110e0616f408784630d7e2c7401b86d30d8502de5478a91016e109463d412585220a146f440ed873a2d2c2c1831508d6129205bc0291512) (ReplayFast.packedGroup 6 0x6c0078a81151e04d40028a8b0e3a00cc03c8a7f076e089c0278e11023622ac57c403587f229fc113807101f6233404584cb012213b41278bce8067005c6bc800f002e19b454080051516006c0198a8f026a0e5c1db827d14f6002421e8931125e0fa2019c00f003629fc0278017150200145458a91151e04d41cb871d009a0edc13e8023003a13d457c80350066023c6bb84e30522033a019c019001e29fc548800515162a045448a87049a09641fc809111de007c0448c1b006500d6547801b000a2a2c0078a8115220e5c53f804d003a2be413c81350e3a13d454483f9009e005c1e484571b1e132c14080cf09c635da00eca8b15120fe45408021003a115c2764033951201c45408397026a29fc027807b0b9a093c03382dd05aa0e04081817703160bac1168abe8047296453d401d95122a2c12881848037006c00b8c510036005c480801d14a6211c40f8046803b003c6598445187e02ec2ba8a7f000a2a2c5448a8100362a3c00b87ab1202377c5948e1d1d3e2a4401188cf1cb634fc5438e3110ae0ffc67f8ba11a122a8c41481ff1a9a0fb46d580731b8e0dd44cd803314b2007439a403395222a2c5478a8704b20e5c09a8ed10f563a7c17281f507161edc6e483a7101e0ed40df803b1ba6206c25c847a8047005c3d589010e6a2a1c33680170ea2008a00eced1103620646c7836f02f623fc2728363065e129418a85831d920e747518baf07ca38e200dc7c7150d005e0028a8b151a005c1798a8e802f005c482851b000a2a2c546800f15022a2400d83bd150e2a3c09a8397071203e43f78af504f229644258849108a0e5448d401b802e241428d8a8d001e2a040028a8b0036211c54783af026a0e5c3f7401b802e003c540800500360764547401b9522005c28d8a8d001e2a040028a8b00362a3c09a8397164a1cb4317401b801e32cc2228c29095215d41a88a81000a2a245468a910c1e2a2c1fc8017120a146c3a18eb11c3a3a7c54783af026a0e5c12c872d0fae01c4768838901f21fbc72d87d3084a107c42580911a7e1f0c4778d4d150e37243fc82fd0b9a132420d8e3105aa1e6411882cd1c4a0634226854f1076374a00bca8d000a2a2c00b82f3151d005e0078cb3088a30fc05d857506a229fc0028a8b151a1d0c7588a811652387474f801714a619ec0198019003600746e48a8f026a0e5c02981311a2a11e467f8d3f0d72221424c8d091ab635343298cc70afe19f46e98e5b15c61e647128ed10a6638c41af4033951a005c0198a8e803f007c45f403394fe294c4238901075e003c5408135000a2a2c1cb803315120b9c01a850d0fdd00d654583970d922322019c08f0fdd009600f80211759005e53f8a8d001e2a04544800515162a441fc8017077a2a3c09a839704b2013401280191b1e00f40c48457053e0a840ba84ed0eba04743ba81e909960e0420f805d069e01841a44025951a2a24002800f15022a2c53f8a91002e2a3c0e88397026a0ef430780250132087c097838f1c2e22aa012ca89151a0014545800f150229fc5488017151e0e5c1fc87d7150e04d439683bd04fa0934307845303a224042e18bad108a00945468a7f026a0e5c39683bd04fa24045d6884b023a211412c82e311de0244047829307c20e0470b807500d6085c1168ab3069e0a4414a834907a21272012c02d011e246a00bca8715222a340078a81151e04d40028a8b072e1cb454481d1075e24046ef860f196630fc05d8a7f16fa1d0c7588b291c3a3a7c42b87c71da20e2407c8e5b11ba10946148ba11a7e08dc22c80ef1a9a25d43cc80170242103402980f706ce00941638784802f34543298885028a0fb42268e250411003e007884714a633ac00b8a86804f0c0417a8b9a802f003c24a8a7f002e2a3c1db80051516003c33d82c3108e294c3938a89151a009c4fc81210bb21c5c3ca814b040e016c209803317d6064c068891105d2138c1a7809c8067317407a8a8d14fe013c0c38747079229042038aa103221eb441f4027951a29fc00b804f151e0edc007867b14a61c9c0028a8b146e31ec0a58099043e217401980d300c61bdc089891109c6148c38780270e022ea436286b7030615ec158822b00121b3a019ca7f002e013c0078a37151e0edc63d814b10ba087c0028a8b0132221461f849f1a2a0d6c4238a8914a62a3433d82c316fa1c9c70e8dc9006a10947188ed10bb2315428087511b1630a40138143196215d4409823708f20ea424c857f0f3200cc53f821f009e00da019c747006500de001801b01aa00da019c0330c760ca42e781170136060a019ccb1046e347472d8dc915162a343a18eb11d3e00cc4bd899b13460d1c252833d0b063b2466584e511fe19f46c38cff061100d6547800f000a2a2c00b8a7f009e28dc1db8c7b10ba087c04c867b058629bc62a8751006a000c00d80d5006d00d65458099151a1d1c148828f192200d41a24037806e1c1448886b6806b138c5d440338efe05ec08b82b10305005e007884714a624043e38017103e011a00bca8f0066052c007867b14a61c9c00b89f9120229fc42387c710b61f6454482e7000a2a2c54680350032007c01083fd00e2034c4eb87a9005a12fc0ed8493090600fc367870f0be61d9c2cc853d07d21e8c4064035806a005c5468121151e0ebc0028a8b151200cc103814b001e)) (q (ReplayFast.packedGroup 6 0x3352095cd5d19a903e61be859481531d6c0c080a8813b2a140954041813a0102035c06b151d026604c8a808097012c54540f581ea2a32053c66d01f100960538a8e8033006401241478a1e0ffa003c7bb000d006e00d8a90803f006400f41458a0a29fc61f8b7d046d050e0a482ac813b02742d641418992106a09acd4d03fe106a098ca05144a280a097cd2b01f9045652c842501bd03be66b8cd91892068a073c48b07ed014e5488a0f0ce6014a05dca91146e19cc08e409d8286016a04bca7d150e025c52c88dc812f2a3c07380970176027453e8a83150e143c1ff89c50f5606dc0d285b305de125c54585a3131238a409785d31a0e059c50b40e7951e02ec53e8a8701ce2a0c04b809d0a1e2a1c1ff8a8d060e19d45438a8b1c52174c35540bb94fa2a1c2878a90813b2a1c04e8ad1151102765478a870f8e2a0c05d8a7d150e027408a81311c52039c04b8ae5026a1dd454587290cea050407784c1087208d428681c682832a1c0738097022a29f454181311c522b9409a8775151602ec4e283070ba6050209aca7d150e143a08aca8714fa143c54840bb950e02ec5688a888177051454680e7012e02ec5728a7d013a2a1c7148a8f026204d42aa8a8b060e24fc2008a830e5219d43e988ed0a1a24040a082d1022a2c0a0a2ca8701ce025c05d8a8d15ca29f47148a8f026204d42aa8a83060e24fc2008a8b01ae2bbc1d8814194fa2a0c394809d01ce19d4543850d022a0e9209aca7d150e143a05dca7d150e143c5484097813a2a0c5438a7d092e1d4428687c71202141c04b87d5108a16dc05d87df0e6a22246df413194b22372097c1bb060e174c46940579522294c02b412b951e0e5c09e838b07620e92070c3b10749018657e806081932a1c3e382ce813b02745688a8681832a3c09e8542813b027454740a38332065a04ec09d14fa14345418a871b66179c2f287d4813b03245448a8301ce19d45438a7d15ce06a40d881af115604ac54084770e6e04bc54582fb07f2027417d83ad02620dfa04eca8d147e16f407e88ed0a0e03841d8809d136619fc5238141174a13b412782650606028c325851e813b2a0454385ed013a167c2cc8ac3079618542fa81f30bae09c40604131854a0bda097ca8314fa035c543412b819232bc06480e715ce06bc0d888ab027a1a9c67b8a8a81932a1c53e8a91108e294c064411d9522047444740e794fa039c54887d9150d04861d68558823b2d8c2ad4075987e29fc59e807482370a5c1c44117982a353a07dc2371a39039e54380fb14b2039c5298a8f14fa2b445448e290f01039e0738a7d150603ec52c8a87151616ac5298a8f18aa098407a8a8c81ef1d4454940e781f629645418a8714fa294c5938a8f01ce03dc71487808137026c54740f785f629f447687291512131c19d8a71114a20c40f28a810f1e03dc4388397046a094c63940e79516039c5438a7d150603ec5938a8d085a045c09b87d4822f2a1c546842d07be2bda073ca87151629f454185ab01f62a3c5938a5311da1ca452c830704c21e0c520866d01fa046c5418a87151629f42d580fb14b2294c54783070f062904130866d01fa035c4428c270ac634541ad8e311da229445268b2711da396c3948dc9158e1f4c07388bd07962e543c88a77196612a42ba847909321dcc70e81171d62047467f8d08823b3a745458dc9075215fc15b8dc9150e19f43298d3f059e04f40fc411b874a1f1c4808b1501ce161a08bc5070cda2a1c2168377100603a465a411594fa063c0de862482270c442a1410f860e07ea020c829113a34a4659804081fb135c3688b2e81f72a1c53e88dc81f328fc2de87510a4903de544867709e621b207ac9c50f56341c2d9830105360f1a077c9c50f560be4216849706420f2c077879f1246285c440887710da23e454a40ef938a1eac17c832113fa0f2c48c887f0f3d039e54380e714f903b606284e481cf11cc0fb8a6d022903865438a8108ee1cdc28385e31bea118c4f184710c2a0b6455386cb0795037e3a881b281af10ec54040d180c63a72062cd8507350306136891481771d4424b80ac816f037c12240ad878a1a0c2db8b1c81572a3c00482fe802f296474f8ed1002e396c66740a98926190a053cba511560e0a051c3bf02d902763b4876d1239026e522802281331d1438d8a9c80f7331403d4085975e02c46ac407b950232c444e84ba80f31434529872e80ef0e1c712407581c20caa035c6e102fe0e2a033ce451c8e0b5c16f817e80cb0d8c4dc86691d61018e3a18c2480c308e42c2405d891224042c7405b8ac61a2202bca9110a61aba029ca91146e20d42ad404f867a0a0a021ce451c8e2e6416d819b0085012e45e80031c8a2e64154874e808f1fe447f4043910a0dc2020c245194900de21984a8806b211c42586a2806716dc5ea401d9ac2276200dc3f909da2f2200bce9f01da2a2a002c00515a22a1a007ca9114a60192002c0051516003c54782c305f6202a007c00f15020014545801b002e2a3c09a8397076e09f400e8a8f001e2a0409a801b000a2a2c5438023002e00cc4678dff10922114524873a803b07b454840178066003c5408a89000a2a2c00d801714fe2a3c09a8397076e0134011827d003a29fc113804f150e01dc4668abf13ea2a441828034803b00dc00e8a910a2224bc49883e8806f) (q (ReplayFast.packedGroup 6 0x38c46e48cc50016126461f85af14fe2df45478a871cb623b46148dfb1aa2373c0808d8719fe05f20d7ca89048211420b5c84b0eed054e0d781b1151a2a3c2a182490d8105460de818f014d011e5488a8f1b9206c40d7888d03ce15fc2a18e13008d02ce543804b136202cc0d38475012502ce6bc890515222a3c5468307150e146452c83cb0e1a00cc0f881b1035e079c2a187c70922161a019cbf3006615a2031c1b1035e079c371403995222a3c543804b1362169452c82fb02a6074c7588a8d14b2012c7188a8f15220bec03185a5000a22745438e5b07f205ac0c785790da222f41208e1d01662a1c02584d714b21d7c0a887c709222aac5938a4d0e1a294401c80fd145615ba059cc3f0dfa1c3407e826716ba30b40d784ed19fe14dc49e80b3088624041738b8682d7074c7588a59009638c45478a9105f6018c0028cc5110a34540058a871362169444e8dc91cb6151404e8cb101ae1114614820503b202d43898d510932373c2bf816b00962a1c5478a9105f6296404e89b10b4a094c47288eb11861c44528833f0c06085c2b44253951e2a4417d8a59150e02744d886fd0e2215ec11e416b94fe30fc5be894f1b0e15f41108e1d0cfa1bf4526871114a2180c0b3857b02d623fc27284b7134606042578315030a2bcc5d7822d1c71054e544883d143a054a0a8ca9107f22a3c17d83ad02a20e0c1c5827b04f20c8c35a84ed089e1bbc46085bf0909090650e88e70f263812116c1b319fe2082110ca871362114210bca2b0e8907b654883f9151e0eb40a883830fa609ec13c866710961ad20e9ca8f15220bec0258a59150e065c04e81cb885a1a140a18376832f063c0de80a682a7239c3c9883110e213140a984750c96027410b4047808e064a059cdc9198a221468a800b088e11e424c85af154a373c2bf8e13150e32c406b8d83185202cc410867d036623fc71c84e5175e12dc0b8c3c315e605c2025ca8700962b42076c0ed009d009654683ad05e606a41fc840d07e231e41538ba5004a0c442c8831b04e9054e54388e70f961e24119413380b609042d74061998a016c2d787411852018461f41018afe07b2025ca8f15122a2c54380050856012c08087c7164e294c5488be505f606a442584270f062a3452087ab0396271431c88990dad04060258a891516081c2158a5315222f941fc82fb0352212c15282a7084e10843c18c83174a2a345208591072200bc381813315162a446578a87000a1b5c17d807f1502290439e8100826729fc10d8bbd156a138c09941018ad2029a063cc151aad012e54381010f8e24040a98e31150e040442b8ddf1516294c54882fb15120fe40028cc5110a3454005842b1c3a3a7c6e48e5b0e86065c61681f1147e3ac467f844708f212644ba86fd18aa1c447148c290ac6016c44687f9029e064c47f839f117a012c0e880c6832f2a2c0808901150e1f1c5298a9105f62a241fc842b0dfa2c9c62a87510cda1c4454b809d074a14f45408b150e6a0d842c3879d0f4611d4325857b079a17d42cc824f032e07ea0a9ca8d147e1eac39a87df0cda200a080ca5315162a4417d8a8907f210ac0808c2d03e228fc15282a7035e2a343608542820337240028cc5110a34540058a5315222a2c6578cb1088a2a0444e87410aea1c4c24c8e5b1c6238745448e9f150e08846e48005198a221468a800b14a62a445458caf19621114540889d0e8215d438984991cb638c417d8a8907f2081c2158e1d1d3e2a1c3a181510ed616443e9827b04f231fc1c886b5089e212c27687830202100c20480f30dfa2c9c62a8a4d0cda294437f839f01fa2ef40a98eb1045a038c2b481d3118108b661f822b0fd215fc709819311fe19f41168d8684432a3475785bd1af229fc61f822b0fd215fc62a87510bb229343368a511aee088440184e30daa1b3436980e90462384c11b88ff0326263c14e87b3132a14ac03880d3185e239448488b1010d0906614866b187d08de22287410aea1c4c6c187e91c3a3724059867c846b2a2c7608ec3132e0c641e64231917a057c4de81de845b253c7148c2883a7042419f41538cda17643a8802f150e35e419a86e71006138c0748ab50052176c0e9803f13b10546548815302a213b43e78850845716bc6628a81196222746c18d50809f2a3c4cd804e844f207c29f40bb9522211c05d421f92022eb210ec35306aa11b41cf42178bae17da0f6ce130cfa07b20c4c1570325013e6658363030a062402742099c720e6c27284b7175e0f0c579819883ef2f340c241f5862a10740c241ed91fe064a0f2cccb0309071e4cd84e5038d03460688e9e83c707641a641dd888e0d320edc5770699076601b8576832306442bb41c799960d8c0b841c58f7219120cac8ff018a21a40ca41c19206270a0b0c90102c106fe20b80ee81cf039c53f41b585ea09720d9c6bd104901de6ef80768347332c4dc8181094a0c540c2818b1d862cd42338a74833306140c383da82e306140c38170832f2d3c5d241959c3a355a0c9c4e5096e268c0c081930505055e71881568327332c0c28314806f158c01b805a832316bc24f8800831b3b2c1fd418b9d9630820c4cec90681061e764831e830b3b2461041839baa16220c0ced1065d05fe768834682eb3b4441541679b8e0dd20abc59306e9053e3cc8374829b371c4bd414b846e) (ReplayFast.packedGroup 6 0x37245438a811962035c0a18b11113a17643938a5d1362111461484750e8234b4290860303b21c4c53f8c3f028a12645be8dcf129e361c0618e311b9222f474e8a8b151e2a1c72d8b9502022b4470e40c3951a2a3c18384250ea219b40de84d70da22a5c27c8b1d190e103c0f885bf0c1618240a98615050d030635e8cff104102e62d4880707cd02a67608ec30f6626640cb404b80b633145d8804a813b24043e388e710622382035c5790b51018e54883070bf5018661f85af198a37ec025c0fb170a3542023ccc51b0605f42bc86ba80731f1c37980b8801f2a1c0078ad11511003e5298a8f001e00e4540804b14b22a1c5488047035222645468a7f153e2c9c381870d005e10b4030806300d61bd452c800f151e00e45408a91040606a409e802f03fa07243c1406b94fe24141ec844b03de0dda031c90504060f5401d827b06ee276409d84db0926036a030c42d047e09ba023ca910352098200ec2551779003e01c8a8100960074544800f15122a1c4738793143a142c451883104822a3c09e8a5918aa011c63f89ab135e0184547813d14b216441838a8d0b7a28fc3a8870d0d8e2b3c5284061874a043c67b4051951e0bec04e4047950e2a243c988e7143a1f1c119401d803a2a44529401d94a6315454780391502096409e8005198a221468a800b196611140258a591b922a1c0288063060e00746ef806110ae1f1c2bb8713093225d448080471d622c9c52687030e1a1c44528802f0a9630d4718806b150e2b4470e854b005e215c6ef8cb3088a2a041018dc91cb600ac4468b430afa0fb46ab8157032a38e427284b70152063c29b88bd19522ebc69e81708153240454387c7151e04f41018e5b074a027458a81fb1d3a161c06481931896166c5ea8b170a4d01ae3c181f1033a102420180fd00d60e9429e8417162a26fc39a8acf0b0e1e8c2078c4b1591011e48087c707be058451f812f064100765478063060e014401c8a8104b204f40028cc5110a345400582031966012c52c8dc9150e0bfc563859103f23a743e9827b04f20e4c22787831c622904204840301e61bf45938a4d0e061c343888a51005e030407e8c351b4229fc61f8215177a16bc0c8806b17020074389841705d2011c70e8499015216f475880c280c733dc0254051951e00e45408259027a001466288851a2a002c65984450406012c52c8dc9150e0c0437e8b27149a1c343888a5100a22944388870d0e06293459386fd06022a3c01c8a8104b204f40028cc5110a345400582031966012c52c8dc9150e0bfc2c881f9005e3a741c980cf03762b1c1d68eb10fa609ec13c80631b421e0c7188a410812100c07e80f3018229fc61f819d177a16bc0c8806b17021c4c20b82e9093202a42db801d1c3a011c06140cf94a21c443868703149a2c9c0258a87151a16f44928a3f0d0a2c7407e8a170c2a03a424083cb020a1e8422e89bd115a02f2028cddf10ae33dc03085770e2612644ba802f15a2152c70e8e3101b206ec7588a870f8e215c6ef8a8f1966111454082031b92396c015888d16860fb465c8157032a03d40288301128a02744a58a6a80a33a740c98ec11d86014449c8937126a033a06cc1fd0f0606740f88223080601ac07e841701b20b8c1d281fb137e0324567821901e1033e1b289a70d5213d4135854103e50186543805b0b5e01846148c3f03f608e406440c38186373c67f8aa4818702fc6e48a8f1cb6040409280c905aa0b4c614819b09c1011e18682bb0b362e5456786570ee21604293401d950e239c3c980470ee60072054ca7f167602f427180cf04220e8c05440c1880610245208a8f027a2b1c13d802f04f236841d680630fa616441c982590406137c5f980e3081e16dc0198bbd0186112c060890702d221944ec4033920a12d4073803281eb2a3c4a089331d3a3b0c0c940ed83be0412059c6bd0366055c076403994a602cc5478a8714b22a440d4816b01662a440a88a870d022a2452c81a9009600e4547826101e905ae546826115122b420a8c0b3152206a40258039150e26c452c8151151a06d4544883d11ce1e4c3e3845508da24ec3c6838482a306dc0d28a87136205445478a9105f606a412e80f482a32a2441e88e70f26136422a8a168167315401cc03914a501565478a8d05e60fe401285b1074a31e415387c7120214f41d88ba50e6a0e2c3d6831d154100e601c804b14b22a1c02a818f037a09045448a8f152206a41308a8d014d024e5ea84ad06ed01560258055007102363d0844880ab2a1c02a81a7011a29645478a910352098467b408d95122874473851c80ab26c41e58475012500e601c8a52808f2a1c473879b11aa123430a4039950e012c4d881af00723a745488a8f00962964059818f117a05445468307008e24143af86fd164e2e8c2488212808f29fc61f81b11b92001466288851a2a002c0c885af0e26126424f808d15222a3c54683071d622a1c02582411c3a063c2d28a591cb619d407e8e310dfa075c29b8ba3008e29ac2218d3d0fd605ac02a41b183e203f433640b3950e012c4d880b3034e11d404940b3800a33144428d15016630fc0c885af0e2600e474e804b079606c4543804b079600e44d885a508be06ec67b41b19d6206c454389b10b4a287447388310a060b1418b88cb053106c670e8a87117a2e544d8889d047a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e00a8a89001e02745434015801e2a1c00f88470cf60054012843d126224bc1498901114100965478025150e007c423800f00da2404450402781761b240e88a3a804b2a3c5468005150e003c00f8015004e2a2c3a18e9f1b92331457a8c3f0b5e076c6588d8303222a0444e812b09321c9c36b8eb114fe2df433d8e5b058600a40178a87001e007c00a8027151619ec1618025150210c439385d9151a2bd442383ad07de013c476850d00f211dc623869307ba1d641f588fd013201445038566809f0014543800f003e00540138a8b1c622a3436b8a810e4e19ec16180290e863a7c6e48cc515ea30fc2d781db1962360c0c8889d025612647588a7f16fa396c61482630fd22b442bf8e1d1c2633fc02785350d0d00be6ef885715a21f644ba8e1d1852098c3f487f902de013c2728e3111fd00a65458a810bb222f41cf84750c960d0c2fa83530199009e54084310e4e176433d884700ae310c08e85a5125628940b682930c922282012cdc9000a3314543801f15ea30fc2d781db1962360c0c88a81113a04ac24c8eb1151a005453f8b7d001e396c68a88850176014c280822b15163a7c70e8c291b9e1d0c4a7857f1b0e15f433e80b319fe208200aca87003e211c0078015001a24044504015802a2a1c00f8847001e2a3c0368901114100565478dc9000a3314543801f15ea30fc2d781db150222740c88cb11b0604ac24c8a7f004e01a400a8a8d081a06a421286a118f233fc3dc87e90afe00bc10d8ba503fa0804718820700523a7c17a87430dae3ac45be800f1cb6140461485350afa00946ef885715a22d0c70e87db02ae355c0ca899b1c7213944d18ccb030a05d425284e91d8a29d45d7821d00ce04641cf4029950e2a0436b8a8f084a13ac02a4015803e2a1c54087270bb219ec423800f151616944d88143162217e40148431108e28944f48649002a01f2014c0950a4224044504027800a2a1c00f867b146e1d4454b800f15021c9c31085230a422a3442380951516009c3648af5187e16bc44e8cc5032232c46c1812b1a2a08ac3f48dc9110a29fc5be85011852253c6c3857d03b612642bf8e31005233fc4104029951a2a2c3a18e9f150e1b5c2a28a810e4e17647588dc91cb61af407c8157032a266c27289a3199606140ba87c715a214f42528e1d09d206cc7628e3914ea2ebc10e88bd073e11d4325822f005101465db83d2807332a45d6403381aa034c3eb401f951e00e4548801f0352003c5438005198a109403180510f02212c6ff8a7f187e22642d7819119fe2a0465886d7006607ac44e8d830f721fa460d8dc9198a30fc2d781db14fe2a4421281a90f0206440f584991d3e226454085d9113a32c467f8b7d147e212c71880631d5e2a1c72d850d0e0230a429a890115a21eac4e28c6f1c3a2bb445e8c190201014600f8063152200e40078a8715160f7c21682930066226453f890501ce13ba019c3df085a0a4c1ae8a810286176439389b117aa21b404986030066228452e85a10c92181c2944039803e2a340318a8e80672a040a186030e4e21b43088720803f2a440078a8718aa007c6bb84d7006600e4547842500a100e65488005150e003c00f803307f2372466288851a2a002c6bc8c3f032216bc389849914fe2df462a8d7709ae138c2de87510cda00bc5408cb1039608ac44e8a8f14ba3a7c6e78425058614346148e31129e361c01c8a870f8e0014543800f003e2a045488a8f084a17640198d7709ae16f40e0875118aa240423283210c9a07b447288eb017900e675780390152016411a805d01a616440f08ab4807337242ec8a87151e396c56889c50c7e387445e8100806728fc33688030b7a0704342875118aa2a2c1ef835d085a292430a83770526362c04884810d3a1a6447280a7017a1e444d58560803f1d443368c551522003c5438a8f084a007c1fc803300da014454b8c1b185900ce546801f1c622a1c002866d0ea2215c3a18eb1198a221468a800b001e372472d8a81196222742ec872714ba11143a08d2d102614342bb871314fe30fc6a88c2909322df44a78dcf1b0e15fc2be8033110a0014540889d198a32c422287411a2a003c2ec87271a5a19b44098d510ea229742868c2914fe2df461f894f1b0e37242bb87131b9e15f400584990afe14842918a8d003e38c45438c551522215c3a18eb11cb62c444d884750c0622f4061814d0442387411b822d041100ce74f80330d7a33fc4104033951e1f6c0ca8188803f2a345488a8f060e109400287510cda221462a8d15005e003c54380c9040601b409e8a5d19661f1c126809111de007c01581f103fa03f40678dff09be2fcc4248845165e16dc0198513007e00e200fce311b92001466288851a2a002c0078a87151e03243e3824d1852076402d8713093201b404888e71c3a2394336875114ba32cc545835d1d3a3ac462a8e5b003e37fc4248845149233fc19c8aa51b9e03046ff88451092292472388bd10f611fc5f985b709dd030608084d10ec228f45f980fd0b6e18b45ca846909dd007e662800b093229fc5be8c3f151e01b4101802f1cb609340488c29195223bc4738061003e38746e78d6d0cfa15fc080814f117a064c0d68b1f01820652067cc29198a29fc61f8b7d003e01842d487be81932a2c5488eb1000a33144428d1500161d443368c55001e) (ReplayFast.packedGroup 6 0x19f40b3899b00a600243d2803a80a7014c0d9866d1d3a2a2c39d8c3f0e32023c6148d3f07721ce41078cb319520cac59c83a10efe02ea01dcaef04762e9a01ace5b00d203ec3a88b7d150e003c0028cc51a7e377c42b87c712022b4470e806b153e031c4e287ab187e1cd42d781db006a29645298b27149a153404582fb072e051c5f28c2910960a945228dc90e6225d4041800f150e2f7424487ab138a058448087c7085a0f7c049886d064227f41dc85b30baa19546458bc70f0600ec4fb40839d3e020c33a8261053608942d9825b0c81020e6e487c712021eac39a8817102a2a7c61f8191138a031c6ef8e311a7e0ee453387231966048c0af814b1452384c6a6822513361fe42d9899311fe247427280d4806b003c0028a8700d61f1c0b080fb0ea2039c2e1810515160bec1cb809501f6003c543806b02c21f1c2e1810515160e5c1fc82fb0ea21c64006808f01ce24043d5873510362f742498a9f0c1e074401980cb016619d401a86a3175a00e4041803d11e60acc0ad83248167003c543806b153e039c3e3890101f605842e181050c1e2a2c17d81d10ea21c640478bdd09260ee41078ca900720f2401a81b90f5102563368719011e1f1c48087ab0e6a20544e28161018e0ee462d820f0e56048c6548a29012a2f542dc8641123a096c57d83fd064102564e28019044a2bec6cc408b8f8e24043d58735102a27140b080c7151610b40498bd50642317c64485a30fc61f740918a150ac101ae543800f15a2387442b8ddf1cb638c407d8751000a331469f8a8d1d621034183806b14b2294c5938a4d14a2098467f86750356111c1dc8a67041e1ca4391802b1852016c55181351a9a36ac1f681671b922d0c6ab81951c72139404a8743106602640458ca9009d02565458e9d1336017418680d680d72a34183840d150e003c5688e1d0f8e215c6ef8e5b1c6203ec3a88b7d000a331469f80e70e321cec2e18c29011e148c61f805b03b211646fd8975012a02cc0358845006a1f0c4368cff1a9a0ee439c8041041e36ac1f68ca902ce013c070406b8cda240407d800f150e039c3e382e7151a02cc3a18751081a170c04a8ddf10ae001439d8c2908b225d466281d9187e1c641838eb115a2387472d8e3116fa34fc1dc873917be32cc0a58d4d009e384c6e487f919fe01ac10440f180760aac5e240e1951a1d0c7588e1d150e215c6ef802b01e1013e7228e470efe22ec20a80e1009d02ce3a880fb151a10340078a8701ce1f1c2e180951bbe215c002873b185211644ba8cc51bf6076402d8c3f0e32148c7588ad11cb62df469f80b3108a21b467f8739154601046598d4d1b56372402a40b3801e00143a887190a462a1c3e385c301f62a3420680e7012a377c42b873b185211644ba8cc51bf630fc7588ad11c3a240472d8b7d05ce040474e8a8b10ae377c66288191b9219b439d8c3f0e3238c469f83b90e722f7c659817b163602ca080c7350f4621b40078d3f16fa00146628c2903b21ce4659814b1a9a3ac46ef8cff008236ac6e48054812b003c38c8523151a0c1c4808a870f8e19ec42384bd0772316c173801917be04641fc83970e8e1f5c3d289e7012a04045d341198cf6316c25e88470e32148c48087c715161e9450689e7012a2e9c0988a2f0b3a188c4698735191e1eb4717410f93fa1752082c42d06ed04062ce81311c5e28bc311874a81f7003c63d8a8081f323fc2cb8cdf1a9d03d60c18a8710ae1f1c4e289010f56058c0b38d81133622f447f84e5199611840c0807d062a062c53a8baf1c7237240d940d380e62a1c1ae87fd0cd21f1c4e289010f5636046e480d3138a3914723815f117a22c445c89831356205c41340d38cfa034a079c0131065036e06d82a509da29146d640f19b920262076ca8b072e0fe417d87c71a223234419884b18360acc1578251035604e459f8b091759036606c82a507c603b206cc40d0d422de406c40ed885e13b2073c24d10461f346fe40e3875a0c1c1308b7915dd036e351865101b30bdc4fb40d782be2ebc048cccb14ea26e404840b784520dea059c1d9029635347188cb91a9e014204cc67d168623fc6ab84e51c7202ca032c4e5151a3ac43a180b680a323fc2728ccb00a201945a1818101320db206ac74301aa0d8c71c8181175e07d403e40bb91fe02ea06accb319fe01aa059cbaf0165034e0b788ff0181033e4128cad09ca12dc02880d10411033647f84e51a2a014466586bd00ca37040c0809987420262064ce3909ca005a063ca510381030e52985c0816712dc57983c3016503064cd80bb89ca02de4d18ccb0167060404c40a996860172048c18b031a024204ecd051a7227da04cc18501230c5403ec4af14b2129203cc41d08c206042578315030a062c760833314e901b665684e51d3e266c7188e39002e20742978aed1d5e1ecc104406b9b0601045a180c680cf003c0028cc51bf629fc5be8c3f1a7e33fc020405191fe13940288e39182a355a031c08f0a1a2d1a02ecd4f1aae055c06281c680b3058450b853080af10f42e1822680ab360c7188e9d1bbe387402081171686053c4cd8053182a355a029ce311d3a2a2c0628e3909ca01460d18ccb1d8201940cc404f951a0d4c08c402f908e18e2014c1bb066d009654685bd01d9007e65280b7194a07140358244802b29fc61f8b7d129d)) (q (ReplayFast.packedGroup 6 0x24040078005198a2a1c00685e50bce17a4003806901f6013437a80091516008c2778c3f032201ac54680ab072e0fe42ec8cb317aa396c7188b7d1a7e2284047850d0a421be41498c290c2a027400087a70296116403386670f620064214865d1a9a01cc473811104be040c70e8cff04a205dc6e483c913fe19f40018075024e0b040a781b31c8a01b2004c00d150e17942f380090bde0dda004c0fb000e00342f285e717aa17a45438a8d0012038c52c84ef12022a341d6840d00d2013437a85e50bd22a1c450808f0a1a148437c82930c2a0274000865d023e03fc1888b8302162eb401c8beb02ca0a2c1514009809a01a4546806b075a103437a8259150e003c0048a53105a28340fc80b7158e150c089838b0f8e2de413a811f01fe04240b4815d02ca0d645c1810b16f60a3413f852111e62fbc32c83c8800f003c002800d0bb232cc2f285e717aa17a472d8e3101f609645be8a87198a34fc6ef88570f8e240456882e70266199c70e857703b623ac4768c2900222a7c0638bdd0f5630fc249860109121cd40a58cd9102e206c3ee854d1a9a0db40188dc90ff205045a1814f1aae065471c84e5096e0104015841f002e001c0bd819f1b9900ae545839707f20bec74f8be507160a9403c8baf1c8a05ec15582a9007a097c5e24011950e003c002800d0bca179c5ea87c71202199c4768c29198a04cc2bb8ad11c3a0b9c2ec8cb31cb638c407d8d3f151a3ac4183802f1d62003c002800d0bb232cc6628a870bca179c5ea87c71202199c4768c29026615dc5688e1d0dba0b9c42b8ddf1cb638c407d8b7d1a7e00d40088a590dd213bc22c86f9052630fc4ba87a317c2052c39a8d4d10321fe46e4814f197200ac614800f000a331469f88bd02f6168c584844319fe1aa44a28054805723fc27284b700a2034403380988023003c5438005001a17943e38035151a0c1c2068eb10bce2f54480866711da331409981db0aee2b4470e82e710ae377c2ec8e5b1c6203ec69f82611b9206ac015873119fe2d0c4ba8aa31aae353471c83ed19720e6c0a784e5096e00ec7588a8710ae39147238b991176166c02e8e9d10662f94027801101e100ee04c8baf01a20242017ca8b1d3e183c0e884f519fe2a8c09a8d4d007617942f38bd512021f1c36e85e90012294c24183e911061be403182c90f46110c4f489e1048e00ba01dc03b14b213bc5d6806700ea0fb403b814f018a00fa020cbdd0912180430d87ab12021f1c2f285e717aa01646f284ad021e0c8201fc99b00c900ee3a18a8710ae377c1308dc900561f4405440358f4a0fa2006c0fb00d21d44543800f006a013437a800d14b2294c07980e315162a3421683df00761ca41dc867915ed00ee480866d001e00146628c2903b2016c54380fb006a003452c8a5301c62a3402680690dea03cc54583df085a3abc74e8a51164e396c71882590ea22df469f83b914ce083c3918cb3016a014c09b87cd010638740208751001e001407d8035001a296452980e3151a014c5be806904b238c472d804d0dea29440798a8b1d3a3abc1dc8723164e299c6598139150e07e40d5878308161014526803b039a13dc01f8cc51852078c69f8dc90e620a6c3e68481016a083c0ec805b00e2212c2e98cff1546353406981c519ae2bf4077865f082e029454e87790de216a2038c00f000a331461481d900b6396c5438d3f11be2c5c4728a1b109e01c467f8aa31a9a034c0e28afd0b521fec1f3403b950e1f345bf87f1187e387401d40418cba22ac276824b15de34441d983f519fe2a8c0ff8d4d01a601040e28c3f01de066c289803f0149020e4188ddc80a730a40078005198a1d440068b2714ce32cc05a83b90e46076402d80fb006a296452980e3151a013403486f501e62a2c2168eaf1d3a294472d8e3116fa2a1c69f809306ee2f546db8cff1c3a2a8c0ff8d4d01a600ac02081c5053630fc04684a08077003c0028cc51852078c69f8dc90e6202d40ec814b1a9a034c67f8040801b01a407d8035009a1bd43a88a87001e039c38c873b011e1484291803b001a041454583f90116107c041891117d6014c33a886d00021974522842904be2cfc128802d07920abc62e81c303d1014e00787510e32023c39d8beb15160e5c1fc8069009a1bd41dc8739041e014c15282790496093c3b189f118ca13d44ec80cb02b2046a029ca8b072e0fe4034804d0dea096432e8a4513ee097c0818b3f04a2173c0bc8173005a0f24094809f00a5022e0798a8a8107003c0028a870ea21c6429085230076041454583f9001a023c39d80e700d203ec01a804d0dea1f1c4e287ab01da360404186750cee21b45ea854700021974522842904be2cfc2df825108ca084427a8039005a032c55781a1051223ca041c03501f601340078005150e1d4438c85210a4600ec0828ad11b9238740348a8b00d63abc74f800d0e76039c6148459198a076461f808f1cb638c45be8d3f07721ce41078cb31952052c1b7817b1a9a15fc709899b1346019c33e88ff09ca332c0c3807d030a0c5201dc0fb006a01340348a8d007601ae06d800901b1014e17182b9039d00ee74e8a8b001e001439d8a8701ce30a422c8cc51bf634fc61f8b7d01f600d40268a8d19fe01040ec805b1546353403983ad1d621d4438c852300d21bd472d8e3110ae2b4470e8dc90afa) (ReplayFast.packedGroup 6 0x373c0158ad11c3900ae68a8a8d0e8638c4015401d95a22a22006ceb11c8a391c5cc88bb0b36126c0068cff0085006e543801b15a2387200dc00f000a0004008801b1a7e331463d866d000e15dc23c8d4d150e179c2f284ef14fe2df461f80df150209640048a8d060e17a46e48e5b18aa221468a801d1d3a03441cb807f083e0084718802a803b2a1c00780050022179c2f284ef187e34fc0008cc518f619b4003857708f2353454080091b92221406f8c2914fe2df468a804b194a15f465981170036002c398857f1d62396c0188e451c8e2e6445d859b09360072018c16f133638c4066402b9852012c652857d198a045c00587310afe3ac40a782090366331c67f817c80432a0405f87bb073e041c0518176803b16a46e0800c8037179c2f28bd50cda28dc44b852109ba1b94457869b165d00460078d3f000200146628db31852076423c8d4d18f632cc222805b09462a341838e5b18aa2a044428d150022294c6e4857f003620c45448e1d1c6200bc33e814f003a2a2c74f81d113360e7c47f8064803b006c4188e1d001e34fc0008005198a36cc61481d908f2353463d8cb3088a016c2518a8100122a340088a591b9215fc5298307075a2bbc13c8a891c623454442884b005e19f40a7825916b61f4c5288b270cda1d441dc872b0e4636e47588e5b18aa2a1c2a5801d1d3a034404d83f30eea01bc0448409175602bc47f84e509ce268c0c0807d062a06145798baf1c7206cc663802b037e008200eca8710ae003c00280010022294c63d801b106238c470e8d3f198a36cc61481d908f23534659844500b6128c6e4857f1d62396c442857d02c6053c4cd801d001a268c6638181005601f459e8b39062a1dfc0fb402f994a33fc552401d9cb6006c4188e1d001e34fc0008005198a36cc61481d908f2353463d8cb3088a016c2518009002237242bf8a531c62053c4cd8a510cda1d441dc872b0e463ac44428a8707420c34015815f198e23fc35e84e50005006e00780011b6631ec5408009151a004452c8307075a2bbc13d8279164e294c3368db918aa2a1c00d8a8d060e00241d6800f000231ec540801114b22bbc3e9866d0ea20ee4395872318aa2a1c00e8a89114e239c3c98a1d18060394295401b9516026c009802f151a2a2c54083070c1e07441fc82a700362ddc02f86ff19521ddc016402f95a22a2200ec00f000a000463d8a8104b234fc6628db31852076423c8d4d1966111402d84a300122a340088a591b9215fc18383ad15de09e45288b2714a602d4336875107721cac3918db91d62396c62a88851a2a2a1c42b890118e20b9c2a58c5f050a387447284d100423544652802b198e003474e809b07f20a9c044806f127e0fcc0868ca9168e102400e802c8057003c002800118f632cc6628db3185202d468a8cff1ab5008658f80b907ce008451586d3142a17c44d08d528023003c69f8001000a33146d98c2903b211e46a68c7b1966111402d84a30cda1d445408a8d1d62396c62a88851a2a2a1c39d8bdb0e3229fc61f852116fa012c65280730022215c3a1802b108e20c44688845118a2f5470e80ad0b6e10d43688dc919fe011c663800d1d3e25244a0802e80572a1c018802b151a003c3368751060e31ec5408db30e7629fc1398db91952183c0e88777005900c65688a88805f07cc5af402b950e00ac000800f0cda00145ed87510e32148444b8a8718f632cc69f8db30e7629fc5be8c3f04e60ee43958723150236e46548dc918523ac472d87510cda1f1c4808ad10032238470e88e51c620284222805b094633140ec84791a9a221468a804b194a01cc33e814f0172370435e80cf02be05ec4df830e80572b445444011801e00140008c7b1966111469f8db31852016c2518cc503b211e46a688850e7629fc5be8d15187e012c65280730ea21c64290866d17b62a047588e5b18aa2a2c74e8011108e20c44688845118a2f5470e80ad186a1b446e4854519fe011c663800d1d862e54499893703e50046000800f0cda00145ed87510e32148454588971d3a31ec65984451a7e36cc614805b094633140ec84791a9a221439d8a7f16fa345461f804b194a01cc13983b90e562a046dc8eb11cb62a1c42b87c712022b444708a891c3a239465480191ada37240068dc1014202e2006c1831a9e1af40d98157018a0302004c00f00022a1c3e38c550ea2002400885e70bca00345ea84ad0b86317c1d28a4d14a223944df861d0179004600489010f8e31543a8866d07723624391872b14a2004458a89bf006200444df8b1512021f1c62a866d005612042c380fd14562224454402b909224043e3866d00562f5440a85b7005d00c662f88e5159e2a7451580fd165e161c26e8c4b005500be2ee8734801324043e387510cda2c9c2908523001a0bb41dc872b0012272c4df802b11ca2054470873517aa222c4448330805731543a8866d159e2a740568a2b0f4603f406e401192021f1c62a866d074a063c0de80fd09f228ac3118b070e6a123c3d1882e801b24043e387510cda29243d187350fbe2c7430e861b050d00262918521164e24043e38c550cda0e943b080fd09ae1b445158c870c46304a000ca8f000229fc248851b06ad001e2d785d1187d00060008a89150e2b42001cccb1372060403e8315030a062c7608ec3166a29d457880848003))) (q (q (ReplayFast.packedGroup 5 0x32940398c550bd202ac74f8e5b1c6203d2009ca8911ce20c400985e5149218543c4866711022c32009ca891062239c36680c70ea219b41dc872b0d361a74022886f094e077a008c00f000a00040018d7914fe2df461f88851a2a34fc6638cff02f9002e0078005000231ec65984451a7e000c6bc8c3f0b5e128c662819108f235344428a7f16fa34540048a87000e2a2c17d800d00fe04546148061194a01cc62a85e9150209641cb841f00421a142f286150bce2f5401180ab07f23a7c3368a3f01fa15143a885bd163a1b546bb84e31cb6183c0e88033024237242be8e31029a266c0088e1d1ac6307c04780810015004672d8d4f0022372468a81b31b822cf410f401191fe0322006c00f000a2a1c0008003000e2a2c1fc8c7b15020e5c17d8d7914fe0024026866d147e03f42de8751001a02245a082730026026c27688ab049e0994563838d166e147c193400d950e00345688e1c801b003c0028001000635e453f866d18f62a046dc8db31952221469f8b7d1a2a30a40308ca5198a30fc0c884791a9a32cc3a885bd163a0ee467f8047198e060c22285af094601cc3668c55018e1cac11880c3150e001c54583f9072e0bec74f8a3f01fa151436a8d7709c6396c0048d4f02de266c006803311921f5c6e48ab70366021c71880c51c720ae42728325002e055417f400d801e001400080031af229fc63d8a811b66221469f8c29196630fc68a875119fe011c66384450b5e128c662819108f235345be8061194a01cc62a80c3150e001c5458e9f1cb63abc71880f4801700cc46487d7156e0afc04340078ea219b42de8b1d0d9a1a146bb8a3f018e31541ae842d07be0414074861514920a4c24080a70f42117443e8881000e1dbc2f5400780520092001ca8f150e00740078005198a00044428d151a7e31ec540800900222a3418385e91b92179c2f28e5b18aa19b45438007000a00442f385e517aa2a1c3e381330006003c00088851a2a34fc017400380062b4470e400380222a1c2f385e500362c9c00187d51851000e0078005000231ec540800900222a3418385e91b9234fc6628a870bce17945ea801b0f8e04cc2bb84791a9a19f44428d1500161cc42bf80231d3a29445938a531d62396c65980b5001a05bc4cd802b1cb6003c69f8001000a331454381330aee11e46a6867d110a345400587310afe05bc4cd835d0012315463d8cb31d823b0c57880b100060e84442800f000a331469f86bd198e00543ff82428007355c06284e51c62000a015c9a3030201f418a81851996139471888fe800f2a2c30781d100fe008c05580eb073e045400384ef185215dc61f806108f2) (ReplayFast.packedGroup 4 0x1e0078d3f000a008461480970002202c0088a870f8e00ec00f8031151e006c53f8b7d005232cc66281d9187e052c6a688571bbe0c4c01989751cb638740038e9f15160fb401c899b003a00d44808009151a003400c84e5004e031459e807719fe121a008c001062604fc0a4803e800f0c4c4058011003e001c0154015950e005404b403f950e0a4c009401d90162a1c3e3801c8077003c375400d9d3e2a2c5468eb10e86003201cce1d1c62053a009c7c70025005647b8014801b268c0f2800c806b002c40584fa8003000404b4033801e116404b40318016202c67240218016003c4168a90801b0084006817e805f011c03d402b803e1aca014c00f18f50086010807c801f003c04b402599fe2a0c0028cc503b9008e67f8a83000a33142234021801a0cf2003c0071521007e51b8a90803b015c548401b97222a4200bcaf51521005634b8a908027120c5484011941a2a42006c09700022a0a005c001012d00264238a90800f279c42a811c800b001404b40039966007c5404001801e001400087510cda2a1c62a80030b7a35dc3428b1d00262a3c543800715a23872003c00f000a00040018d7914fe31ec5408009001a2a1c0038a8b05f601fc08a8c290022002c7578cb3088a34fc61f85af094633140c884791a9a22145be8d1500c2)) (q (ReplayFast.packedGroup 3 0x116c01880150059001e68a800d005e0e7c6638e13030603e40034031812e29fc1cb8a8d0b96116c27a803d195201245f5820b041a0bac174892d069e056c0968256805300a45414013801e1baa003c031000d00160028a828017002c009400d8016003200ac00b0029007e005801e8063002c08e402b80160752013c00b0aa1005e00580168013002c004401d80160c4a00dc80b0017002c54140198f8229f2008c00f1a7e3724398400789ca001a006c80b003e03da000c00115122b44543400789ce0032000c097001e00044058011150e1f1c002801b187e33140108c29005232cc05a888500b634fc0038cff0005) (q (ReplayFast.packedGroup 2 0x2c04b8005150600846628a871cb62a3c70e8cff004a00440078d3f004630a401b8aa31a9a38c40098017003230fc1cb801b05860024544801d0a4614840158027151a172c0148cb3003e22140018073000e2a0c0108a87151e004c00b8a89003a006c16183970a42148c0158027151a172c0478a7f0002) (ReplayFast.packedGroup 1 0x54180011516007400185230a4200aa001c01d00162a1a000c00115a22a1a000c01d150e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008808000088080000000000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008808000088080000000000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008808000088080000000000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 175, 183, 187, 207, 215, 219, 234] 0x40008808000088080000000000000000000044010000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
