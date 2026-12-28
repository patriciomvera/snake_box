import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1438d6)) (leaf 0x1141b3)) (.fork (leaf 0x1c218428821) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x2023846e861)) (.fork (leaf 0x15a24446885) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1706d929e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f43c841) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762b45588b) (leaf 0x12964b494)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1488e0)) (leaf 0x1101b9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15229c14827))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de39c718a7)) (.fork (leaf 0x16a2744a893) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1131a5) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18c7112ae)) (leaf 0x1151c5)) (.fork (leaf 0x1ee1e43b837) (leaf 0x119882))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x10f1dd)) (.fork (leaf 0x12e23c43883) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x14d69328a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd219431825) (leaf 0xd212414809))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d639c71863)) (.fork (leaf 0x340580a012223044010) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1e2384688cd)) (.fork (leaf 0x10817b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc748b9)) (.fork (leaf 0x15a29451885) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e6f52a6)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21d42a835) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14a25442883) (leaf 0x12581a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1fe3dc778df)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1626bd296)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1ac3184b) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13e2644b817) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xced96242))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023f47d87d)) (.fork (leaf 0x1722c4548a5) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b2344648c5)) (.fork (leaf 0x1f21e43b869) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1be27c4b88f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x19226448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x42004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 58 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 84 [82, 88, 92] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x148e8a288)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x15a2744680d) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x112a23)) (.fork (leaf 0x1c629c51883) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1776e72a2)) (leaf 0x1171bf)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23b45686d)) (.fork (leaf 0x1762744d81b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x11621441803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x108159) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x15b6af55c)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1d21e434849) (leaf 0xc216428849))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fe2043f86f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ce2a453827) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2b7)) (leaf 0x1ce32463847)) (.fork (leaf 0x1021e43b875) (leaf 0x11a804))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4688b1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6785f)) (.fork (leaf 0x15226444887) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x2023f47c8f1)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 52 [60, 36, 116] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1478de)) (leaf 0x1722d454899)) (.fork (leaf 0xee1a433863) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1021f43a86d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f23d45c879)) (.fork (leaf 0x1ca2a452885) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1857032aa)) (leaf 0x19231442845)) (.fork (leaf 0x108175) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc5786f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x3105209411821441004) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1622b44682d) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1696cb29a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722644b895) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d22a444829) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f22043c869) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6e861)) (.fork (leaf 0x19623c45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xc3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 74, 92] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x146685286)) (leaf 0x1ea2d459835)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x107131) (leaf 0x1c234450861)) (.fork (leaf 0x19a27446885) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x173ee02a0)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1151d9)) (.fork (leaf 0x12621c42883) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a2ac4582b) (leaf 0x12a64d498)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1576a754c)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf21a432849) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15229c51827) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x18ff182b0)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xee19c2b837) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1e23bc748b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x18e25c47887) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 63 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14fe9828c)) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19431825) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e234464891)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x181efc2a8)) (leaf 0x19a32462845)) (.fork (leaf 0xfa1d42a835) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x11519b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x18a25446885) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1622b45288d) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x165ec4298)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xde1ac3182b) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a454869)) (.fork (leaf 0x16e2644b817) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd0599244))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1722c454829) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1f22043c875) (leaf 0xb7567236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x116a2b)) (.fork (leaf 0x11e23445883) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x5a034)) (.fork (leaf 0x1e2304588a9) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1458da)) (leaf 0x17e2e45b837)) (.fork (leaf 0x1c61ac31823) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x760d419813) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1a22444788d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x17aeee2a4)) (leaf 0x1822fc50841)) (.fork (leaf 0xfa1e43a855) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x17626c4988b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11a22442883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1da2c4568ab) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x15eeb6294)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x105169) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13225c49887) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1141fb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2bf)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1021e43b869) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xce12423807) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x15226444885) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x2023f4708c1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(start h 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x153ea053e)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xde19c31827) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c718c7)) (.fork (leaf 0x13a2644a893) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fa2043e85d) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23a45c879)) (.fork (leaf 0x1ca2b452885) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x188f0a612)) (leaf 0x1ca35462885)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746689d)) (.fork (leaf 0x11e22443883) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1da2b45282d) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x16ced229c)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfa1b43284d) (leaf 0x15a29446885))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1722844c895) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021fc3c861) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x15e2b45582b) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1151cb)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x11c808))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1c22844e821) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c68861)) (.fork (leaf 0x15a23445885) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc216428821) (leaf 0x73)) (.fork (leaf 0x16a2cc51893) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 46 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(prev h 61 7 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 36 1 4 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x145683286)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0x380400610bc16028020) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x104131) (leaf 0x1c2364688a1)) (.fork (leaf 0x19a2744888d) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1f43d85b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c629c528a3) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x150870)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10c16d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1b23244c859)) (.fork (leaf 0x2022043e841) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x129e4c496)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x156ea654a)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21a433829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a2644a885) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1b235469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f63746c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x158880)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x18e23c43883) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 42 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 47 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x1468dc)) (leaf 0x1822e45b899)) (.fork (leaf 0xda19431825) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d638c51863)) (.fork (leaf 0x1a626c4a893) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e234466851)) (.fork (leaf 0x1fa2043e87b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0x1548f8)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ea1e43a835) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1e23bc738af)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14a25444885) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61bc35863) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13225c43817) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1722a452829) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462849)) (.fork (leaf 0x1021e43a869) (leaf 0x11b806))) (.fork (.fork (leaf 0xb214424847) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x15226444809) (leaf 0x128820))) (.fork (.fork (leaf 0x10aa13) (leaf 0x4e01c)) (.fork (leaf 0x1e22c456891) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 84 [82, 92, 20] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 36] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x149e8c288)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1c61ac33863) (leaf 0x9211404805))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4780f) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1161f7)) (.fork (leaf 0x1c62ac51883) (leaf 0x11662526c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1528f4)) (leaf 0x2023045f8b9)) (.fork (leaf 0x10c16f) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1b634c6589b)) (.fork (leaf 0x12621441803) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1622b4558a5) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x14a8e4)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fe2043f83f) (leaf 0x121812))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10f1fb)) (.fork (leaf 0x16e2bc53827) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2bb)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21dc3a859) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4688b1)) (.fork (leaf 0x14227c4d88f) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13224444885) (leaf 0x12781e))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x2023f4788e1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(start h 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x15369f28e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xee1bc33863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ae35469853)) (.fork (leaf 0x1fa2043e875) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023e45c879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1887092ac)) (leaf 0x1ca33462885)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2744d895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1da2b45288d) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x14e8ec)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x19231444885))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3e861) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0x1f21e434859) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x19216424809) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c23045089d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6c861)) (.fork (leaf 0x19626c4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x6604c)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 46 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1448d8)) (leaf 0x1722d452835)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x10b131) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x15a2344280d) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x151872)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1de1fc3784f) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1762744d88b) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x10e21441803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1762ac5182b) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x157ea854e)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219424829) (leaf 0xda19426845))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2644a885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ea354698c5)) (.fork (leaf 0x1fe2043f877) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2a453827) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2b3)) (leaf 0x1ae32463847)) (.fork (leaf 0x106a0b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc688b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6b85f)) (.fork (leaf 0x13222443885) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x2023fc788e1)) (.fork (leaf 0x17e2c45788f) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(bitC h 23 0 5 (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x150e9a28c)) (leaf 0x1822e45a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a625c49883) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1e238468891)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f23d474879)) (.fork (leaf 0x16a2a452885) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1558fa)) (leaf 0x1aa32462885)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1422744d895) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x18a2944a885) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1622b45282d) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d8ea)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac3182b) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1422644b895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1b235c64899)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd159b244))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722a444829) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1f21e43a859) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1422744c891) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15623c4688b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x60040)) (.fork (leaf 0x1e22c454891) (leaf 0x13e6754e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [92, 68, 20] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14c69128a)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xea1a432863) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x1a224447889) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c2344668c9)) (.fork (leaf 0x102a03) (leaf 0xc057923a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x15229451885) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1538f6)) (leaf 0x1822e450841)) (.fork (leaf 0xf21d432855) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23bc758af)) (.fork (leaf 0x17626c4581b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1c23746d89d)) (.fork (leaf 0x18a23442883) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x14b8e6)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xde1b435863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394648a9)) (.fork (leaf 0x13225c49817) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1be35c69897)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1131a7) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d2324638c5)) (.fork (leaf 0x1f22043c877) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13222442809) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1546a1540)) (leaf 0x1f22e454899)) (.fork (leaf 0xee19c31827) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae34c49853)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ca2d452885) (leaf 0x11e635468))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1578fe)) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xf21dc33837) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x1ba2744d81d) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x14e23c44887) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14f8ee)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1942682d) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23846c899)) (.fork (leaf 0x1021fc30841) (leaf 0x123896))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3446688d)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1141f5)) (.fork (leaf 0x1c230450899) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c2374688a1)) (.fork (leaf 0x19a2744688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1c220430859) (leaf 0x7c078)) (.fork (leaf 0x1762cc51893) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 46 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x144e82286)) (leaf 0x1722d4598a5)) (.fork (leaf 0x380400610b816028020) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1c237450861)) (.fork (leaf 0x15a2744888d) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1f43d86b) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1101a1) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1706d95b0)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10616d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13e2744d893) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f236464899)) (.fork (leaf 0x1021f430841) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x156ea6290)) (leaf 0x1111b9)) (.fork (leaf 0xf21a433849) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16a25449885) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1161a5) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c711620)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xb0559232))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3846f8db)) (.fork (leaf 0x14e23c43883) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 42 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 47 5 (by decide))⟩,(bitC h 27 1 2 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 62 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x14685c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1b432863) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ce38c51863)) (.fork (leaf 0x1a625c4a893) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e234466891)) (.fork (leaf 0x1021f43d875) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a29451885) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x154878)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ea1e43a855) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18a23444885) (leaf 0x12589a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1da2b45588d) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14c868)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23c474869)) (.fork (leaf 0x1ae2644b887) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee35c69897)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1d22e4548a5) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1f21e43b859) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xb212423845) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1922a44c889) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x4c018)) (.fork (leaf 0x1e2304588ad) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [60, 42, 122] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 84 [82, 92, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14968b288)) (leaf 0x16a2944a835)) (.fork (leaf 0x1c619431823) (leaf 0x5209404805))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x400708de1b836050060)) (.fork (leaf 0x19e23c4380f) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1141f7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0x108a0f) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c6989b)) (.fork (leaf 0x14624c42883) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1131ab) (leaf 0x12c6514a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x14a864)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d21e434829) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c648a9)) (.fork (leaf 0x1aa2744a885) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fe2043f85f) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16e29c51827) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2b9)) (leaf 0x19231c43847)) (.fork (leaf 0xf21dc3a869) (leaf 0x11a884))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19226444887) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x152e9e28e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219c31827) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1101d1)) (.fork (leaf 0x1021f43a85d) (leaf 0xc458123c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b452885) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x15687c)) (leaf 0x1aa33462885)) (.fork (leaf 0x10a175) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3105209411021441004) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2c45682d) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x14e86c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722844c897) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1021fc3e879) (leaf 0xd259d244))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023f46e87d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1f22043c859) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x15626c4788b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x64048)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 46 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [75, 80, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x144858)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x10a131) (leaf 0x20238450861)) (.fork (leaf 0x19a2b446885) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x173ee05be)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1de1fc37867) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13a26c4981b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x14621c42883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1d62b45582b) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x157ea8290)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf21a432829) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2644a815) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35469895)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18ff1862e)) (leaf 0x1ae32463887)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3185309611021c41006) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1622bc5388f) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 55 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x15069928c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xca18c22825) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a626c4b893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1e234464851)) (.fork (leaf 0x1fa1f43d875) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23d4748b9)) (.fork (leaf 0x15a2a452825) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x15587a)) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1942a835) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fe3c4778af)) (.fork (leaf 0x11719b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x18a23442805) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14d86a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0xf21d434865))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae2644b817) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c23646b899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1622a444829) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21d434859) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd214424845) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13623c4688b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x5d03a)) (.fork (leaf 0x1822c454831) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 66 [70, 98, 2] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14be9028a)) (leaf 0x1722dc53897)) (.fork (leaf 0xda1a432863) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1ce39471863)) (.fork (leaf 0x16224447889) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1e2384688cf)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x153876)) (leaf 0x1822e458841)) (.fork (leaf 0xfa1e43a835) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17626c4981b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3846e8db)) (.fork (leaf 0x12a23442883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1622b45582d) (leaf 0x12d6534a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14b866)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x107169) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16e2644b893) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1161fb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x63e)) (leaf 0x1ae31c43847)) (.fork (leaf 0x1021e43b859) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x17e27c4d88f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444885) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x2023e4788e1)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 44 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(finish h)⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1546a128e)) (leaf 0x1f23045c899)) (.fork (leaf 0xee19c31847) (leaf 0x10218420821))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x13225449885) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c69853)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xc6585308))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23645c879)) (.fork (leaf 0x15a29442825) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15787e)) (leaf 0x1ca31442845)) (.fork (leaf 0xf21dc33857) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1131ef)) (.fork (leaf 0x13a26c4681d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3746685d)) (.fork (leaf 0x12e23c44887) (leaf 0x12681c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2b44682d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f86e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22e44c895) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1c236464899)) (.fork (leaf 0x1021fc3c841) (leaf 0x123816))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1762b4558a3) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1181cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11c888))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10f1f5)) (.fork (leaf 0x1c22844c891) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746c8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x129822))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf3)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 46 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x145e84286)) (leaf 0x1722d459835)) (.fork (leaf 0x380400610bc17028020) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0x106131) (leaf 0x1c236468861)) (.fork (leaf 0x15a27446885) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1f43d83b) (leaf 0xbc571238))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c62ac528a3) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1736df2a0)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13a26c4988b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x1021e430841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1d62b45588b) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1576a7290)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd219c24829) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2744c895) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe2043f87b) (leaf 0x120890))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15229c51887) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x158900)) (leaf 0x19e32463847)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14e25c47887) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x14f69728c)) (leaf 0x1722dc54899)) (.fork (leaf 0xea19431845) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1a625449883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1e2384688c9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23dc5c879)) (.fork (leaf 0x15a2a452885) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1816fb2a8)) (leaf 0x19a32462885)) (.fork (leaf 0xfa1d432835) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23bc7386f)) (.fork (leaf 0x11219b) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x14a25446885) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1da2b45582d) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1656c3298)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1ac3184b) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a464869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x122894))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x15229444829) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b234464849)) (.fork (leaf 0x1021e43a859) (leaf 0x11b886))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1151df)) (.fork (leaf 0x19226444809) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x54028)) (.fork (leaf 0x1e22c456831) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 51 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x14585a)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x1c619c31823) (leaf 0x11221404805))) (.fork (.fork (leaf 0x760d419823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x12223c46889) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1181f7)) (.fork (leaf 0x1c62cc51883) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a6ed2a4)) (leaf 0x1822fc5c841)) (.fork (leaf 0xfa1e43a865) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1f636c6989b)) (.fork (leaf 0x14621441803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1622b45588d) (leaf 0x12ce524a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x15e6b5294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x121892))) (.fork (.fork (leaf 0xb215429845) (leaf 0x110a1f)) (.fork (leaf 0x16e29c43827) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x2bd)) (leaf 0x1ce35c63887)) (.fork (leaf 0x1f21e43b875) (leaf 0xb4561234))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2844f88f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19224444885) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1de2fc5788f) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(start h 6 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x153ea028e)) (leaf 0x1822e454899)) (.fork (leaf 0xde19c31847) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635469853)) (.fork (leaf 0x1fa2043e86d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23a46c8b9)) (.fork (leaf 0x16a2b452825) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x188f0a2ac)) (leaf 0x19a31442845)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2944682d) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x16c6d129c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22e44c897) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b235464899)) (.fork (leaf 0x1021fc3e841) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a23445885) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x70060)) (.fork (leaf 0x1762d459833) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 46 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 92, 108] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x148689288)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1c619c32863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x400708de1b034050060)) (.fork (leaf 0x19a2b44e88d) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x176ee62a2)) (leaf 0x1101bf)) (.fork (leaf 0x1de1fc3782f) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x14622c42883) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x105159) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x15aeae55a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21a424829) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225442815) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3785f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2a453887) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2b5)) (leaf 0x1ce32463887)) (.fork (leaf 0x10c177) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x19222443885) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x2023fc788c1)) (.fork (leaf 0x1de2c45788f) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x14785e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xde1a433863) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1e238468851)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a2a452825) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x184f022aa)) (leaf 0x1ca32462885)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1422744d88d) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x3105209411822042804) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1da2c45688d) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x168eca29a)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd618c2582b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f47a87d)) (.fork (leaf 0x1d22e454829) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1021e434859) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xd216428849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e899) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x43)) (.fork (leaf 0x1e22c454831) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [92, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x14ce9228a)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd219431845) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c51863)) (.fork (leaf 0x1a22c44888f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x17def42a6)) (leaf 0x2023045c841)) (.fork (leaf 0xf21d432835) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x11a21441805) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12de544a6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x161ebc296)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xf61b435863) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1d22e4548a7) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a232463889)) (.fork (leaf 0xf21dc34859) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226448889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x2023e478881)) (.fork (leaf 0x1622b454891) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 66 [65, 70, 2] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x148860)) (leaf 0x3703e0600b916c2d054038)) (.fork (leaf 0xce18c23827) (leaf 0x620b414825))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de39c718c7)) (.fork (leaf 0x13a25449885) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1b634c49853)) (.fork (leaf 0x1fa1f43685d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x18bf102ae)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xf21dc2b837) (leaf 0x119802))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1181ef)) (.fork (leaf 0x1ba2844e88d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x18e23c44887) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x16fed829e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22e450899) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f23846c859)) (.fork (leaf 0x1021f43c861) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2ac5182b) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346284d)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1161f5)) (.fork (leaf 0x1822844c821) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1c237468861)) (.fork (leaf 0x13a24446885) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x7f07e)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 92 [91, 90, 96, 84, 124, 28] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [80, 92, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3666b380d981b2071e3568be481b7368c06dcda101b7379c06dcde501b7348c06dcd2501b7036c0e3c6af17c9003e0dd800f801e378a0ddcdd50377062c6eb400f801e06ee0dc81bb802206ee6e881bb9ba606ee6dd81bb9b7a06ee0dd81c79ade071e6c681c7837e071e6d981c59b42071661a8da2837f364c6ce41bb9b7a06ee6dd81bb9aca06ee6198d66802306e4008c0111ae906e60dc81bb8386357a0dcc1b9037706f46a741b9830606e60dd8d3e801f0384007418381c2060e0dc8d2c81c303840c1c1851a3103860c180e180d603860db80e19a06038668280e199f2038667d80e199d6038666b80e199a2038660b8cd2801f003c070c1b901c306ec070c01101c3070c070c1bd01c336e4070cd9301c33674070cdb701c3368c070cda101c334b4070cd3f01c3353c070cd5f01c335d4070cd8d01c335bc070cd7101c33594070cd6701c33574070cd4d01c334f4070cd2b01c3348c070cd2501c303840dfc6b317c9004600881bf83863582008c011037f06f46a84011837600460088d40837706e40ddc1c51a6106e60dc81bb830a346a0dcc183037306fc684418380d6060e0dd8cec80d73394035c18319cd003e007806b9b26367a007c1b9001f0714007c011001f070c007c1bd001f0614007c1bb001f363c007cd91001f35ec007cd7d001f01ac007cd1b001f34c4007cd41001f3544007cd61001f35cc007cd75001f359c007cd5f001f353c007cd3f001f34b4007cd19001f003c0e3cced038f340c0e3ccfb038f19bc5f1400f99ca003e0078ce680d706fc035c1bb00d7341c035cd0900d733ec035cced00d701ac67341b98372071e0e181c7837a071e00881c7838a071e0c281c7837e071e0dd81c7836e071e6bb81c79af2071e6b281c79ac2071e6a881c79a82071e69781c79a62071e69181c79a36071e68381c79a12071e67c81c799de071e01481c799a2335a0e2c185038b071468e41859a2206160c28d128373070c0dcc1b91ac5070e6aa81c38006355a0dcc1bd037306e46a941bd9a8a06f60c38d46837300440dcc1b91a8500460e48011838a004669980119a6a004669180119a3a004668880118022344a0dcc1b9037b072469b41b9837a06e60dc8d20837b070c0dec1bd1a1d070e0e381c3838633da0e3c1cb038f071c67141cba1b2072e86b8cce839306e40e4c1c51a3d06e60de81b9837234320dec1c3037b06f467a41c3838e070e0e18ce0838f435c0e3d0d5199907160dc81c5837e342a0dcc1bd037306e467941bd838606f60de8cde838743540e1d0d3199506fe0dc81bf837633c20dcc1bd037306e466e41bda1a606f68688cc8837706e40ddc1b719b506e686881b9a19e331a0dbd0cf036f433466241b1836242420dad08f03632fe4846400b80163d5a0d7c00b1ea906b60058f528357002c7a841a980163d3a0cdcf4d00172fbc7a540098012002e634800a833300240cccc670015001e004800798ca002a002c005000f31740034197800a065e62d8006832300140c8cc59000d063e004818f987a002a001c005000730c400340018002000e6168002831b00040c6cc2b0005062e000818b9852000a0c3c001030f309c0014185800206166118002830700040c1cc1f000506065fd818197e2302a0bfcbf902ff2fbc604417d97e205f65fd8c0682f32fbc0bccbf9180905c6539800a82d729c4005416794de002a0afca6d001504fe535800a827b2914005413b9482002a09cca3f001504de51e800a826b28d400541339462002a098ca2f001504be516800a825b28a4005412b944e002a094c00b0253288c00441278016049e5108008824b002c092ca1f0011048e0058123943a0022090c00b0243286c004411f932e001a08ec995000d044e4c98006821f263c003410d9316001a085c963000d04264b08006820f257c003410592ba001a081c95b000d04064ac800681e3255c00340ef92a6001a076c94d000d03ae4a5800681d3252400340e7928e001a072c941000d038e00380e3927e001206fc00701bf24f400240dd800e037649d800481af001c06bc9390009035600380d5926e0012068c00701a324d400240cb922a000a063c913000503064868002817f242400140bd8fa6000a05cc715001502d6389800a81671c3c00540ad8e1a002a055c70b001502a6384800a814f1c1c00540a58dc6000a04ec6dd0005025636b8002812718d400340918c66001a047c631000d02363178006811718ac00340898c52001a043c625000d021630e80028107185c00140818be6000a03fc5ed000501f62e4800280e7171c00140718b8a000a037c5c3000501b62de800280d716ec001406988de0022033c46b00110196230800880c710fc00440618862002202fc42b00110176210800880b7002402dc4150015016600480598826002a02bc00900af1044005405580120156207800a80a70e8c002404d87420012025c39f0009011e1ce8004808b0e6c002404387320012020c397000900fe1c98004807b0dbc002403b86d2001201cc367000900de1b2800480670d6c0024031800a00c61aa8006805b0014016c353000d0096002802586a2001a011c00500470d340034021827a002200fc1370011007609780088033041400040178122001200ac0830009004e03e80008023017c000400f808a0002006c03b0001) (q (ReplayFast.packedGroup 6 0xe561c38402872717642d7434f97d20d3e107834e87232fa41c8c14b01910e3e7ac838f916e3d6a1c6c37b08090e16203838588060e161c0823886ff025c1bfc0a104710de65f28379865a0de607c83798142030a1bbcbbd17fd0dd65db8bfe86e70cb41b8c09b17c10dbe3778be486db12941b6c49b17050dae5fa836b86460dae60d832886d321cc1b4c20f17d50d9e0518367813208e61e58239879e05e2064c23917d1030e06180c9819205e21b2ca8f06cb248456e416982ea05a60b4817e82d71f040b5c7bd02d705ac133436197d20d86107823886bf0a441afc87517d50d765f6828686b72ff41adcbc906b72c0c59e435997fa0d665e88b3c86af230c1abc8cb062d0d564b6835592ee05f21a9cbed06a70454154435197ae0d465458b7c819f033c1a8c0d302f10d3e0a581e6869b05bc1a6c17318010d2e321834b8fea205a1a2cbe1068b16dc1a2cc750b610d0e53e8180867f0c7c5fa406397c2018e01a80638566018e00f806380c605fa19ecae1067b329c56e433b8da22f9219ccb450673145c5ff433794f22e12137c26f066f13045fe40fd81fa2f9219ac92517e90cce27c8bfc86632fd4198c2c5063d0cbe5fa832f86820cbe15c831e865b03d45f2432b850e0cae13e832b85120cae5ff832b97d60cae5a18bba864b2ffc192cb43064b21cc192cbc717750bde17b8bf2863b2f9418ec6cf063b31fc368431b8b020aa218ccaa106332a640c043178d0a0c5e3468c02857f2f9415fc2bf062f05f418bc6890d9d0c0e2fd83038c06300a180c60f05ff2a5c3de42fd97c20bf630482fd914e16ba17dcaa705f72a7c0c042f982a20be63978be685eb1e0c43441a183422f9a178ca8105e31e0c3df42af94c20abe1578be685c70b8c80242e185c2417a177c2e3200d0bb6171900885d30b8483042e58d1e1b32171cfff05c7065c80042e1a0b60b860cc905c84f71e0c13d42a18542407216fc2a1203d0b76150902085b740bc16dc3d920610b6657582d995da0b561188be885a72f9c169c1f5034d0b460cb8178859f001c21642cb90ce2faa15fc641057f19540be413f8f7a04fe3e3813f827e09ea15ecbe9057b126c11841a383462f9a069c69101a7034c5f542b385fa2fca158c7bd05631f1c158c13f05632a540c042af94c20abe53181a2855b001c156c47d08590aae4cd82ab934e05f2152cbe9054b083c0f342a1a02e0a860029018853f129414ecaf517d10a6e229829b94d22f9a14cc9a1053326d40be414597ce05160a2829982d2069a14ac83517d10a3e5ff828f97760a3e5dc828f817a0a3e0658c02851b042c146c105051b0a1c145cbb917fd09ee3bd818084f3182448042778bee1b4208bc11704ef1bcc5f24275820a05f2139c9c302f909c63be82718f0e0602137cb0504df131c5ff426d94ce09b64938ad884d30ef4134c3b904d32f94134c60f17e9099e39a82678e3e0602130c49b04c312945c2425d8e52097638d818084b706640bf4259870609661be817884af2a8412bca4915c1094e11b8be884a3432c86d424fa192436a000c0011fb1092e0008fd6849300047ea424780023f4a0c6c18d1d19090e0c68e8a847706347444233831a3a1a117c18d1d0908b60c68e82801f003c70d40d981b2381a114c0d91c09089606c8e02843f0364700421d81b237fa0ddc1bb1bc1086e0dd8dde843306ec6ee42178376376a106c1bb1bb100460088dce841700446e641b9837236c2104c1b91b5d060e0c18d86840f060c6c241cb839635aa102c1cb1ad1070e0e18d5a8407070c6ac41bd837a352a100c1bd1a9103860708d3a81b7036c69441fd81b6349a0c2c1851a2d07ee0c28d1480d701ac67541f980d633a20dbc1b719b107de0db8cd683e3433466141ef97f62be20f6cbf1117d07ae5fc851a83d32fbc16541e784762fa20d3c1a717cd079648c81e595522b8a0f1c5db17c100de2018037806e101a0f0cbeb03c31a3c0f0cb4910c507765fa81dd874e0776185832883b72fc40edcbe103b72fd40edc2c91179074e3a481d38ea206020e7cbf3039f0ae40e7c34105ed073649081cd951e2b620e4c007039311e40e4c4a7085906fe5a18b8080033f34000c0011f9d063673f818d831a3a02008c1b9002336d4008c011037d06e60c181b983720722008c1b9002300446c641838396060e0c18d6c8373060c0dcc1b91ae1072e6b281cb9ace027e04f81cb97ca072e3258be2813f027c0e5cbe10397193c5f141c99b1207266c98d9a8307060c0e4c1c31ab9060e0c181c9837a35320c1c0e10307060c69e40e181b603860708d2a81b7348c06dcd2500ef01dc06dc61117c901de03b80db8c1a2f82007c0d9001f003c70440d99bf603660c78dfc801f003c06cc01101b306e406ccdf701b3379c06ccd9301b3036406dcd9d01b7362c06dcd8d01b735f406dcd6f01b7359c06dc66d17c503660dd80d9801e036607080d9830603660de80d9837203660e180d99bee03666c980d99bf203666f080d9838e03666e680d99b66036606d80d99a56036669e80d981b207266a681c99aba35c20e3cde7038f37940e3cdbb038f30e46de40d981c203660c180d9837a03660e180d99bce03666f280d99b6603666da80d99b4203666d180d99b3603666c480d981b6036669580d99a7a03666a680d99aba03666b680d99aca) (ReplayFast.packedGroup 6 0x1ae0358cfe8827104c749448b88263a52244c4131d2d121e7758eee890b3bac77844839dd63bb2240cf131e2d11f67898f1888f73c4c78a428185023c9a237c2811e5111b61408f24882310447fc43bf877e40a2207c40f20ad1006200906687f70fec83743f387e6425a1f8c3f1213d0fd61fa90ae88d7104c74c446988263a6a233ceeb1de511967758ef488c73bac77b44619e263c6a22fcf131e3911767898f1e88b70a04795445985023cb222bc4111ff511562088ffc88a70efc8154451877e40b2220c40f20b110fe2009068887b0fec838443b88263a7221cc2811e5d10de1fa90b08023004470c443587e64262219c3f12141003e0078e32886320c45f3442f8f1610be3bf8180885b050c216c15502fd10ae457842b950e28ca214ca8b08531f8c56c442797d2109e0508252884b2ffc212c0ef084b03c45dc442389fa2ff2210c98517c5106e545841b8fce2b6206dcbe301b7323406d437397ca0dce03b83738c160dca118cbe90463027c118c6450463106c118441f86320f221c5c09f071510762ef841d8ba2300a1a4c9b90691105e03b841780f61b221c5c81307170594118413b827606021a4ca8917110c8634782ca861b2b64186ca590631022604482ca811b022c046c08d05950af639382bd8c0e1ef208dc11b17e9007615e801d803a094a175c0770f790ad604b817882370c8c08dc2eb0641039634480e58d1e05f206dcbfd01b70e2c06dc52b01b7149406dc4fd01b7036c072cbc301cb12e45ff40db9516036e5fe80db8716036e29580db8a4a036e27b80db88a2036e27e80db860a036e5f380db8a5a036e63880db8a5e036e2ac80db97fe036e13780db883a036e06d80e58fc2039656c80e5874a039619a80e59542039654c80e5872a039612e80e5822a03965f280e5860203963de80e580ee0396303830c81b731c406dc52501b714ac06dcbfd01b70e2c06dc30501b72f9c06dc4f701b7114406dc52f01b713f406dc55901b709bc06dc41d01b7036c072c40301cb0d24072cad901cb1fbc072c7e90635036e29680db882e036e29580db8a4a036e29780db97fa036e1c580db860a036e5f380db89fa036e27b80db8ab2036e5ff80db98e2036e13780db883a036e06d80e581ca046e08a811b82360ad65f282b593720ad64d182b597ea0ad61a082b5881a0ad602282b5807a0ad620f82b588420ad607782b582fa0ad600182b582f20ad615a84238846109603b831e88472f94211cbe308472f84211c64508471764211c33b0847023c211c5b708471cc4211c71d08471d84211c319074910865ff842197720a2220fcbf5083f01e4197441d97fe10764fa841d97720a2220dc15d17c1105e5fe84178716105e29584178a4a105e27b8417860a105e29684178a5e105e5b7841796ee105e5bc8416883316cc5f0441788a2105e5f384178fc2105e56c8417940e105e19a8417872a105e08a84178236105e5f2841797c6105e33d84178d92105603b84158c0e1056307830d865e2f82182cbfd060b113c27b420b8e56082e39282d483ef0c140fbc30d1801071e5f081c7805e071e6078034837709b45f941b78ef61f120c2c0cd02f1036e5c480db96fa036e5a2854081b3364c6cc400f801e004606c80118022036e0c180db8396036e0e180db837a036e07080db81b606160c281b780d606de67f81b799f606de0db81bb97ce06ee0dd81c797c2071e0288cf8837700440ddc1830377072c0ddc1c3037706f40ddc0e10377036c0ddc185037701ac0ddccff037733ec0ddcbe30377177467c41b7802206de0c181b7839606de0e181b7837a06de07081b781b606de0c281b780d606de67f81b799f606de67c81b78bca2f8a008c011036f06e40dbcd931b31004600881b79bea06de10d81b79be606de0e38dc880d701ac0dbc1b7037707c40ddccc1037732fc0ddc1f7037733440ddcc1119a500460dd80118022082e104820b9b46082e6d0820b841610566dd8415986a36f2209ce9108271f9c747428188260a065f58281882a0a065f682819e460a02209c413082f2ffc20bcf2311091056791835e88273c8c14944119fe610460c88ff4877f10441dfcbe5077f40941dfc3bf204510468128411937a408a207d053081f001c82a4401a0ca100614d906287f741ac1fdc00920d90fd685583f5a15a0fd61fa83f796962faa1fad0ad07eb0ce485543f3a1260fce1f983f597fa0fd614f909487e7424c1f9caed21290fc684d83f184de427207ac20f046d00ce5f2803381f200ce07a8033985e00ce2018033880e00ce01b803380660fc6023817887df3d641f7c8a91eb50fb67b983ed9eea0fb646983ed918e300a1f5c16903410f9e5f583e78d360f9e3fa82ca87cb00140be43e389fe0f8e25c839c87c342f486043df93722e021eecbfd07bb12f427d43db802e05e21eccbed07b3161c15443d397fa0f4e2bf83d282f705a40d2416d82da05ee0bd817e866b0d1c19a43d788f605fa1eacbe907ab08c41eac1e707ab12a41eac21302f10e562bf839487a7126c27b43c994c22b821e3cd7b078f19a46be43c18b0e2ff21b1c0a306c50ec670e83b18e9a387a1d2c29b15c10e8e5fa83a3920a0e8e651890287430eac1d0c3b702f10e7e2d78be0873b09bc1cb439b870e2ff214dca6305370a6c5fe4399830a036a1cbcbbb17fd))) (q (q (ReplayFast.packedGroup 6 0x960168025804a10065fe840184b20efe25f842287333e3c7d442ef9f1e3e92176cf5f1eed07ee7af8f7c835707ec0d541bd83f606f2106c20d0379087e75f8420840b3afc10241f983f23a9210ece3b1ca9085e71d8e5a8397384471141c39c2238a20d4c1c30395066e22f819b833606a60d481fb843a07ee20881fb881e07ee20081fb83f6085e1df82178732085e177821785da085e10b821e8857295c21542178306085a070c27d17d901ae03580e0840f01ac10340d980d6036227dc06b09f5117e035845e833701ac0cd41a980d606a210ec06b043910460358410881f01ac207440180d610020fdc06b03f50efe03583be873301ac1cc42ef80d60bba176c06b05d9087e035821e842f01ac10b418380d6060a249c9e911810b365ab89c08373124c16640d981b206e227dc0d91b55081e10384fa81c303846d344fb81c236b20c1c0e1030510de21b90b8891710dc85b41b1a10606c223dd08103610b7e16f907888d711ac83c42a1854211ea234c46908f51226150903a80033ed400044679f6a119a243cfb308cd12167c48f9c89073e1c7ce44819f123e7a22ecf871f3d002e0058f6e887f11747b7423b887e08ea22ac43f08a910f621e845488fb3ad476743fb9d6a3b420c6ce6503190ba673283fa801f003c726421b801e392a104c209043506e60dc82e881c303846cb446da17643020f8ccd303e10b8666982e085bb0b7483b4281850211b223dc281207911be14090368487090c81a446d848640e2070c0e11b01036607080d8886f42a421b43f5a14e0fd20d8d089036106d684381b485bf413416f446ba0960b7a150cfe9054111a67f382a080033f2c00044679f920002125cfc7049511967e2824a84933f0c12444639f820922123cfbf048d11867de824688bf117c7bc419b83363d8222fc19b1eb9002e7a4800a88bb3d1c00541af9e8a06ba22dcf43035d06b67a081ac88b33cfc0d641ab9e7a06aa22bcf3b035506a622b81a8837b3cdc0d4419b837a066a22bc1bd1e7108ee788823a88ab3c3c11d42339e1a08ca229cf0b046508be784822e88a33c1c117422d9e0a08b2220cf0304590876220821c841b3bfc10e41bd837a0832220c1bd1e0110fe7748462887b3b9c231443b9dca119221ccee308c910d6770846688673b7c23344219dba1212209cedb090910462088486840b3b5c24341bd837a0812208ced9037b06f475e440f9d8206f60de8ea2880306f4753418d9cf606321fdce7d0319080e73c820287ef39dc10142019cea08021f9ce73040107f673881fc87e339bc0fe41fb87e207ea0fcce6b03f506f60de81f887e339b40dec1bd1ca50efe72b81bd837a38e21ccce3d037b06f471042ef9c4a06f60de8e0e85db06f470942299be208a2112cdef0449087e176821e839737ac10f41bd837a072a176c1bd1bd9086e6e5821a85d3372410d42199b8a086210bc2e9042d070e6e08216837b06f40e142e99b8606f60de8da4830706f46d440d983060362103c20701b106f66ca81bd837a35fa035c06b0731093e862824e85c7431c12741f1997e07c2170ccc103e106c60d88432836b06d41f841b1836210d20dac1b507e50b7e16f843c85bb0b741fd42df85be10fa16ec2dd08010b7e16f82e885bb0b7417042dfa0a2110216ed04f081d0a86150845085030a04229424384860efa150c2e305b90a0614082de8487090c15042e385c64052140c2812025090e121901085c70fdc176428185020bba121c24305c50fde7f8845485033fbc22b42439fda10420cdcf35033508ee22e84388467117c22c422f88c2116a116c47d08dd08762408280841b11b4106cefd08f5081676a8482831b063421d4203848611a2100c23b08d507f6119848883f708bc24541f9882607e6734822c839737a410e41c39b7e0832070c0e1039506f60de820481c303840e141bd83f2080a070c0e1037907e610081f99a7207e60fe81f999fa07ea0f8c1f903e307c466a433986720fda1c4c389084310845f94251a186094612884fba17e13ee85e84fba17613ee12784fba18e13ee63990c487c70f8c5fe442b8e7210aa1b1c19106c50dce30783728463191c11844f981ea2fa21a5c34b17d10c6e18d8bec846f08dc5f444f784fe2fb2238c00908e113ce4358bea89e322845f6418b83161b92277c86317d513b64328bea89d713dc5fe44e997662ffa273c6cf17c900d601a8be0834b06945f3419f833e2f9a272cb3d17f9138e4348bea89c31b2c5f244dd801229da26dc0030c6d13660cc8a4689af065c4b244d591da2fca268c8f317e5133e0038a32846b08d45f444cd89f62ff2265c4ff17f913261548bec898f1b345f244c58d922f92261c5b717c103e607c8be489831a045f144bb902e2fa225ac77317cd03ee07d8be486470c8c5fa432986522fd2193c32717e903de07b8be4805f00bc5f04187830e1882259c8eb17e50d1e4748bf281670d1c059c34101672b64059ca5717e502b65f580ad815a02ce0598868896317745f140bd817a12c65518c02895f24045fa44ad924e2b92255c19112a1128e13e84a3850e127e5f5849f96862ffa24ec03f093b010c1b5449784fa125e143849797d6125e0df8bfe892b2aa424acaab18051246493849194ca2b62247cbfd091f15ec247c4b9084512364188be8863f01dc18fc60b063d) (ReplayFast.packedGroup 6 0x2f9230ac7810c2b1dd460145cb80ee172e30585cb8b960cb2309c2150595184628285408c1b20f45f1414f97d2053e24d80c8828305040a7c14f02fd0bbe23082ef848e086e2da82ee8413268c104cb491701071604f81c5902a169a007c011001f086c007ce37001f38d4007c00f038b38740e2cc411c3d036629880d981b207166de81c59b7607160e282088b6b3edc2dac5b51f711816805860587124032300d0750c032a3483940118022179630085e597c217962f2860597ce1816706860582b6382a300ce0d0c031cec70545e59c1617963958e0c8a632f8c298ccfb0a6333e4298c5310bcb17945f3400f9c5e003a104c4fb041116be05484ee8a7f14fc2d7c5af17e50be625382f88bff06942ffcc21034d033606685ff8d3617fe0bc85ff832e0aaa2fecc53099517de108817e8b3f1c745f0437184a60dc62cf8556859f35ec167c0b11af90b0e39382c386e2082a160cf5905830b0c7ad40b7858202de0b182ce815f02bc05bc0b702f10be60aa82f9889a0be22fac21d03f117ce04d82d48be32fd42f8c1790be30ebc2f8c30b064517be5f085ef857200ba2f6c83b09910c7e15d831e8bd72b042f5cb21072d14362868bfe8bd32a841cb409189da024604884e28bbf023c2efc0930595175e5f585d784f6138a2eac50b02fd173e54985cf827e173e390856e8b970f145fa45c98512172653c80ac8b8f0aec5f945c58292171610882348b871efc2e1cc8f0f8116ae30385ab8e661ef22d2c44b0b5505465f4815182a216922e0cbe50b83181c2e0c651098916fe0a3851a89133e14244cf9909133ebc244c4650913119c244cfe5091312242dfc4110b7f11ac2dfcf630b7f411c2dfc4570b7f11bc2dfc4410b7f3f8c2dfc4130b7f118c2dfcec30b7f3eac2dfcea90b7f3e542dfc3f10b7f3dfc2dfce590b7f3dd42dfcf730b7f23441f540ad894602b613e80ac827b26e409ec13d17e916f67ba85bd989e3dca2ddcf590b770b247ad45b997da0a1a2dbcda30b6f1a446d045478882151e72c85478826151e2a38ec2827b16dc1a040ad827602b6056813d865604f609e81808b6f163c2dbc9af080516d67d185b598aa3e822d9c7830b671dec2d9ca4b0b67295c0c045b197d216c60a982d48abb2fd42aec60b0ab916be7ac85af91623d6a2d6c1810b5b0c642d6ca4b15c50c5652b8315915e133a184cfa306133e84184c31506130c2460045ab888a05fa2d3cbe90b4f052c16a45a5992e12ea2d0c5a106e914462888bea8b4304dc145459d949a167652c818083a7387c0e9c1d31c390b5e7ba82d785ae3dca07ec07701fb163c2d040c381861672020c58500831ef4020c301008303f4020c04106e51686363832c8b3f0cb42cfcc3501fd005e07e8017865a005e00b83ae8b3b03f42cecc2501f50bae175832c808301041ed459b8302166e18c859b949a2b822ccc31915c1165e2488bf2875f0ebc2cbc3c302f1165625185958512155a09dc0ad0275164e48f858c86273e8c189c3131f41164642c87c08abb2fd42aec91d0ab9163e4de858f9376163e5f2858d87762fd22c5c5850b1701d42c5c73317c115de0ab857782a615de2bb87bc8857001c215458996862e12032c065064d161603b858583ae1ef22bdc4a3170915de3038be08ae302ec145456f94fe15be54981808adb2c0c2b6cb010adb03942b6c27b09d915ae58084e48ad33e8c2b4c30f1f41159e31f85678ca605f22b2cbff0acb0b2c2b2c4ed0acb02d4286416d9c3e05b60b68e1c84eb044c13a4563a05e158e8188563879a158e1e881788abb229c257455b97fe156e212835a8ab308542acc20f09dd155e10a8557841e0b2a2aac4950aab22041cb45539346154e4db855197ca15460be855181ca154631f833a8a9f128c5c1454d97fe153613f8bea8a9709f45f545498d261526345817c8a7b1a0c29e454787e23aa22a2cc490991150e23d848a8a7f3d6429fc2bb1eb506ce72881b38366393a29ec687180514e620d84c885f30adc167416185f205860b08be885ef2f9417bc607056719142624039856600e601c82f6885f2fcc217c607085f183c217cbe1085f2fd40e7c04f039d0fae72883eb885e393a0accc1302b305641f54533805a14ce2ec81a08a6333e4298c02d19f514be74f852f84423a8217dc65705f7197c0be4273a0fa09ce17d907a82ef387c0bbc1771c3902ee4e48272816302ec058c0b102f112c63e284b1836e12c2296c319073914ae054852b814e138a294c7210a531ce418c441f8e52107e38d841e84eb022c13a452782ea10b2292c3350a4b0d04292cad90a4b297c5f9452397c2148e20c852398f6130a28fca810a3f1e0c3e0451d914e147604f851d81360e7a28dc2110191146605c81808a2f0c64571451594f60602289d02f0a27117c81842ff8c160bfa288c1810a231fcc288c77b09c514360c0850d86321436580839688bf277c22f4509889a1426223817e8a0f41f4283caad20f5140e1ca8bf289ff102427fcc51080d13f648f8bf489631e0c0c0445f93b205f2022c04502f1108632c817c88233e14208cf810823121c208cf9908233e54208cfaf08233eac208c4650823118c208cfe508233f8c208c489082311bc208d04708d5103e074817c880310045f34015802a0952200c169034901460278be0805b0144016c4b117c1)) (q (ReplayFast.packedGroup 6 0x13be07284ef89e613be65084ee8b97181c2e5469984f61efa34ac4b117d51a4e52f8ad88cfb11fc5fa45a197ca16864de861c85030fbc14042dd8b422faa0d8c2dd036100460088e488c4f004472340d981b2189a33dc11717c5059639d816597c205960b2867b8e6e2fa208bc6ff022f045c5f6441f991e107a2f5c4a317d9033659985ea818b031406645cb8b962f920a8c14b02a115de0a585768b171f9c2c5415982b22f9a336c66d17d117fe4118be88b8b17145f445bf8b7e2fa2146c28905190be623c82f88b0b17fc5f345678fce16120b0cbf502c303540b0c0d102c305842b3c67d0acf2fa42b3c14b0acf05742b3cbe70acf2f842b3c5670cf719ec5f146918a161502345c4bf02f10c3665c830c8cf72f8433dc6090cf51a0e25e817e8d032b7c340ccb915b119fe3f984ba8a2b2a1428a467d97ea19f633e867f95e619fe5f6867f8692128a33ecbed0cfb2f0c33ecbff050d19ee459839288173e44205cf930817102c7c6467790e619da13cca8904f3247c13c4679951217b65e18b80888f2bac223c29d08450ff622783fd870e13aa1f7c53f07df0fbc5fa417582ea0ff622381a285270ff4149c3ff05270a4c2f6c7e70bdb1f8c26444a597ca129637884c4853b129414e429397aa0a4e1498be2853f155c0f3429385260a7e5fe829f853e17b654585ed87fa17b61ff85ed95da17b614385ed894617b614485ed971217b64f885ed93fe17b62f68679851619e6590841a853f20ec5f6429397c60a4e14f829397da0a4e37e829389e20a4e149867997fe19e61488679910a2faa14fc29f0cf32fa433cc2890cf309f433cc4a30cf30a1c33ccbff0cf30e1c33ccbf30cf32a2c33cc33d0cf3249c33ccaa10cf32a6433ccad90cf3295c288429f853e19e624d8679951615ea33bcbff052515765fa855d9356157233ac38717e518ce74f8633842a3a82061c0c317c9102e7c5840b8b7a0bb2073c0e709a90f2e31983cb87420f2e20583cb880e0f2e1e582588ce71354339cca30965189603b862580f61ef20adc15b019114760a580c88113026c044cbe10113182c28e4087810e02222d0c5a10c4b0a2c312c27b0c4b2c0c3124185818a0612338c24b0ce30a84338cfe30cdf118c337c2490cdf16d47d3415782a6055e0ab866f829619be17f8be08cdb084c11a440b881619b663084028cd31e54334c15b0cd30324334c2150cd3083c33343d187a219a61e6866988be19a600181788c4b13b4312c0910c49199e5f586679686138a017cbe1005f054c017c075005f013c017c2b9005f026c01741cf839e2fca13ccbf504f3229c13c41c5894a0712332c9af170114365ff850d979214322b2c5650ccb2f245ff466183ea132232fcbc70b11196e03b865b80f6196e03a865b8f7a196e39c8be0807713ac01dc03b09950b3e82482cf85b6090a069c4fb01a7081c069c0d3059d0b1625082c587060b161d982c5858a0d8a2fac0770beb181c31840cf9b46033e6d080cf8b6e033e0678bea84b70fac12dc1c104b508b6220822d845a17d677d85f5840a17d632685f481a7368c069c0d31b411966821862985ba41fa112c2250c5118c65f28631822a18c2164c2c917c11936728864d8f0a393a150cfe505430a84326c46f0c99195632a8f748caf19240be4101822604060be81018206040608084d88cab23447b9465393062f8a302c3a70c0b0f2c203449d97ea127624e860483db2fcc0f6cbf503db0aec0f645bb97d216ee0a985f28a7f16ec29fc53f17c1193e04c81788c9b411c235464b97d2192e399864b8ca212ea321ca4f0ad514be74f852f9d4214be29786438fee2faa0e0ce510383393c0e0c785038307045f542ab978a0aae14482ab89460aae13e82ab851a0aae5f582ab837e0aae04682aa86530dac194c32306530ca4321c0770c870e7c321c8b117c118fe25e84ca8c7b20c45f142f585120bd625182f584fa0bd628882f585ea2faa2e4ccb70b9118ee7ba863b919a3dca31bc387060918d623f84fc87cb19741f2463386fa18ce1e784048c630eec019462f84d20dca316c6890c5b1a3c1aa462b894a18ae24d8b7c87cb19ac1f2c3e5016118161d384068c03027c300c64704a512be2d88be088eb21cc23ac4b917fd0f5e23a83d681171314045c08b06750e8e14c84c6823b2fd408ec91f023b0e8c08ec4af023b0474300c8a302f9179649585e5924e100a298cbff0a632c0c298c9df0a632d0c1454489951612265e8848986321226573858888230cd4208c92108050ba630082e98c0a1042140c60505031804244419b8c0a0a020c6c5e5031b14c40cd400f801e0632114c00f05d101ae298806a840f14c410341838a62060a0e1c5e50385036606c822889f714c427d44698c0a11a20d5c5e5035714c40d542a18c0a0a8216fc60105bd072e2f281ca88d7180423542dd8c020b72237c60508dd090e3028242837b14c40dec5e5037918a62f28e148c4f179470b4011802238c22f9c5f317d10b0e16186278e4a2fa2056c2890159022e0458625821e05f2252caed094b12945fe415b8e76056e0ad8be08b332a2c2cc4623813e188e04d862389ce188e3788be28c432f9c310ca650c43178c25a461f8fce1f1230ecbe50c3b0394273461b8682186e19a83468c330a2430cc2870c33128c30cc28d0c2f2f0c5ff45538aa6) (ReplayFast.packedGroup 6 0x113c136cbf304db0a6c136c42304db2a2c136c33d04db2b64136c26d05ff0cd417fc91f05ff2fd417fc3bf05ff0e0c17fc71105ff0c9417fc4f105ff128c17fc32d05ff109c17fcb8105ff0ee417fc47305ff150417fc50b05ff019c17fc2ff08e30dac238c3af17c1109e550842789e2109e5f584278946109e5fa84279516109e5f48427884e11c623b847188e611c61d78471970a11c65f084718dee11c60a9847180ee11c631884718d7211c62ab80c8884f163c213cbf5084f2fa4213c42708e3054c238c36b08e30c2c238c17908e3193c33644278b1e109e278842797ea109e545842797e6109e5f4842797c2109e2ed8427875e109e0a5842785fe109e16a84278616109e04f84278a520ca21d7c529075f17d43de432d97fe0a1a192c445064b2fa4192c42d064b1694192c21101910bfe5f482ff82f20bfe1098390859322c4164402997d200a61078390800f1f8c003c00700532f8c014c4b900532ffc014cbc700531c3c014cc8900531c44014c4f1005320b4014c83700532f9c014c241005312e4014cbff00532f1c014c26f00532fac014cb4300530a2c014c325005312f4014c391005300a406442d387a2101a014ca8d00532f1c014cbe900530594014c42d005315dc014c157005306dc014c7bd00532fd4014c077005311cc014c589005306fc014c319005304ac014c42900530cd4014c9ed0c61001e5f180078972001e5ff8007978e001e38780078e22001e5f580079686001e416800797d2001e41b800797ce001e5458007800e00a60928029825200a62958029896200a62eb8029842a0e42003cbe3000f12e4003cbff000f2f1c003c26f000f1c3c003c4bd000f12fc003c711000f2fac003cb43000f0c94003cc89000f13c4003c82d000f2fa4003c837000f2f9c003ca8b000f109c003c211000f084c003c557000f0914003c215000f138c003c785000f00a4003c2d3000f001c17fc2ff065b0594196c577065b055c196c7bd065b2f94196cbf5065b01dc196c3af065b0cb408a42ff97d20bfe00382d485a72ffc169cbeb05a72d0c35d4007800e0b4e55682d382fe0b4e16982ff8e720bfe09882ff97c20bfe5c282ff97120bfe32782ff8a160bfe2c7854085a7027c169c7bd05a70b4c17fc09b05ff193c17fcbe505ff02e417fc6b905ff2fd417fcb8105ff0c2c17fc50b08e10b4e3de82d380ee0b4e5f082d38c0e0b4e17f82d397ca0b4e5fa82d381420b4e2f880b280532fa4014cbe70053052c014c1f500530b4c014c7a100531e94014c1df0053169c014c1a500531614014c5dd005300a428ec09f0a3b1c3428ecbf30a3b0e7c28ec8af17c1109e5f184278972109e5ff8427978e109e38784279912109e25e8427897e109e388842797d6109e41b84279516109e1378427864a109e416842797d2109e5f384278e26109e28e84268e272fa4389c5770191109e5ff842789e2109e5f4842797ca109e064842782b6109e213871384a61c4e216871382ae1c4e3de87138f8a1c4e04b8713955a1c4e5fa871380ee1c4e3c2871382f21c4e1d7871386161c4e238871380a61c4e07c81148e232f8c388cc890e2313c413e470f88ea1c3e5f582908e1b0a6c2cc470b8c0e1b5639c87bc81732f9405cc9b90da902ae05c80ab81561f12053c7bd014f029c3e047099fba1c2619a8fda8e0f0a24383c4a30515135e26b817c8dff09bc14546df889e1bfa11ec23d0dbf1b7c0f341bb8fce06ee22781ba8c8f191c16a470588e605fa37fc92717e51bee13786fb85361bee59184ca80cb019419f46f98dee1be663c84b08def1f0437bc7bd0def04c413d46db97ca1b6e26286db8db60c7237acb830deb32b45c246f3898a1bce074808a8bcb247c2f2c5e50de72fd41dc46eb8fce1bae3f184c88dd33dec374c4630dd33e5c7d546e585361b9659684ea8dc709f45f6454797d6151e77c85478c9a151a370c7f502f91b7e24d86df97fa1b7e41a8be28daf0ee436b45ef97222b82028c07700a3181c028c0510bdd1b765d186dd97421b760c584948db726d407246d997ce1b660b485848daf0d0420145cf97ce173e027869e8a070cd4281c9210a07247c281407580ea173e03d85cf97c2173e03b85cf8b9e1b5e32d86d784f61f02339c57917fd179e3398bf2893f12e424fc20f093d17762ee85e78bce1b5e5f086d7809e2fca36ac60f0989145655085158632145628a86d594aa2b62369cbfd0da7113c19946d195162e122a1cbff0a8711b42a1c5070a850ad621382b48d9f0e1c367cbf30d9f178c5f146618cc22fb2366ca870f8913a65ff84e9851613a665c84e8817b292c05e46cb807a0112364c08d02f91b164d1861c8d77175c35dcaa107391ab65f386ad83421ab60d386ad82861692079c07701e726f4079c0f309891aae13486ab877a13121eec3dd02fd1aa67c686a98b7a3e2a353c10306e91a963528bea878704d456e437997d60de60938379968e175a136cbd504d9030e5f280c386f2030e1d780c38786030e04b80c2817b1e0405ec615017b02f4353c91915bd0c865f5832196920c82352cb430d4b21cc16543bf97fa0efe1be83be8d471014351c03d07411a865f386a18bb61a862ee86a197e61a7e227819e8c9f028c327462f8c5e1ef208bc11717c519ee5f6867b8cf6198234dc04b064513be5f584ef84f6)))) (q (q (q (ReplayFast.packedGroup 6 0x21e0438586830b173c5f940fd95ce03f612b86f8810f021c07ecbfd01fb01ec07ecbed01fb2a2c07ecbd101fb1d0407ec09f01fb15f407ecbff01fb061407ec29d01fb0b6407ecae701fb059407ec0fd046f13e45f540fd97fe03f65f680fd822a03f65a180fd837e03f607e82378f7e08de3c182378ef608de144850c830b2a2c0c2c589030b2fac0c2cbed04f9021e5fe808780f6021e5f6808797a2021e3a0808797ce021e043818597fe15f2043cbe9010f027c043c1c5010f2a2c043cb85010f2d0c043c34f17d501ee3a0807b97d201ee04f807b8aba01ee5f1807b80f6021e2c080878ae6021e636808797fe021e11b80878ce6021e1b480878fc6089203dc07b010f0614043cbff010f2f8c043c55d010f1d04043c09f010f19cc043c7e3010f2a2c043c351010f0a9c043c35f010f0db4043cbeb010f0a94043c4f9010f0594043c29d010d0db65f4836d96860db60df836d84c20db607e836d88b20b521a8c7e306a319cc1a8c35f044901ee0c2807b97fe01ee2ae807b8e8201ee03d8be6844b322427841858aba15e207bcbf501ef3ee407bc309054103ae5258ada810f2a2c043c7e3010f0d44043c7bd010f03f4043c117010f0a9c278407b978e01ee5f4807b813e01ee0a5807b869e01ee2d3807b838a01ee0f3807b97d601ee250807b8dea01ee10a807b86d201ee5a1807b97ea01ee352807b86da01ee043807b80f603ae35b80eb8b1e03ae07580f7821e03de0be80f781ee06160cb81848433086411244ad924e12b6256869d82721a76268869d98ea12ca34bc569054115765fe855d90762f8a22cc1650f79115e5fa8457952e15720e5cbf303973be40e5c6270397390c0e5c6e903972fac0e5c64d039739740e5c203039719b40e5cecb039710e40e5c4530397116c0e5c6470397081c0e5c219039708940e5ce27039738fc0e5ce59039708040e5c67103973b1c0e5c433039711440e5c459039719640e5c4b90397003c0e5c43d039710fc0e5cf8b039712140e5c2c10397115c0e5c71103973e040e5c73103973e540e5c20d03973ec40e5c205039700040e5c1f9039708740e5c1cb0d2f06a434bc06b0d2f368c34bcda10d2f1a7434bc6970a7d15c65ff8571810e15c23a1cbeb0e872d0c3a1cae70bad1d066428be28e3b1c740e5467397be19ce5fe8673978619ca39fcbe70e7f068439fcc3f03451cf60d4873d841a1cf60e5873d8e2a0812231c4630c651cee0d481ca8dfb045c37ec6fd09910cde5a383368e731b7c38447379af61cde1f28d7c87df09ec1f74251a16a0942398c1fb0e633e5c398c171079f3ec41e7401b80362f821e7c001079d1cbe230870e8e5b1144396c72305011cae228872388b2196229fcbf30a7f3e2c29fc3ed0a7f3e5429f43f187e21c4a38bc4510e2f110438bc4590e2f115c38bc6590e2d1c7603581a88deb2f1c37acb430de919ae6bd866b8cd635f238cc4570e21061e2f081868e2f1c441504715843a07e2384c29b15b118de31b8bfc8bd32ff42f4c3870da5151e5ff85478bae151e58485e888fb0bfc5f9440b83f6102e7cb840b82e2102e7d5840b8cde102e7d3840b8c66102e230840b88de102e387840ba08e102e121840ba08606c21cfc04f033d06c684281b085830e7c2a3417182e2102a112c2c1044908b61cf822c85030e7c140c709050106361cf818d858206360b8818c83530b040d4400b82e2002a176c17105d911a6384846883570e7c0d5c2c1035507ee0b881fa837b0e7c0dec2c1037910fe0b8843e83f30e7c0fc400f801e11f61cf847c87f70e7c1fdc00f07f51c4e1cf8ea88e2305c47b1470f8e123f82008c0111cc1036606c8e2c8dd300447314671873e3ab2336c39f1d6119660b88f668c8f05c47b546338e123f8a318c7091fc9189e06c8e2a8bfb42142a145f59eea17d646c8f728a5f3e54297cf7b0a5f3ec429745f18bfa108a09acadd026b04d456c43c38fce0f0e1e1841a826b04d40b545dd853607322dec1650b7b054c2decc8509750ba639c82e98e420602150c70905433e14150cf8105433e6c150cfaf05431194150c00105430a84174c2e90b7b3f8c2dec6a90dd10ad615a825286872a1c1a1454d8dfa2f8a29fcf7b0a5f3e441e7c709079d0bbe1cc82ee879f3eb4338438d879e0e32061c0770187182c061c0c317e91476545851d97aa19921f7c13f07df32043e2422995c208a60538318836709ec0d9c8cf0c29003e008800f8452003e00781b38c9a2faa007c011001f08a4007c00f036706cc733401181b2004600883ef9c560fbe31383ef82ee38d21cfc52f073f18cc5f4417187de05c65f981718a7e05c60b88bf484533984114438f97c20e3e2ed838f915e0e7a170c19f05c305142d240d981b20b066f382c1822e37920b8c38f02e30b045f040ff877a03fa0b3c17102cf059c1cb401b83e2006e00d82e089fb399c27ec1b31cb112e67c284b99f3212e67cd84b99f1612e62de8f7e88e311bc238c24308e3411c32c415f82be0602214cb4908532d042a6442797ae10a2196c09f0c8d0c9657883258e7a0c5217fc91f05ff2a2456c426d951a09b6239826d89fa2b62003cbd7000d00565f48015842600560648015846e00560c48014800f2f8c003cc89000f1f8c003c00704db20b4136c83b04db0d7c136c83704db2f9c136c4cb04db) (ReplayFast.packedGroup 6 0x15c604d857197c215c61a885718b7215c625185718af615c65ff8571970215c61308571899615c61f1857184de15c618c85718cd215c6095857193da106a00bc2ab002f0b8400bcbed002f132400bc7e7002f2a2c00bcbfd002f1ce400bc0170ae30a742bd40178fce005e5f4801785c2005e129801785aa005e01d801782ca005e2bb801782ae005e2b38017802e2fd2155c2ab0ae32ff42b8cbe70ae320f45f142ab855615c65f38571906e2f8a155ca8b055515365f4854d8062153610982b485572f8c155cbed05572f9c155c2e1055720f4155cc7d05571534155c63305570384155c5eb05571bf4155c6470557269c155c28705572ffc155c28905570aac2b8c7e10ae312442b8cbf30ae317c42b8c26f0ae319a42b8c5710cb327ac2604647850e191e5ff8647837e0a42319c54d0c672f9c319c83d0c671f9c319c2e10c671244319cbf30c6717c4319c26f0a732fb429cc2e10a73045429cc3870a73091c29cc6690a7327e429c454d97da153614e857a852318cc148c7e305232fac148c54d0523191c148c4f10521191e5f5827c8c672fac371446b9cb211ae10b846b838211ae0b6873a848f0a6c123ca6109d5086e397821b8436091a234c29d08d30a6c234cb2d09950b7e23482de87ef11a42354247848e1c3a101c6e90405004600883f68c631ba41fb40d981b23912313c0d91c85070e3138e42835306a40e141ab83561c42125c24b0c6109261248632835f06bc32341ad835a1962101c2030cd90fde1fb866c8403080433843f387e619c2020c7e7008117362e68be2856b0ad45f445c995061722337c82317d10bbe1778be68187181c0614669850e1c1a32ec28717d90de609183788bf317643504225844a2fb2192ca83064917c62f88bfc8af30a7437241ef853a07ba170c2e117c50b5e5f982d79f1a0b5e16b852e89432fa4250c14b09430284250c4a105a91576761855d9c7e1572170c57905c31f8c17045798ce615e617085798af217e6112835e8be721cc11245efa05e17be1e890308af32f8c2bcc2e10af3161c2bcc83b17f912e608584e885c32fb4170c2e1097319cc25cca8b097315ec25ccbed0b0511c67cc847189723e320fec1fd0e250b8623882e185c215e641b8be288e311c42bccbfd0af32fb42c3446188c215e60da83f488e32f8c238c83d05c1119e1f2825488cb1194318445b88b6191a1e7c02d09810dce7c883ce85c30b841b9c37308cf1f8c5f6437386e6119e5ff857c86e701ec1b9c2e106e71e6c1b9cbe906e70a741b9cbe706e70e441b9c21506e7052c1b9c36106e70a2433342e197c60b86170837397fe0dce1b9846788ce11c65fe857888cf20ec5f6437397fe15f2178c9270d250b865f382e180f60b865f482e182960b8614e82e186c20b865f582e197c60b8633982e185c20bc65f682f190e60892170c58705c32a2c170c07b05c32f9c170c29d05c32fa4170c39105c30854170c14b05c30d84170cbfd05c319cc170c25705c31d0c14441ed825e07b2150c313054101ee233807b80f60b865fe858682b305140acc2e102b316940ac42ef82a6173a0f6c29d03db03b40f6c1ed05df124c0f742dd8c8613e2166c66f059b0bbc238407b8bf201ee339807b88ce01ee03d82cd951615ea138cd7b04e335f4138c66b04e319740be40958bde139203dc07b012b2ffc04ac4670af9021e14e80878df2021e258808797c2021e0b285f280f7119c03dc07b010f2fac13e407b97c601ee646807b810e01ee3f0807b97ce01ee233807b8bf201ee575807b97d201ee14e807b8b7601ee5f0807b8ce601ee545807b837e01ee2c7807b8fca01ee3f1807b968601ee573807b95d201ee5f1807b80f6025634e80958afa025608a80958512025613e80958cd2025616e8095821a025613880958d82025604a82cd8e020b3638182cd859a0bc64df82f186e60bc63df82f185e21a963bd850c84e309f4138c28904e32a2c138cb4304e32b9c138cae904e31734138c2710d4b2c741954271953209c655082718aca09c613886a5813a125234ec5f90d3b19cc34eca8b0d3b06fc34ecb430d3b2b9c34ecae90d3b119c34ec6730d3b15f434ec9f10d3917362e686a5883e130234ec2890d3b09f416e40878bf2021e5758087853a021e33980879516021e043869d81fa1a765f3869d8b762f8228dc1430a35198e39d821c8bf3119c2c145b584f616d65f5827c84e309c42dac5f90f7d0b6616c86468ad72ff42b5ca490ad5124e2498afe88cf19cc233cbed08cf1f8c331400188ce000600085b58b6a3eba34bcbf50d2f3ee434b467f80ee0cfa331cbe30cc72fb4331c22506bd190e493864394ae2b622cdc1cd17e915ce3e28573836e15ce3c1859a8abb39641f844f986320cf2230c1fb08c305c4230cf9708c33eb4230cfa708c319bc230c46108e318cc238c70f08e112b60b284ad8b961ef2244c2670cfd11663218bfc81d7249c07544218f82108663c87c4883f198c21043c994920f2652a836d85d212c21a8c721036d0d3e2568bf280f70d3c03dc58700f72f8c03dc07b06a320f45fe434f97c60d3e03d834f906e2fb216cc45308b50a9e035873c854b129c16a40879516021e3f08087883e021e1e48087836e122201fc03f010f011c07d407b80f6021e5f68087810e160a11bcb431711021e03d808797da)) (q (ReplayFast.packedGroup 6 0x7402ec05d05570aec155c29b05572a34155c2ab063f110c2cb42ab855605fa15dcbe90577005c15dc02f05772ff415dc49b057700e415dc2e105770aec18fc5f1063f0ad45f942bb80720aee11582bb85c20aee5f482bb802e0aee01782bb97fa0aee24d82bb8a820aee0fd82bb85aa0aee02e82bb803a0aee16182bb80c20aee0bf82bb80ce046e14d811b839a046e15a811b9516046e5fa811b97e6046e312811a856b2a2c24842ab88e6166a115c017045707ec115c29b04570f14115c1cd17e9088e109868a83f72fa40fdc01703f700bc0fdcbfd03f7126c0fdc2e103f713ac0fdc03903f71f840fdca8b03f70e1c0fdc49117e500e61708039807207ee3f381fb8fc60d4a01ccbe90073005c01cc02f00732ff401cc49b00732f9c01cc2e100732a2c01cc739007313ac01cc03907fd014e2398690807307ec01ccbe90073005c01cc02f00732ff401cc49b00730b8401ccbe700732a2c01cc7390073132c01cc3bd007300ec01cc5bb00732f8401cc03900a70284029c09700a705e4029c22300a70324029c16500a7126c029c57700a71ef4029c0530457182c115c54104572fd4115c473045712f4216422397d2088e00b8223805e088e5fe82238936088e5f3822385c2088e54582238e72088e12084ca80732fa401cc49b007107ee00b81fb85c207ee5f381fb97d207ee01781fb97fa07ee24d81fb951607ee39c81fb89d607ee1ff81fb805e07ee5fe81fb97ce07ee25081fb85c207ee5f481fb802e07ee24d81fb951607ee39c81fb807607ee2d381fb812e07ee0bc81fb829607ee06481fb877a07ee27581fb97c607ee2dd81fb97c207ee33081fb83f6088e111822b870e08ae22b8bf2844711fc111c54104471414111c50f04472ffc111c5f317d507ee5f381fb829607ee0fa81fb834a08fa029c05303f703e40cac0770f7903d607a8be88327183c0964087850e2fb2026c3f5086d00be017804d97ce013641e8be2805f2f8c017c829005d00e625682d4805f021c017cbed005f00bc01ccbeb04f900be115802f805e00e6043803997da00e600b8039877a00e65458039822a00e65f48039829600e60a9803997c200e60b28039810e00e65f1803992fa00e600b803985c200e626480398cba00e63758039844e00e60c98039832a00e62b3803997fe00e62bb803985e200e612b8039869e00e60fd8039896200e6111803981f200e607e803997ea00e652a8039899e00e656c8039857600e619a8039864e00e601c804d809a0ad2115cbe90457005c115c08704572fb4115c2e1045700bc115c1650457052c115c15304572f84115c22b05572a2c155c115044f172c03ac6eb0f7900be5f4802f805e01d6064807585aa01d605080758b7601d65f08075810e01d65f68075951601d61138075822a01d65f6807585c201d632e80758dd601d65ff807580ea0aae07e82ab935e08da113cbed044f0b84113c6610229031614686c8805f2f8c017c83d005f0b84017c087005f00bc062c7e706a500be062802f97c600be4be802f802e00be1de802f97d200be043802f951600be253802f893600be14e802f97da00be178802f97e600be155802f8ad600be1b2802f805e089e2108227869e089e113831f8f060c7e13d831f97ea0c7e14b831f87920c7e174831f8db20c7e56c831f8f7a0c7e267831f88e60c7e19a831e805f2fa4017cbe1005f00bc1b6c29106db17745fa42278936089e14e822792fa089e2b5822785e2089e5f98227877a089e2548227894e089e2108227869e089e3c1822784f6089e5fa82278792089e17482278cb6089e56c822789ca089e3de8227899e089e19a822784de089e2e582278576089e2d182278b52089e45c8227844e0db6032836d89820db60b4846686cb2fb41b2c2e106cb198408a42ab810e0aae5f682ab97fe0a1a148c2ab17d103165f480c5810e031608b80c58cba03165ff80c597c6031617080c58dfa03163f380c58cf6031637880c597da031614880c58b76031616a80c5819203165f080c5814201d65f48075802e01d61a7807597ea01d61e28075951601d612b8075894601d607e8075971201d62ca807580ea031606280f8869f24841a7ca8f069f0d941a7c3510a290a465f48291802e0a46043829197c60a4617082918dfa0a463f3829189360a46545829185e20a465f982918cba0a465ff829192fa0a4614e82918ad60a4641e82918cf60a46148834f85360d3e52a834f825a0d3e258834f98f20d3e5f082ab81360aae02782ab83ce0aae11f81a285232ffc148c09505232b64148c9fd1711021e41d8be2802f005c043c087052320ec5f141fb8f8a07ee3c181fb852207ee15581fb95ce12c20b8c1fb02e104b63de812d8f8204b6096827a836706cc1a7c8c504f5021e545808797c6021e043834f8fc6005a155cbf305570a44155c42b06d90a465f9829194960d3a043c0870523005c148c22506bd021e00b808797fa021e043829185c2001a043c29d010f0a44043c017010f197c043cbff050d005e00b808797da045200bc2ab002f2fb400bc291002f0b8400bc661002f2a2c00bc4c9002f1f9c00bc017010f0a1c043c57b010f2ffc043cae7010f095c043401797da005e155801785c2005e5f480178992005e14880178cc2005e14480178fce005e545801797fa005e39c8017802e) (ReplayFast.packedGroup 6 0x656161819585aa06560b28195822a065617081958512065626481958fce06562518195832a0dc2020c1d100832fa4020c03f00832ff4020c02500832fb4020c2c300830b54020c25300830594020c11500830b84020c4c900830edc020c3bb00832fd4020c04105c709042114041952e01061be804083a32fa40e8c03f03a300940e8cbed03a30b0c0e8c2d503a304540e8c2e103a30a240e8c4c903a30744171c3bf05c7128c171c54d05c70e841b842c397d20b0e01f82c397fa0b0e24d82c3804a0b0e54582c3853a056a113cb4304c1059e5e1858882b72fb40adc5b902b7185c2bd4047836e011a0abcbd70da10186275806180c2108a012cbd7004903fe00b80ff85c203fe3518402804b1f8c012c02501ff045407fc11701ff13c41af40258fc6009206cc3fd17f9009601280d997ce036641b8be2804b059c012c227004b2a2c012c5bb004b2f84012c0d9004b2fac012c03f004b0b84012cbe9004b009407fc20f01ff030c07fc15b0f7903660b380d9844e036617080d9802e036654580d9807e03665fe80d997d203662dd80d997c2036621080d986a2036606c80ff812e03fe07f81578c6e055e5f98157808e055e5ff81578796055e19a81578b66109a023c4f9008f295c02340d997d2036616a80d982ae03662c680d8844f089c161cbe7058720dc5f1424794ca091e33a8246844f059c113c227058700a45f5422782ce089e5f48227807e089e2d3822785c2089e54582278296089e0648227842a089e04f822797c6089e2dd8227844e0b0e31b82c397e60b0e1af82c3867a0b0e13282c397c20b0e14382c389460b0e12082c397fe0b0e27182c389960b0e29482c38f4a0b0e3bd82c3871e1c32148c29b0523113c23e40ff807e03fe17080ff874203fe07f82918e1200ea113c2250ced059e3f181679516059e5f1816797d2059e01f816797fa059e24d8167853a059e1af81678af6089207fc03f01ff2ff407fc01701ff0eac07fc25901ff0e8407fc2e101ff0cd407fc59301ff101407fcbf301ff00f42f4403f807e03fe6468be281b3059406cc57705d500fe01f80d997ce036641e8be2807f005c01fc0d9007f0ef401fcbe9007f0b8401fc03f01ff03fc0b3cbed02cf0d4c0b3c11502cf2a2c0b3c7e702cf054c0b3cbe102cf052c0b3c16502cf15dc0b3c62f02cf159c0b3cbf502cf00cc0b3c34102cf2f8c0b3c33502cf14940b3cbf302cf176c0b3cbc902cf32d40b3cbff02cf186c0b3c4b302cf2b7c0b3c4f702cf22bc0b3c1390d2903fe41d8be2807f00fc07fc0ff02cf2f440b3c2e102cf03640b3c01702cf2fb40b3c11502cf2a2c0b3c35302cf1f9c0b3c5bb02cf2f840b3c66102cf0ef40b3c08702cf2ffc0b3c04702cf095c0b3ca5502cf16d421040ff90762f8a01fc03f01ff20f45f1403f97a200fe171803f97da00fe170803f97d200fe00b803f822a00fe1a9803f8fce00fe161803f81b200fe24d803f853a00fe1de803f951600fe371803f810e00fe5f5803f97fe00fe2b5803f807e03fe04d80ff97c203fe02380ff94aa03fe13d8420808f2b64023cae1008f0cd4023c529008f1ef4023c077008f181c019403f853a00fe171803f97d200fe06c803f893600fe00b803f97da00fe08a803f810e00fe5ff803f8ad600fe170803f8dc600fe5f5803f951600fe144803f86a600fe3f3803f858600fe1de803f863e00fe5f9803f89fe00fe01f80478536011e590804794aa011e148804784f6011e5f08047844e011e17480478a52011e0b38047969a137201fcbe9007f079c01fc215007f0a7401fc49b007f15ac01fcbeb007f1f9c01fc4a9007f005c01fc3bd007f0b8401fcad9007f0d6c01fc095007f0cd401fc037007f0f5401fc03f008f011c07fc0ff069f175c1a7c557069f159c1a7c6b7069f03941a7c6bd069f04cc255431f97d20c7e06c831f83ce0c7e10a831f853a0c7e24d831f8ad60c7e00b831f877a0c7e170831f94be0c7e56c831f812a0c7e19a831f923e0c7e203831f806e0c7e5fa831f87aa0c7e023831f8bae0c7e32d80fe85c720ec5f142c385c20b0e16182e397da0b8e08a8660858720ec5f140fb89160aaa01fc1e7007f03ec01fc03f07b502862fe80a08577150c05042b58a860282155c3e10141093e23680a084570cd420d41fb87a2101208dc335084d03f65a180fd90e60a2a06ccbe301b3036407ec83d17cd036608d80d997da036617080d9822a03661a980d98fce036654580d981b203f62dd80fd8cc203f65f080fd97a203f65f680fd8dc603f62bd80fd850e03f65f580fd81fa2ffa08dc83b17c503665f180d997a2036614e80d9951603662bd80d990762fb2050c24f014319cc171405d9cba080a01cce2701b100be5a48b7e803b3e0c00ec451003b110400ecf99003b1c8c00ec719003b000400ecf7f0a5d005e5ea80178072005e3f080178072005e5f4801797c6005e41b8017802e0076017801d97fa007624d801d803a0176546805d85c20176248805d97e601762f8805d84de14e200ec22b003b0b8400ecbe9003b005c00ec02f003b2ff400ec49b003b150400ec039003b007402ec1fb00bb0b0c02ec09700bb028402ec05d023705e408dc4bf023717c408dc2b517e50176025811a803b07ec00ec039003b2fa400ec017003b00bc00ecbfd003b126c00ec2d5003b))) (q (q (ReplayFast.packedGroup 6 0x8e01380239512008e0188023841e008e1b48023848a008e24f802397d6008e1128023834a008e01180d38b0e034e31b80d383ea034e55080d397e6034e0c982fe806308d4018c09f0171009e5f1802786be009e41d80278016009e00a8027804e2fd200ac0150995009e3f180278586009e005802797c6009e41b80279076009e4168027804e00c60d2803197ce00c65f180318062034e5f580d386be0d82018ca8b006309bc018cbff00632f1c018c35f006311d4018c5f300632d0c018c0fd0063161c018c361006318dc018c2a3006313ac018cbf300630324018c38300630854018c22300631aec018c3a700630f34018c0b300630b8c203402797c6009e416802786be009e12280c880470f8c011c39d002b317c266400b8fc6002e161800b97fe002e5f1800b906e002e5f3800b979e002e227800b97e6002e222800b8896002e14d800b9076002e852800b904a002e769800b9c6e002e044800b97ca002e416800b9912002e1af800b8522002e00a800b804e002e2c3800b912e002e1b0800b877e002e211800b97d6002e137800b8b6e002e5a1800b81fa002e16a800b8192002e196800b842a002e108800b8aae002e190800b82fe002e344800b86aa002e018800b8046002a018cbe30063193c018c22300632f84018c19100630394018c5db01dd009e5ff8027979e009e1af8027844a009e1b480c8802b0d7c00ac4df002b009c00ac01504b1009e044802797ca009e1c180279da6009e1be8027819e009e1c4802798be009e5ff8027979e009e1488027889e009e22280278896009e14d802786be009e1b080278016009e0bf802784220322005c0310017158c005cbf500170e9c005cebb001705dc005c1c300170224005cdbb00172f94005cd930017034c005c2190017389c005ce3f0017397c005c20300173b2c005c00f001710e4005c23b00172ffc005cbcf00173e2c005cbf300172f8c005cbeb00173be4005cb43001721cc005c4530017002c013c64d004f2a2c013c187004f046c013ce59004f0cf4013c201004f2aac013cec7004f10cc013c451004f06bc013c485004f009c0abc32d03b9009e75d80278386009e06980278432009e71380279c7e009e72f80278406009e76580278872009e77c802788a6009e5f580278c9a009e72c80278402009e76380278866009e2288027835e009e5ff8027979e009e5458027867a009e5508027884e009e4938027a082009e2f9802790e6009e5a1802797ea009e18580279cce009e1d780278582009e5f08027835a009e1b5802784da009e859802782ae009e0df80278142009e37b802781d2009e34b802780ee009e35c80278e6e009e0d58027864e009e2ab802783e2009e013823483bb2fd40eec30b03bb0e9c0eecbf303bb2f8c0eec47703bb0e440eec36b03bb07741c9c55707272f841c9c2c90727176c1c942c397c60b0e5eb82c38fc60b0a1d0c9b90cf1061e49481878c06061a1b2cbf306cb13541b2c4d106cb174c1b2439397e60e4e2608393868e0e4e26a839392320e4e03e831686bf2f5c1af437f97ea0dfe4dc84c486e32f941b8c9b706e3192426242e597ca0b964d182e486bf2a2c1afc35f06e30984251435f86be0dc61b8837f8fc613c21b8c08906e32f941b8c6ef17c50db62d6836d94ae2b8a159cbe50567182415941d383a60db60bb8be686cb246418b43538c0e0d4e322833a86a30cd456e434f952e0d3e30787c0868b1a241a2c6b5063f0d54260427f9f0a11c2082c9a3020b0a24082c429020b0c84082c27f020b17b45ff40bb88be02ee05d840881df03bc082c105098104360be810d821a1872175c7f509b50b8e543864285c318dc5f942c386be0b0e1438224843f364c10fcbe3043f104c10fc21f05873b4c161c1f905870f1c161c71d043908867d58221843a0886231822183f208861fb8221840a08868238221841a0886110819a856f0d041ca42ad9cb20ab639d8e4084431cbc110c1711f4d07661c98be082f705ec5f341d18826074610f81d19da607460fc81d18762198a075caa101d503fe15b82ac8187113c5f9409b8536026e19a8ad8812f2f9c04bc14d0b9d022600b8089905a2f8a023c29d008f2bac27540418d2e028201fc22117d5009621180258d96102200bc03f002f2ff400bc1d1002f0e1c00bcbf3002f2fa400bc041002f2f8c00bc09b002f2f8400bc5db002f00fc00bcbfd002f025c00bc017004b0744012c259004b0df4012c0ff004b2a2c012c09f004b0b0c012c2e1004b0094023cbed008f0454023c4c9008f1f9c023c2e3008f2ffc023cbc3008f0cf4023caa1008f2a64023c529008f0224023c1d9008f0bac023c0c3008f011c5f542eb868a0bae3e182eb871e14620ecc4c903b319840ecc1d905d72f9c175c24705d7106c175c33505d7101c175c04306510b8e01285b883a303fc0e8c04103a30b0c0e8c03f03a30b840e8cbe903a300940e8cbed03a3005c0e8c11503a313240e8c4eb03a310240e8c40303a30a6c0e8c37f03a103fe5f480ff808203fe04b80ff858603fe01f80ff97fa03fe17080ff804a03fe5f680ff822a03fe26480ff875603fe1d080ff84b203fe01d80ff884603fe07f82e385360b8e25b81d1866a07465ff81d19786106a0cacbc309f101060e8804195160106020819597d20656012819597da) (ReplayFast.packedGroup 6 0x74e09381d285633e04161426183ea0c6a11cc69f17cd02f63cf80bc8447088c5f2410f8d62043a0fdc64103f5061e3f2818683d32f840f4cbf303d322c40f4410f821e0d120fdc0d703f5061e3768186806300c45fe40eb979a03aa029c3ad00a505660ac8be68203162c00b400b9072002a031c063034502161de8502803f2f9c00fc585003f067c00fc01f0a1101b65f5806d96ca01b65ba806d95ce01b64db806d97a201b6165806d8cce01b62eb806d8d6a01b6072806d8d1201b6346806d8eea01b6524806d960201b6550806d977e01b6080806d81de01b60368085866e02163f28085810a2b92065cbeb0197029c065c1b701971dec065c6b90b5d0246377835c810708e4206407f878a01fe4d7807f87c201fe5f1807f822e01fe1ee807f87b601fe5f4807f937201fe5fa807f936e01fe4d1807f8b1e01fe1e5807f97a201fe41e807f851201fe13e807f850e01fe5f5807f97fe01fe03f808397e6020e1a08083810602465938091870e024617780918cd202461958091881a02465f080918196024655580918a6202464f180918c8a02462e680918606154a041c28701072ffc041cbd10107128c041cb85010709f4041cbeb01072f9c041cbe901070f14041c9b7010726e4041c3cb010715ac041c08301230594048c1530123052c048cbe10123181c048c55301231a64048ca5506b5020e5fa808397ce020e5f4808385f2020e143808397fe020e13e80838512020e2c7808384da020e36c808388e6020e0418091851a02461ad809186be1302041cbeb01070394041c415067501fe1e2807f87c201fe5f1807f850e01fe5ff807f84fa01fe5f5807f894601fe144807f822e01fe1ee807f936e01fe4d1807f879601fe5e8807f94be01fe130807f88b201fe2ad807f89ca01fe0be807f835e01fe072807f811a01fe048807f867601fe260807f80fe020e04182b18ba60ac636e82b184f60ac63ce82b18f2e0ac626782b191c62b92130c3c504c30f84130cbe304c30a1c130cbff04c32f44130c4a304c32e14130c27d04c32fac130c83d04c32f9c130c11704c30f6c130cbe904c32c9c130c261056319a4158c32b05632a64158caa105630fbc158c1650563054c158cbe10563052c158c57705630ac41b9c77b06e50fbe13e83ef97d60fbe25183ef85120fbe5f383ef97d20fbe4db83ef84da0fbe0a783ef847e0fbe2ca83ef834e0fbe07283ef805a03ba1f0c22509910f766468be287b720d45f143d197e60f465fa83d185720f460e783d180ca14221e5cbe3079720d400b43c98c7a005a1e2cbe5078b0f1400b43638b060d8e5e883638afa0d8e5ff8363844a0d8e54583638b120d8e5f58362878f03942b242218c0e088617487bc83830704110c31304410f1641a8be281b7036c2a043bb866a10121dbc7e106010ebe5f283af935e1292156c433055b10d4156ced3055b3b0c156c3b1055b0ab41f840cd97da033626480cc86c709f45f641d1835207462ae81d083db148c0f6c1ed083108e61b18238871b0e340bc43ab97ce0eae63e84b487472fb413e439397da0a1a1c8c83d17c508fe11f80c886e7181c1b9c2e90f7d0dbe3288be886d30cec1b4c31d0cfd0d7e016835f85360d7e3b8819e866f277419bc9db180506f610681bd837a0cde2db8efa862b20ec00542ff97c60bfe044836e819b0a74066c289019b3124066c673019b2f94066c27d019b2fac066c583019b161c066c54f019b2ff4066c4a3019b0cdc066c9b7019b2e14066ca83019b1594066c0cd01c90a865fa82a19f720a82175cda305d715246d042e395d20b8e4db8b7c85af0b5423d400b80160b5e5f482d7905a2f8a16acf8305ab3dec16acf9906e509de5f282778d0e09da161cf9705873e54161c6a91ef50ac618c82b1958a0c52153c2db054f17bc5ff42a397fa0a8e2d283dc853f2ff414fc5a5053f18fc0bf400b97fa002a148c79709d909e61d68540844b089413ccbfd04f320ec5f1426d802e09b65f2826d97d209b604f826d8d6a0a7a066cbfd019b03342ad4225844a09b65f4800a848b11e43824225905a2f8a111cbeb044707ec111c61d0447268c0be41fb97d607ee2ef81fb811a07ee07282ea800f2f44003cbfd000f19cc003c00703f72fb414341f1842a03220f7c51f03df09740f7c3ef03df049415841dd876a07ea0d7c6390cad06b62f781ac818f031c5f241ad840e06b610c81ad8c4e06b672e81ad87e606b676381ad886606b622881ad8e4606b671381ad9c7e06b672c81ad87e206b676181ad882606b622081ad8e3206b67c081ad802206b676581ad887206b622981ad88b606b600781ad88aa06b621f81ad9f0a06b624081ad84fe06b600081ad85ae06b639881ad819e0a9a0d5c0d50d8906461048191970a06462078b8082af0dc404540c781ca0e8a05ecbf3017b1e8405ec0bd018f1e74063c615018f04b4063c27b018f2464063c133018f2b7c063c0c709a1046e19e811b874a046e5f9811b870e073a07ec49303dd034e32782d48063161c275400b801600c6044803197ca00c63f18031951600c62bb803197ce00c641b8be2804f30741294023950602ca00acbf5002b26e413c400b86be002e5f1800b9076002e0058015802a008e161802397fe008e41b802397ce008e044802397ca008e41680239912008e5e380238fc6)) (q (ReplayFast.packedGroup 6 0x360fa800d834a00360b2800d82a2003625d800d807e00360b4800d8506003625e800d84aa00365f1800d90620036299800d906a00360ad800d86660036009800d801a02c61c480b1898202c6058811587ca04560b0811588fe04561d6811583ee045608a835d97e60e1a08ac333022b059408ac11506bb0ca41fc41a580b6069602a81a582d2069624d81a597d2069622281a5834a0d764188be28637126c18dcbe90637111418dc05b0637015418dc1f50637053418dc16906370c6c5f143538c5a03e212fc0f904bf2fa412fc49b04bf052c12fc5a704bf032412fc09f04bf097c1a9c34b06a701dc1a9c1df06a7183c33e434b802e131218dc831034907f60fe831b8c9a087217ec58705fb0d8c5fe42d38426094a15bcb7907190a4e00b829397d60a4e30e829396ca088a130c01704c303e4130c07704c301e41bf41858ba206162e9818484b717e412dc02d04b705645f041bb8c1e03e20dbc389036f0a740dbc26f036f2c6c211415b97ce056e0d3815b8e7e056e2228140826b09845f6411581f204560a68115829604565f0811586de0bf2080c0171b7503e600b8be4803b070c00ec631003b397400ec3f3003b3b3400ecec9003b10ec00ec453003b116c00ec3fb003b115400ec43f003b120c00ecec3003b10d400ec21f0039022601f8254810b1c7c0db407b87720ada019cbc30a59005e5f1801785a6005e03d80178112005e5f68017802e00ce2648114802f0c6c00bcbe7002f022400bcbed002f1f9c00bc3cb002f2ff400bc2d3002f01ec00bc25b002f2a2c00bc01700670454019c6e3006716e4019c2890067128c019c15b00672fac019cbff00670ef4019cbc3006708dc019c1bb006703e4019c33500670214019c39500672fd4019cbf300670404019c33d006700cc09acaa1026b1b1c0b540f9863603e65f380f9811203e65f680f985a603e603d80f9879603e65fe80f9822a03e614480f997fe03e65e180f9951603e65f580f984b603e611b80f9837603e63f380f9802e03e61e180f9883603e656e80f9826a03e654c80f980ee03e636380f98a2203e607c829380660a4e52b829387ce0a4e059829397e60a4e5fa8293870e0a4e2f4829393660a4e05d86fe83772ffc0ddcbc303770f2c0ddcbfd03770b4c0ddc07b03772a2c0ddc9f1037727fc0ddc1bb05270a2c149c41b052709bc149c6fb05270a4c199431b9062005a169c08905a72fb4169c2d3063707d418dc3c917cd0b4e04482d397da0b4e169811485eb0d2c2a542d381120b4e5f682d384b60b4e54582d389920b4e33982d387960b4e5fe82d386360b4e2518b8484b7022412dcbed04b7005c12dcaeb04b72ff412dc25b0b0d08061f9820189fa080212dc08904b716e412dcbff04b72f0c12dcbff04b7022412dcbed04b7005c12dcaeb04b72ff412dcaf104b70a7412dc11504b71b8c12dc4c904b72fac12dc7e704b7096c169c59905a70c64169c6fb06550ace1c182d284b7022412dcbed04b7005c12dc12904b71fcc17a41c18dbe2b8a062c289018903d65f480f586c203d660e80f482ab2f8c0aac31506b9050e1a98be480db2bac036cebb00db399c036c01700db36ec036cd9300db2f8c036cae900db2f94036c38d00db268c036c27100db081c036c21900db0f3c036c17700db00e4036c63100db3b2c036c00f00db3b4c036c43900db08ec036ce2700db26bc036d04100db2dd4036cb6500db0acc036cfb900db2fd4036cbe900db2b9c036ccbb00db0594036c15300db0554036c14300db15dc036cbe100db096c036c7e300db1914036c60700db3974036cf3300db0cec036c7bf00db0fcc036c43f00db3b1c036c43300db08cc036c45b00db0e8c036cbeb00db3be4036c5b700db0394036c69900db211c036c06b00db0664036c5f500db1cec036c42d00db0c4c036c85100db1144036c60d00db3e0c036ce4100db2cc4036c72300db38dc036c48100db0b04036d0a300db09fc036cf7f00db0874036c48700db1c64036cfaf00db07e4036c2b100db1194036c20500db0704036c20d00db151c036c2b300db2fd4036c31300db0e34036cb7900db42cc036caeb00db005c036cbe500db26bc036d04100db3ee4036c2db00db102c036c06d01f50f3e4148be2871b2bac1c6cbe9071b005c1c6cbe3071b0bdc1c6cbe1071b054c1c6c38d079f2ba41e7ccbb079f0a741e7c315079f20f41e7cc8d079f0d841e7cbeb079f0e4c1e7cbff079f2d0c1e7c3ef079f08fc1e7c61d079f0a341e7c3cf034d103e18a8bec87fb2fac1fec3fd081f15b41cb43fd97d60ff618c83fd95320ff63bd83fd8a560ff62b283fd8d721efa159cbe305672bac159c01705672f94159c9b905670acc1fecbe107fb2fa41fec15307fb0a741fec32d01710fde10083f78c9a396216bd08505af04a416bc65505af09cc16b43c780fe08da1c2c3c717d50be61a082f9870a0be61d982f887df32141f7c01707df2f941f7c09f07df191425743e18e3606da0dec6af0b21046e2d5811b82362f820c1c183037b1cec0dec21d037b07e40dec20503790f762518b8882bf1f9c0afc3c302bf057c56e43c5829a0f160fa83c597c20f161268532871b2f8c1c6c31517d9091e5308247848e2ff21b9c58f0d5500fe3fb803e868b2fa41a2c64f0b610be6302838c85df2f6c56c41d38242) (ReplayFast.packedGroup 6 0x25e06e81aa81132ffc143403f84fa00fe5f1803f81f200fe5f5803f853a00fe2c3803f862a00fe01f808997d202260a580898cf6022606480898512022610a8089872602262ca80898946022634280898d120226346808989c60226598808981f20226006808997fe02265e1808997d602262c380898c6e02265f980898112025e5458190807f00fc251408997fe022603480899786011e2e980478bc2011e24a80478d4e0a3a01fc805007f00fc023caf1008f2bcc023c289008f0a1c023c293008f2ffc023cbc30a8d00fe07c803f95e200fe579803f97d600fe144803f812200fe251803f97fe00fe5e1803f807e011e16580478a8e039201fc0f9007f003401fcaf1007f024401fcbff007f2f0c01fc4a3007f0a2401fcbeb007f1fd401fc7f3007f0c6401fc32b007f0dd401fc103007f2a2c0c8400d97c60036006801987de0066642801989362fa2006c017001b0894006c135001b045c006c00d0033006401fc1bb0989006607c80199372003607c800d801a00665f18019844a00662c080198512006609a8019822e00660fa801997ea006623f8019803200fe5f4803f894600fe24d803f829600fe0a7803f842a00fe01f80478b1e011e5bc80478a82011e4db804796e6011e5bd804784c6011e03f804797d6011e27180478596011e31b804781ca011e5f9804792da011e14680478982011e1af80478f362b6201fc017007f131401fc25f007f1e9427140198b02006600c803f808e00fe251803f850e00fe5ff803f978600fe545803f971200fe579803f95d600fe01f82e0808f03e4023c581008f2dac023c9b7008f2dcc023cb7b008f0f6c023c637008f2fcc01fc017007f2f8c01fc225007f0a2401fc135007f045c01fc287007f09f401fc047007f088c01fc14d007f078c0344019807e006203cd041054101a6034807981de01e625c84c080d303bc034c0f109d100fe07c803f936e00fe4d1803f96e600fe5b5803f96f600fe1ed803f807e011e00b804781f2011e006804797c6011e11280478512011e09a8047822e011e0fa8047850e011e13e804797fe011e5f580478446011e30c8047884a011e2608047805a011e1af80478bf2011e41880478472011e571804797c2011e5f9804783ca011e34080479556011e0c280478bc2011e3cd8047862e13b201fc49b007f0a7401fcbe3007f089401fc581007f0a2401fc135007f045c01fc165007f053401fcbe1007f0bd401fc287007f05f401fc619007f109401fc4c1007f176c01fcbf3007f113c01fc387007f0f143694019802e006624d8019853a00661128019826a006608b8019898a006627380198f6e006625d8019850e006613e801997fe00665f5801990aa00665e1801995162e22006c0f9001b1604006c225001b04d4006c117001b003400ccbe90033126c00ccbe30033052c00cc32d0033053c00cc4a30033006401fcbf3007f113c01fc387007f09042804019802e006607c801997d2006610a801997c6006614480198c6a00664948019923e006648c801997ea00661dc80198a820066131801997d60066165801989c60066342801986a6006600c803f898200fe30c803f8f4a055a00cc5d30c29003619a800d844a003609a800d82320036023800d97e6003631a800d923e00365fa800d877200365fa800d97c60036642800d801a006611280198b0200661448019826a006600c803f904600fe143803f850600fe13e803f894600fe034803f97fe00fe5f5803f82ca00fe0a6803f829600fe0a0803f97c200fe2ed803f864a00fe194803f80ce00fe183803f862200fe185803f8a8200fe600803f869a00fe14e803f893200fe057803f897600fe01f80798fe601e60198254808f005c023c0f9008f01e4023cbe3008f3214023c225008f1604023c289008f04d4023c117008f07d4023c387008f011c044c831011320d4044c097011317a4044c287011309f4044c24d0113128c044cbe1011309bc044cbff011314cc044c4e901132f0c044c0ef01130e74044c22301132b0c044c9b7171101e62c08079844a01e609a8079803201e6006807997c601e619a8079823201e6227807997e601e631a8079923e01e65fa8079877201e608a8079850601e6034807997ea01e6227807997e601e6642807982ca01e60a68079829601e60a08079831201e65f080798bb601e6194807980ce01e61838079862201e618580798a8201e66008079853a01e624c807989a601e60578079811212ea034c0f900d3005c034cbe300d320c4034c22500d3128c034c28700d32ffc034c27d00d32fd4034cc8500d30a24034c13500d3045c034c1f500d30544034c9b700d3088c034c96d00d31864034c4c100d3176c034c25b00d32f84034c07900d30dac034c06903bd054607c8151978605465f58151882e05460ef8151951605463c28151846e054640284e2822b208c5f140b195e22e2202dc38900b7194c2114055935e03e2006c00d00ab2f8c02ac44500ab160402ac05500b712f402dc835099501560068055888a015602d805580aa02c62c080b183ea02c65f480b1829602c60a780b1848202c626580b187221002009c0170b81003607c800d893600365f4800d863600365f0800d8ca2003624c800d853a0036222800d80b6003602a800d844a00362c0800d826a003600c800d822e))))) (q (q (q (ReplayFast.packedGroup 6 0x11f40b5c16b0567100c159c2b30155131e26284c79022131e24d84c79786121a262cbfd098b20d45f144b982ae08da256c4ad09732ff425cc83517c512d671f8e5e895f39741f944ad801a12b65f384ad90622f8a254cbc317fd066e1cc819a817f0d1c05fc4d5017f02fc254c07d0c29129e0b084ec894b20c45f142a98fce0aa63f182a888e32fcc238c38708e1128664a87be823f047c188448597da09f2240c481090b1214250c6a91f05127e07281148933048416b449385ea05f2243c48709272a2c2bd449193061392243c2cf17d90d762218114859b0b340da418b97c6062e260818b8ba6062e46f818b86ba135a055cbe30157055c055c1f101570bec055c18b01571304055c5d3060502a605580a98152136a23eca5708fb133c23ec8e10835118621a84619d8a11860bb846084e309c45f1415f9516057e3f3815f866a057e011815e88ef0e1c09e4475813e11d6105847584621ef2164c2c90b8d0bee20f82fb85f60c0a238cbf308e3113c0e742af90522f8a021ca5f00872fcc021c29b00872fd4021c1cf00870ae4021c04f00870dec021c2af008705cc021c3270087193c021c04308e307dc238c11109fd031e18380c683df0c1c0f7446d859e2fb20fec45103fb08bc0fecefb03fb104c0fec1fd1d8511ae14d846b94a211ae529846b97e600c65fe8031870e00c21eac29d07ab18ac1eaccbd16fd0f3e5bf83cf99762e02017c02f079f32ec10443b385260ece0a0830a805f0a4c017434d85ee0d360a1834d85ea03920cdc2490337086c0cd431385b60c4e2898bfe85a3193c1ea42c795120d32128c3b304a30b441e741fd842e07f2103c17104a1070e0e18207840e0b1e10c82c79c4e0b1e71f82c79cbe0b1e1f982c79d8e0b1e21982c7845e0b1e39182c78c620b1e76582c787f60b1e21c82c784760b1e21f82c784660b1e22d82c7890a0b1e7dc82c797ea0b1e18982c785420b1e39682c78e320b1e77d82c7845a0b1e1c882c685033e2c140c20705030864140c039050318c4140cecb0503003c140c455050310fc140c4390503114c140c45b05031214140ce2705032fcc140c2eb050301ac140c40b05033904140ce5f05030fcc140cec7050310cc140c45105031c8c140c2a705010b1e035840a8337066c163446790a20452230c40b0e290b3e18a8be2858f0b3c16f41c9858e07221afc25f06bd09467d382518e5e09460cd8251a08e094616f825188f609462458251849e0946128846185b6118222fc31517c511660df8bfe851b2fac146c2cb051b0a3407243e5851a0f9222bc3c317d511165f4844581921116129844583aa111660e8445857a2f82221c25f17c110be3ce842d90b20c2a1eeca8b07b90ff614e83fd90120f6601f82fd842a009a0c1c7e703071f8c0c1c7e103072f9c0c1cc9503071bac0c1c2fd030715140c1cbff03070a240c1c29d030719cc0c1c3d90307160c0c1cbfd03072bac0c1cae703072ba40c1cbe903070e8c0c1c4970307128c0c1c3af03071e6c0c1c14b030700fc333410197c204060c8810182620e3a00ec101003903e608080f9830603e21d7c3fd01f106f60de80f8802f005c1d74385870a03e20a1c0170285046e08d80f883a304040e844298c0e03e2065c0cb01f1088611080f8876f0edc07c4091812203e2066c01701990da600b8368855b04041564277802e09da00ac01501f106be0d780f886e3005c1b84187830e03e20d6c0f9035b04040d644278e1603e21b2c36501f10d3e1a780f887430e8407c4223802e088a0fdc1fb01f10b8e17180f8818f005c06342e5802e0b92082c10501f1043e08780f8821b005c08642eb85d603e210fc101043d10962bb80f8882f15dc07c4415820211aa0c9c19301f1102e080873a835304040d44219820208620e5c10103950fe628e80f887cf199407c4209841203e205cc01701710cb619680f880a3014407c43e5802e1bca1efc0170db503ce07980f887b713bc07c43cf802e1682190c32101f1022e00b808a8797192c07c43c98c0203e2067c0cf01f10f1600b85528787005c30e43bd8c4603e21cac01709890e462db80f886ff15dc07c436f8b5603e209ec13d01f10d7e00b855085ef005c17b435d8a7a03e21abc42f01f10636080818c869b0f7c07c4349869203e215ec2bd01f10cee20a80f8846308c407c40e581ca03e2199c35701f10c7600b831c857f005c15f4317862e03e2181c30301f10c0618080f88653180c07c43258bf603e218dc9b501f10c4600b84e683c3078407c4299853203e2185c01709c10c1e30780f885eb26dc07c42e1933a03e2149c9a301f10a0e4dc80f884c726bc07c425f8c0e03e212ac6ed01f108e637380f8844f1b0c07c42258de203e20f8c6bf01f1077e37780f88377320c07c41ab8c8203e20d2c63901f1064632280f883131a3407c41858d0a03e20b0c6af01f1056e35980f882af1ae407c41518d6203e20a6c6b501f1050634780f8826b1a2407c4115802e0cea081c017098d03c600b84c4815f26bc07c40898ed202263b287bc801b09f4006cbeb001b0224006cbe9001b0034057c09f015f169c057ca8b015f02bc078c28717fd02be5e1822681130034044cc8517c500fe0f88be8801b09f4006cbeb001b00fc006c00d01130224057cbc3015f2d0c057ca8b1709025e07c8097802e) (q (ReplayFast.packedGroup 6 0x2e00581e185fe078633981e1890e078614e81e186c2078601f81e197d607860f084578f4e0822190c31517c5002e17f800b8ce6002e005832197da0c862c183218afa0c865ff832185260c865a0832195162e02005cbe90017052c005c00b17cd0bfe17f832197da0c8618a8be285ff117c17fc32105ff0bfc22bc0d508af037422bc29308af2f8c22bc31508af08c422bc0e108ad0bfe08b82ff85fe1322190c32108e32ff4238c1f508e32f9c238c83d17c5117e22f847197fe11c65f18471862a0e4a234cbd1090d117e190845f853a117e167845f88d2117e22f865c88d32fb4234cbeb04f9117e149845f9682117e5fe845f9782117e5c4845f94f2117e541845f859e117e0a0845f88be11a62b286e288bf0b3c22fcbed05110c865f4832188d20c865ff83218642117e14e845f8936046a190c45f06432fb4190c4710643124c190c11706430a24190c6e306431324190c3210933075401f44938526124e22f849397da124e06a849381ba124e1e1849397d609f2238c23117c511a622f846997da0a1a1f3c14106150f561ea8be287bb2bac24343d5818e0f565f583d5862a1b8a063c141018d0b461688be883a32f9c0e8ce3503a10b5671f82d59c820b5671a82d582ee102a14ccbfd053320f45f340c7860e031e06e80c781c6031e14c80c781aa031e16a80c685df16045fe42d583760c2a12dc49b17f9077e08b81df83be1322117c9ff05dd076e75d81db90223ae207cc27f01f30b3c07ccf3301f3399c07cc22d01f31c6407ccf8101f30ac407cc49901f31cc407cc3eb01f1070e5458b7e82070c1c081c2830205059e5fe81678be2059e23484d481fb04bc07ec0fd03b5034654583d480730e4401cc4fb0073086401cc07f0073045c01cc66f007305dc01cce2700733b4c01cc64d0073321401cc0b900732fd401ccd9300730b3c01ccf330073399c01cc7e700733ae401cd0b30073025c01cc831007320d401cce370073429401cce3f0073396401cc3f100733b0c01cc413007300e4068c16501a31ccc068c71f01a3202c068c73501a31ea4068cbe101a3121c068c27301a30dc4068c01701a30454068c7db01a31f94068cbc301a32b5c068cad301a311c4068c5cf01a309c4068d04101a304d4068c0e501a30d4c068c33301a30aac068d08501a33e2c068c31301a312cc068c48b01a3096c068c1c308f500e61438039990a00e608b80398072034603f80d19516034604b80d197fe03465a180d181a2059e25d816795e6059e0728167822a059e3cb8167851221b2068c80501a31fd4068c49316fd00e616780399e6600e603f80399d7200e673380398c9a00e633780399da600e61c8803989f600e610c803982ee00e601c80d19cba03461f980d19d8e034621980d19c4e034641880d19c6e034671f80d19cb203461f880d19d86034620980d1845e034639180d19516034641a80d19b26034633580d180d6034620580d1845a034638c80d1856203460688167850e059e0b38bfe81a3034416ac0df05ab0c4c16ac2cf05ab3ccc16ac07f05ab3ae416ace6705ab193416ac01105ab3b2c16ac00f05ab3b4c16ac43905ab08ec16ac43f05ab0e4416ac4fb05ab086416ac17705ab00e416ace5d05ab0fcc16acec705ab10cc16ac23305ab116c16ac48105ab30ec16ac29d05ab18dc16acbf305ab18ec16ac28705ab18dc16acf8b05ab429416ad0b305ab2ffc16acb4305ab0dbc16ad04105ab0b54050436f978a0f9a03fc07f06df0b3c1c942b38bca0ace34082b385360ace52f83d282372f0c243407f97c601fe03f811b90622f9a03fcbff00ff046c03fc29700ff12b403fca8b00ff01fc159c2b306df20343de42bf8ba602f2159c4c50567161c159c4ad05670b3c159c0e105672fac159cbff0567131c159c07f05670a24159c11b0567045c159cbe305672d0c159c2b3057f20c415fc2bf06df055c1b7c80705950afe5f182bf97fe0afe54582bf90220afe16782bf81c20afe5f582bf82ce0afe1b782bf97c20afe16282bf86fe0afe41a82bf877e0afe15f83dd80a60f7632783dd82f20f76109823c857f2f8c15fca8b057f0b3c15fc0e1057f204415fcc85057f0c4415fcbeb057f0dbc15fcbe1057f11c415fc353057f050415fc085057f2ffc15fc3dd057f01a415fc2bf097312ac25cc8ab032901fe5ff807f951601fe167807f902201fe070807f851201fe03f84b98f2e088a23ecb6b08fb055c276422397d6088e5a182239786088e25c84ec80ff2ffc03fc11b00ff045c03fcbe300ff321403fc4c700ff131403fc58700ff2a2c03fc81100ff0b3c03fc7e700ff038403fcbeb00ff059c03fc28900ff1f9403fc7db00ff03c403fc11500ff2dac03fc18900ff061403fcbc300ff01fc111c371044718dc111c22308fb2fcc23bc06908ef174c23bc49508ef0cdc1ba43dd805a0f7612d83dd8a4e1ab2159cbff0567046c159c11705672f8c159cc85056702e45fa416b923e05ae52586808237131408dc4ad02370b3c08dcbe30237161c08dc6e3023720c408dcbe702372fac08dc2890237132408dc7e70237321408dc81102372d0c08dca8b0237021408dcbc302370f7408dc3490237163c08dc2930237098c08dc2f5023711dc08dcbf502372fcc08dc11b02d713e40b5caab02d72aa40b5caa102d71cd40b5c0b302d7) (ReplayFast.packedGroup 6 0x5a65ff8169968605a612b81698d0205a63e08169845e05a61108169866a05a6423816997c205a6206816989d205a61e6834480a71694029c501048101265f480498936012612f8049860e01265f0804997ea01260a98049868a012602980498b4a0126280804983921a0a015c35f00572fa4015c35d00570b3c015cbed0057126c015cbff0057083c015cbeb005715fc015c01900570dcc015cb430057084c015c005005720f4015cbe700572cec015cb3900572c9c015cb3500572a2c015c387005713d4015c25900572fcc015c18700570794015c0e7005701dc015c25f00570c1c015cbe100572fd4015c153005716c4015c05300570724015c401005705a4015c7e7005707fc015c1f30057068c015c52500570124015c02b03ef0c9c0fbc1f70509039e5f980e7872a039e08a80e7874e039e2e980e78982039e20f80e780fa039a1d3c185074f06241d3cbff074f155418b401986ba006600c83a7907a2f9a1c2c681070b2b841c2c229070b03041c2caab070b001417d43798ba60c5a1afc83517c50d7659a835d9662121a081c0c702070a0c081c34f02070c04081c3cf02072164081c42f020706ec081433d82fa0c8617a832195de0c8645584aa862b1f8c1c942cda0820b3217fc2cf05ff2fb414342e9859e0ba65f6828685af2fcc16bcf8b05ad0b862ba82e18752184216ec7e705bb295416eca8715b10b1e1a184f8851f32345f1413f84be04fe54386d4813b097c09f40818516020604e808181020a3a09fc13f058f1c84128c27b04a30d0c3e0417b8f4a119a07fc26301ff2a2c11b40d596860fe2063cbd1018f0354063cbe3018f20d45f44097818e025e0d7809681ab2f8c06ac40f01ab01fc06ac31501ab035407fca8b01ff20f407fcbe701ff052c07fc00501ff0e4c07fc3a301ff0a2407fc4a301ff2ffc07fc17b01ff0d8c07fcc3b01ff03fc128c18304a32f84128c25705b905ee5ff817b881e05ee15d817b84a205ee0ef817b853a05ee573817b95d205ee5f0817b86be05ee01f854681ff097c07fcbff01ff2d0c07fca8b01ff035407fc36301ff160c07fcc3b01ff0a7407fcae701ff0b1c07fc18301ff2fd407fc25701ff09ec07fc7c901ff059407fc72701ff1c8407fc52901ff0ba407fc19501ff0e9407fc00901ff2fcc07fc0ff02f50b7614e82dd87fa0b7606482dd85120b76132874284a32ffc128cb4304a30a24128c2bb04a30a74128cae704a32ba4128c3fd04a3094406442bb95160f1a148c25f05231c9c3e4425184ca03ae2a380eb86f20e1206ac0d501d70b3c5f640dd874e094206ac1f501ab2f9c06ac83d17c5025e18383de80f703ac03dc34305b9002e19a836a800b2f8c002c00b000b01ec002c117000b001404bcc85012d02c60c080b184f6137203dc00500f701ec058c83517c501ee058807b97e601ee06a807b857601ee1ea807b97ea01ee1a0807b801601ee5fe807b870e01ee03d80dd8b0e037620180dd8b1e03765a480dd8386037614e80dd891e03760f08bfe81ab0b3c5f640b197c602c620780b1850e02c65f180b1816203565e18bfe8163002c058cbff01632d3c058c00501633214058c31501630354058ca8701630a4c05840d59516035600580d5800a03565ff80d581aa037606e82918dc60a46170829197fe0a465a7829182820a4619e829187660a46442829085c32a84170c31905c31fcc1ed42bb80160aee0a082bb800a0aee17082bb85762f8a162ca8b005d0aee64282bb844a0c420f0cbc303c10a665e1859883c32a2c5c040d1951603465e18b88801711b4005cbeb04f90016167800597da0016002800b97d609f2002cbe9000b0344002c0050017084c005c00b03c30a4c0f0c14103c32d240f0c1c303c30a740f34079a16601e65ff8079857601e61b7807881a30b3c068c29301a303440f0cbe103c3097c0f0c6e303c32fac0f0c3e703c306445f140d183c203465f480d187aa03465fa82c4800b2fa4002c2cf000b2fb4002c1e1000b002c002c587000b0a4c002c00501a305e4068c28701a309f4068cbff01a32fac068c0d105330a641df400b83c2002e5f4800b80160bfe16782ff97da0bfe2c082ff89360bfe17f832197d60c860a0832186420d765a7835d80ea0d762ab828880eb079c03aca8b00e90c86167832197fe16e217fc2cf05ff2fb413e41e1859e07865f681e183c20bfe5f5827c83c32ff40f0c1e105ff2a2c0174299951600ba0f3cbe903cf094c0f3c0c903cf027c0f3cc1d03cf110c185407597d201d61298075819201d60b2807585fe01d608b807583e201d20f0cbe903c3002c0f0c2cf03c32fb40f0c1e103cf2ffc0f3cb4f03cf05040f3cbfd03cf0f540f3cbf503cf00140f3c58303cf0ee40f3c1e70533045c14cc289053309f414cc4c9053313b414cc7e705331e0c14cc29906432f24190c56506432954190ca87064302cc190c42706430dfc190c68106432f84190c2d10643282401b429997ce0a665f18299907a2ff20f3c0d503cf03740f3c1e705330a4c1e141e78532079e0f3832186422f8214ccbe905330b3c14ccbed0533078414ccbff05332d3c14cc1410533155c14441e797d2079e04f81e783ce0a660a9829985322f8a190c1410643050c5f142ff813e0bfe60e835c83c30b3c0f0cbed050d002e17f800b8642002e5f6800b8b06))) (q (q (ReplayFast.packedGroup 6 0x25676380958866025622880958e46025613f80958c9a025672c809597ce02565fe8095801a0256733809587e2025676180958826025622080958e32025615880959f6202568528095801e025621e8095887e02562408095800202565f48095990a025603580958816025610e809583f202561028095841a02560b880959f5a02561258095812a02a617680a9831a02a632a80a9803602a611780a984be02a639980a988561a6204acbff012b141c04ac24f012b421404ac399012b092404ac21b012b11bc04ac243012b412404ac2df012b11ec04ac437012b0fd404ac0ff059900de0fb8037808600de0548037815600de5f5803783fe00de00c8037830600de143803797fe00de5e480378ad600de01b8095860e02565478095825a025604a8348806f07dc01bc0ab006f2fac01bc287006f2ffc01bcbc9006f07cc01bc1f7006f11a401bc043006f0a1c01bcbff006f2f2401bc0a9006f006401bc227006f295401bc183006f2a1c01bc35b006f025401bcbf5006f02cc01bc3b9006f02ac01bcbeb006f15ac01bc285006f2f8401bcbe7006f2f8c01bc835006f2fa401bc153006f0a2401bc0e5006f0b2c01bc037007d08f61788f8c806f07dc01bc043006f060c01bc0a9006f2f2401bc019006f15ac01bc285006f2f8401bcbe7006f2fa401bc153006f11a401bc0ff006f14ec01bc49d006f00dc168422783ee089e143822797fe089e5e482278512089e055822797d6089e0ff82279516089e11b82279686089e1d781f3951607ce17a8236815709f40fb40a9991a2f8a021c1f700870d0c021cbc900872f9c021c2d500870464021c117008707fc021c01900872f8c021ca8b008708dc021c2bb008703fc021c28300870bd4021c58f00870a4c021c7e7008707cc021cbf500871494021c25700870a14021cbe100870d34021c077008702a4021c17d008725bc021cb0300870d6c021c83500870b0c021cbe900872fcc021c4170087010c02840a997c602a605580a9851e02a2055c83517d102a60fb80a9868602a654580a985aa02a65e480a9846e02a617a80a9822e02a623480a983fe02a614980a9857602a63f380a9869a02a611380a982ae02a603b80a984ae02a614280a997c202a614180a997ea02a629280a997ce02a60f980a98b1e02a65a180a981fe02a608c80a997c602a620b80a9815602a625880a984f602a62ac80a9847a02a602180a9853202a61c280a881570064055c4c50157089c055c15701571f9c055c2930157163c055c2f501572f24055c46901572954055c2dd01572b84055c35901570304055caab01572e84055cba3015702ac1aec55706bb2fcc1aec0c906bb14ec19d434d97920d3612b834d80320d365f1834d825a0d36147834d86b60d360d7849e86870b3c1a1cbff07250b560fb82d597d609f20bac17517cd0b0e00c82c394be1242159cbe705672a2c2124285818e027609f809c846718c4119cecb046710e4119c453046708cc142cefb050b10cc142c64d050b12bc76340c383ee030e5fe80c38b0e030e5f380c38566030e06183d284f307dc13ccebb04f301fc75c422f97d208be53e822f89120d0a107c1a905a9081e1678f3283ef0b3c5f641b197d206c610a81b1807e06c603a81b182ca07da07dc2db01f705c407dcfa701f71cbc07dc2c301f73eb407dc46301f7090c07dd04301f7421407dc46f01f7081c07dd04701f7141c07dc2df01f706c407d41ff84fa07fe0638bea83f72fa40fdc25f03f7050c0fdc3cb03f71ccc0fbc85102d103fe5e280fe83cf2d0c1b741c981be07ea0dec627037b18c40dececb037b10e40dec43b037b3b4c0decec7037b0ec40dec3f3037b389c25a416989421f1a0a7cbf5029f09e40a7c3ad0d35012610a804990a2079a00cc01917c500ae5e4822880330d7c00ccbe900330d7400cc2cf00332fb400cc49b003315fc00cc0190057077c015c28900571f9c015c02b00932ffc024ca8b00932f24024c257009301240a7cbeb029f031c0a7c14f02d305940b4c03f02d305a40dec5d7037b09ec0dec1bd09e505a61ae816986be05a65f48169859e05a65f681698afe05a624d8169803205a60ef81698fce05a6015816997fe05a65458169979205a6024816997d605a60638169829e05a60b28169807e05a61448169826205a65f58169968605a6165816982a22e220a7cbeb029f2fa40a7c2cf029f2fb40a7c289029f1ef40a7c161029f2d0c0a7c61300e9012616786e280570b3c0434019859e00665f68019850e006641e801997ce00665988019966a00665ff8019803200ae1ae802b86be00ae5f4802b829e00ae545802b805601263f3841680570d74015c2cf00572fb4015c57f00570384015c2bb17d500665ff8019907a00665f380199662006659c8019964e006659a8019803200ae1ae802b8afe00ae1af802b97d200ae167802b97da00ae24d802b951600ae107802b842200ae5f5802b86e600ae0158049809205a60cb8169897e05a604b81698a0205a65fa81698b4a05a623981698a8205a61a68169857605a6033816997c205a63f3805381360daa024c35d00930d7c024cbe90093083c024cbeb00930dcc024c21100932ffc024c2cf00932fb4024c00d009315fc024c49b00932a2c024c04900a70e54029c11500a7014c0b4c00902d305a40e4c7e70575) (ReplayFast.packedGroup 6 0x4e1be801397ce004e71b80139516004e5f18013819e004e5f98013990a004e0ca8013830e004e18c80139786004e3f380138fb6004e18a801380f2004e571801383ca004e00e8013802600e6078803980de00e65f08039800a00e60be803985f600e65848039898200e60c08039805a00e60048158803b006400ec1f7003b081c00ec1db003b2bac00ecbfd003b003400ece67003b13ec00ec219003b189c00ec631003b3b2c00ec24f003b1f6c00ecbe3003b2fcc00ec187003b3e2c00ecd93003b2bcc00ec313003b003c00ec293003b2de400ec271003b05f400ec823003b42cc00ec06b003b18ec00eced3003b028400ec48b003b083c00ec177003b08cc00ec439003b072c00ece5f003b080400ec40b003b116c00ec23b003b1bac00ecec7003b085c00ecf83003b10fc00ec039003b10cc00ec3f1003b117400ecefb003b07f400ecec3003b007403dc72300f7104c03dc3eb00f73dfc03dc44100f73e5403dc71905ad01e60fb807980e201e6575807997fa01e65458079870e01e65f98079832a01e618a8079978601e618c8079853a01e656a80798df601e61b68079967e01e61cb828880832f8c020c0f100830c44020c325008309d4020c11300831304020c04102f901c65f18071906201c65f18071803601c65798071800601c6575807197fa01c614e807197ce01c654580718c6e01c622380718af201c65f9807184de01c618c8071978601c614c8071830e01c6571807183ca01c63ed8071866a01c603780718b1e01c6149807196ca01c6206807182fa01c64ef80718ac20dda037cbe300df3214037c0f100df0c44037c32500df0014037c17d00df0d54037c2fb00df1304037c18b0083174c19b401b95d6006e5e2801b97fa006e14e801b8632006e545801b803601063f0804197ce0106020806f89d601be2bc81c0808307dc020c3ff0551006e5e2801b8532006e03d801b8af2006e5f9838680072bac001cbfd0007006c001c00300830a64020ca8b008315e4020c19500830e1c5f9400383ee000e00d80038006010608b82a8803707dc00dcaeb00372ff42c3400383ee000e575800397fa000e2c3800395d6000e5fe8003853a000e101800397ce000e001801b89d6006e2bc801b8532006e64a801b803601065e680418dbe145a00dc20300372bac00dc16300372ff400dc003003715e400dc29900371f6c00dc3190037063400dc1ab0037038c00dc0df0037035c00dd04100372f8c00dcd930037010400dc01b00df40bc037d03100df2784037c07100df2fac037c7f500df127c037c2fb00dd01c60fb827c80df40bc037d03100df2784037c9e300df037c037c0d700df2fac037c3db00df04d4037c49f00df136c037c30300df01c4037c06f09b101064118be2803707dc00dced300372ff400dcbe7003738dc00dc29d0037123c00dc57900370c1400dc29900371f9400dcc9500371f6c00dc4eb0037112c00dc423003707dc00dc2070037006400dc0d70037037c00dc2eb003713ec00dc2190037189c00dcbfd0037003400dce670037076c00dc2330037116c00dc1770037389c00dce3f0037397c00dc3f300373b1c00dc4330037038c00dc271003701ac00dc40b003707f400dc723003709fc00dc41500370fc400dcec30037104c00dc22d00371c6400dc2b100373ec400dcf81003718c400dcecb0037003c00dc439003708ec00dc43f0037120400dc0010037093c00dcf8b00372fcc00dc3190037421400dc29d00372de400dc0b900372db400dcb65003700cc00dd0b3003701e400dc3770037029400dc0a10037122c00dc2a3003714fc00dc0f9003709dc00d4003840e000e0fb800383b6000e06b800381be000e175800389f6000e10c80038406000e71b80038c4e000e575800397fa000e5f38003801a000e73380038c62000e765800382c6000e071800384e2000e0d580038006010600780418436010682080418706010612c804197c601066c9804190460106153804180d601067698041841e01060bb80418872010611980419cbe010620580418476010622d804187e6010610b8041887e010624080419d8e01061f8804188660106761804183fa010620980418e46010611680418e3201061438041803201065bc80418172010685980408437098c0b1420390622f8a0c6caeb031b2ff40c6c29d031b0634101c7e104071bec14c418d80320636103818d83ee0636137818d82c6063606b818d81c60636138818d83560636001818d81be0636575818d97fa06360ed818d853a06365f3818d801a063637d818d8be20636211818d9cce063614c818d96f20636131818d81720636859818da08206365fa818d9f7206361c1818d84b2063618a818d97c606366c9818d8ad20636050818d90460636769818d82ee0636140818d8552063601c8efa82c706ac0b1c0df02c7035c0b1c3c302c707dc0b1cbeb04f904b6103871681ff031c07fc29b01ff297c07fca4901ff0d5c12840b382c60a92055cae9078502a65fa80a987720cba00cd0a300330064852409583ee02565f9809597ce025608d80958b06025601b809582ee02566c9809583ee025610380958bfe025676980958722025627d80958432025671b80958c4e025671380959c7e025672f8095840602561fb80959d9a025621c809588a6025622d80959d72)) (q (ReplayFast.packedGroup 6 0x2fe52580bf899602fe0c980bf95a602fe56480bf84660e72043c041010f2f9c043c537010f14ec043c637010f2fcc043cbf5010f247c043c307010f062c043cbeb010f2a34043c2ff010f2ffc043c087017f045c05fc1df017f060c05fc1ab017f1f0405fc5b30d01021e03980b880eb11cc03ac479053d01ce020807397ce01ce29d83ee8093146c5f44041808201264188be880831f84020c20f00830104024c83d01f10106020804985fe01265e18bfe808307fc020c53b00830104024cb6b00930124039c15700e7155c039c83100e901260ad804983fe01260708049951a012629d80498b8601263de80498f0601260b280498e4a012612e8049819201260cc8049842201262ab8049848a01260a8804981722fd2020c1ff00830384020ca8d008314ec020c0410093170c024c7bd00931e0c024c72900930974024c087009309d4024c22917fd01060ad804183fe01060708041951a010615e804197c201061f080418a7601061838041864a0106194804197ea0106239804188f2010605f80418b3a0106020804995b2012657080498182012609b80498302012612e80498d9a01263ba80499062012607a8049809201ce1168073830a01ce18b807382c201ce20e8073824e01ce0a48073848a01ce41e8072824f11e4093c473024f14ec093c0c9024f0844093c245024f20f403940bf857a02fe5f080bf824602fe09380bf968e02fe25880bf82ca02fe39280bf807e02fe07a85d6808307fc020c30700832fd4020c479008311cc020c0e100832a34020c3e1008314ec020c59d0083010405fc165017f1c9405fc25d017f032405fc1990bed0106546804195b201065708041818201060ff804186520106192804182b601060708041857a01065f080418a7601063e280418eea0106418804181ea01060248041851a01061168041830a010609a804190b201060b08041883a010641e80418be20106211804197e601061c4804185fe01065ff80418516010626080418ae6010602080bf915602fa039c06100e70a7c039c38900e70eac039c073098108b6165822c851b07fc146ca8d051b0af4146cbe1051b14ec146c28d004f009c064428d860e0a365fa828d84220a36122828d907a04ea0adca8d02b714ec0adc47502b7056c146c3c9051b155c116428982c20a16107828580ea0a1610a828584ca0b2a0ffc1ff050b2ffc11d41ff850a07fe29d81ff80fe07fe2df81ff87ae07fe0ff82898c6a0a265f98289907a0a2609d85f083ff14ec0ffc28503ff091c0ffca8d03ff1f8434040e197d603820b3cbf302cf041c0b340fb83f203ee10281f48033006407d41f783fe07da062c0c503ed0a1e2e481f6850b160c0fb427d84fa07da140c2cf0dc509de167848480ff01fc0fb427588d607da12cc3e503ed060e0c181f684a30a340fb4031806207da06dc0db03ed092e16783a284930b3c1c940cd859e033211dc2cf072508ce14481f6840f0d8c0fb41ad840e06b2082c10503ed021e1678086845f081c38c40a180320282116c4a303ed08ae33481f6844f006415a421b859e197210cc2cf0cf5085e14481f6815b02b40fb420f851207da106c59503ed080e25181f68403123c0fb41fd8032122a0fac207041907ae24b81f681c30b3c07041dd865607da08cc11903ed044608881f683b715f40fb41cf987607da0e6c27d03ed072e14b81f683830a1c0fb41b7859e13220d5c1f503ed06362c181f683170b3c37141678736073a0b1c1f702c7045c0b1c1df02c7060c0b1c1f50f79056657880028227044c211413b897a2ff2089c4b717f9043e1be8bfc821711245fe4107889e2ff207ec3c103ed03e617781f681db0e0c5fe40e38fce111206bc29d02cd00ce0198bfe819f043c5f140a581da03f2046c33903d501f64188be8809b0064026407b840e01ee11d843e80f3081c03cc455087d01c627d821880df081c16c4039840e1caa00ec28703ed00360fb800d851200365fe800d801a00765f3801d853a0076137801d8be200765f9801d8df60076211801d836e00765f5801d9686007600e80398fce00e63ee80398fda00e6367803997c600e6118803983be00e62608039811a00e60858039800a00e60be803981da00e60748039868e00e60b38039862200e648c803980fa0c5a00ec1f7003b0a2400ecbeb003b2d0c00ec01d007304c401ccaf100732bbc01cc12f00732fa401cc1f700732ff401cc00d00732f9c01cc29d007309bc01cc423007306dc01ccbeb00731b3c01cc16700732f8c01cc107007308c401cc0050073039401cc17d00730b2c01cc5df00730ff420c401d83ee00765e1801d851200765fe801d801a007614e801d84de00762f8801d97e6007601c801d9516007201ccbeb00732d0c01cca99007304ec01cc319007314ac01cc62117c50076137801d853a00761d284ca80370b3c00dc28300372f0c00dc3a10037034400dc7e100370a7400dc4c90037091c00dc41b003708ac00dc1cd00370774208401383ee004e5b380138512175a001c1f700072bac001cbfd0007161c001caeb00072ff4001c0030027004c00dc38700372a2c00dc19517e5004e001801395d6004e5fe80138af20a62001c0030027045c37540038036000e820800395e6000e001801395d6004e5fe801380e2004e1c48013894a004e1c18013870e) (ReplayFast.packedGroup 6 0xdd2026cbe7009b17a4026c107009b09340d04043853a010e0e0804381ca010e17a804381a22ffa020c02700830a74020c25b00831f8401b40278fc2009e5f3802787de009e0c580278fca009e3ed8027992a009e01380418fce0106020804381f2010e107804383be010e0e0804397fe010e5a1804389da010e0c280438312010e06c80438446010e5f980439786010e1b8804388ee0392013c7e7004f0104013c0f9004f083c013c1df004f2d9c013cb79004f0bdc013cbe1004f009c021cbe900870704021c27d00872ffc021c4e300871fcc021caf10005009e10780279022009e1fe802789c6009e132802680830104021c7e117cd01063f38041831a01060db804183be010615b8041907a010a010c53b00430104010c18b004314dc010c04d004307dc010c03700432bac010c0750043083c010c02100c72d9c2714021808200865f380218a6e00860268021806e008601080638fce018e0ef82b6804314ec010c041004314dc010c04d004307dc010c03700432bac010c07300430084031c18b00c72fac031ca8d00c71ef4031c6f700c704c4031ca4900c700ac031cbff038100865f9802197ce00865f48021951a008603b802184be008618380218f2e00865f0802197ea008620b8021809e008615c802188e6008623c8021868200860648021806a008601080638a12018a039c20f00e701cc040c53b01030104040c53701030134040c1f7010300dc040caeb010301d4040cbe701030fbc040c18b01032a34040c081010f1f04043c4e3010f1f9c043cb6b010f077c1ca408180e60206020808197ce020629d808187de02060c5808197d60206040808796d610b2040c04101032f9c040c18b01032fac040c53701030134040c78301031dec040c073010300dc040ca8d01030204043c163010f04c4043c21b0a190206020808197ce02060c5808197d6020602680818a76020629b808183ee020601b808195d6020603a8081859602061f7808180e602061ca808181d202060728081830e020611d808197fe020603480819792020658180818ba60202039c04100e714dc039c04d00e707dc039c18700e714ec039c03700e72bac039c07500e7062c039ca8d00e72d9c039c20f00e7138c039c79700e701cc043cbeb010f0b2c043c4e3010f1dd4043ca5f010f0c5c043c919010f2ca456c407597d201d60c5807597d601d60d8807587fa110a039c00500e70104039cbe700e70134039c53700e707dc039c03700e72bac039cbe900e714ec039c18b00e72fac039cb6700e70a24039c98300e70fbc039c5d300e71304039cae9083d013629b804d808201365f3804d8a760136043804d809a01ce024807480bb2fcc02ec68100bb246402ec31700bb174c02ec35300bb04d402ec19500bb2f0c02ec13f00bb0c8402ec17d00bb107c02ec33300bb033c02ec36500bb02945c4404d808201365f3804d831601365f5804d810e013623f804d809a017629b805d8a76017617f805d8c6e01765f9805d80e60176546805d80fe0176042805d800a017603a805d80ba02565ff8095a05e0256818809593be02560ca80959786025639a809595e2025625d809583e61b8202ecbff00bb2fcc02ecbeb00bb021402ec05d012b09c404ac977012b0c840ca404d8a6e0136020804d97ce01360c5804d97d6013629d804d810e013617f804d97fe013631b804d83060136060804d87d20136817804d809a0256002809580ea025602e809584e20256254809595e607ca02ec18f00bb2fac02ecbff00bb01fc02ecf8b00bb3be402ec09500bb2bc4001404d808201360c1804d818201361ff804da08201361f4804da05e0136087804d812e01367dc804d97ce01360c5804d9df2013613c804d9c6e01365f5804d87220136038804d8c4e0136326804d80ba0136765804d9cba0136043804d88fe0136733804d87e60136763804d88760136037804d88e6013623c804d82da0136713804d9c7e013672c804d87e20136761804d886a013601c804d84fe013629b804d8fce013610f804d88820136117804d856201367d8804d88ca01367c0804d85fe01365ff804d846601360ef804d8fb6013629d804d96860136283804d849e0136007804d80f20136240804d8002013631b804d97e601360c3804d9f160136039804da10a01365f4804d850a01360c2804d831201361f6804d8a7e01367bd804d88f601367c8804d809a03867d680e1836a038623180e188de038682380e18c52038682180e18486038639780e19f4e03862b480e1868a03865f080e18852038617b80e18bb6038603483c48183021c060c53701830104060cbe7018314ec060c06101830914060c18f0183108c060c26f018313ac060c29b01830bfc060cbff0183062c060cbeb01831f9c060c2330183077c060cb43018318dc060cbf30183061c060c07301832a34060c03301832f0c060c1e501830124060c1c901830014060caf101830d54060c0e7018308dc060c79708f902fe08b80bf844a02fe2af8408812f021c04bc47f012f010404bcbe7012f062c04bcbeb012f14dc04bc53b012f18dc04bc073012f2a3404bc2ff012f2fcc04bc91f012f0c1c04bc187012f2ffc04bcb43012f02fc04bc681012f1f9c04bc7db012f077c04bc09701830c74060c395018325b4060c333018323fc26840bf8536)))) (q (q (q (ReplayFast.packedGroup 6 0xea4012c3bf0c9d002e013800b80fa002e051800b8132002e12a800b822e002e0c2800b81f2002e021800b8042002e2a0800b804a002e1c4800b8736002e087800b97e6002e327800b8bc6002e0d9800b8096002e2f3800b801612ca02ac0f900ab085c02ac04300ab008402ac11500ab0c2c02ac1df00ab163c02acb6b00ab150402ac48d00ab2dec02ac26b00ab01fc02ac61301c501365f3804d8086013602a804d809a029604f80a5841602563f0809595161ef202ac22500ab015404ac231072902060ae80d280e7193c039c2d302f10136112804d815e0e52021c043009b01cc026c1c1009b2ffc026c25b009b2fa4026cc85009b0a74026c027009b1e0c026c04d01031f9c040c081012b0f2c04ac4bb012b059404ac267012b1e7c04ac095014b05ac052cbf3014b2f84052cbe7014b03e4052c107014b013c052c1a3014b17a41264095853a0256021809597ce02560398095804e025612d809597d2025664280958102025625d8095879602565f08095809a02563f380958ef602560e0809597fe02565fa8095812e059a040c04301032f9c040c0730103009c040c1c101032ffc040c25b01032fa4040cc85010303e4040c7f501032144040c8450103214c040c081012b045c04ac225012b0254052c39b014b17a4052c26f014b13a4052c0a501531b5c5fa40a5860e029618580a58b1e029618d80ba812b010c04ac29d012b2f9c04ac073012b009c04acbf3012b096c04acbe9012b020404ac853012b013404ac7e7012b1dec04ac1c1012b2ffc04ac0f9012b025c04acbff012b0254052c1f101a1025e39a80978f3e065204aca8b02c5020614e808180e60206013808190a2020612d808197d2020602680818fce02063bd8081810202560e0809597fe02566428095804202560fd8095822a02561888095863a02565f0809580ee02563ce80958f4602562c7809597ea025604a809797e6025e2d980978d02025e19a809786d2025e1648097899e065204ac0210151013614e804d80e60136013804d810201360e0804d84b601365f4804d990a013607c804d804201360ef804d83f601365f0804d809a02564288095822a025618e809580ee0256054809583be025618e809597ea025618880958b1e025608a80958f4602563ce80958f2e02563bd809597fe02565f980958b6602563408095866a02561b480958592021e2678194809b0a74026c073009b096c026c081009b010c026c0f9009b2f9c026c1df009b07ec026cbe1009b009c026c77b009b0704026cbff009b2fa4026cc85009b12ec026c5bd009b1cd4026c795009b1e7c026c04d010f06545f9408180e6020612d808197d20206642808181f2020614e8081808602065f3808183560206013808183be02063d0808182f612ea039c04300e70a74039c207006d010e2468043907a096a020cbe90083084c06440278086009e0208027804e01ce039808184b602062468081951602065f3808180c602060d5808197c202061a78081810a02063e2808197ea020639a808182ce02060ca808197fe0bfa039c04300e70104039c0f900e7009c039ca8b00e701cc040c72501031cd4040c71f01032f9c040c63701032fcc040c19501030bfc5ff40738c3e01ce0d5843080c71084031c29100c706ac5f340438502010e10780438082010e01380438086018e031807382ca01ce0ea80738f8a01ce3e3807396d2129a031c20f00c72fa4031c25b00c700fc031c66700c72ffc17f4043841e010e5f4804384b6010e07c80438042010e0218063865a018e01f806389c6018e19c80638a820dca021cbe90087096c021c0410087009c021c16500870754021c61f0087010c031cb6900c70bdc031c4e300c70bf45f0404181f20106013804183be010610780418082018e5f4806384b6018e031807382ca01ce03980818086020617b808197c202060e08081983a02065ff808184a602065a18081842a138a039cbe900e70084039c26500e709ac039c25300e71504039cc1d00e7163c039c2f717c1018e020806397d2018e12d806381f2018e107806383be018e0108063865a018e0648063807e018e132806389c6018e19c80638a820dca020c02700830104031c06300e701cc040c081010f2a2c3e24081838202065ff808197c202060b280818e4a020639a80818e3e02063da8081809a02060ca8bf280e703e4039c02700e70104039cc8500e7077c039c7c100e72dec1ca406384be018e39987c68083083c020c02700830104031c29d00c70704031c27d00c72ffc031cb4300c7138c031c4ed00c7018c039c15700e72a2c039c8030f91018e0e0806397fe018e5a180d0809b2f9c026c107073d010e23e804396f61f22020c027008303e4020c1df0083083c020cc8500830704020cbff00832d0c020c27d0083138c020c7f300830104021c043009b0e54026c7bb009b0564111404388fa010e54587c8808303e4020c7b700831ee4020c73500830e54020c31900832dcc020c3a507c5009e01380418a6a010610180418fce01061078041804e01060668041822e010614e80418082010e5f48043891a010e642804397ce010e01b80438316010e0e0804389da010e3ed80438fca010e5ff8043830a010e0c4804380860136034804d805a0136026806397e6018e2e98063866e018e24a80639786) (ReplayFast.packedGroup 6 0x2fc025c40300972ffc025c3350d0100ee5f3803b848e00ee14383aa8047002c011c0f90047010c011c02100470bfc011cbff004700ec011c58f0047012c011cb6b0047009c011cb7900471dec011c29300472dec011c2f500470a0c011cb7300472fd4011c05500472f9c011c18b004718dc011c3ef00472fcc011c5b300470794011c05d004713e4011c42b0047008c026cbe1009b0cfc026c14f009b0b24026c345009b0134043c197010f1e7424f405d830e01763ba805d97d201763cd805d850a0176062805d86f2033a02ac03b00ab163c02ac0f900ab010c02ac04b00ab2fa402ac28300ab2dcc02acb7b00ab009c02ac77b00ab0bfc02acbff00ab002c02ac3bf00ab015402ec09500bb055c02ec08700bb1f8402e408797ea021e0108087867e021e0a780878592021e043809797c2025e39381d8810f021c5f440958086025607c809580760256025809597d202562c78095804202565bd809585fe02565ff809580aa02561df8095850602565b98095804e02563bd80958016025608a8095828602563cb809597c2025602e8095829e021e198807280bb0cd402ec30d06a101561e48055829a0832025c07f00971234025c02100973214025c04b00ab0c7402acbf500ab2f9c02ac04300ab045402ac2ff00ab2ffc02ac0f900ab18dc02acbf300ab00ec02ac58f00ab002c02ac02700ab1dec02ac79d00ab1e5c02ac7a300ab16cc02ac68100ab0cd402ac33f00ab0b24026cb79010d012e01d804b8096013603f804d990a0136013804d96f20136428804d8f4212ea025cbe7009701fc025c2ff009700ec025c1570097010c025c0f9009718dc025cc850097009c025c04d00971dec025c73500a900ee17f803b97fe00ee01d804b97d2012e642804b872a012e188804b97d2012e642804b804e012e3bd804b8f3a012e428804b82b212ea01dc043007701fc01dc2f700772f8401dc0f90077008401dc0950077150401dc04b007700ec02ec4eb00bb132c02ec0ed00bb017404bc09f012f0cb404bc0b3012f052404bc13b012f1754039405d80860176025805d806201765f9805d804e01763ba805d8ef6017617f805d97fe01765a1805d80fe01761ca805d8622017605c805d865201763d2805d8f2e01763d1805d828201762d9805c80a7053c039404b85fe012e5ff804b804e012e04a804b8eea012e3bd804b80fe012e010804b9686012e17b804b97c2012e14d804b8096014e1ca80538622014e05c80538652014e19d80538f4a014e3cb80538f46014e0a0805c80970084025c0f90097010c025c5410097009c025c77b009701fc025c09f00970fbc025c23100970cb4025c3c900970e2c025c0b300972f9c025c1490097012c029c07f00a703e4029c3bf00a7025c039404b8a16012e025805382fe014e0cc80538ade014e3f08053876e014e5e18052812f03e404bc0ed012f108c12040958086025603f809585ee02565f0809584d202561d48095876a02561b9809585ca02560d78095832e01ca02acbff00ab2fcc02ac5b300ab1e5414c404d82d20136428804d96f212ea00eca8b003b2f0c11b400b8086002e07c800b8016007631b801d97e600761f7801d80ee007600e804d8b1e01361dc804d872a01365fa804d8472013612a804d83be01363f3804d8616013609a804d86a60136545804d82c6013608e804d804e01363ba804d817a0136199804d8b6601362e985e6803b010c00ec0f9003b002c00ec637003b2fcc00ec3ef003b062c00ec077003b008400ec541003b0ce400ec04d003b009c00ec77b003b085c00ec055003b08e400ec255003b077c00ec7e7003b2a2c00ec567003b01f400ec2cb003b06c400ec01d012b025c5ff407d97e601f62d9807d8eea01f63bd807d86a601f603e80958366025619980958642039203ecbf300fb0d4c03ec36500fb04cc03ec19500fb0bfc5ff405581f20156021805580420156005805587de015603b8055804e015610b80558a82015619c80558c6e01565f98055872a015608a805586e201565bd805596e601560c2805581ca01562d98055830e015602a807d8ba601f630a807d83ca01f65ff82fe80ab0bfc034404d8042013607c804d808601362a0804d86720136005804d8c6e01365f9804d87de01360c5804d80ee01360d5804d83be01361ca804d822a01361b8804d84c201360f1804c808b100c022c407008b03b4022404d81f20136021804d804201365b9804d82820136062804c801701dc005cbe7001703e4005c04300170084005c0270017002c02ac23100ab075c02ac3b300ab015403ec1df00fb216c03ec85900fb0e5403ec0f300fb098403ec2f500fb2dcc03ecbe100fb031403ec5d9009b1304026c0cf009b036c5f9400b80ee002e5f3800b8086002e005804d813e01361058094801701dc005cbe70017009c005c7830017010c005c02100170154005c07d0017002c026c395009b2dec026c2f5009b2dcc026c0e5009b065c026c04d014b323c052c727014b1ca4052c20b014b0974052cbe1014b193c052c2e1014b2ffc052c2750451013603b809480172f9c005c07700170154005ca8b00172f9c005c07700171f84005c0f90017077c005c027001701f4005c78300170134005c0430017159c005c2bd00171ca4005c20b00170974005cbe1001709d4005c00b014b)) (q (ReplayFast.packedGroup 6 0x76179801d9f1a0076173801d9ee60076241801d889a0076005801d97a20076545801d85c60076859801d97fe0076050801d81aa00765a1801d87420076414801da08200761c0801d854e00760a2801c805f004c017cbe1005f006c017c027005f002c017c469005f2b9c017cbd1005f2a2c017c1cd005f2fac017c835005f040c017cbf5005f0ae4017c02b005f0704017cbff005f2d0c017c1bf005f095c017c58f005f032c017c6f7005f0dec017cc51005f0e04017c319005f01dc017c179005f02c4017c30f064d00ae5f0802b813200ae10982348043002c010c46900432b9c010ca8b00432f44010c2e30041009e0a98027907a2f9a011cef90047399c011cbeb00471934011cbd100472a2c011c2e3004700bc011c271004711a4011cae7004742cc011cbff00470284011c0d500472d0c011c1bf0047095c011d0410047032c011c2c7035900865e88021841e00861018021838203aa00dc1cd0037031c5f54013839a004e5f58013818e004e0c8801397d6004e1c8801380e2004e77c80138016004e85980139cce004e12f80138c9a004e00b80138766004e0088013a082004e1fd801384f2004e1c080139d96004e6c9801380f2004e41e801397ce004e71b8013806e004e54580138c4e004e84280139976004e574801395ce004e72e8013854e004e138801387e6004e03580139d8e004e0d480138876004e71f801380de004e72c80138902004e1f8801388c2004e01c801384fe004e41480139da6004e0bb80138582004e2058013845e004e10e80139f02004e0fc8013840a004e0fa80138e62004e11380138026006e18a801b814e09ca009d085002742cc009c227002711ec009c315002707f4009c09d0027095c155400b8016004e5f5818a8017002c009c013003720d45f440138016004e41e80138026006e5f9801b8016006e52f801b831a006e00d8021808600865f3802183ee00865458021806e00865b380218042008e08b80238512008e0b180238306008e09880238056008e1748bfe80432f9c010c01b0043010c010c01300432fcc010c00b0043297c010c18d004300dc010c02300432f84010c5b10043028c010c021004f2de4013c3ef004f0e54013c077004f0c1c013cbd1004f02ac013c2b7004f106c013c197004f0cd4029401b906a002a009c0130037006c5f440138026009e02c802780ae009e00580278086009e0108027804e00ce5f08033816e00ce2848033907a2f9a009c01300672f84013c18d004f002c013c0c7004f2a2c013c025004f2f9c013c023006d00963f082bc8047062c011c18d00472a2c011c25f00470644011c00b00472de4011cb6700470bdc011c1170047077c011c2170047058c011c6eb0047018c011c52b004704c401240138016004e0c68013804e004e01b801395ce004e00d801397d2004e0c680138046004e013801397ce004e0a980138086004e06480138016004e01b801380ea004e5b38013809e004e0c5801385d2004e01980138252004a019c211006705d4019c17f00670024019c50d0465009e41e800a804b1e0c012c42f004b07042864023818e002a00ecef9003b38dc00ecbe7003b399c00eced3003b05dc00ec175003b10cc00ece27003b05fc00ec039003b38fc00ec2a1003b0b04117401b906a002e011800b81f2002e021800b83be002e3f3800b8016006e545801b803600765f3801d8c6e00760d5801d97e60076042801d804e00762d9801d803a00963de80258e6a009617f802585322ffa00ec1f1003b0bfc00ecbff003b0074012caf10531006e418800a802b043c00ac113002b108c00acbff002b00f400ac3bb0d01002e07c800b8046002e0ef800b822e002e3f3800b84aa002e11c800b844a002e0dd800b801600560218015804200565458015802a006e5f3801b8c6e006e0d5801b97e6006e013801b8b66006e00d80258b1e009613480258616009603e87bc8037062c00dcbe900370bfc00dcbff0037010406140159516005607c8015804600560ef8015822e00563f38015844a00560058015808600560108015848e005600a801b8316006e0ce801b8356006e275801b8036009617f8040803703e400dc0230037077c00dc7e700372a2c00dc2bd00372f8400dcbe90037010c00dc3a9003709a400dc7bd003700941054015951600565f480158046005607c8015808600560228015877200561d4801597ea005600d801587360056087801597e6005600a803380662f8200dcbf50037077c00dc7e70037045c00dc2170037089400dc4230037070400d4033810200ce327803384160eda00dc26f0037091c00dcbe900372ffc00dcb4300371a0400dcbc3003713a400dc33500372b8400dc3490037006c019c40500672a84019ca9900672bbc019c03d006707bc019c0ad006700cc025c0810097167c1d5404581f201160118045822e01160108045808601162a0804584d601161238045951601160ef80458fce011611280458016011602580458042011607c8045848e011617f8041873601065f9804181da0106087804181f201062a0804197d201065ff80418d02010619a8041923e010619f8041864601060a78041808a01060338041811a0106039804180820136290804d80be01360dc81e8809703e4025c1df00971f9c025c2250097045c025c4230097) (ReplayFast.packedGroup 6 0x5603f8015950600560d580158246005609080158fce0056110801597c200562d8801582620056180801597ea00563de80158652005630f801597c6005631b801595de005609780158256005609280158eea00560088015850a00565b2801596ba00565a1801582be00561de801597fe00563028015802a0d1200cc00b17c5004e5f9801397c6004e0c3801382ae004e0c28013819e004e1a980138f82004e15f87bc80232fcc008c0e500230ccc008c35306c9003e5e181be8013002c004c11b00132ffc0e04001801600060008009853a002608d800997fe0702000c001001318dc004cbe700130024007c83117d1002600080098c6e00265f380098fc20026000800980260026211800980fe0026004800f84820322004c00b00130004004c03100130044004cbff0013046c004cbc30013006c004c00f0013083c004c1df001308c4004c0130013108c004c26f0013042c004c29b00130184004c07f001318dc004cbe700130594004c15d0013051c004c03b00130eac004c17f001331f4004cad90013002400cc019003b02b400ec24b003b08ac00ec203003b177c00ecaef003b2fac00ec0ef02190046000801180260802007c001001f00c4007c013001f108c007c637001f2f9c007c00b001f399c007ca8b001f0094007cbe1001f0074007c24b001f2fac007cef9001f003c008c20117fd003e13c800f8c9a003e71a800f8722003e038800f8c4e003e72e800f87e6003e763800f97ce003e0de800f801e0046008801f9d96007e03d801f80de007e240801f8132007e051801f8ac6007e6c9801f8fc2007e545801fa166007e5e1801f837e007e0f3801f8136007e104801f8b1e007e141801f85ea007e820801f881a007e5fa801f9f72007e138801f86ce007e01e801f80d6007e050801f8c9e007e0d4801f83a2007e156801f8ad204b200ec01d003f092c5f5401d80020076018801d8c6e00765f3801d8fc20076005801d951600761f0801d804a00765f0801d80260076085801d85360076030801d80fe007600e801f9786007e08d801f837e007e14c801f8136007e2c7801f8506007e090801f97ea007e37b801f8572007e03b801f80ca007e2e2817e803b08045ff401b8002006e009801b80fe006e31b801b97ce006e545801b81c6006e2118240803307b400cc8e50831005e1498017823e2e02000c24b000320f4000ce3700032fac000c391000301c4000c62700033be4000c00b000311a4000cae700032ba4000cbd100034214000cbe7000309e4000c00f0003004c000d0b30003031c000ca8b00030b14000c64d0003399c000c27100030044000ce5d00033b2c000c3f3000301e4000cec7000310ec000c06f00031204000c01700031f9c000c10300033ee4000c0190003029c000c6f7000303fc000c2730003074c000c25700032b84000ce2700032ffc000c2ab000304e4000ce3f00030b6c000c1fd00033dd4000c829000311ec000ced3000310cc000c2c1000300e4000c22f000309fc000cf7f00030ac4000cfb100031194000c001003707d400dc205003707e400dc21d0037102c00dcd9300d50006000801b82e2006e176801b8e62006e7d6801ba082006e11e819a8033002c00cc83d00332a2c00ccbeb0033005c00cc7e70033040c00ccbf500330d0400cc46900332bac00ccbe900330acc00cc2790033031c00cce3700332ba400ccbd100332f9c00cc013003301dc00cc25f0033014400ccbe1003300ac00ccd930033027c00cc0a300330ae400cc0190037037400dc2af00373b4c00dc1770037008c00dc08300370bc400dc04907a100660058018802f002c00bc83d002f2a2c00bcbeb002f11a400bcaeb002f2fa400bcae9002f2f4400bcbe7002f005c00dc0770037097c00dc30700372f8400dcbf50037054c00dc04f00370ae400dc3410037014400dc0350037071c00dc09f0037007c00dc0650037037400cc2250035005e0058017907a005e234801795d2005e5f380178026005e41480179da6005e00b8019837600660d28019871a0066189801984c600668208018802f002c00bca8b002f2fac00bc469002f2ba400bcbd1002f004c00bc017003b410400ec01d004f037c013c313004f0064013c0f1004f06fc013c09117fd006677c801984f200665f58019818e006673380198c9a006600880199d96006671b80198722006603880198c4e006672e801987e6006676380198876006603780198866006601c801984fe00665f3801982ee006671380199c7e00661608019845e006615880199f6200667c08019801e006603c801989020066000801988d200665748019858a00661388019a10a00668598019827a00661418019822e00660888019823200665fa80199f72006603680199b26006623280198b0a0066035801982de00660b980198816006607b80198612006610e8019844e006607d8018803b039400ec49f003b0c2c00ec1170279006e08b801b83e2006e17c84588027004c00dc2950735004e1cd80138036004e009801d97c200760e6801d906a007675d801d804e0076017801d8fce00763f0801d82aa007677c801d9cce00765f5801d8c9a0076008801d9d9600761c8801d80e2007671b801d8c4e007672e801d87e60076763801d88760076037801d87f6007603c801d97ce0076027801d833e))) (q (q (ReplayFast.packedGroup 5 0x784003cb81000f2ffc003400997c6002600b800982ae002612f800997c200261258009841e00261018009859600261fe8008802f005c00cc01100332f8c00cc00100332fcc00cc5e30033002c00cc019003b077c00ec20f003b0dc400ec203003b2a2c00ec01d003f007c010c07f004308ec010c24b004309b4010cbeb004301a424f401f8696007e0e281c2803b022400840198356006654580198112004200bc011002f052c00bc153002f2f8400bc25f002f2a2c044401197c6004600b801181fa004600b8011802200665ff81da8023002c008c017002319cc008c48700232044008c29d0023004400ccbe70033073c00cc019003b2a2c00ec183003b0dfc00ec257003b032400ec03f003b0d8400ec743003b2fac00ecca1003b06fc00ec6f7003b09ec00ec1570ab100660058019802e00663398019890e006607e80199022006614e801997ce00660a580198052006601f8020802f005c00ccbe70033002c00cc3ef00330a7400cc11b00332ffc12440178016005e000801797e6005e008801797ce005e00c80179786005e00b801d843200760ef801d8fce0076545801d832a0076053801d83e207aa00bc00b002f006400bc11b002f2f0c00bc001002f2fcc00bcbe7002f2a2c00bc017003b007400fc165003f054c00fcbe1003f176c00fc25f003f0bdc00fc143003f130c00fcb65003f023c00fc259063d0076005801d9516007600c801d8236007614e801d80fe007601f801d849200761b0801b8016006e5e1801b8002006e5f9801b97d6006e5a1801b837e006e17a801b8466006e128801b8cce006e165801b8312006e067801b830a006e02380e480332ffc1244015835e00561aa833c8023004400ac019002b0a7400ac11b002b2ffc0e04011803200460088015823600561248bfe80232f9c008cae7002303f4008c63700232fcc008cbe30023004400acbe1002b097c0804011803600465f3801180fe0046573801181fa00465f18011802a00461ec801195de0046107801183be00461f780118c6e004609780118256004612580118fb600465f98011830e00465f5801180220076279801d8f2e045200dc07f00372f9c00dc1530037032400dc01900372b9c00dc01500372bbc00dca83003703f400dc3d90037041400dcbe30037077c00dc3ef003718dc00dcbf3003704bc00dc12b0037092400dcbff00372f0c00dc1e500372b8400dcaab0037090400dc05b0037006c00ec02d003b08fc0d3401b97c6006e260801b81ae006e17d801b8212022a00ac1cb002b01fc00acbe7002b2a0c00ac7e7002b0dfc00ac01500370d845f5401595ce005607e801597ce) (ReplayFast.packedGroup 4 0x3e3f0800f97c2003e07a800f97d6003e062800f80260a12003c009000f002c003c007001f0044007c431001f2a2c007c025001f2f84007c015001f0a74007c0f5001f2fac007c00f002f2ffc0e04015951600565bf8202801b2dd4006cb71090d0026004800d97fe0702004c00b00130024006ccb7001b121c006cb63001b001c006c00b001b32dc006c487001b0a74006ca83001b03f4006c20f001b0734006c00d002b077400acac5002b0c6400ac52b00750026008800981fa0026000800997e600262f1800980fe0026002800980160026004801582ca005600a801786c2005e064801797d6005e00b8019978600660df80199686006617a8019818a0066067820c802f2ffc0e040158016005614e8015823600565ff81c08013002c004c009002b0a7400ac11b002b2ffc0e04009801200565e1801597fe0702004c23100130044004c0fd00130004004cbf30013178c004c07f00130014004c00b0013121c004c009002b0bd400acb65002b083c00ac1cd002b070400ac0c5002b2fac00acbff002b003400ac0cf002b077400ac2cb002b13b400ac3d9002b02d400ac319002b0e3c00ac12f002b07c400ac419002b01a400ac0930029002600581ea800f03f4003cbe3000f002c003c009000f080c003c1c3000f0a74003ca8b000f)) (q (ReplayFast.packedGroup 2 0x2f8a002c001000b19cc002c18d0009001e08d800783822ffa002c3dd01f900065f4800197c600060008005907a0042000cbe300030004002c00b000b0704002c11b17fd000607e8001800200160038005801600165b2800596da001614e800580fe0016006800585ea00160048005800a003e008800f804a) (ReplayFast.packedGroup 1 0x4001c009000709dc001cbeb00070014001ca8b00072f8c001c00700072bc4001c1c100072ffc001c01b00071fcc00140098016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2002000000000000120020000000000000010002000000009180000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2002000000000000120020000000000000010002000000009180000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2002000000000000120020000000000000010002000000009180000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 55, 56, 60, 63, 97, 112, 173, 185, 188, 241, 253] 0x2002000000000000120020000000000000010002000000009180000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 31 ≠ false
    have hv : Q7.OrbitH7.ext p d 31 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
