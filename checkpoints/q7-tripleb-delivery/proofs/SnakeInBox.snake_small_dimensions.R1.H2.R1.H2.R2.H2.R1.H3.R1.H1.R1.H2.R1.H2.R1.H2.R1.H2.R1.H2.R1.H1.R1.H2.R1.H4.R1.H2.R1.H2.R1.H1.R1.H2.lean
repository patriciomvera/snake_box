import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd619431843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x108133) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d439855) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdfdb824c)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1962ac45883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e82c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb355f2bc)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c5b877)) (.fork (leaf 0xfa1ec3986b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea5cd252)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee1d439853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd2d9e33a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xea1941a825)) (.fork (leaf 0x1aa25449815) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x13683c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3946a8c5)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe45c1380)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1da1b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcb58f240)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda1341680d)) (.fork (leaf 0x10d18f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f73ec)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c470881)) (.fork (leaf 0x18622c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf1ddc256)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12581a)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ae0e41a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe619c31823) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3945a8a5)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1d432835) (leaf 0x146685508))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca38c62865)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758730c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744680d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfcdf225c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a433865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11b806)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43d85d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d239c54869)) (.fork (leaf 0xf61dc39833) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd65a5348)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee1cc1b833)) (.fork (leaf 0x10e195) (leaf 0x153876))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x108e0a264)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3746d89b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x118629450))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c728e3)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10e1f5)) (.fork (leaf 0x1021e43b869) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239c53867)) (.fork (leaf 0x108a0f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcf597242)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x16228448889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21a432849) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc05792f0)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5702e)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xf5de4258)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4748b1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb2362)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1b22e44c889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10de14426)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 19 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d439865) (leaf 0x145683504))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d2394718a5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11f88e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e47a8d9)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1408d0))) (.fork (.fork (leaf 0x104147) (leaf 0xd4da2246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda1ac1682b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11762744c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba36c6a8d3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe65c5250)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x130830)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21a433829) (leaf 0x125643484))) (.fork (.fork (leaf 0x10213d) (leaf 0x11d80a)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x87)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61cc29833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd219c32863)) (.fork (leaf 0x1b22644b889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10ce12422)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea19431845) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17a2ec5a8b3)) (leaf 0x1ba2744a88d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ea1d432835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe35bf37c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da39462865)) (.fork (leaf 0xe21b43582d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x120890)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19222424809)) (.fork (leaf 0x11218d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfe5f525e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb956b236)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1021fc3b83f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12b8a6)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61dc39833) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd85a9248)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x109e0c416)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1378be))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb155b2b4)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021e434859) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x129822)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c434831) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x107145) (leaf 0xd159b244)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1035ff3fc)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d21a432829) (leaf 0x128649276))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x11e88c)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x73066)) (.fork (leaf 0x19623445883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf7de825a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf21d439865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12689c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1348b8)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1c61ac32863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xea1cc32855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe05b924c)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61ac2582b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4d82302)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xfadee25c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x112a23)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeb5cf252)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61d439853) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x123896)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235c64859)) (.fork (leaf 0x1ca1b432825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14585a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1288a0)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1b43582d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15422843) (leaf 0x121812)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x11518f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1d21e434867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x85)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c828)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe61ac31823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17a2ec568ab)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0xea1942a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe2dbe37a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3a472865)) (.fork (leaf 0xe21b435865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc8589310)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x10e18d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f82e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219c32849) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb8569236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149862))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeedd63aa)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212423809) (leaf 0x124898)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x20230440841)) (.fork (leaf 0x16e2644b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10960b414)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3cc738e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021e43b839) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c436831) (leaf 0x13666527e))) (.fork (.fork (leaf 0x102145) (leaf 0x122894)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x116a2b)) (.fork (leaf 0x1d21e434865) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6a054)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x108153) (leaf 0x12d8aa)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10e615428)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1c61ac33863) (leaf 0x13583a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17e2ec4f89b)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12781e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc6d8623e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44888d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf03de)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb6565234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x104a07) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xed5d3254)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61d439833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10c147) (leaf 0xd5da4246)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x720dc1a833)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x107607262)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x10e1d9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10c177) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xda1942682d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xce595242)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x104159) (leaf 0x101dfc260)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21a432829) (leaf 0x125e44486))) (.fork (.fork (leaf 0x10813d) (leaf 0xbf57723a)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x4f01e)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xea1cc32863)) (.fork (leaf 0x1b22644a889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613424)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1a432845) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe3dc037e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xda1ac3284d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xca58d240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfedf63ea)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433829) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba56d236)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023fc78881)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec39863) (leaf 0x141852))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd95ab248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10a60d418)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ce19c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb255d2b8)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe95cb252)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd1d9c336)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x151872))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x103e003fe)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce39471863)) (.fork (leaf 0x107169) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc357f23c)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x79072)) (.fork (leaf 0x19623c45883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf8dea25a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e638c69873)) (.fork (leaf 0xf21d439835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdf5b724c)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3345688d)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xce19431843) (leaf 0x110619268)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619431823) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762744d81b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d439835) (leaf 0x143856))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdfdb836e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc4581300)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12e8ac)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ce19c23827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11a804)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeadce252)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x123816)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x105603262)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xda19422825) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x128820)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x11018f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf825e)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x5)) (.fork (leaf 0x18624c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf25dd256)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12589a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x133836)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c5b8a7)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc7d8830e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12222408809)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21a433865) (leaf 0x139842))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb7d68236)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x110a1f)) (.fork (leaf 0x1021f43d83d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee5d53a8)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb212423809) (leaf 0x124818)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x111195) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b264)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3cc728e3)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e43b859) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c436851) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x122814)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x12e25449883) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21a432829) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x101153) (leaf 0x12d82a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x13e2744d893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10e615266)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd619c31823) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe0dba372)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239471865)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc658523e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11620c05803)) (.fork (leaf 0x15a2744888d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfbdf025c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb5d64234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e4748b9)) (.fork (leaf 0x102a03) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xecdd2254)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61d439863) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x107147) (leaf 0xd55a3246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2744a815) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x106e06262)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x108177) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe65c5388)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c718c7)) (.fork (leaf 0xe21b43284d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcdd94242)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1308b0)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21a432849) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10313d) (leaf 0x11d88a)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x4e01c)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xda1ac32863)) (.fork (leaf 0x1422644a889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10d613266)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xca18c22825) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe3dc024e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1b435865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc9d8c240)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2444788b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21a433849) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb9d6c236)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf05d9256)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc31853) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd8daa248)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d264)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6585b)) (.fork (leaf 0xce18c23827) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e434839) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c428831) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd1d9c244)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x103e00260)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10413f) (leaf 0xc2d7e23c)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x7506a)) (.fork (leaf 0x15623c45883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d439855) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdedb624c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10fe18268)) (leaf 0x1ea3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe61ac33863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xea1cc32835) (leaf 0x145683286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe05b9370)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11f80e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfb5ef25c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12a824)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61d439833) (leaf 0x140850))) (.fork (.fork (leaf 0x101147) (leaf 0xd45a1246)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04406)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ca19422825) (leaf 0x11762726c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c6a8d3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe5dc4250)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1ac2682d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x121892)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d21a433849) (leaf 0x125643274))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbdd742e6)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c8a8)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 3 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xd219431845) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1722dc5a8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ea1d432855) (leaf 0x148689288))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21b43584d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x120810)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x10f18d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12f8ae)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xd219c32829) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12b826)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1ae2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x109e0c264)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c23827) (leaf 0x13783e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb0d5a2b2)) (leaf 0x1be2fc4f897))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021e43a859) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021c434851) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x103145) (leaf 0xd0d9a244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d21a432849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11e80c)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x72064)) (.fork (leaf 0x15623445883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf75e725a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12681c)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x134838)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe619c31843) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394568a5)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21d42a835) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea39471865)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758723e)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb6d66234)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d875) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214427849) (leaf 0xeddd4254)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c64869)) (.fork (leaf 0xf61dc39853) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4346)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1328b4)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11862926c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2844f897))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1021e43b875) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe6dc638a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239c63867)) (.fork (leaf 0x1da1b42682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xced96242)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224446889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1025fd260)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d21c434865) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbfd782ee)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5602c)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1161ef)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142854))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb224a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22844c889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10de14266)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219422825) (leaf 0x115623444))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc72875)) (.fork (leaf 0xf21dc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe45c124e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xda1ac3282d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcad8e240)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xff5f725e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21c434867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbbd702de)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e478881)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf15db256)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf61cc29833) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd9dac248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e27c4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb2d5e2ba)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe9dcc252)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1d439863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd259d338)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x131832)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f2fc)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2102202402803004)) (.fork (leaf 0x19626c45883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xf95eb25a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d439865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdf5b736c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619430)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aa27cfcf9f15393e4e7cf8a9a9f532a347d48f9314fd3f4e7d48a7a9fa325942e74fcf92d2167a7e6c9690b393f2e4b285929f93259c1624fc792c60aca7e2c96302c53f0e4b380a29f830ac43c189769f7f0b9c2484fbd92d601040724fbb823225b27dccc750f1e31da7dbcc531ee631527dac1c912e13ece4b38f9502f53ec6043807c9df30c9c71d832e9f1f2acc55a8f898b96025c4ba4f8b96723dc459d4f9996ae2d647cac97102f21a144bc4f91968e26fc5a44f8d96ca3de45b34f9b8c0625ca7d6cb2516462bdc4dc8af89f4f2c3407a8b0e9f5f3ebc58f8b0d161e3e847d78fa51f2e2c7c7d38acd15ba2bbc7d78f971f462c7c7d38b21160a2c1c57b8af915d62b6c7d68aca9f432b844db8ae29f4f2c3c5868ac313622b127d7cfaf1f4e3e5c56f8fa515a23e845608f9d15623e6c7c68f911f2a3e647c58f891c12381c5204f899f12293a7c5cf8b14b93e667cc8a669f2b3e5453a4f919f222a127c6cf8d15293e6e7cd8aa29f4f3e5c7d28fa31f3a3e7c5798af515c22b8c56e8acd159e2b0c5628abd15562a747d38f931f1e29f453f8a7914da3be45354fa7951a2a1c54481031f4d3ebe7cb8fa51f462c245858af715f23eac5778add159e3eb655d8ab313562ad27d5caf915ee2b844da8ae29f533ea45348f6d14d53ea67c78a6c9f4f18d44b64f9795a63ddc56a4fa59f463e8455f4fa39f463e947cb8f931f1e2a3c5488a8914fa29fc53c8a6d1dee29aa7d2cf9f153d3e8e7ce8aac9f433e847cf8f9b15413e867ce8aae9f3f2a5c7ba8a989f3b2a947b78aa69f373e347cb8a929f1b3e447c68a829f233e547c88a729f2b3e647ca8a649f333e647cd8e071c0a28fa7cdcf8914993e667c58a5a9f2f3e347c98a809f1b3e447c68a709f233e547c88a629f2b3e547cb8e051c0628f27cbcf8914953e567c58a589f273e347c78a6e9f1b3e447c68a609f233e447c98e031c0228ea7c9cf8914913e467c58a569f1f3e3452f8f8f1f2237fc6fe8a369f233e245224f8f9f16294a7c6cf8d1f1e38046ff8a389f1f3e245234f8d94aa3e2e4b38a509f13258c5214f87801227e40054f85801227dc0054f83801227d40054f81801227cc0054f7f8012279c0054f7d801227540054f7b800a26640034f79800a265c0034f77800a26540034f75800a264c0034f73800226440014f718002263c0014f6f800226340014f6d8002262c0014f6b92d225944c24f6992ce258c4c14f6792ca25a44c04f6592c6259c4bf4f63801625840044f618016257c0044f5f801625740044f5d92b2002a7adc95500153d664a6800a9eaf252c0054f559292002a7a9c94700153d46478800a9e9f1e640034f4d8f2e001a7a5c795000d3d263c980069e8f1e440034f458ede000a7a1c76d00053d063b580029e7f1da40014f3d8ece002a79dc76500153ce63b1800a9e6f1a5c0034f358d2a001a799c693000d3cc634880069e5f1a3c0034f2d8d1a001a795c68b000d3ca634480069e4f1a1c0034f258cca000a791c66300053c8633080029e3f197c0014f1d8be2001a78dc5ef000d3c662f680069e2f17ac0034f158bd2001a789c5b300053c462d880069e1f16bc0034f0d8b5a001a785c5ab000d3c262d480069e0f169c0034f058b02000a781c57f00053c062be80029dff15ec0014efd8af2000a77dc57700053be62ba80029def15cc0014ef5800e15c40024ef3800e15bc0024ef1800e15b40024eef800e15ac0024eed800e15a40024eeb800e159c0024ee9800615940004ee78006158c0004ee5800615840004ee38006157c0004ee1800615740004edf8ab2002276ec55700113b6e2a980089db315440044ed78a9e002276ac53d00113b4e29d80089da314e40044ecf8a6e0022766c53500113b2e29980089d9314c40044ec78a5e0022762c4bb00113b0e25c80089d8312dc0044ebf896a002275ec4b300113aee1fa80089d730fcc0044eb787e2002275ac3ef00113ace1f680089d630fac0044eaf87d20022756c2e100093aae16f80049d530b740024ea785b60012752c2d900093a8e16b80049d430b540024e9f85a6001274ec2d100093a6e16780049d330a640004e97852e000274ac29500013a4e14980009d230a440004e8f851e0002746c28b00113a2e14480089d130a1c0044e87850a0022742c28300113a0e14080089d0309fc0044e7f8322001273ec18f000939ee0c680049cf3062c0024e778312001273ac187000939ce0c280049ce3060c0024e6f83020012736c17f000939ae0a280009cd3050c0004e6782820002732c13f0001398e05c80049cc302dc0024e5f816a001272ec0b30009396e05880049cb302bc0024e57815a001272ac0ab0009394e05480049ca3029c0024e4f80f60002726c0790001392e03b80009c9301d40004e4780e60002722c0710001390e03780009c8301ac0024e3f80d2001271ec067000938ee03280049c73018c0024e3780c2001271ac05f000938ce02e80049c63016c0024e2f80b20012716c02d000138ae01580009c5300a40004e27804e0002712c0250001388e0028023000d38860028021000d387e002801f000d3876002801d000d386e002801b000d38660028019000d385e00080170005385600080150005384e00080130005384600080110005383e000800f00053836000800d0005) (ReplayFast.packedGroup 6 0x2b14078862d12d93e9e56e8acb15b62bc45828fa716353f767ee8aeb1fc23eb45804fdf9fc23eb47ef8b05163a3ebc59b4f91a2ba2dfa8b5cb93172245ac5c08f91170545ae7f48b511fe23fe47cfd15d16f93fa67f48f9f1f3a2c748b58fdf160d3e7e5998f9d162e2c345878b31164a26ec5914f9da2d62c0c5808fab22db3f6c573516b9fb63f745764fdb9fb645ac8b68f9d1f3e45a47d4516d9f1e2ae28b5d153159145a64b88a8900ae2a1a8b3cc451efa311a8b2cc831ef632128b1cc9121fe324a89acd3f10de34f28b0d161226a25dc6d088e91b4545864b78da1095e368a89acda121ca368a838d0711b96449c6e4507192ee41c46e591351b9141c6838897c9faf37ac7c28deca2bf37cc7c38df49fbf3f745788fdf22a63e945664fdd9fba457c7c78fd6a2bf454c5654f8f95663e3c4b58093156945765b9915d16e625cc34f8b74a2bb25bc5ba819f12f53ee663b8c751f720b0c4bc515b8482085c8acc08f011625d442c896aa2af0124815515597ee09545fc51539586179c562515196462c9432d86551ed5453e2c28620a29b25c40e48e6f0399452e09c8f68a29336142378d86a28f1f042de85b4a28b18bc81051439b0a117c6c3514192ee228c51088a4a27f1ff44ba513d895e3be289dc97d120628ac48551399ca2395410a51379cc6397410a4fbf9f7e25ea89ac5092267449c4bb513189e225f2897d0051ed2012c19e512d8d5a25ba895c051067144a634f8972a24f247c286897ca24b19347b5510b847a08fc1218f6906be442c4c3512383e207cc7b2511f865e3be44bb843308563aac88f5121923621dc486511f9cf23da288ec74b04be25ba88dc4970946261a88cc62712d5445e4d68218a22b25bc0cb896f02ae07540dc5113847e055c10d511181d203bc3a3803f12dd443e8088f69007603ba886c61f04c603a2885c49706c20cba884c977093e1004215510788aa115c7b45105882a104c7b25103867e0d044d2887312d944064ba878110aa1eec48d90f6a1ff0bec4bd50fd92ea200c5108804a1f725e47388e7f089143e68028328a1ef1ffc4ba50f5913e25da78ac8191e2a203a879c2411ed143c604880e4a1df098c39850ed8cae19644c450eb918e230c46088c51ed619443298988a1d336144648d86a1cf08544d38218a1cb12844bd50e385f61232870c48f12f541d64ba9075072225dc48f850b1215437e67787e519e1437635f86bb1311436e35e86c3131143664b8833d20560ce40e48e9d1cde3da2828c7d320a1435e4b9869b0dba1cc286ac6d50da6434e3ce8f66a1a31f443ce8844a19f17ec3e98844a0e337246e59071124625d2866c9730eb61b5c39a50cb8e8e1cc2864c827104a3daa863c515071943164e181cea187417c48150c1975e2f1285fcbf7048a2fe285ec8191406204a85dc11d12d942e64bd8407215542de4038974a16b25ec20390aaa16720645028816a107420c4b750b18d3642be3378666a15b25ec24389eb091542ae243897aa15325e449b90251179429e6d98f811b693c5678a9056a14b36146c388cf11a23daa851c96d214309c408f509f823e25b284ecf6b0ef6201a84dc86d205d42664b689af0231425e6758cfea12b35247bf8d4aa1173754845509393c613ca848c3ff09d9423e25882caa11b25cc3008734a0df41bc6ef508ba0de377283ad07512e9422646188c11311421e27a89cf09d5421649a875f12b53cc6798896ea1073ccc79786a8a10317cc2da4f319e6a3cc4354507f8cea3daa83ec50b03ea13c283dc50b09e141e6258817ca0ef180442450758722276c1c950739b0a11646c350719b92145c6e5506f9bb23e0c6ed5067a0ce25b2836c6df0dba3d9a835d0251205417e3e6905ea0d31f1481c893b1e8e1c447948f6aa0cf19045038642a0cb3c747b550639f2a08b4824506192d61d1c2fa8620a0bf1f2c7b34fc99f9241763c78978a0b73c6c7b55059885e276c21850579e9e3daa821c96b0e8e410a82ac7811236227a7a5cf4b12e9414e3e986db0bf616d2828c7d11ecd413e36b897ca09b3e0c29f504b82c219ec4bb50498dae40e2823c4ef12f941167c183a50a7d410e4b5885f0c0218827e1c5e71f8541061fc848ca07f0ba41718f64a07b25dc21584331cf211547b4503b92e205dc7da501385de404a7a3c80f1e8e205281cc93b0e1540de0bb8444a06b248448250338d6a1aec80b50318f16203a817c81714462052816c9370f6a203a815c1cd12e140a648c88eb12ad409e485897ca04b220c4428f66a04724dc4be50218c4a25aa80fc52309d54076434886b1311405e40e9016a037215c4288988a0330db41b78f649e973d2c401901790423daa80ac62912d5404e1758f64a023048c0928f68a01f1ecc3db8f669e9725d43ff8f4b100540361b383631ec9402e1b583691ec940261f083e7200f1ec44245005868a0d2c7b450039bf6382a7dbcfb718bd40067db8c5c9fff3edc62d4ffd9f6e31627fdcfb718ad3e367c68b709ff33e345b74ff79f1a2db27facf8d16d53fce7c68b689f333e645b14ff19f322d827f7cf9916bd3fb67cc8b5c9fd73e645ad4f8b9f162d127f4cf8b16853f9e7c58b409fcb3e2c59f4fe39f162cf27f0cfaf16693f7e7cb8adc9fbb3e5c56d4fdb9f2e2b627eccf9715ad3f5e7d18aba9f3b3e745554fd59f3a)) (q (ReplayFast.packedGroup 6 0x40027ffcc2d1ffd465e6158ffea2cf309c7fe4ffba5523fec8b38c25232e30ea8b3d16718914aa660792a797f64a965f292a397a24a865e1929f975a3f8e5cc8feba2ba2e127f9cb2922a545768b0915d1fe63fac5a58b271fc545768ae8b76a2c32c447ebcae515f53f6653c8fd8a2bf29dc7ec5003a006457c7eb8df0a2bf457c6fc5003a00645847eb8deea2c3457c6fb50a7a14e36c48b08da8a14f429c6dd5169a2d236bc8b08da6a2d3429c6dc4fd39fa636b48b08da49fa7429c6db4f939f2644d46a34f93a12a354a7eacfd5226a35127ead0951aa13e3e7c791351a813e3e84a8d4c9fcb3f947c78fb919013e3e8b28c8e9fcb458c64e4fed9fda3f947dc8c7e9fcb45946464feda2c6326a7f7cfef1fda3ee463e4feda2ca322a7f7d16319313fde7fb8fef1f7231ea7f7d16519113fde8b18c969f6f3edc7fb919718853fde8b38c50a00340047fb919718813fde8b38c4e9fff3ffc7fb9197187d3fde8b38c4c9ffb3ff47fb919718793fde8b38c4a9feb3fd47fb8fe7169e3fba7fad15d16f5454e8a98ff51fda3f945a65153a2ba2de27eccfd922a63e3c7ea8f931fa645a294ec591008225aa94dc40d12f2101443e8976a53334cc69892991a620f4c699529990b625d294bc87307ce25b27f0c5070a3214547f052959ee206840b88146a5273dbc2e085b4a5233dbc042807ca1d73dbc05e809f00f9451e7b79146a22f08fc0ab9117222542be7b890aea24344844be50ed9182230c87690eaa1033dbc84050539ede414a842cf8721094a3e7cb8278a51b25f448e887f12094a2e8bb897aa5133e1c1ef85470ab54a1e4b5862313fe4052942cf7908ae05b40ea815903254a0e4b781b5137a06da84cd0992175416682c8976a5033ddc05d527f89e625f293ec4eb12f949ee27a897ca4f311144bc52778d6625ba93ac38d12e949ce7b98770a4e322844bb526f917625e2936c8bd12f149ae7c1894ea4d33dec3cd5267917225e2932c8bf12f1498e7c28554a4c303a44b5525f8c4225aa92ec62312d5496e39a8972a4b31cc44b95257900a25d292ac80112e9494e2f38967014149467b9829aa49f200c4ba524d885625da925cf71028d49261c58974a48f0e3c4ba5245872225d2921c39512e949067bf83f6a47f0e4c4ba523d9ef21a6291dcf6f00f948e6071896aa46f03b44b5523581ca25aa919c0e712d548c6075896aa45f3db4017522d839e25c2915c43312ed48a62148976a44f10bc4bb5225885a25da911c43112ed48862238978a43f11344bc521d889625e290dc44912f148667c084bca42f072c4b85215837625ba909c1b512dd48467ba806ca41f06c44b7520d836e25ba905c1b912dd4826247897aa40f12244bd5205891a25ea901c48b12f548067b886669efb3df414651ff892225ea8fec8a312ed47ee4528976a3f31abc4b751f78d5225ba8fac6b112dd47ce355896ea3e3229c4bb51ef9f0a255a8f6c90712f947ae485897ca3d33e1c4ad51e7920625f28f2c73712e5478e44e8976a3c324344be51df921225f28eec90512f9476e08b896ca3b304544b651d789da25f28eac64512d9474e7b785b4a3a319244b651cf8c8225b28e5c64712d9473639c89729f431ccc4b9516d8e5e25ca7cecf870ab546be22d8461130d3f9e7f391af165a2cbc5928b231f5a3e748d78b2d1f5a2c8c5928b2f0c9e2c3c5898afd22da2b847cd8ae29f3b25ac095896d161a2c4c57e916d15c2183457151afa35e3e745878b0d1f423e7458691cd235e472c8b68aff15ca3f648a98f8f1faa3e4c8b48fd314ee267c53c51cd9f3a2c348d7896b15f22bf48e5916c9f432bdc57e8fa122d9472e57080c315c54726611911d1841471e68990c91a29435e4b9874721ad47160d9896ea3870bcc17c8f64a38325f449c86d7227546fe06580c91ec946f63609016a37725c40d081711f6946e64218a251091462e4bd848f091a27848c55055a0aa25da8dbc4031ec946d608d896ca36725ec24789e1091945a68b48a8a9f3b3e7458b5071a0e2373a8d8d0711b9946be7ce8b189f1f3e3c55b5153a2a62b1a885c241047e3da4154910b065d46b61619102a357085c4e0821aa353331c1a68cc8a34f2fdc38f8bf8a34b344c4118d14a3473e5c43791a18c7e045a8cfc86d12d9467642f90d1108a1e7c7b3519b864e3a8c1945199a1fe0bd4422519798723e5c61b5195980a2fdc4e98bf8a32725ac07289b301c5464642d885505ce0c9a8c7c60b0e5d46363a08730a31743fc421518982ee112a8c3c32f230b267419551839cce39947da5181855a0e328bfc97b081645da8bec1d112e145ee7cb875b12e225b402a8fb4a2f305cc4b85177891e277c2435175a03621228b9c977055a14542155171903e206c4c4501fa03e25f28b7c96b01da26740744fa992ee0ab4282842a9fc324243da89749f4f065c2494fab92a216527cbc9731f2e09dc4b84f978ec225b27d2c5e50c81421e843897c9f47412c8734faf8742208c4ba4fdd92ee0ffc24e842a9fbf3db42c1504b82be412c4b74f8b8d021c643874f998f7a1ee47b34f8d998e0d746644f91908e28a4421516ba2d63e447c68f991fd22d547c58fdf1fba3ebc7d18fa51f2e2cd45918b3715c23eac7d38ae315c22c945918ab3156a033430a896a9f4f2aec5678fa715c62b845928b231586) (q (ReplayFast.packedGroup 6 0x41cc9758d7d1b1a3fe29f3c9370a4e25e29f2d01124614f8e2ee88151e3a1c429e2c45327894f863349200a73b1c649ce53df964a2c8c9eec13b027a3da29edd2011ecd4f660f29218a7af44a44b753d599f64f4e6858d1ca7a301fc91d53cf98c24e8c631535180a64d429e6c2c124a13c3e8f98f0f23e94f2e6b593c99afa36327f3cfaf1ed13fe6979913520de4aec7fc908b1fcd4f1e8d78f68a78b11444c353c38e363daa9e0cbd717d54efe36091f6a77b16fc8e953bb9e9e205a82dc96d0bca20547a3905b23a94ee62e38808a76f16ec8e9509d92ea3d2c80b85c721394ed64bd849f21c14ece4b6864b0bb647529d8c50b23ad4ebe24f8fa6a75b25d43c0892d21ed4eae2f091d29d873b0c4c351338a3244ca9d4c96b0c96170c81053a792ee129c4b7867911d247ea9d2c0c5018e3d929d1cfc1055e25d29d0c85310c242229cfc4a7007e0c9a9cec6810e25449e2829126a737065c855514592d616f48a29080a73345b450a925aa72f25bc253815d272e06748e2539792de129c0ae82a3272247129cac5871fbd4e4e88e925aa723066c7b2538f92d643b49b5858b250d4e364bb89892112237c8fe538b8d3a1a6c7b3538982e6492a9c3c32913b20cb29c2c9750b7e24b49bf513d9df244f49c1c8e912dd4e0634d90aea6ff25d43c09326a6fb182c4b588590b8a192c3a390209e9b47ec7a690f4a6f721e443d8f66a6f31ddc9395377832e25bc3a0912923994dd624e91fea6e7176438d93718e2a284c388536f9c7238f4918536d9eca448c94a536b918a4da64638f6aa6cf065c4b7912921954d9694d83f9080e25dc48e91dca6c702549b0cf8912d54d7e7cb925aa6bb25bc0eb803d250543164b890c520554d6e2859127a24e47729acc2ed018e4cca8dbc401236d43c64b5825b21e14d5e49c8978a6ab25dc0ae84ad055a45cc4f49228a6a70a8492853518066031c0ca922ea69f25f428581f922614d364ba850b011249d283ed07d12f94d2e0fe81fb1ec94d264b5825b010a48d299ec03726794d1e1529250a68b10442078f64a41f25bc256815d241e271c8e25343a42a4d060ea81d71ed14cfe0489274a67b0ab42568326a67711344bc5127a24e145c4bb533992de00f40eb920ca66f25bc12d814f23894cd624e8976a66700d40d1922ea6630bf417f8f64a65f02444ba532d90fe22047b3532b90b60f4c4ba532990b6215442c896b094e00fc194532792ea215487b5029893a25ec1fc8fbe9f0b21747c2875320514c964b59237135248ca8b3c49d05ce48127ffcffb2592300c9508fb7182a3ffc8b292cf17de459c654931325aa30147f78cd3262e425c60c8ce719f24aac7f68cab197e33546748cfb25be34349728d1d25ce34ac9758fd525e635748378d6b1fe235f48018d8d211644d495d5323811a4982990cd651af54c7e6b28d769f1f356469a8f8ea63b345c693531b99e6342298cccf31a094c5e6668ce2a62b458c65b5313994632da7f7cca31979459e8b38feea2cb459c8b252a197fa3042954cbfd182d3ff694f8be69ff72f4c5f34ff797a62fb27f1cfe3178945768ae8ba0a54f2e1c5d052b5a2ba2e6a95bcb8717354ace95992b719e94ace95992b519c94ace95892b3199d4ac68b192b11971458e8b192a71fee3fec6345163a2c63292953d2a71ffa4aa461452a7a54a4a9c60952a5a5464a945ff52a3a53e4a8c5f4529fa53e4a845ea529f9fc64a7c5e34fe39fd63f8c5d85311817e041c05e810d1eca0bcc19e4feba2ba3fac5ce4fb19ede384c8058fb0a2bb3fcc8ae8b88a31b25cc0cb81a5231a25ba707ce0f1c1a3db4028903f005d42c67b888810dba42c2831c5e71f2e418a987c7531f0a218c475892b12ad4c3643a85a4a61725142e9530992a6168a983c95112614c164a8882ca60725442e8530184fa029297fc4b108f94bf625882b8a5f712c40f752f98962059297bc54d07594bd62a682c8a0e3153413d4fd78a960ad28b0c54b04d13f6e2a581ec9fd33fa47ed51539fd22c4c8a9916116553fce7f48ff31fae2c52853d0a720e14ae695c9070a57b429c95e52f3a5724af2978cd831b254bbe6c08d92a5db360c6c852eb9b023642974cd5f1ae14b9e6af8d6ea5cb34b47c952e39a22348a970cd0f1a454b7e6888d20a5bb343c69052db99d6340296ccced1a014b5e6768cfea5ab330c66c52d3998a3362968ccc519b54b3e7f28caea55f4abc6584fb7983a3eda966cc1f1f6d4ab660f92aca5972fd460452c997e63022963cbf518154b165e68bdea2d745ac5de52c3a2d62eea7edcb131fe53fa67f48fdb15d13fa65728afea007378c8014fe79bc2400a7f8cde31bcd3fe66f08de6a5834b045d24f9fa5822e8a8b5d2c122d62e9a7facff517154b069608f9f1ff23fc47f38fe916a54b067fa8b8ea57f3fd45c650039bca400a837cdd720dd41c66e39070a57b371483851b19b8646c295dcdc12361429e6cf90a6a573367485351699b3645a289acd9922d13f4e6cb8fd29f2734ec7c94fd59a723f5284acd37212a44d46a15095a12a353a95bcce1256b332c959ccb52563458c6504fe598e23f92957cc731fc93fb66378fec9fdf31b47f74fb998d63fba8b2cc671fed458e7fd916322ca31947dc8c78a2cb45946435163a2c632527dbcc331f6d4ab661a8fb6a00330c480052ab985e) (ReplayFast.packedGroup 6 0x24744b986d10f8a24ec487887712f205cc4b854efa9de129ca77848109060dfc1c0897309ba138c4b794532a0e25cc4b793630122410aa83c09112d61804a7695070dae25caa83c971291e25b4a838971009253c47208e39297d541e7b48e9f1d52015419f550592e23e5c4bc9179294e45f493c8e331d3e3da2a81c0492a0309c47da515792e64e647cb897103c2455aa7fc33f0682440c4d291b929fb182c4b654efa6c615244b984dd29de53f44b9819b012225ac300885f0f8a438c42254fd92de0244821c96b0b1e410aa7dc87729f324dc48754f592de4474a7a53f38c02182c9f9896aa9ef38cc8be54f5829e52b2a77c4dd09c60b9ca7754f39d3e3ab49158877243d53c68468f97205553be1bf8381065e3be47548f6929da02444b554ed92e6180436b897329d225bc3a39259225225c4a75c14b02ce492aa74c19b0292492c0b38970a9cf4914921808905423d92a72c08f2489538e7dd8e5323b153863089050a9bf030c306896ca9bb24dc82f890ea9b7181c9d554d992fa4f9c3e291dea9af24e48f351258c964492a6ac2ad093a0c9a909d1c51cea484a9c1c4a72705534e1098e77042d5346153832ea99f049c0948986a99b052c0b4924aa9973ab47b454c992de12744bb867911d247caa63c8e905ce480a848c97d0a0a4242a61c977093a45ca835c97d127241aaa62c97d298a1054a619104a98b25f4285927f24f607dc80554c3a0164d3aa60cfe91fe6511458654bf864a277c19651638a1649d27c7d32b252e0ebc4264ff59b1a44d495d4e819d123a0481553c792f249e490f8e6f278d506e9969378a86325d4a1892549ff33fe46d5941a9ff325dc6d58d7f25e2522c7fc4fd99fb22e5c4b8896f1706500c7fa8b9f176550367ec940ca7d336ac9f452e59b563fe295ccdab25714a6694c92e4a2bf457c94c8f8e9fa736ac7e95095a532425295fcfd9257d45969e79164a8af3f649e7945722c632f27dcd3cf1f714a967ec9457254a305a7f6d3cf1fd94b3e9e792ce9f3f3f647cf54bd9fb23fd28aed4571fb24572960cfd925814acea2b93cf1fb24acc68252b19fb24f3ca2b92b0a62b515c7ec93cf26293ff67ec94571ff94a8e7ec945725454ad6a2b8fd9256952eea2b8fd9254a30427f1cfd928ae3f8a7f5cfd928ae3faa7f9cfd928ae3fca7f4cfd928ae3fa27ffd15f279e36ac94c8ffea53f3f64a2b929f17d94b1696192c4a5e736ac97950a79b56429a95ecdab257945a66d59168a26b36ac89a52e9a2be4ba2973d15f25cd3f5694c8fd49f274a646978f92a973457c6ad54b7a2be3572a5ac5f90bfa3d9aa59c96b024a00e491b54b182ea492aa57c9771ed2441c1559224a95b471471c920aa95751dc9208986a95348c44cd9260a94f05cc7da51ed9272246c8f654a59d4a3da2a51c96f24ee283c89654a192de00fc12d920ea93f25ec0d190aaa8672164a19549d97ee094c5fc549b85862062a4cc34b00760cb2a4bc97501221454924549592fa1b5c49d91e6a92717744095491964a193c591548f92e61b5c4b990cd0eb62854397548da65a3d9c3bc88a8a8b74cb4a2d8f66a91736346c790e91aea35e2a44c96f0b0a521e3a891f2a90b3614a248d86a90736146c388d511b24072a40d4571fb22e5c7f1547f90b217fc422547da6560f1c425547ba8ee0ca2a3cc25b246951de1a38349130d3e267e083891f1243daa3ac091012643daa39c79f28e32154422523392d648cc4d39230a8df25ec2538197240951b60458241043543c64b5803f07a243c2a35d1a919a951a68af92991ac625dc6598ca91976335c6748cfb1a1634746958fd51aba35aca328d671ab642546948d191a0e33dc6739467a3523342a32cdab1afe506497892bd226a518e8379461a576422ca2a545f8e1a285c3854fad8eb61b547d6545d901e1f54408516b919211a44bc54538e8e02444b551ada20646b482e545b92ee246c3bc90f4a5873f64961945b172a5164a29916aa8b73e7c8b55459a8062e028afc97b1aaa4a6c6ab4fd9968e412c5a45457a8ae3f6494e915ea8af25bc8af80431fb151566f49002a8a73fd496054518c0e177c8e9544f9ca63944930544d808e00c4917544b996632eaa24c8dd11b63daaa23c3cb07aa261aa22cb2502562c8aa21c3c50781510606e80d924e950fe028943aa87b24ec4a1927aa87700cc9175439a6560f1442554378cda47caa1ad1d51e12473a9ddcf49277550ce2e490f6a86327fc85b542f8062011491750818bbe4202872d0e512ed50b6152942b857e4942a14cead074e3da2833c96d0bca419aa13c49f12ed47b643b91eca84b179438b542386a63da2a10c09b27a1507e24a8986a83b1794407541b9afe4bc47fc94199b1a363c8398d731af1505e5d481e7175550565fb872117f1504e5da9411972e4adaa07c16d2439454e5d98bb528062e0495b4fad8bbe1c2a7f4cfe91f5a454aa06cb971f3e25c45db8bb928062e7c5c08ff4a8173344a04cca71975501e5d486b9175550166c288dd1b0d38de9308e372469500e5d481d9175550069e28976a7ff25bc33986b923e94ff641085db10294fee6b38d78a7f3179c94853f7811609248d553f5979e2f5a9f9c12512d94fc65fb872317f14fbe0ae92229e531c44794870a9e3342dc78c90f6a7db027494053eb8092485a9f4c9791aea)))) (q (q (ReplayFast.packedGroup 6 0x54fe0259098aabf25dc48d88772aa1558e26984dd099253bcaae89750f763a9474f8ead1fba246c90f88771276243a99bc96f033600fc2539336a9e73a94a79555da84e5514a7789750a92137426981552aba4cac42c88552ac625ac4ba89771236557ca9f814b12ea25dc48d955f12e64e647338f692ac23f04aa888772a09558e4b7896b0292129c01f90f8aabb25dc4ba891b1cca1eecaae8877126e243aaaec849252e211487f921d1d5a39e4aae553f85ce54faab0c2e71df1557e4b9939912ee412c73388e923f621dc0a59504a8b7052401f9557a00a0caaaa6c747029e25baaaec86d225e25b2a13cec32a8a53bc4ba87bb09921374271942711ea23fcaae815512ee5534a7795451d86509c47f84e309ba132447a955d2aae53bca1389732a8a3b0c47f84e309a6137426488f52aba05544bb88771cce4e640a59504aaaf25bc25395571d4a25d442a885912d64cac0a58f69007643e2aabd4ef12ea2154aab942710ee138c26e84c929de551476188f511fe557473282e728b5555ea77897510aa4cac26484dd05ce447aaa6c8872a995576aae81a112e15576aae89750f7625cc925954b12f228c44bb849d12ea49349118ea51f8239cc46888cf1ed23dd47b5882924aa50c42e393610b7225ac109938b21dd55764b7819b249625c48bc816712f228c44bb849f249a3a9499c8f68aaa71d0c2e4925ea84f55142a494ef09ba138ca1382e72a8a53bc4ba87bb12e6132426e84e32aa63994734954b12f2557442b88512aae1b5c4b95557a732555c4b8555d92e61b5c2a494ef12ea1eecaa2897310924a5caa98e6927323e5c4b8948f12da015486c833d1c8240aaa13d427029e25baa13c9730dae25d43dd9559108a43fc4b7819b249625c49ab890f240a246ca13536181264d82aadc96f12ee127ca5694a524994e169c285bf12ee43dc24f8fc1249955064b784a72a8155664b7819b10b225ac01f84a7266d442ea248f751ed14e1e9c3803b2215555e7329357121e1d5c3ae891b122625dc4c4849d1196488a97bd35712e1554e26e84e32aa6492c0d08970aaa7554ca77815512e625d43dd89771236553a89ec74127164962aa3d103109155563688921121d540ea818970aaa7137426989792aa625e4a7789750f76137426984e32aaa3f043c0945b2496120c93c921d1d3e11a47b48f751df25124995882921fa1714802954712d555564ba891b0f765554aa6814b12ea208c4ba885510b225ac995891b1c2e48748258ead1da210847b490f500764e0c89e83291f8e3adc97b82b6aaab492c0d08970aaa725dc22c921caa8f00ec195545baa8a1524a7789750f761374269814b24f23a7c7b4945b26562164a4c896aa8b7212494b912f233d55364ba8823216d4bde97b83aa9d8753bc4ba84dd09a6138c761954d28b639a47339546aaa349c450791f0a8b743fc4ba891b0ef23b94773932d0f7625cca2d89792a9f1b5c49c890ea8b7459c902938321ea412caa5554d8ef23b94773932d0f763dc4939954d1cd2547aaa6d54d1cca412c3c5945b08424872a2dcee51dce516c9c182e709195536925878b22f225e2aa5d1792495550601f91c49d8725dc26e81552a8e39a48b3554789ba138c92581a112e143e617390f8aa8b53bc4b984dd2a8a551c73486110c1e40947b88f6712ea208c3c58ec312ea1eec3bc95409d87459c4bb5547899253bc4ba87bb12e618447b8860f1ece551481284e309ba184c30586012a8e25b42a085451d861de4411878b2a813b0e4b5897702aa439c925848324463ab473f8f692022012c73f8ead1ed23b544b5803b200a48cc9088eb51d8555267e08fdc9d873a3476155479ee225cc368892129b95516a7784dd09c625cc308860f12ea1eecaa2932d12361b5c49d890eaa8b25e4aa2817312e155164bb8155249606844b85541aa8220d493955439eea3daaaa0c9750ef2246c85b553f9d4a3aa48c3553d92ee0ab488f553b8f1649ca744c91d121d53bea7784dd1d1154e63a081552a3554de300861327e65482744c2e71d1154d643f9378aa3f1e2ca8f553380aa25b2a98c971245a268c8be552f9ce20852a96c14f2a57096c10955298c02217c422552780aa4362a92c3d1273d548e9d1877924e94de63ce9378aa4325ac01d83d12461547e3c69278aa3b0f44a6a4e8992e2068490253e5a2524812a87c359130d546e1318212aa2b534c80854efa9de15042a284c909ba134c27184e109061204a8a924b094e25bc4b9814b2a361804309860b0c22183c4b6950f12e6182c4b6860112d6184c093825922dd543e7b8896b209605544bb88e928b60f44a879275073e0c6c9f2551ba4961f140a5896f2a363a240aa8976aa37492c4b7950722fa460c7198f69073e0e6488d4e8992e61b5c9cc924b029624ec74488772a093a264b9890f273224747cb917d1d1a3a2410b4e2f9c7238bc91655198e961d1c91c803b12d5545e75b8ebd130d541e4b98f970dae4e62a8ac9731cca5454a83849d12ed545610a82131daa39c488e8e872a2a1804309860b2a1e25b2a8ad0cd12da446c75b8eb107323da44b880490679544e4b9890120a21a7492c55118f161e3490f550f92d6125c88d83d1299e0e64918950d80763da2a85d32b10aa49d2a84c6110c1e434a9b7c6010c264dba9b1c16712e14d5e0b99356aa0f) (q (ReplayFast.packedGroup 6 0x25c27e0d56b09ba138caa582e712f221dc4bb849d240955ae27084d31d8625cc7b8956b29c2184430784dd09925524300896b1f825234ab14fc192e655ac3088f710c1e3d9c27084d309ba1324761954929c2138c300896b0c163f04aaf927321fe42a427084e309ba13244b98ec312da15042a286d71276243cab195551236439c4bb82a9093a488c73f8ed3220e11448029011225e012c01d921107ba4e12854d0a91f2a55829c2ce8d130d557ea8f878b22f225e27e0c4e109a613244b98ec31ee255aca7086110c1e1374aa4860112d655b4a468fdd1236447e36b91859276243aa46cf711ece399c732951f24e643fc902916712ee412c48d9383291955263088f710c1e3d9c300896b274655b43bc877512ee55240a68977093a0b9c8029185223d55ae76185490992137427184e12ad63f044b5955f274655a49c28e6eaabf3f044b58f710a9255ac8288ec30992137427184e12abe3f044b58f710a9255ac8288ec30992137427184e12ace451c4b9896b2a9a41d447c939924b205544bb891b122e244482591fd11be1a9caa2924526c2497c80a88531e7a1d744c4507582aa55428a3c14f12dd559eab3956912e61d1c925954b25ee25e49258f951ee241444b9926d0f1641b47b3897102ce178c8e9914726c241d49958849233246b2ab3c9732ace25bc0cd88f929d252b448d955912e952b64bb849f24463a9c7b494ad04be42347cb897126825372ab3c6d71276243aaafd5692abe216442288491cde3dc4828896b10b246644b9954d2ace49c44b95567a4b2559c92e814f209605544b786a72281557e4b98f7120a225ac921924726564d844228849233239bcaa6902124e2559a9c2c97312d655347b89051274605544bb938527464d84aaf9246a70b0b9c9c2896b12e621643bc884926c640829c2d2432656211442490211e7e4d8e8369566aabf16f43bc8f66a4e323e483692712abe25baab3d297211a3e5c31895669cdf24ec92589730dae3e547b8905122f225e4936878b1ece178c8e9914726c2491aa6ec04d205546b694b8f95211a3e5c8bc955b24da3da475191acaab325bc0cd84a7054e3da49ae89709f833f04aac94dd274649c44b781552aa153767e0956b09ba138ca6e81a112e153767b889732496552c7ca94dd12f14cde87f955aa4e305440a99270a8b725bc0cd825b2a8155667e08f710a9255ac8288ec312e6132426e84d309c61384aac84e109923b0cab68fc11ee21524ab5905128b639947338fc12ad63b0c4b984c909c24cdc0aa89772aa21de4836917b2731516e4b7815102a625dc9388781094e516c99582e7273d5566aac8e6f26c64e14925954b1f2a25e4a6ec93b29ba49b43c5906ca70b39a42418485270a2674802832a9cdf25cc7b890512ada2154868906d1276243aaacd56d1ee241444b9896f2ab2066c422924b21fe39bc868906d1276243a737c96f007e129c195920d1cde4012ab6c975248626a4923555f82aa3cfcaa85385a496120c1978ef91ed23a74aa79278aac3492c0d08970a6c725cc26484dd09a6138c36b9363121e55843a0814b24b244a492555618296439c49c8e711cfe48727e0cf710a9255ac8288ec312e6132426e84e309c223e447995631242246c4bb815521ce3f04ab092972372210c42490ff2656556424e82a92732488c7cb8e7f1ed200ec19493851c6a39047349216aac3558c490891b12ee055487395612ac625c448d897702aa3dc482881a12496552c7ca8979291e49b43c7896d0f1601547b385e30672474c3fa9198aac325bc0cd849f04b6492c91194ad1ce255827e0c4c909c23b0cab1891b12ee05547ee55619d4e3da2a3fcea306aa3da2a13c97712de066c24f815120b2492c7398f69007248349a08970aad73b0c26484dd09c255ac47c94272ad623cc47b8549099213742718921123625dc0aa849d1fba0aa4a3f947312ee055424e922321ce39fc7b4803b270a06844b8547f92d655a4a3f90ff2409509eab1896b1dca3b84865896f094e55a41739204aac725d41e880912489432e4b9938b21954e16925954b1f2a25e4936878f05ce401487c932b2a8d55aeab586d712e5516e42290ff28b54cde4ba83d1248544f67728ee1227a25caab5c7c52ad555763ad870aaad724ec48754ef80aa0cf2aa2c97507a6275c92f8097248d5546aa889769d8725cc36b8ec32a8a1524a7789750f763dc44b984dd2ad6557476195450a9253bc4ba87bb1ee225cc26484dd09c64cdc8dc947310aa4a5c7b3884521fe4e149cc956326fe06844b8556392e64e149cc8f97291e25b44b881a12a4d4cdeaae95450a9253bc4ba87bb09ba138c99b9563284e4cac422884921fe4a5cab0834b291e25b44b88049067955867b49363249606844b85427aac6138c26e94ef2aba509c4ba95611f82557c0d08970aabf25d499b924b26c63da401d954b12f2557c24e90f8aac3138c26e84c929de55744ba87bb1fba55840d08970aac3246c4b9954b12f221dcaa7556b92d621644228849233255a4ab5929712e655849cc8f970c6e559aab5d1471ece3c1492c87472ac155a60d08970aacf25b4ab2c9712a0b556ca93556192de129c902537f9f2e4a5caadc971009a0cf4720902aa70b25d43dd896f0336492c9c290e71ce254b412d955b26c2246c9bf538592ea21543dd89212709) (ReplayFast.packedGroup 6 0x85472f825f12d625cc128825704ba4a5c89c89e509b6562c36986d52b22563426d90ff2b1d5636422932b12f61514173958cab2f1eac64f559592e61b54ac55461a26a5182ac9c9731f42287492c5591aa52434e3cf90d2ab1f51bc4b8558da8ee25ec2538329034e4812ac5c97324b63e5cac4c75b12e225b402a91daab0f01544b85585a65621648ac91472b07397c10a558192f222ac23d5153a57e2e5c5cf915312e155fe4b987570e7e496a90ac96f242a2684905557d92e645b450491e4aaf725e422b816f243955e636485e3276d55de2fd85bb0d9241d2a54d4a912d555d67548f68aae7084c72d8218aae32f8c8d38beb1801521e4b7858f290d53064b58af9298155be9678c1925aa4aac84b8fed25ba32ac94c8cbf25ce33549758ce925e633ec8378d0b28aa347484593639a564aec7ea9135279752dc9e54ff59afa3fd2938d4b71faa34ac68e8d0b19f651ac67454dd8072075c0de54ad909a282c42153eda0224fb2879c23f21e553a6a3b9240a28f25ac01f825b247146b62a2854128ed551640c8a05102d3a8693c8ea124394e864bb867521e9552ea1a8f2920b53bee3e187c71ecd41d63e385e323a53d768bc917a9eaf0da4aacc2a105c650aa97bc035064d46be0938129235e4042a76c60b2919507e24d941ea32b301c8ca8be317d53e2642a87bb28e643447b3548d8f8a21b48dc5121926e4482ab1d2970f8a46e2a38c7bb28e139be2c28fdea6ff50549f88f6aa2eb11944c3538592d6217c2c7925caa271eec42c88449f534cac42f94bea0bb0b0c82e55498656275c194533990924a5c19e54e1890640aa832cf290e22419440954f9a04a53e2a93c823209955ae24e90f8a70f12749c35181a65621648c089749d8702f405f8f64aa7354e44bb815509c2138c26e84c90a8a15044b985491d8655aca93953929c24ce4aa4860b12da183c30886d712ee12747ee92231f520aa422c847908de11d44ba8f69202225e401d90252a26401402590f9124248441e6938521cd550e22c847712f23da44679542a67325cc36b94e112ee127499c815512ed4ce67ee92231f520aa422c847912ea3da44bc88cb119a25c44b981a126724e643ab875d203645d442290ff26fd53867b8897329c239baa9cc7c509a61374a9c956311fe5232ab1c4e1099225cc76195272ac61b5c49d890ea9ef39047b4545ba65621227d6d4b71ad554e627084c91d86549cab5897309c613744b89563271225e4518954f0f7625d41e880912489544e49d890ea84f25bc0cd95409cdf25dc7b889730f7625d473794272a26514ca9c554d8e8a238c8f7554992e6183c7b886111ece1e7427084d309ba1324761954929c255acaa6887f110625dc4bc84591f5a399490e4fad92e6183c7b886111ece21fc4bb95271f5a516aaa6d2732a3e1e2c8bc8978a65f215499790a8a66f4344422879f20d944060489100a483125c88d94cf079a0f7492055639236558aa93c4dd09921524ab584e109c6134c76195270dae25caa7ac9d7248955a62e28f6aaa4f549c4bb81552a4e25cc4b586012ad2492ca7a925b12e23e5c0b39336a9eb492c4bb87430e9e1d1c10c896f1ce2127c91194f508ee3da299bc9771fba0ab415489751ed21eec42c9336aa4f25cc4b586012ad2549c7b8954d249653dc7c4932b10b2490c4ba94ed25ee55627c4c97312d618047b88f8912d65534a7b89732ad2492ca93873f0e9a3d5c3e28f5c9eaf25cc300956924963e547b8916d12e24a549ab8713121e3d5c82890751e0a211a7c4d2591f1241443dd8efb12ea497c9b0924513ae491a97bc74725ee544c48754f792e61804ab488f729ee246c4ba89730c0255a4995924329da5564aa59399274225e2a7bc84521fe3e243a3896f094e481283ad38912f2230480e4f5d92e641dc8bc8f5d12f221a48444f8992e6180442290ff20ee4a5cab4925b12e23e5c99b90d900aa43344b6554d92e625ac30095691cca553492d8f971f1223dc48d814b20ea53dc4bc93a1266d41d67cb897112d618047b4907520ee211494b90ff21b20154436896c9f13549c7c4954512e625ac300954d24b63e5c73295691ee253dc4bc91ad2a26451a8d6c937121d55160a58f68a7431d5c3ae93a0a66f180483b8845252e4cda83ac97526560a9c9215147829e25baa7bc97129ee529a7c4ce65286648743e28937121d50ce23388c912f1549e4b9896b0c0223fca9395691cca55340aa925b12ee25c47cb887712f2529c90e917d08ce39e47198f68aa4f25ac47f88fd11ea3dc4a93897712e618047ee93a3055a25d4a1988591f12211487b82131e8a16f488e8f671e0a4962a93d56910ee549c4bc55678c22183c7b35527a2f2492a737c975055655b27d6c8ff11f623f476185490992137427184e11ee225cc4b8938912f2220c7d68f672716184492c9473265e54e2993c09126c24c9a7d6c9710342492c7ca929512e6183c7d691b9273225b494b8f971cde179c8e993612152211487f937f2a4d39be94b896d00aa55868ec89b323b544be2f3880ea71306849c450a9a6562154922555f92e6184489e4fc1a096478aab5d56b11fe13742698fc1291b25cca4686110c1e4cb40aa8976a91b523443b815512ed52367328e6712e6487493c8e791d423da4a4693991f2e53dc8c1548d829e25ba7e0cfc10342))) (q (ReplayFast.packedGroup 6 0x279469287c92372137c1b4836b2b3643fcac184cf09c236fc26284db2352327ca4e8bcf177e52f45718ff3254e504c5e48bd717d6300460a91971f72329c65d8d0319be50345e58bdb17de465460c92ab1fda32ac96292c91f6e4b3c66092d1212e4b7494c92e9265637446688ce719ee341c68c8d29212a52e46b6945502aa0ab4a328f651ace358c21283272562456499588592492398c10b875529154ac601a896a9d7b0e9c49f8818a9174f94ac9545592ee35846b38d7f25e24bcc837945521164aeca459134ab0725cc26f84c52b0655cc76d8ebd256246b4ac684cf09b6279427095a70a8a25eaad3cbe312de2e04ab9931d12f644a43e48dbf1d02569c047821504a24ce489b91392ae6447498e91291d02023c10a8251265644a44bd808f0d3a3ddc3e482e722ce51dca6193e529560cfc9c1911b252e41747bf83dd2b3655144b687e50eb61794924959f286a473c40793a31e8a3f3c49985a1260e4c1441593bb1eb647c299cd19928ee4ce2ad3c7c912ea55cc4bd8cb32b4e216442a8af9193e25d489c9137223a4c748948e812b524c748948e811b2a2f3c5df94bd15c62c8c7f992a728262f245eb8beb281a2f2c5ed8cef12ea30348e491371a2652747bb92c519be374469290ff27ca5654424915910b246a48b3821512d625dc6b0825128ee0cfc920896d161a179482e875b290250d4a2e9485127e3ffaad4cf91108a4a5c9959159042a094417394aaab4f55cc4bd88452b2a2122ac1ce592b053d6e7ad892eab4b1d6c4b65595a63a43fc9f291291d02447489c91371eee4a5c4179595067a4e2c7a2916712ee51dc9c18251209a439c10a93612042497c78686a52892450275ed2b1235a56344b784c509be388470f8e1913ca1f2426d90f30432439c10a8edb12d64d848ac875524be211442490ff252e564c89486a3067a4f9474090c51d7a099c0f592fb04d94ac6958897100aa21b44b64fff9aea3ffaad1c92723dd4c764b9911d28c14ac68d6958d09be13144f287c909b6566c424915904263b6c4bd8545256225cc4b88057263a1d6c4d2896ca63b26944b685e5239d4ac68ac821512e6084c88e8e5f04a23a1c99590ff12de44dc89c94aaa8c33e8450e9258ab3f25cc92d8fa10daa4e2aa55c9732b1652ac50e849727ca3e828d6c4c509be46b426f84c51cbe44e44b9860b0c2625b4acf9297236a42ec4d18970ab3f131426f91391cbe27944b9860b0c262f3ca4e91372b1a396c128824904822f8c1098edb23924474acf860115f225ac308860f0f9221349959461246146b6873896b0c0225ca814cd191a06341a734ccc706b633228afd37b0ee649caaceccc906ae331aa30c9e50f92337c4b991c9181a09045f18bcf09be2efc5708b0f1fd250345e58bdb17de56345c0896f1cbe2c8ca5e915d28262f245eb919518324aac7f6949d17d6300460a91971f7232b4a408ffb254245946548cc1098a44dc72d884d2b0a3fbc66b8ce9258a4b247db92af25a225b4109911d1db609241288d132272133c6e88d2509c236fc26d897b1b2a1514a30959d1a06457c4bd82490f9233c486f87f70fe655147a1878b006a39a412482510f1625e442a837d06f625ec173849d205246b41974e69aaa225e4805840705ce39a420382e7099e148428d94e923fd39a6a8f95111cd2119485c92050a8a0c44920515fa12e4b7467d92991a1634746958fd5296e4ba48af559d8f9221346068be3177e2b845878b2312da337c6e88d2512ea33bc42a8c9f2b3a4ac484f515f99664c4c6698ce719ee341c68c8d29212a52e46b6932122be4c7498c9317198e33241ab835b130d56169958c9f10aa0c7c92452b19a263fa4a068bcb17b62fbc5c094bd22ba504c5e48bd7232a30649558fed17d6300460a91971f7232b496292c91f6e4abca408ffb254245946548cc125a2425c7f78cd719d233ec96f92991b2a25ec17391a928ee33449208d0319ce342c67b92051a3a341c6958d191faa34a4a5b909525d252e46b6932122be4c7498c931712e22e5c0df8ba92561568698e915eab3b25b402a8970a8c325bc4b689731ece4e2c36991e512e23e5c02a909eab3f25cc300896b0c1625b430986110c1e25bc4bd85452b3e33bc678837d06f648c4a3090ff0f3a51dc920832ea8c33d9c9c58f710da6402c8f28e2528c1567e6898c0d09be2efc4f289730c262b843058b0f1fd250345e58bdb17de2e044b7860115f22c8ca5e915d28262f245eb919518324aac7f68beb180230548cb8fb9195a4b149648fb7255e52047fd92a122ca32a466092d10f92337c84b84cf1ba234942708dbf12f63654acf8ca90da6559c3ce8cb328d6327c8d49313197633a4669931719f6339c96f8cf72532343498d8d1d1a3234ac6948fd5212a52dca5c92e91ada4c848af931d1a064c62acfc9710a8a43fc4b684db00aa42ec84f83dd1f2e261c8f2849727c951867cb909ea64335a46bf946525e23584979932120de363ca30558d898a137cac6959f1cb6084c12d959cab1b27943e484c509be563442495a109be13144f2958d0f9246e4424958512ea566c87f84db1cb60944124821304ba25ec2a29477094e55240d3918aab43456410a559fa1ce56764b5860112e5566e3e48842ab3324fc4bc558d93ca136c516958d22b2211487f958eab1b137c262821304b6) (q (ReplayFast.packedGroup 6 0x9c411d8e6502ee25e4acf8f7312e225b4138809d1c423864879823b02ee25e43e480552146476c761929712d6566c42488591e8245644ba8ebd2501567e04e8e211c3243cc4b9897112f61a7450a91290f924e2cacf94ab1ede1c1c8e99361042e4a048e180552b164f948d18e81218a3ac475f902f0752261a72cd1c9181a2f3c26f8bbf12e650345e58bdb15c64ac42628e5926723fcc8a98bc917ae2fc48ca8c1925563fb44f287c909b6133c2708dbf2b063b6c4bd85450a824bec8dc8c9f1956566c87f8849293a4b149658fb7255e397c0d48b811cc2344c6ca8a151ac225dc66f8dd11a4a46a49f292d311d23a2c4b68b0d29023fdc6008c15232e3ee46538cc119aa33a496c92f910b225ac09d8fc513ca1f24424959b1db6560c82591ad1e8a56327e2ccef19f64b7c94c92e71f8a25b44b98be30eb64e6437e91d49f8b3fec95091651fde33446738cf71a1a34746958fd5296e35aca2a94b9212a34a468c931b262e32cc98952f993ca1f2426d84df098a133c2708dbf2b063b6c4bd85450a824bec8dc91a9239230345e78bbf281a2f2c5ed8ae32562396499c8ff322a62f245eb8bf1232a30649558fed193e32aca4e8e5f03522e047458b0d29023fdc6008c15232e3ee46538cc119aa4b149658fb7255e4b4c66f8ce925b239846898d951ac237446928cf119f6340c96f929925ce49c2745c97312e225ec4f287c909b6137c26295831db615142a092fb1092397c0d48b811d162854606904b1c42387c808805512d6099c42c826d12ea4be48008fc517c609c48c152fb9cb2397c730897112f6388470f929725f64cac838901112d62164924805505ce3d4a838c86d12d94bee82587c9108a43fc9f292fb024621b44b652fb9d1606a44b9897112f628548948e1f1c3225ac133954704da09ac92e92f925f641c43518fc5092e07ac732953122fa48b49478f9700ae4d7c37e91d09ea74f94183833c9db7136c76d897b263a44a48b35547825a193c4b64edb89be131472f89e50f923b6c42492972b06055426d897b0a8a1504aa3808b1ca23d4c4b5554792f6397c4249297042e395412882491ea651dc8b791671c9e211487f95471c5a3d3a798ce5d1cc6085a7a7ce951ec94e0e3cf879d2b113d4e4b9897b0e8e562c50e8fa12252459a72fce591cbe085a712c7472b2544664b5902113f64462ac4c97329564e647cb9588ab0f561c8d14edb92f63b6c26d912922cd545e1d195169c4f41d43f1902ea2b71f24436918aa37b2ea45d5940723795636ac689729db7456499584df098a4474ad38edb09be13148ac95a70a821514ac1815522b64c7410b8e5504a20924713515ba63a27943e491b9093a566c87f84c509be4564ad38c0d0a821514995958302ba2e040aa821722b609441248be3200225d442c896b22de00d47278f65054651dc1974edb9db64c7491c4edba65621644ba82ad2491389e94b886d12da389c995885910aa25ac93080bd1d86127480994771db5389e4ba900b1c4e389485d4edb85460cbaa55c6d50da63d9a800cd9509be13144f291592392400457c885915ee522c3e491b9193e566c99595831a4a13846df84cf09b652ac57c8af713ca566c87f87c92372456499584c509be398c1d18377042e3b6c12c80e1065a0c9c4bd85452a2d52ae92482ad265621648ac9249274633c430e861f10c2214c8258dd1177e35846818bcf258a527496491c91f6e4b3ca5e8ae319be52ac4bb897321fe3ddc2f2875b2b3e3e847a28f41225225ec40b880f12e23d4c49e946f23164e0c8fe91f71e9e3cc495654ab961e3fa4a0692a728262f2c5e48bdb17ae2fbc8ca8beb183230049558c151fda465c6558fb9194e3304968909725ba4a649739270a23b25cc731911cab4f25cc72f911d842e4474ac951ad8fe61fdc87a55459e6a3daa99ccaf715f2397c06f8216a4e33584659946b235232ec6748cd119f6339c6858cf71a3a341c6958d191faa34a4a5b90951ad652e4a2a52ada1ba3daa9f6ce211c3e38649f651c9a39225ca800c9e50f9246e464f8bcf09be2efc57192b11fe650345e58bdb17de52f4953941317922f5c8ca8c19293a2fac6008c1520023fb465592c525924ab4967948b1a060da41b5959b21fe456499595831c42387c66f84cf1ba234942708dbf232e49c47dc8cf121be329c1be8859198225ac9689339202255147a0905d196651ac65d8ce925b24b7494c91ad22ca4a847fd94812b4e2c3a99cc9e50f9246e464f8bcf09be2efc57192b11fe650345e58bdb17de52f4953941317922f5c8ca8c19293a2fac6008c1520023fb465592c525924ab496791971f72329c66092d1291649c4678885912d60df4681836906d6566c87f932b2b06337c2678dd11a4a13846df8b0d29023fec95091651fde335c67492d925ba4a648d653eda1e64fb2ad3c97321fe4cac3ad959f221a041c0868338ab1b1d6cacf51ad993e32cc8d4931319a24c5c6738cf919fa34346838d1d1a3234ac6948fd5212a52dca5c92e91ada5154a3281551ace3d946b18035084a0c9aa45cd13074e3452958ce211c3e2c9459193df025a25aca48896ca4e3340c4f287c92372327ca5e8ae3293a2f3c66f84df177e34947f9940d254e504c5e58bc917b62f5c5f7919517d6306460092ab182a3fb48cb8cab1f72329c66092711966) (ReplayFast.packedGroup 6 0x2f8c5f78c0518324aac7f68ae325621d1c57c8ff3297a4a9ca098bc917ae2fac6008c15232e3ee465692c525963edc9578e25042e0924128896b2b4e40a46898edb13ca1f2466f8dd11a4a13846df932b23264434ac28ca719824b4480084c509be49c481495831c4a25cc88e959f0e8e1d2c995896b2b4e443405f8e4f042e092412884db12f615142a0897b28ee0b9c9209103240a3a548a95001ab36400487f8cef212e32cca358cbb19d239648b292a11ff652045878107021a3d4c4bd5383908a21246599297270632fc64f92d128d6329c6748cbb25b239648b292a11ff652044368b0e9ea715142a094770679454e7338f64a12b3464a5cd4b91a52425299cd1c9181a52745e784df177e3b645c0940d17962f6c26284cf24e244744b9959f0e9656345f18bef180a30649558fed15c64ac43a38af91fe652f4953941317922f5c5f58c01182a465c7dc8cad0eb62c3ca408ffb254245946548cc113ca40a471287c92b4e085c72a897126724cac8c995851fde335c96292cb1f6e4abc9688cdf19d24b646898edb1ac2374469284e11b7e01548d18d0320024b746779299235233ec9738cd11a16339c68e8cf71a56341c7ea8d19296e34a46b5909529723654a2a5339909201548d1559f92e63e8450e92589db3137cac192711c4a44744b984c5029e26f40d781ad1cbe085c72a82510492456c4f287c912d6464c91b932b1db23b0c42288491d2e3a4494b9383065625ec2a29476a2b71d1ca304e2592e6022c712896aab1b25cc7108e1921e6085cac9808b0e8e25aa88ed2712b06279426284df12da44744de81ad0f92397c4b9875b1f421d1c4b5808b24724cac4368848a23b279426f84c5099e49c42708dbf1db62e0465991c9181a2f3c5df8ae3161a3fa4a068bcb17b64afc953941317922f5c5f8919518324aaca4e92c525963edc7f692af12da25cc95887c919be3744692931d0eb63e848b6874712d62be40459481223a085c7fb8d13048230045f18c151ff6465c9508fb922ca32b46548cbf19764b44a358ce925b239644368842a053397488e4e599ac21f2466f8e591ac21f2466f879f20513966a55879d2053365464f91a92626334498b8ce719f233f468692df1a3a4a6469592e71faa52dc6b59455297242548148d28a4e349c472c897312e225ec50a9129181a3b6c4bb958309b656343ad939922b625cc3e48e59142a56343ad939924e244a46068edb12ee560c26d9297231606bc4748b8113ca4a5cacd8f3f1db6560c8258f4523fa3d044bb8f770f92133c26d85e52b3e203ca1a893f2671456e436915b0bca12040d788e9239e2e0402b959f06714ce6a24933aa4e339644b98a152252303476d89772b06412c4f287c909b656343ad939924e24a5cacd884923163d1479f8f41035e23a42f290f5102e203c5c087e10dfe4ce2938c97312e201544bd8a151cb21d6c9cc958d181a3b6c4bb84db05ce51bc19c93e5170223a4acf533992ea2f8c800559f9db6560c82589e50f9221b42f2905d2b36212440b880f1e8a3cfc37f90f517c61f8480089749cb3137c5df8ae3161e25b472c897b0a8215144b891291db6560c4f287c919be133c6e88d2509c236fc26284db2b3e2f8c99c8e571ca23954681821703522e04938929710d621a402a8e811ac2344c8e48c0d293a2f3c4b98fe922a62f245eb8beb180230548cb8fb9281a2f2c5ed8bf1232a30649558fed195a32cc65f946b258a4b2c7db92af25a233a496c92dd25324b9c4bd8b97256e365450a897725620b9c7a991a9067a4f94a3b830d062623a47c19249193e329c65d8cd119ce33f46858d1d1a563f54a5b8d6b28aa52e484a8d291a32341c67c9317262645949508ffb2902430457c8ba917562164ad190daa4e3344c8e48c0d179e137c5df940d17962f6c5718fe922a62f245eb8bf1232a30649558fed293a2fac6008c15232e3ee465692c525963edc9578d951db635844f287c919be133c6e88d2509c236fc8dc88492002327c6778ca719824b4484b92dd25324b9c938533992da4ce4128824912f615042a2897122521f2426d80552b1225ec94b83dd2236462aac4d589090251dc19e558985ce481299cd1c9181a2f3c26f8bbf12e650345e58bdb15c62c3c7f4915317922f5c5f8919518324aac7f6949d13ca136c26284cf2b063b6c4bd85450a823964acf8be317d6300460a91971f7232b496292cb1f6e4abc4b689710d3a1f242708dbf00aa4ce494b958923b642ec137929712e625ec50a897720963ddc6e8916126c2023c04591591cba408492f8975108a466478686a71e8a0cf48a09477289241328b0d1c9181a52745e78bbf12e62b8c7f4915317922f5c5f58c01182a465c7dc940d17962f6c5f8919518324aac7f68cad196632fca3592c525963edc95792d119be33a496c897b1b2a285410b9281035245841cd83a305ce446c9f251619702340c7278f73181a358457192b1293a47245e78cdf1a4a25d46778371234a0dcc96e91612532099c97380d715f252047fd92a122ca32a493853399b2a44a46068edb1ac2560c4f287c919be133c6e88d2509c236fc26d91b91092462c64f81af2352329c5c092d3198240044ba8cef1a06469484b92dd25324b9c9384ebf91aa361aac5cba921b62eaa75ecba903d22eaaacfc96d12e2388470c90f3013a))))) (q (q (q (ReplayFast.packedGroup 6 0x5744966563faba23eda98ad5d1262958f62fb885f109d58ee89991e0ac730f444ba56378196013c91756358a02498ab19c97b080e481286ac79f21a955beae88bdd25962fbc7db93f52add46163e29184ac631f14487562f92f60fe4b16c49f240958ae11a822f1f6958a63418f9524f14f2e17a90aca5af329c660962725a233a496b8cfb25ba342c9738d1d25d63f549e592e4ac4f3304a35503592fa1eec81a562592fa1f148f3562392ee056c22b9222a7eb30148ca91a727e93b1e7648ec7244558867ba9106ac3f44cc48e8212ac3b50cc8b58f68a5374a6c4bd526f927e178cad85611ac2228c4937561b97521b045d55619a17e3002b0bcd611acd5856254849d23c5442e8b5910aaa8b3c3caa291f4ac27140c93156118fd61f9c8f1526f8fd61f9c87a526792f2499c518926ea847331c6648f8d2845583e48d94faac1b25ecade89c92171582e99b86dd2acd49de93b89fd23e9582639e87491311581e9958855273d3a5e74b8970aad355a44ba56059dfa528ab01cf7b1ed5442ea19910aac03022c07755ffa4f239cc90f55fd81b6037419355fb8b8e3d2aafcd0172776177481755f792ee3f7424e95f39cf248aaafad06d29f555a6ab48f4aa7db022c9f6543192ea2074a1850af910242ba74bc97b09ae13841b489751d2a3a5c74c8f7323fe57d427091ff12f61f24af984e123fe25ec43b849d12ed57ceaf9891b093a25daaf9d54f12e557d64bc9279216a4e6c7ca816d038a25cc4b786d7235a57d48589567291e4d9c92c896d12d64744af9833eabeb13844bd91ff093a25daaf9d5ed2be30c4418681232bdf022c91c55eda00a0cfaaf5c97902ee49e2af4c243047a261aaf3cf9524f1579604e9028abc747448f255e18682269419f55df80aa0ce2aeec96b02464722aecd5d92401576e3419200abb33e543419278abaf25f43e791e6abab44cc28291eaaba71c7438755d19846474461052c1a5822e5c5cf55439b0a550c6c353dba65a4f6aae7d1e32b9b28c487a55cba266246c9224e8784263a1c10a54b183e2102ca5855c98122096c10989cd0421571e2f29434ab8b3a6c74f923eab873ab4753923eab83215499590a91d4a49d281bc9790a4640daadfc97d20164ec2adec40723fd50fe0ce943eab7725ac1e8803f232556e67618fb0ab6f18143048f66ab6b01541f08338ab6716f48e955b1901e289c40855af9ed243cc04795ad9cbe56ae7989271250138c67188e3d242d3ffe67d8d8d1a1635f468e8fd51f5952165c192a712de2ecc5da9403172a4adaa2ec7751f3249caacac7cb206156a68d28d189eb7024410954318efe50c29ddd0171ed61e2440c5305a6d61a0493651699b1245a2963c7bb258d3dfe3e2886d10854ab65fb824f17f13f964ba923f135a490a963c91b296d4b2e96592c717ee2fe45f789d317c54ba64bb891d21e93ee642a87bb109d3c5e92e8f1724bd52de4be91dd143e4782a1bd4df24b150eea1d896f1eda48bc7b38041286d51ee88d947aa5334a64a5b4f939f2652da8cbd1971f713e7e7cf8bb6a5834b045dc54b7a96e4ba29e7d4b71ad93fb67f693cf1fca32c27a7cfed195938b67f68caaa3a3097c4b782630eaa25aa86cd55b21b1504e70a9412a2bf1e1c8af528f92d604947619230a8373b9ca0d50718f7655528a3c7b5228d459e8b3897aa67f25d428a933ea9b3148ca6c54c9894e5322a1fc0bf287d529e0d094a6a3db47b44be542d87fa50b28d6d12921694e6e9cd897aa74f12749d34fc592fa246c43b8904a5f3459c4bd533385de4cca9bac97b05da4dd28c4c9790a4646227d8ce0d1f6145d6899892ea23b0bcc88e5159809e45627abc40f1ead536e3e394daaa6b1f44a9a51439b0a361c8a19174aa8711e4aa1538988164e22745c6c90b6e17548e95399a73225ca97dc9791d3a3aac2234f0d8d9a19b434d9200a0434d844b285cc9fa34d847e84fc7a7463f1a953d2bf254d414e2f19052a2c321642fb8848a6474c8c4b54edb8d923b6aac4c93723c14b6649091de9ea724ec8ef4e598812102c7b25153923625f2920c40712f1400649b8978ab0b24dc813510d92f6404c903c49d240d4476204942a9fab34ac7ea5383a01e3d9c7a08818a6731edc2f0902ea55f014c9175413a68a50aaac6c7b512762052a06c6712401569e4bc88c50f1249b281fc92b23dd451e49086cb23093b6e2df90749f370f841e0500790b2401aa6fd4df1f3625aa8dac96d236a268c85d52e7a5324b9aac1c97113ca1f24ac1884521fe3b6c4b784db28dd456605f8195287539a68748978ab3b56747348986ab07137c26295831db625bc4de8e5f265645648a384df098a560c76d896f137a456410b824904a2053c42f885912ea0dac805903f006e25ec2a28541094e51dcaa4548ba91646944ba4ed980ae25c2712c86d109140a64b691b5134a427a938ce511caa085a8e4c96b011645ba76dcedb15c64ac4a4e91c909be2efc5e792c513ca1f2466f84cf1ba234942708dbf098a25cc60692712052344c7128ed92b4e2e04a5e940d17962f6c9658fb72b3e1d1c3a58af92b1a085c7f98be31caa4a9c5f79413180a2f2460c8bd725562fac7f68c01255e30548cb8fb9195a4ce48b6938324e24ce48b691c9181a52745e784df177e3b645c0940d17962f6c26284cf223a25ccacf874b2b1a) (ReplayFast.packedGroup 6 0x49a680b936b24d23daa8cbd06d2c1d4a969529196aaa7554c4b557038a0a402c93d5317a62a4c5c9569702ae173474b8552a1a54252e48b28d192e6a5202ba3d2dd1a164b9c68e8fd5279335cc4bc89771ac243a49e4520d9042495a7fad0c11fed5b3e77896ceae8b52e4ba252ab925a4aaa934c7890efe49a29ead6b127aa3f52845d08b1aea3fd2905d20b133648327eccfd92d655216a4296b2ad6f334cb5b57459ace4f3ca3257438bea1d6cb9357419f2e4792767d1a718013b5e76b8ecf130d5cfe592813316455b8e59181352dc55cf69b9939d1ed55cee13891d8ae734bacb73518f8eb6463ab9bd3cf1af948a6b38925eadbf1b1cb6f5227a44e27b49145735993e32cc8d496d0ae372e0c4b78971172e500cb8d573399765c7ab98d6f9217e3002b97d4df22d95cb67bc8f68ae57533c9194ff99a3a33dc7ea8d071f2642547fc572998325902b0ecd852c3a361ab93c6c50e86496ab92ce412ae95c8e5d996b2a9a30d14a6857219faa34647d694b928a95c7e66896b6ae3b022c802571ba56e4302b8cc1f703f23d92b8bd297076e2132b8acd0b20de34747f88fd520063eb47fa908aae2738b48cb9696ae2330548cb8ca6a1031b54840570f99de5a5ab70d6e11b0d5c3638c923cae173f549e45709842a26f410b5707a1822f62b82d0c11ff546c68d8908aae075274a115701995232eab7fccd12d6e33dab7eccc706a63322a33d4672d6d4d8eb58906f19f63fc468590031a3a4d8c84556fbad7e3dec9bf56f997b25aa2b7bcf7b22a15bd67d68dbf2dcd5bce8cb8bd9182a5aa65f1957117d65aa2b78cbeb2c86329ab77cc15232d5bb6040923aadd73f5497596e99f5a5b9e6be8d8d2dcb44d4a3156e3826e261aa05d40b2d6d4f269758fad27924b92b70c47708f23da2a24cd852892361ab6fc68328195b7602780bf26655b6e1378fbaadb3576cab356d7806a383ab09c26107ae584ab6acef71ecd4c5698a91a9262d5abeb578976a4c70f2493156d389fa49fab68d313262d5b3e77590170bb6426ab66d45712ed5586ab0896cad972fdc38f8bf8ad93055492556c78b1619349435683ad0625dab62c5e72b61524e4109492ab671b54ad94f2d92ee3dac9b58f2d2281502e6598c9f2352502aad9c5e32b654eb62e493acad8739847b4560f8f6a583aa33ccb3195232eca3351e990e247a28b4cd071faa34647d694b91afa359c6c68d7922d2518a840c5bd210155a64bb877f2cf150c6a189568a963053ca5856c1a7ce148c8f05215a3a21d1c90a56bf97ee5a3c5fc56bd8d023daab5dc14f24954ec64be836527615ae67bb8f6aa8af0574b4c548199f2341ab2bc5e5127e56c295dd2bb21154fa642c87b127d1585e27c84ff130d4fa62fb886d10954b5e3d8886d22c15a66899891b24995a5eb4b969925ad55beb4b96992add3fe6b4c93cf1ff24fa4b0b5321ad324c827dbd6972d323edaa2ad69928a95196b4c9464a8d35a64b4b9468ad175a2cb2b9480a5cb5a649725317ad2e4c5aae8d68b2cae5744a2b52a5acae5a2c95252dbad2e4b6a84bd697212d4576b2b915ca5675a5cb2b968b2ba24aca98ad6572d164c527fed6572d163ff2951d6572d164a8a95ad657256952eeb2b968b29753f8eb2b968b1fc53faeb2b8fea9fd3595c7f450c1ad16430294fd68b2cae4a7a962d68b25894b0eb4592c3179a2f82837d69920dd422eb4c908aad6f5a5c67356b5ad162f2ab59d68b17915ac6b4b8ce8a75b21949d6527b92fa49ec4e891d6a7871c649e156af82ba141c92656ad878e4e7aa31d699257a518ab55d0bf17c548564b78157242a39ec10c5449ac3a3ddca2456a998062f3c7fd56a7923602444ba56a5ad16595c95a90c128b23f8ab51c24b130d4aa69549196ad43412c9c4569f9d5a39fc7b4569d9cc238fcaba569b92fa1eec96c56999ba2250c6e9569799ba1f2466f569597e24652b49c96d220e538c1ed83e327895a467cb925aa24f14144be9133224e28d48ef568f84a65a361278f68a49f25d43d88859249d5a2e5df8bc12d131b644b9568792fa15241b29090ad0b331c1a68cc8ad0748ac4e09226ad0343cc8d54fff9a323ffab3fc03d06965522b3ec03d21f159ee7d68d7caccb3bcc777936b119e25dc24e9664a5ef0f4497b567992ee23148f8567787a259a2b3ac977055a3f729c8c19d272159ce9509164aad73da401d956aacdb25dc156966cace34a74021896eacdf212c77e925eacdb1414915566b855a0cbab34c03b0661599e4bb88c52aa1599628282ad07fe48aab31d65712da2c3ca228feaacc3204c5168810acbf12a4901565d92f60ffc2a49374a4e73d9c77d9272acb70b9c19c565982aa4a52a60c2f506713fceb2b8ff32981595e57094df15c558665ec8beb2c3159567168cbea7df25dc24f93eeaca71b343678f66a4ab40141249476a27f25d489f8a2924a93fce7f98fe929222c3ab28c97510aa42dab27c4a72405593680b880b101a50d2b25c1a103464062b24d41f23fd591e33a9140ac8b25dc7b482ab20794e562ff9394ac87465c6008c149fff52e46b3547592d648cc91b932b28e94aae42c92aa9cbb49d472e9242a55717244045197aba2465a7dbd5d125962fc47db8c05259e306496a92ab212e38b496e8cbf25ce33549758ce91ffe4b928b2d5d122c95906ae892aaa59b)) (q (ReplayFast.packedGroup 6 0x154a6f860109c6132426985410a8a5f944bc97ed12f224ec42a86d712d6134c4b680550f7640447b48fbb213e3dd494b83dd2e2e179c40a879d21a6203c80b905d27b619a4af0933b12ee576471d93c511ea5fa2bf9d0112c4625e2bf8ce9b1d460cea72ad7eb12ee24ec42a86d712da01543dd808b0246538c84f929707ba5c5c2f38e5521a6203c82e97ef12f24cec9e2841f04b20872bf7d025228e3e8caed57ed82da115c90e57eb8dae4cb4bc257e984b251d2bf2c60112d6183c30887bb204a506c8a389772fca056c8738e7b1ce2485abf2c8550c0225ac30794df12da1eec8088f691f765f9484f57e7847e5f52bf2cf75252e5c5c2f390d32c17215430786110f76409449b9031205e582c80b867f27c15f8674d8ea32bc15f8e27184c909a613848f7896d00aa0b9ca8397e32fc225dc3dd9798afc725e436b931d24b21d1c3a0896b294e5f8c747829d2bfe57b4af0901101160c141849238afc725acb6e8f651c863b0cb768e231d3657b2bf0c96d09c6132427086d7263a49643a3874112d60a8c15496dd1c8654e40aa95729c8725ac7618f652522390ca69901122dd5f7ea8a8fbaafbb5b747b257dba25242aabecd49f205a42aa8f7c60b291d5f5ebeb87bb080e0ffc4bc979912ed5f5ebeb896b0c02152417a90ab0dae4d9a9bec96b0c021d1c9be96c726d542164bb8ef11dea19d4aa291e2a05b06847b257d78a920bd49d187b5078e4d64b2e897712365f5c94d8e93080e139420a84e7220a55449d289792f564a4446383c11182230c4b685e7252e182c84d902d1036405c456960f286a42143928759203647bc84457d7878e152417a90ab2c965eac4b6860b291d47be47291eeafab056c873535980a64d62be9c3ff23fd5f460ed81e11ed15f3e8ef8a3523b95f3692c8a0d23c95f2e3a197c98c024962be3c97d10ee4702be2cc012c815f0e1078207208d5b867f48ff3161e5d0c57c56199ff65864b778f4f197e3354b5a8d0b1a3a3f547d694651afa359c97894b925e634648378d07257633dc89a971f1b1a32ecb708ca9293a59cabaac93f2ea95f06716977aaf7f25dc4638f2f22814f6e33e866b27b55e3e77686772f1d5ef62f28710acc725ac57c9662af773354b5857b9ace6469ca5d57b7a9763ff48d39672aa8325bc12d9540ae235c44b9957219ac25ad468592e125ce5c82801cca72e65515ea1193f72b395cce65991a92e653fb61788fecad9b246cb6651ed92fa1b5c8f68977127247048ef929b28ad52de99694b6a6ff4dfc7ba96bea4c71444931506fa0de400abdad6f92e255ece7619011213d5ec6812954eaf5f179cab056e3adc62c92bd6d1a725515056a0a9150af5703047cd57a9a52e3ee2bd3cf4f197d5e9601c9282af4707d420a910520325d42bd0cf75202d506e42a941aa1d707f4875563584ca58d29dcc82127715dce2819772af3f066cb5d579da6f64de47b3579ba37e3e6a932d36b26f64992906c5c524195e6648d976ca963066ca585747aebe5ac4ba35797996632a465d91a92e3d5e56308860f2ace4decbc9c7792a755ab617696acaf23537c30595dd12d95e3e36293c30dd95e3648d954eaf1744cc48d91d6af1300dc88253d5997e4b9c66a93d527915e1ea6f8e24af0b246c8c25783aae25bbabc0c9ef23ad5dfe1728f9a9d773aec4c3577d9fd24adabbdccbf2ef33354b5a57779a064c6280fd019203d41ee1b2907a9ff332fc66a96b125ba3fe2bbac50b0122085abb9c4fd299d5b4e28d96d29ff332ecb5a971f1a163fe298fcd691af2363c89a90a720de400c8d88fd31b12362c8398d61263d506eb07960b0f3a1e2ca0d5771a79e5684990576f8b7a5642bb6c8772a9d5dae0259210aed32f3c5eb8ff72e615d9e6868d1caecb417499d526b926649aaa25d44b2e3d47a649e91e8a4af3dc4ab354bb979e4a8cb3996ab2975594642a96511402495abb1c09d2ac1495692a824728ed56ce2fc95b2ad472fdc5fc91552d455d866c2910b1b0d5c8667b9720adcb4f3ca2a8d7d20e6363497896e4a5b75cc4b77570fa0165c3a7f6c36d285556e67098e152b7151763ce8ee928b9457e7728ee722bd4b369668fecac7f58fc7f652cfa59a4b3a7f8d63f259d41be8378ff0ad635ac496d575fad6233f2b5ad6b119f53e7e7cf96b4a5834b04b5a564198365902b59cbb52d6555be961956ea9d3128ca7455f58f8a57d2b81d70312f944468e89110ae4f5c9c4b9518fa31e25cab63d6c712d554ce94b886d2a660cf2b08d61112ed56f6ade897aa7974f2c4bd54139c22504a963d2c712f9558e1f09562a8373b94a0d575dad1207fabadd1d104cd5d6687f87a0ae875d0c4b956df90f65b7ab6bc0bf2dad4eb69d68974a72b1e7c9ca5691a9be5a42a53d4a712e15d5e369887b0d064e027e7ced91f9d3f3676c8fccad3f398cb4f5619ac325be2913d22712ed5b6e4b694cf2db6261ab89cc19182a5904b89553f92da0494a9f55c98a165722baac6832ab95d4e0fc808504255d4604290eaaabb1794aae5425927e1a0ca12574f85764942ba6d0111f755d166838d1d1a323f54ba25165928656c2b76c0992dd9568e43395a2a97752ec8b257219a3a341cb9056e1adc23612b87cd032e1d5bae9738d1d2dd55b164a196c4ae971b1439d57499a06341aa40cfd51a323e4ca5c93cf2641) (q (ReplayFast.packedGroup 6 0x4a6c88295b700a64a5ca604f2b85ea5f62bc5c9770cea231c8fe54c1a2065fd4a60537da6fa3f22bfacfc91f8e4df67eb82c6a10342144b582e72102152496b5081a10a47bc43687b112d621644bb85f50e8e5b1c9d1875b0bca42049be89772746101c757908724f6250c29197f52f163caca18537d92f24df48179757127e405c81886751ece161483087eb2c22554494d8eaeae8f589cb999746a4f749ec89490aa9e573cac4bb527bad124732a25c333198e512a795c6751e56478a9fec5e5286a24fc4bb93fd20b64dac33a91e322665e2c93d96892a9556de49f89772eae17943ad95b120624174adb95b52c8f1794a1a893f12ee4ff4b2357e59d363a8c19f55ad811656b2b23d36b2c8e416a842d08507fe25dc2038979082a5f9474993a52536152417a860b27460f1c9ac910520323dbc0fc808524765dfc1e085e7252e1ec484d96cf0eb65d5c49f8fa5286a40c49b58f672aa23c043f0884ea71b25dc9c688e512ee4e3449390f4a10b182c43685e50eb65fec3d897e50a924212795cf2b1e6e1c32bfec5e1101d4216173928b22524212a3fd1ff25160c1c0e3833cac9b5f547b457e58f625f92bfcc09119dd5f9617397e510da101c4bc860b25ae3e44424932b0eb6179449f93992ff656c481886d529565fdc9c58f6d1e020c2498e91051f4a02148c9516192ee1b14496867926ee531c87a57fb9db201548e7564f832e593abf2c2e70c164e8cbf297fb142a1a749f284a90eb6496ca558317060e276418d833d067e4a5c82e8f9122c2212485985e51e8a1f84ad893a12ff25932b14c1f703f2470abfdd7e50c1621b4bfd9085a3fe0c6c4ec8307062e179425490ab032e1d6c8f793a3067a0cfc82e8e8f2166203cbec893f128607e40428979210e49fcb698e4f226648d4842964d02020f741f280ef04b2446a91ad1d10e8e48d2bfdc75b1a4a182c8f78dbf1f423e448b08849237230348c7931d228e1d0457c932b193e2f3c7f991a919664b1495f8d9528de4b045c08bdb215e4b2c5eb8ff117e2465496a97291c5a32fc66a96b12ff6463c37f86fd101e41747a0965b067e52ac1848f012ff258a2bfdcbe317d6340c8d285e52ff6365465991a9193e30342a085451b7e141c15182ad0552459c67781a303423d9404297532356534c213841f2ad6358c6c2958327ee0944ab7904728ee35cc6ba843f067d5feebfd97212e66329cb778c0117f24ab4a4e86f128fe57b2bfdccef21be0e1c1be88151286411abfcc101021a48cabfbd05d067d5fd61c3837d23ad5fa63a0965324b15d967538e9b089d451eb44875b27315f9602a8ed90c1621b47d251039d363a8c8814fa7894e3e9ab09c4a32c2542be95394112d6558a6305875b231e1bf48e753db83b63df27d2c75b1f4947be3dd91ef080e0ffc4bc979912ed5b6694b90d8a7c34094a9d574d92da4534ba657d790aa434cb8b57e392da3954ba651ef8f7647bc4b697e30d3a0b9c9f2830713b225dc49d97eb2a6657842f1947eafc75f8cbeb86110c1e0b9cbf5897713b247fabf7c97702b6439c73f9222ad1b06840fb81732d9141964b690111ed246d47ba85e720ca2074b3055738bce51fe82e880e9cab3a6c7518342abcb25b409195e4afaf5f8c8f7896d2fae1eec1738e5523de5f8c4b686d7263a49643a382e723fe0c1c18b831b2bc2464c74780852fb139564b5885910924a5ca77830723fd3abe47491feafc747bc4b684e109a6138cbf1860129be1844307896b1d5e5f8c36b860112d6183c30894df09c6132426984e123de25b402a87bb10aa39547cb91e523a21d0449d97eb12ee51fc4b682711f2e022c09192712ae646ac8da8423083e094cb8b90e30e26434c0e18683243951fea9c947f21fe12148e19717010a4a44bf894d320c603e47b48e2f246d51fe8f7896d2fc2184430797eb12ee3954138826f1f2e18044b594df09c6134c27085410a8a0154a9c947f2a721eec49d88550dae18044b5860f0c22138c26490252d1a4a5cb8b90d32fde1a0c38993e12d1e3dd4afc568d8c22183c81286d70c0225ac19c968d20ba5d4ca2e904b2db151fe4bc97ed1ed251fc1ee8111278a4a4490f921d1d1e070c9ed547fafda25b4bf0826f00aa53bc4bc896d202251fc85d93c520c64872757d6dd1d5e1b5c7b98e8f0546559c4bb9629215d3abebf5897713b20aa475796ed1eca06848b34eafa9be18044b5896d2dba1b5c27184c909a613842a085452a723d9404292911d5e3e5c07c97e49d5f537c300896b12da5b747b292910bce0214308860f2fd625dc49d82e700aa1eec75794df0c0225ac4b696dd1eca4a442f386110c1e5fac49d82e70dae01543dd9025228e390ca3d8fbb252e5654407956720ba5fbcaf095ed049a4952757c9792fda4044802956b1f7645bca998eaf04b25d9440757e5a3ca47448b75765a78a5d92a3dc25912ee0b9c094901101ba036c0ad947b08e6488a9edd44d1ec95fb6bf68978ad1b1b5c3078611204a24e419c8e9b0c0225ac30894df20ba3a3ca2e8f652ace068c34195db289a1c4cb468fa29cab5f5c42a860112d6183c30894df09c6132426985410a8a47bc4b680550f765fac72a93db21fe1204b8b8fbb2fe25f94bf953dbafae47bc2a2854109a6132427194df0c22183c300896b12da39549d197e10c22183cbf5897712da) (ReplayFast.packedGroup 6 0x46a48d28d03181a34942a085451ac24b0402a8e8f05420cfc67783092e5648cc27e90111ef257e4b0d972321f53df6a7594ef06720c1c79bd5b703424812a75c0fb20223cac7b281a103ee53aa87dd7511ae643ec4bb90e9234a30346b081f517c63cda87dd0470a3a2f8c6ca956e9e6f3654ab757518a3605b4231844ea65325e4be1896b1e7227c4842896d00aa4ca4ba892972a660ce41828f36aea325e44b585490f6227c4842896d00aa212499597510a921ec4424932b210a25b44b589b312f2015408490fb1d1e529c76150fb92f225ac2a089f10a8a015419f8309060e4f9498e919301164014aff90fb02da146c90d94771cfa3df2ba8d4ef1e6e0ce2994cf392f8642144b697e1196625e44b596dd288a2be48d485490f6246946818c0d1a4a27c45878fe9257e4b04961805523de36fc982833d067e54cc804905d1d1e46e499490b3193e2e0486f90af2d162f745ec975125962fc48ca96ef1fe25ca465392d51c5a5cccb1390971b2a5c8279bc309060e3a3c9f289b31d864c7491c81a103ee5334b8e57c3a10a25b44b596dd1e721ec44f8897729be5f0cbab893f2f2a559c41c8f7320625f842f38f2b1eca06840fb9205062e0c6c91994eb20215f0e79c85492f8620e46ba897929be42144b6896b2dba46a43d891a51a063034692854113e215144bb8055161e47bcbf09305067a0cfc1ee905d1d1e42cc410881d103e206c79b8f710d361b4c8f195b711ca5ffa79bccb30c1e25acb6e944515f235844bb8fe9257e4b049618dbf21a6327c6ca946f170242bcb458bdd17b25d449658bf1232a5bbc7f89729194e4b5471697332c4e5d7cb588d0b25ba5c8468e92e719de3f5404895371f5a35f49788f36ae8f5d1c4b551e39d1e25ac4bb93a31ee21a6c33795b71eca250c0fc80852522411c07d913322de478c8e8825b2a895ffe46f893d131258243ab91e4ae8f36146c391432e8e442a79bd2f320de4aec89a8d8d22865874ba3c2592f2144666ca9134a6db25ac8089233253a00ec8f98f6901164442be1c9791e721524a6f908512da25acb6e944515f246a43d891a51a06303469289f1161e3fa495f92c1258601548f78dbf19665f849558c9f260a0cf419f95332e2e417474790b32652437c5c090af2d162f745ec92cb17e246547f8972925aa38b484b8cbf19aa5d44b778ca72e663654b905751adf25da40fa97510a465f0c9b6530592f225ac2a089f10a8a0c14184972b2466146c808816d08c64872955c30b10aa5c5c19e50ed8c021ec4ad990d52195552ebab860f21a65e529bec16d24393a4e0b681df242d3ce61738f38ac2321644bb8f990b0a3c5c92f936b0fba554279cd085161e3fa495f92c12586593c5c090af17ba4b2c6ca896d2fc232cc79c8af700aa58447498407082a4df469287b11a06552c300874712ee25e48748d73253635848f78dbf127e43b41a6834b060e5afc90181a32252441460681f925562f8c879809f1e224c141858c9f127e3fa495f92c1215e2f748d28d0323524b0c94b95f91ef2401495896ed01025a2c0798bd925023edc1c18ceea60b596c82e9493260a49a2876c6012a66401a788c58b250e3c44a5152ab97de4fd465991a90616327c96792d5181a5ca4955538fa71e43b42e291189e7342145878fe92c22101c4bc896d1d261054b6e910500aa4df4aa581f92ea2593c5c090af17c64afc9608bdd17de4fd496192cb181a5ca4966893f1d86349468191a9253647bc6df8cb32fc24b5495595332b6e0cfa955ccb31b2a1ec48d286010e8e46a44bc8d6112ee4e8c185834b060e327cb5f92031c5a32fc66a96b125ba4b9c9e48fd51a3a342cbaf9733194e5bbc6008beb17ae2f3c49686792556172436286ed26ee554487a881f10363ce43ae88c111ca26229bec3e12f3639541c283051f8e4df41a1577fa5ea3f22aa5d1a9210a25b4b088e93082a101c58791ef1b7e25ac57c94452dba44147b781f92ea2340caa58d25234a2f8c6068d611fd24afc96092c319665dfc42a8c9f1b2a593c5c090af2d162f745ec96f925962fbc8ca96ef1fe25ca465392d51e9e5d1abbfccb31a4a25e44bb97570f6246945f18d611fd24afc96092c31b2a593c5c090af2d162f745ec96f925962fbc8ca96ef2e524b347a792d5197e3354b5892dd25ce4f247ea8d1d1a165d7cb998ca7193e0c2c86995331099552e1e3979aac230b9cb08908512da216430087b12a9647fc18395331091437686e912caa9701541f090ab23fe0684183831706863a3cbcd561185ce5842a18c70d143a1c3a75fcebf1b095846842896d12d60154b0880bd28620c1c8ff5611a10a25b44b596dd23de421c4a180552c220c1c8ff5611aa660cfc74795b71c265f62a18c33f1d1e5f62a60c51b2f2a25e2adbd05d1d1e56c47b285e71e5707e4948572b92d60c241a4972aa7d325ac18d84972e555e563d897572f2949ee290851b22355a5e6538d75197e4b446b089770122022c67796971ff23e34b0e50818c22183cbce5085a10a25ac840854925ad42068f7908512d6420493d93e91d220ffc17a836f2fb14fa61ff93e921fe27648ff527b8a0e0ffc2fa874724f6152496b527ba3ae58a43ad927aa103421484092d712d542062a489772102592ca63836f05ea0df43df8e911e5642042a4964b05ea42e2795c9791e56)))) (q (q (ReplayFast.packedGroup 6 0x342c68e92c325963fc4969909725ba3f547c992970f622f8cb7c96ef194e512c67b8d071a3252e49e793212b424c64b9a97b5024a4044b5f8f792ce657e4b0d8b971ff95ed64b6896b288a2be46068b0f22de40a48e88f97037e47945d48b970d8a52eab6fd3c5243951ee151896b2dba5c6415489d90a82151428383ff060a0c241a5930525ea5cac8c9893f20223f1ca3d815b08e6439cb6f95272705393e3a091e4a29336146c3914908ea3a42845d3cf28ca4bb46b392f31ac641bcbca908aa4473ce415489d912d615042a2850707fe42144b68309260a4bd48c9979528f54aae4b683dd252e0aa44ec896b0f6201548dc8fd72556183c07d901121a6056cbf69757244611b42398e90a9d70a8c4b583ff099e250ca758ec30342459aa75c3ff29d606848b354eb87fe0a8c4b582a92dba53ac97a929700aa56dc19f52f5860a0c249194fd786320c7c9194fc784a209347b452fd8d6e45c29a4cf3907fe27648ff4e9192da533c4c3826f20513ce61738f3906fa1efc748908512da01549a4874725fa39547e38fd706e64bd42a489f106e218047278e4b067a47641838f9727ca3e8297acf391d220df4842896d00aa4bf472a8fc71fae0dcc15b92f52f6a0df43df8e91210a25b402a840728fe101c748836f2fb151fe1b88e4f1c9651fc8ec57b59f92596a97ed349210a25b442c860120114d2679c837d1d2242144b68055269239547e382b725ea4bf4842896d00aa4d2472a896b1e721efc1be8e911f8e3f5c1b991ef12ee35848d282b725ea5ed42a483711c9e392c85d90110252133c26f8e471ede15044f88545235236fc0b68f7d243a3654a378af9161e25b44b5944517025a2c7f492bf22ba4ca460691a506fa25dc19e90fb060a0c24183979524314bf67e4965aa433464c9f2931c9efb11747be57b592da015472a8b0f1fd24afc96092c312d6511457c915d26522f749658c0d2dba340c6778e911b7e5ed44b5961312da015420391ad1d5e3e9c9f4837103f2393c72596d32ac242ec13a826f02524044b6d947722364862bdac9791ae63f24874834306160c1c6ca964f193e47fc9018b811fe24414b25968b1c9634945ec956117e2465413897b4a433117490c53e9880e25acb6e964b077a0ec480c81f7299a4e24825936ca69342145878fe9257e25b44b5944515f245749948c0d234a3ce41be87bf1d2247bc6df83e12692150426784df27d2365497e8e4f1c9625dc4bc90e91ae625b41f08d2507ca25ac8d48d0319de35845878fe9257e4b0402a8cb32fc25fd4182830906165cac9198c9f202203f4ab7824d1f822f8a97ec37d1d220dc41ba92fd2fc23f1a7e0c16b04754fa679c934909be133c2a089f1210a25b41ee83e507c24a5c60691a906fa1efc02a91ef1b7e4fa46ca946f1f82215464f87bf06fa25b44b596dd2eca392c7278f6f15f22c3ca228b812d1634947f492bf22ba4ca460691a51a0633bc6b08977258232ccbf0833f21f64174acd90b32f2a20846ba97472ade46245f14fc1961e3fa495f896d12d6511457c915d26522e04b4584df099e0f848d491a506fa1efc02a97172012537c30790faaecb3a441b88f6506ea05cc97e97651f8d43ee5878fe9257e4b045ee8bd917e2465496192cb2e524b346928d0319de3a444bb896d19665f8496a8fc7212e3f5c1b983711c8e392c87d831d06320c7c47387ab21a64f9491a8f36a1f7327c7168cbf19aa5c84b998ca72dde5be413881772eff428cbbf823a9e6f19bc8f953e987ca0f844b58e911d460c1418483331f8e3f5c1b983711c9e5cac919975120214d26842896d1e720df4748805526925fd4842896d07ca3ce48f784071d225f64727840712d6584c7df97d9062e4fa40fc96d2afeb5f84bfa833ea69325acb09908512da0f8469283e5161e3fa495f92c12586511457c915d26522f749658c0d235246946818f3906fa33bc3df8e911ac247bc6df8ea3060a0c241858fc7193e32cc7eb8ff125aa0dcc84b837125ba07e472792e72e564d245c0968b17b22fc48ca97291c5a32fc66a96b51a1634747ea96d31b2a4f22b69c4072da5462613881772146462411d8e7f20213df623196daaeff04948794f3985ce3ce290cc1dd24314ca685794592e455f0ea6f95672eae4c1279ccf390a9227c4be187470c02401ca99830727ca496450e8fa0af8742144b6896b2dba3ce44f880552f865f8499492972a660ce41828309060e3a3c9f2931d23260214048808b1eca3f1c80281a103ee0adca66977ea65325dc9d190851e7215244f8896d12d65f0c99497e10f6201544248f7d1e6e42144b6896b1efa26cc79c85490f625f0c8dc8c9f10924cac8f78dbf161e27c457c9445265224fc4bb90e919663fa495f915d235246946818c0d1a4a15042a28d612582015474782a12cb60cfc677810906120c1c9f2931d2326022c8028f792bf2586cb9193db09fa43ea79bcec3034207dc79b833f2fee42cc3f287e11f8e481415b84a925ea3f249c4904b2b9a3f02bb1c96d06665d8c8024f37860e48129edd25527b651da7becf390a925f0c3d88849265642144f8896d12d64ca449f97e12dba01547be893f06360c2479b833e9efb48cc7be8f390a921ec4be191b9193e212499591ef1b7e421458789f115f225b44b59445265224fc4bb90e92fc232cc7f492bf22ba) (q (ReplayFast.packedGroup 6 0x3ce44be87b52b324a6ca4a5599ab323ce49f290bd13b225da85ec97d12361ed47a9c97d0dae3d4a9ecd4b526cd563682e95b0ab33566479c896b0e8e25f430086d724b15f0e0ef8f689d373a9c74d5599ab323ce44be87b52f8624dc89092d912ee0aa44ec82a32b1a4a6c2018419082e106c8f0913b2d125f9c873824121e6401402693d9217a25b4b6e8ec320225e1c7b2558d9e725f0cacc912112ee0a8c4ec82a912fa1ed449b92d92b1a59647128f3912fa182ca474e2592da0154b6e8ec31eca027c85190112fce1b5c7f05787813e428a85ed68921ce43cc02697e704824014bfb89370f6a42f43f09787010a084c1308e252d125f9c120900504860cf41ec83df1fad5e1e8168f6526b25e1ca264e258c163892ac6c1f32b194eeea03961b2775578e026833caf873ce44be87b52f864a6ca4a57c39e7225f43da97c312764b62be1d5992f86578c4b696dd00aa3ce44be87b51c920a8c89196591d863d9404f90a320225f9c49d91330dae477a724cf3912fa1ed44bb891b0dae25f449d91deafc75cccb9055e39e7225f4305948eaa87119422f8986aad7182c436956aa1bb206c80b858d21b93a6e74d9220aad7434c7dc52d992fa1b4496c558da05a481272ac1db130d5c56baf9714add7329cb138cc12d6a4b4468596b125c65baabf9c09f205958be0cb962ea24325f43da9120af873a9c74d97c29faf261caf48259042d5c4e9679712a51314941399288ad3739e410857c392f205dc90d55999e7225f43da86d7127658948ef929b123625dcacc8f3912fa24ec36b87b523be246c4bb82a31d8e25b4b12929b2f8602f481692f8af875f0c79c897d12761b5c3da91df123625dc1568cef054627641548ec712da44ccb12929b17c65a6c1f0929712ee2764154897d0dae2154ab1907729be18443078fd720d65fcab4dd16703423b0c64f896d07c2349494b9445235225f449d86d72d362f3c5878fe9257e4b045ed8bef258a4b2c3da91df1236358c4bb91332c4a4a6c8d28d031b7a30347f88e5510b24cac3f08af92b1a45742f385dd26522f5c9fa8beb2e5238b4969956b1ef2387c95696232a8630046b996ef194e36546609362aad725b4808956b2052578caee4e55981a25b41f08d25252e51148d48b0f1fd24afc960897d12761b5c3da91df1236358c4bb91a51a0636f480490770c22183c57c906b1b2a45744bc8d75265241cc659956eaf873ce44be893b0dae1ed48ef891b2f863b1c899969b2c4a4a6c72a8977054627644b680552536220c44291672ace40b4a8397e32ac23924bf74e5592f225dc4ec82a912da015472a96232afa479480891d125ea47241a1905d20c956664b5860126ce4be2af1cf972bc54d8e84b92dd25ce4bac979946b26c55f0e79c897d12761b5c3da91df123625dcb12929b13b247fa763c97d0dae463ab95d74123b1395672a8f972fc65d342419622a60b3dd4b47561592ee481425495cdab9a5852adbd3a5078e0f02b64c9771d5e24b433c95cead1b09c481d53bda77a4e642f391a2a3df3b0cba64edb8c1e3b6ab16c1972c5953ae436860b23714dde30586c50eb64dda816c1a320594d2625492049e730b9c79c50859ce639f4a984f399e724214300874707fe27649f28fa1143a4962842cf3907fe42144b6896b05464d2476181a122cd4d26842896d269253ac79c82a312d65b74b8c83ff13b24f9415485410a8a141c02a91ef2d1a53ac79c82a3210a25b44b596dd2e320ffc4ec93e505524d242a0854500aa133c4a196c91c260214b7692910bce56dc1828309260a4014b95919302b63b1c4a18f3905521ec4842896d263a5304be18839206156de1a195332b6d5a36823968d010a392c8ec90bb1f2e0494808815b29de25ac18283092e5648d47e391e50d8a439ab46c2a312da25acb6e83ff1eca5b24b469598a4473e547da572b860a5caab64c2a312da25acb6e971905520ffc02a8f6503425964b64815524463a3c28383ff12da0154b4696c91f923e540b382cd2fc640449808f97236a179c7e1945f2271488e0b3834320224bd2a75cf39054642144b6896b07fe53ac76181a122cd53ae79c83ff29d6459a955c45108a63a42a75d349210a25b44b58f3907fe141c2a285490a820a8cb6e971913b24f94a7592ab23de411c94b82ad19de0aa46df81a11eca3dbc0428e4b2446546c182830928f648d43089592aa3725b402a896b1b2a065c5c092970a923494283833f20ba546c4b6805512d636540cb8b8107ba152469285410a8a0ffcb6f8443289609c4bbf56df92d625b4bf6901122de40a412c81c32dbd546e4bc893f289656c485186fd0e0e40448f2815b2a35488e8428f39269215142a0896b12da0f741ff91ef29d6141c15196dd2e32411c0d08f651c9645248d28d03055a33bc6068b0f1fd24afc96092c315f251148ae932917ba4b2c2a492ab193e3fc48d4819717025a2c5ec8bf1232a5ca471692d3212e4b740428d95252e1ec46928dbf1f1e3e4491191a51a0632cc65f8cd52d6a342c68e8fd51f265ba464f91a51a0641cc84594b91a32341c67b9733194e5bbcb7c8271270e05dc11d56e992f235ccbca92eb1ac65ba2a8dc7412a35512e49f91a51a0646a464f8c0d161e3fa495f92c115f225b44b5944522ba4ca45ee968b17b22fc48ca97291c5a32cc65f8cd52d6a) (ReplayFast.packedGroup 6 0x32ccbfa8c9f2b2e0c8c189832123e653fc91a82bf2cad3fe64bc84072fb636fc30791a51a06434cab38c9f196636548558f731c5a4b540d097192b7e33bc7fc8ca72dde5be4bb48fc30e821b148f2533992f2101c7d397db1d5e584c4b6860f0c221804a6f8055216641747a08f67067e596c3378349068e0d141f293e92bfe4db418691feaafb1804b0e957d23a25e42b2bc0851ec95b3e4bc84072df25da47e1874123c95fd68d492d5194e5a5c7fc8cef0a165b161e8900b072d442e40e88210c1e25dc30897eb0c02537c4bc8f710cde1b4c8a093812a8a3e5433e91d10e82405cbc88f752216486c90e905d057a0afc7b497191eca0214b6284c129a54fa64a1851b102a179c74850fb880e01542a483c707c25eac75797db1f4e43ec9f4535992ee4d643d8860b10da212442b97f5253627c4203841312f25b3cb2b8f6f0bc24ce4882902d0fbe1f84b6e94c72aa255a4a1a88c10ebe3922b2bd3590f625fd4203897925363ce4305886d1092581cb2b8f90a8235044860565790ae21b43d889770eb65d5c2f2893f2cae426c81887df0fc24e2caa888c1115a47a481957f58c1648f49ac87b12fea584496b8f390c1621b44249311265652647c8914712ed5c56b7792eb194e4bccb999714a8eb1fdc3f99550a28f15042a2932b0c16451c43687b11e721d6cbab85e5127e595cbfd9399213640c482e97f70d8a1f7c3f0938b1ece596c1a2931d1e023e94089810d02025774a3a92612bda0c4404293db240a13f47e3902d21ce4f3473c84cf2a4d5fd6305923d26b2584464f92d715f23fcc95f92c125863ce430587b110da2124b038b81215e2f749658c0d1fe23e4469291a51a0646a43ad85e5291e4e646df86c5179e32cc6ca8bd725aa2fc48ca97291c5a32fc66a96b12fea4e2c7a090b32b62437c37f86f12e422f8c5fc96f12e655fd66b093591a4a46946819611193e4b5c57c8ff3257e4b049618f390c161ec443688492c0e2e048578bdd259630347f891a91f221d6c9cc8cb325aa1b145e78bd717e24654b948e2d197e3354b5892dd25ce1b4c6ca948f1b7e17946ba932b293221444bb8fa1263a5fd440f882321be5ad4b908d0b2e6634746538fd52dde3eb46be92f125e641bc95d91351b1a3afcb0e9609293a24f4600940520b651445f557f58bca1d6cbfd8817102a41747a089432cb60cfc7b395ff200a3c047d2810d2bb948f63ad923ca8a34fb45f15311a6b24b5c30587b110da21247c8897726225f6c436860b0f621d6cbab85e5127e595cbfd909b20624174bfb87df0fc61f84b2d945110da182c7b391ff1e020c4498e8fa5021a0404a3a54518daa5142988d3590f6221b430585e51aea5f6c96b8af91fe63ce44249607170242bcb08932b2932327c8a38d25234a340c8d4928b291e06846df8cb30eb62be47f992bf25824b0c5ee92cb0c1635844bb81a326ee56fc606931d179e33bc7f88bd725aa2fc48ca90971b2a47fcb9492dd1c5a4b9c65f8cd52d6a342c68e8fd51f5a35f497892e51b1a5124b0e94350116577497a9310a6b325dc2a483c726b25fd494d8407082a25e480c97ab0f62182c436944f2252531cb23544fafea101c4bc8413082a1ec49ac9019220a4e94795854910da182c1e397ab0bce1d6c49f96572ff6416cbfb8f79200a4c747d08747289d5fd69ac854912ee3ce4bfa8f6f1dc23b9c2f08fed232e21b48b28e172fb1459680c8f65210e4f348b24fed9ede15244bc8fed2fb15fd64bb97f50f625e64bfa854912ee3abc1e390ab2c965eac436860b0f6225dc3ad85e52c8e3e949fe909b26f63c043ef884eafeb182ca47886d0c1625e479c8fed0a925f6c1e395bd21565f64b2580c5010a3cacb6285e720ba1d6cbfd833f1f420c4491a50fb857a0d141a151699a3a45a282dd43520b5391e20a97d8a8ff065c9a081d29ffb50fc7b2550f97ee2fe48aa96bf04960d54a8756059d2e504ab08c7b129d548f636a93989e5b1d0433c91f4af7f25dc33a88c7228159e64b5897715ee5a2c5928b2322a219743bf9679124a562c8608b97256d3bb64bb8eed1de23bd433a88c70d025efc796923c9e231ef43dc938b1f3228a44bb896b0e8e3c442c296110fb6497a819d02f2062207c40d91711ece58248199604a643437c7db53878f6225e40428c0d2ef633bc805850b2b720f442f38397104640ba92acfc724a9591e4b6875b2c8d467e02a919eadd33e5c7da577f84de25e40918129024a441ca0f9209086a070c0ad921b28970af480856dfae3e5e5cb7e8f8d2b275afcb3951bb84e246eaa3dc2bd2bd95deea5e92c125863fa48578bdd25963fc46b091a51a0634945e78bd717e24654b948e2d25a6425c96e92e727923f5468e8d0b19665deaa8dc6bd2a613f0e38490370e0e56328e4c8792f254bd61868311232555f66c3944911123c3a724c96d286a426c3ac9170ad8b421cb628f2aa1bb207c86e5637ac6e4062a49c93f2925403e3f58812ad8f25ac3a385f52d8e25dc8078585250e192c9b58e492aa21f6c3eb90609c931f743ec9060a89b52acaae4e25a99a0af47b4507f8d063c32ab4c97726d647ecab4907eaf0f52247b350bda8ee446c1974e8582e6529c742922c9e730b9c79c503592fa1b4481a55ada1e656b47b4513b926e44eab2cc1f12cb156660459280a96f25f448d94b69e73))) (q (ReplayFast.packedGroup 6 0x208c86f91bd278e35848d492d3212e4b7497381a1193e35d44bc8ca72c4e5ad46858d1d1faa3eb46be92f12afa1b5c6df8cb32fe955f6606918d172e5ccca5d8cf72e6a341c98c8d192b4252e498f5605ac0a36fa8bfc7b12dba21241e397ab2c9645fc80c533992f24d645878fe9257e4b04961896d181a1ec4a228d0312ee3ce430086110c1e2be48ae932917ba4b2c87d8d252fd64ce46df88551062581c64f8b811fe25a2c5ec8bf1232a5ca4716957d1b2a53849c58b971e8642cc8de9235253e4b6aa70d35912da184430789772afa365499c8855193e30345878fe9257e4b04a22860115f245749948bdd1e72581c5c0968b17b22fc48ca97291c5a4b0c9658ff110625fac6df897921f634943d88d0329c24d644b686110c1e25dc6ca96d30a82151499c8855193e30345878fe9257e4b04a22860115f245749948bdd1e72581c5c0968b17b22fc48ca97291c5a4b0c9658ff1265620c4bf58dbf12f243ec69287b1234a340c7b8866f0da65b3cb7792352166417464f896d181a2c3c7f492bf258251143008af922ba4ca45ee8b812d162f645f891952e5238b496192cb1fe252646df897712f243ec69294df080e35d4b6e80551a063584a5f8dbf29be340c6b0897706920d1cba393e92dd633bc2858f5720165c6482354bf8686461ca5f83dd0952125c94e974727d247ccb75921f2bfe33bc8d7809122215386ab38f43216648d49e3d6ef2ed21b14b67523590aa327c8d29234aafb5b4c2a0854526b225b499c88551e724caca4c88350c1e184430094df12f2101c02a89772afa1a6c9c593e50ef249cc82e833f2cb60d1c1889233024e048c07e927b278e5382abed6d30a8215149ac8b0f1fd24afc96092c312da51143008af922ba4ca45ee92cb181a4ce442a8c9f1fe246a479c960717025a2c5ec8bf1232a5ca471692d32656526441a860f12ee1844bf58dbf12f243ec69284071aea01548d28d031ac255f4b69935912da4ce442a8c9f181a2c3c7f492bf258251143008af922ba4ca45ee8f392c0e2e04b458bd917e24654b948e2d25864b2c7f888310c1e25dc30897eb1b7e25e487d8d2529be101c3d896dd234a340c33786d32d9e5bbc6ca92351ee242cc82e95d909a2133c4a19413102a4fe47b2557daace1de49398cb320ba32fc81b833f19aa5be41a396b12dde4b7465392e72e665d7c6858d1d1faa3eb46be92f12e8e3634a318d9522695d1e30094491dd65d1a91ad0df24695b4e9ac896d2672215464f8c0d161e3fa495f92c1288a180457c915d26522f7479c960717025a2c5ec8bf1232a5ca471692c325963fc499594991062183c4bb86112fd625e487d8d25080e35d4b6e91a51a06358475797db2da655f46ca90ab03425c3cb7797690d8a5b3ab69c979080e5f6c4bb8eaf2c264d644b6933910aa3ce499594992c0e20c441a860f0c225fac30096dd00aa5b4c30094df12f21ec44bb866f0da6442c8a0938121663e5482e921b08ce11a49b656d3aace3dcc3bc971924e65b4c82e833f2cb60d241a3834507ca261ca67825904de4f6cbc88f68ae1f36fcb8796eb282633bca60d7192b7d4ce69ac896d0c1e184430094df12f2101cb6e805512ee5fac99c9297107254ccb2d8349068e0d2c1a282bf2e3250d42a285412db653047be8f69202242ec04c902d2c660c34a075339a6b225b430789770c225fac6df89790c0243ec6928b0f1fd24afc96092c3288a2be48ae932917ba4b2c2038c0d0f625b748d28d031e72213499c869b2b1e4e2c9f28d95172e434c5c08f731e8a1de47a084a92d4a327cb8c90b317b23fc441191bd17e2465494f97292e625bbcb2b8cef0fda5b14b5090f4a6734ce42a0854526b225b430789770c225fac6df89790c0243ec6928b0f1fd24afc96092c3288a2be48ae932917ba4b2c2038c0d0f625b748d28d0323523ce47fc8823237a39247b8866f0da65b146778d9528de2e04b458bd917e24654b9492cd2d9e5bbcb2b8f4f193e565c96988e723e6425c6598741197e2e5c66a94bb2f2e5c82724d1a526b225b43d8860f12ee1844bf58dbf267215142a08ff9104625e430090fb1a4a2c3c7f492bf25824b0ca228af922ba4ca45ee92cb29be101c60696dd1a0646a479c90d32ace327c6598d9528de3dcc7f892d517025c64b458bd917e24654b948e2d197e3354b588e4912f2101ca3796dd0a1602441e883972d8a133c0d08173271253347509633209612a49b64e4999de5c84b998ca72dde5be4bb48fc30e821b148f2540f862248ca7bec9791efa503aa1ac96d2c265b4cb6d85212ad309d47ce56579c5a48d68d492d3194e589cb5897332e415b1628580912d893fe64bb896d12f2180487d8d25161e3fa495f92c12586511457c915d26522f74965860f0c22537c2038d75181a5b7402a8d031ac242cc82e8f41206e0cfc7b394ab17c60d241a383452a1e3dc43378bef27d23014aff9729200a40449668f772f223654a37974723a22e048f2968b1f2e5be481496ef01323d3c7b28f5719de5bac64f959711ce47ca99cd35912da183c4bb86112fd636fc4bc860121f634945878fe9257e4b04961944515f245749948bdd2596537c2038c0d0f625b748d28d0323523ce475797db1f4e2e04b458bd917e24654b9492cd2672208c7fc8f710cde1b4c6ca91ff2d9e5bbc7a78d2512f2) (q (ReplayFast.packedGroup 6 0x38b496990fb1a4a1ec499c97991b7e24fcb6e91a51a0632cc65f8cd52d6256f482e82bf293656c4b8c87df0bce400aaded35912da25dc9e3917f10aa327c6068b0f1fd24afc96092c3080e3e9c5c090af17ba4b2c7f891a9288a216457c968b17b22fc48ca97291c5a4b4c6598cbf19aa5ac487d8d25235a4c74b0987b126725e646df8055234a340c19f965b07ca4954ade96890d8a5dd4bb48cef2d2d56f68d6931d12ee1ec4bcc8dbf181a469468192590e825da4b778ca72e663654ade97212ff24bd29e3d35912da25dc3d893392f3236fc49f975721d22c3c7f492bf25824b0c60694452dba469468191a91ac23ce4a6f86010c22183caa597952ace2be49bd8c9f10824e0c3bc903122ba32cc6928d951046179c9948bdd25963fc496a93c70a8a27c42a0946f17025a2c5ec8bf1232a5ca47168cbf19aa5ac496e92e72286208c49f896d0f620154b9c82bd087210fc7129187067a12a424b83dd1dda3a44afc84fd1eea3f1ca93573992da015419f8349068e0d1492a8e912ea257b48089598a28735cc97592f320de4aec89a8d8d1afa3eb47ea8d1d1a165ad4baf8cef2e661fb4b628ca703425bbcb0a86792ed14f1e4bb93392eae4d644b697950c1e32cc8d4954b193e30345878fe9257e4b0496194450c022be48ae932917ba4b2c7f892d50f6224fcab390310bce5b747b997190c224e0c4118d95108234943bc97991b7e43a48d28d031ac23ce4b278b812d162f645f891952e5238b465f8cd52d62400c2038415220a35ccb62938719de4f1a712c349068e495474884fd2a4d4f1e8d38fb6a0073654b6497d92ed256e4b778cef20054ce699c8979080e35d49ac8b0f1fd24afc96092c312da3034b6e8055234a340c8d493c7252e54ccb2d8cb306920d1c1a58345057e5afcb8c95430a9215142a08d2524aa3894894958f27ca36545c08313215e327c5ee92cb1fe24b548f793990dae1b146df8bcf17ae2fc48ca97291c5a32fc66a96b122865ccc65396ef18022facb468be2a287358496e92e71aea25e4baf97211a1633bc68e97751faa09647d691432e7138962a48d250a8a25b4b6e9719252e101c5878fe9257e4b049618c0d0f6251148d28d6112ee4c74a1a86d70daa1b4c3628a1d1b7e2f3c7d08bdb0e8e1d2439e92cb15f2520c8ae932917ae2fc48ca9729259a5dd46778d9528de2e04b4597692dde3d3cb758c9f10aa38929e3d33912f24d644b696dd00aa3ce49e385491f2258147a292a122521a749c594ab1ede3b6c9cc8f971eba45347b282bf2826560caf652a1a6724f1c2a48d9526b225b43d891b9193e2c3c7f492bf25824b0c79c88492c0e2e048578bdd259651148038af92d162f645f89195259e46a460697291c5a4b4c69296dd234a340c95090b321be425cb6786d70d8a36fcbb48cb32fc55b3e99c935912da1ec49e3854910923ce468191a52dba46e48039445161e581c5c08af92d163fa48578c9f181a4afc9608bdd17b22fc48ca97291c5a4b0c96592cf23524b4c6ca92a12166437c42b8d251aea25e402a8d6112ee49648b696cf0e7a3e5c3ae96ef294e45c475f96eb1b7e24ec27095b12826179c7618f2b1ec947be4b68f971eba47ba712d0d3108949561a2834b24a950d698e971912da49648b687470e823e5cab094a71eca3b0c0428e4b22de5dcc721554392da5b7415f840700aa5f6c98e954312da101cbed931d2dba0afcb8c834b068e0d2402a86d7143a50d47d080bd1d861d1c8168e252be2124aaa1d25922da1d1c7cb94a71eca021497a95bcafc75bbc65f8ca719aa5f8a950cc9f0a9234942a0854512f2101c60680552352358482e9037067e32cc5f196f9068a543c65f96ef19aa329cb58973325ba5d7c9738d0b1a3a3f547d692a1263a15246928c0d24b245b43a08f97179e529c7fd96732e6a33e46838d19297251546df84e309c21324a098e42ac0b4d644b687b126724f1c2a491b9193e2c3c7f492bf25824b0c79c88492c0e2e048578bdd259651148038af92d162f645f89195259e46a460697291c5a4b4c7c88d250a8215144bc84072dba01548d28d0312ee58149f28d95172e12a4aa187df0fc2437c8de90f5223e425c94f86791b7e5cc4a5d96ef1952589cbf1554392f2101c9f2869d0f6242cc82e8f41067e4e2ca5583470bc64a4c83a881525ea1fc43fa894304b25544aa1921eac0b1ec48dc8c9f1fd24afc96092c317ba4b2c5ec8bf1232a4b3c8d48c0d2e5238b496990071092215c6928979080e469468196050fc2437c88f90971b7e32cc65f8cd51f861b14bb496969f8735d460691a51a0635844bb925922da1cf43ae8fc322e22f8c6ca8ebf2add58163d88c9f12f2101c6068055234a340c8d48d61216641746ca9037067e32cc5f196f9068a543c65f96ef19aa329cb58973325ba5d7c9738d0b1a3a3f547d692a1263a46944bb925922da5e143a08f971b7e529cb908cef0a163d5c80597191c855a5e6ca96ef2007400cb9052a18dae1b146df8bcf28aa3fec95053c7a67225e42039359161e3fa495f92c1258625b460687b1288a5b748d28d0312ee3ce4bed8fa7263a2e048578bdd259645fc42a8859193e2be487d8ff12d1634945ec8bf1232a5ca47168d9521564f1c4bc840723fe3654606805520ba40dc19f8cb32df24bd4b7780852d2e5814bec53c7a166) (ReplayFast.packedGroup 6 0x44a434e938b26f63dcc3bc8fc91eca4e341638e650296546c7ed81eb24595dee7c8935912da4f1ca99897726725d5cb6e977b193e434c1898f6f220a47fabbdd339127e4d644b68055278e4a5cb2d905d2ef659848de88232a8635cc7c8883b1a4a54cc1a583452d7e32cc4bb87b12f3236fc8748b0f1fd24afc96092c3181a5b748d28d032352358479c8d952c9e2e048578bdd1c8e5b146778fb728222f62723ce131c2e391abbdd6132a864f1c9ac896d1f2220ec4bb933922fe54cc94b87b12f3236fc60696dd00aa2c3c8d485e72ac23e5c13a8d952c9e4e6492a8b812d121b14bbd8cef2eea56e498e91052fb5550e7c8897726b225b499c93c722fe54cc1a2834900aa4a5cb2d96dd2a860afc2a2943521aa327c9ac896d181a2c3c7f492bf25820154b6e93c7252e54cc1a4834512ee4ce48bf965b057e550c2a294350d8a2f3c5ed84071f2251bc5c090af17ae2fc48ca972925864b2c6ca854124aa5c6421f84391076349482e8cb30f625e646df893f234a340c8d48f392e4249541a583452d7e32cc6df8b0f1fd24afc96092c3181a25b402a91a52352179cab08f9704e209bc6ca946f27322f8ca3b8b810d8a4b2427e90af179e3fc4826904717ba2f5c96a837917de46545f58cef2e52300484b8e2d2fc55c86b308823237a3fc496a8e2d197e3354b5897210a161fa43f696c51f460684b0a572199de5c84b998ca72dde5da48608b97256d50d69cc9435225247ba7c8c97726b225b499c93c722fe54cc1a583452d7e015494b965b20ba32cc3d897991b7e24fc8748b0f1fd24afc96092c3181a51148d28d032352358479c8f911ae6389c2a48d25108a215442c9607193e2be45c0968b215e2f645ee8bf1232a4b2cb9492cf1c5a4b5465f8cd52d624b7497392eb21be327c6068f9704e24e645f196f90d8a5bbc5e78ca71ff65cccb39975f2e6a342c67c9168a1bf55842f3966121be5ad46858d1d1faa3eb46be8d8d28c6365489a4e2792ee4d644b69339278e45fc02a92972cb6417449f87b11c4e21149e485e30daa41d43f19660a7933ce49ac896d0f6225dc99c93c722fe4a5ca9980552cb641747c88e27108a581c99588591a4a524c1a683492eae5b749e4929b0826105488297932e323b0c042938b1ece4c74aee8fbd22de40147ef8f7924d23c2ca51874129a612fcab49772a7934d645878fe9257e4b0479c896d2c0e2e048578bdd288a216457c968b17b2215464f8d7312ee4ce49e3917f2a660d2c1a296bf00aa4a5cb2d905d19661ec4bcc8dbf127e43a49618c0d234a340c8d48d61279225b4bed931d2c2601542f395611f2e09bc13a939928ee4954b4486c509fa085c8eb80851d2a5f629e4d66121be36547db4e2792da5b741e397ab20060db41b784152fb13e464bb935912da4ce49e3917f00aa4a5cb2d905d196654cc3d897991b7e24fc5878fe9257e4b049618c0d288a469468191a91e72550c2a48d25108a215442c9607193e2be45c0968b215e2f645ee957117e2465496596412dde4b3c7168ca725aa589cb9996b11f22179cb3090df1b2a5c827c8c97726b24f1c94b896d267245fc02a965b2a66550c2a48d25234a340c3d8884510aa327c5878fe9257e4b0479c9607170242bc5ee944510b22be4b458bd917e24654ab896411c5a3034b778ca72c4e5ccc65991a925864b2c96792d52d6215042a292552dba0afcb8c843f0872101cbcc8dbf2ac209bca3b84fd209a411c1bc8cef1b2a5c828bfc8392f294f1e99c9359161e3fa495f92c1258625b460687b1288a01548d48f39278e45fc2a48d251f2246e44249007193e581c57c8b812d1642bc5ec8bdd17e246549659729259e38b496989772eae389c6ca87b12f3236fc49f90e9181a46946818d61196632fc66a96b125ba4b9c9e48e27181a55c4b8889770f625e646df91a51a065a5c6ca90df2e415a5e4bb97571b2a1ec4bcc8dbf127e30348d28d0321664e0c45788b528ea33bcb9096972e654f266b992eb25e641bc95d91351b1a35f47d68fd51a3a342cb5a975f21be5cccb4b9382a2ff45fc6b993c726b225b44bb87b126725e646df893f2eae43a45878fe9257e4b049618c0d288a5b748d28d032352358479c8cb32792104c20a91052e323dbca3e90d3193e3654b278b81215e2f748018d251092401c9c38af9234e1b14aaf968b27062f6499053c9a2fe4f1c9ac896d12ee1ec499c97991b7e5d5c60696dd161e46a479c8fa717024f2482e926f2166208c87d90d3193e365494581a12d8a33bcade88492ef61f7cb6453c9a6b22c3c7f492bf25824b0c7d38b81215e2f7496593c712da5f6c98e8cb322fe584c4bb87b126725e646df8c0d288a01548d28d0323523584ada965b067e34948dc900707ca327c57c92551fe25a2c96a8bd917e24654b948e2d197e3354b5892dd25ce4f24b4486c52eea33bc6ca977aa79325dc3d897991b7e30348d28d0324b21d04bb496ef194e5cccbaf8d0b1a3a3f546ca93c89c4f1ec42f186d51c4d55c65ec97692ae21b14138918d20755a5e65396ef2ed21b14aaf5003878e400aa3ecf9128fa400e80c97aaab7b0f1cb2597aaa1f725b47c8947d2f56592c855517fa6b225b44bb93c722fe215464f8c0d161e3fa495f92c12586101c7d38b81215e2f749658ff12352511442c8af92d162f645f891952e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec430791e51f2e50dc0cb805510aa390c12c8f372b19515e7c891872e3a49541a382592bfa439c4c38fbb213e10840ad93598666401472b8099209a4d64816558d9e724ce41ff81a30c0225acb7e8507208e53fcaa58978a9ff250c2a487b10a821514a09851b205a51dc795953329fe179cac64e43a31e25b4b8a977124b21ec442a860f23ca3e5ca1b819700aa3cdcb8a977124b218048c7896d1e724ce40d196fd0a0e390caa589789e6f4e3cb8b97d70f563cdab7ec4df2e323dcca09956725275d5c4bc5771ae2a120c6df85410a8a463c99c85071e7247443a3896b2ee25c74b8a8c0d231e2c3c7f48197170242bc3a38af912da25aca22968b2ed25bbc2a487b1179e4afc9608bdb17ae2fc48ca97291e9e32cc65f946b258a4b2c96692d12d6221548d28dbf2ee247440d081a31a4a15042a293391a064b74949900b19de5ad46858d1d1faa3e4cb7e954b28f55bf60d081a3201633bc2678cb312d636542a48d250a8215144b6850707fe25e4bf696fd197632a4a2b896b032e2e044b6805529be5e44af68e95057a40b480880851c965ed2a2bd1b92b064014a9952938e8e47444b693390a0e3ce4721897910aa1cf43a491d100aa5d5caa5939920121d7419c905d25255c768c3925521ce46ac0ad971ca8f706844b68055273240247cb8f8d9f1a0ce2721c1a103460154a098e431c463884a3d4f8da71e3a5476156fd92f235d4bf6907325d64bcc83792bb226a36346be93cf297234646838cf72e3e5bf47c69457284640447e3808b2b555dc66068bcf161e3fa495f92c117b6065c5c090af17ae2fc48ca97290e8e2be44b6896b288a5a2cbb496ef1e9e1cf43a491d1258a4b2c9668d950906068c2a48d250a82151402a93390a0e0ffc79c81f509be5c646818be31ee649449e69413234a3fec4bc893f2eae559c9cc8f970eba2e5c9498c9f1f22461c8d48347194e5a8c19992d32c4e59cc65997332ac25ac4b9a975f0bce4b7467c8d0b2cc2341c68e91bd1a323f5495994b91f265dc2949c979127e1ec43c091b928e621a4a99979d2112178c83a92932cc21fac454904b24aa0842b8ad33907fe12748ff538fa3b20ce47258e95205948be05f922eaae35f9c24e918706960d14ad6574b8eb65d2a82dc86d20b5568e4be893b23c14ce64bb933912fa246c3da8f52a71b3ac488d565ba7165182bccc7bb2f3156ce84b92dcadd34d9cb749398aa871b5cb075339a34a340c99c8af71fe64afc96092c312d61d1c8d48d6112ee32ccaa185490a8a27c42a08d2525ae303442c86010f6225b45878849108a56cc02a90092a6621ac434965b06920d1c6ca946f20ba5a8c5c090af17ba4b2c9c68f97143a1d5c9b39259219648147da90d90d3a3d143ce84a91f2a4ac4bf58c9f2b465a2c6df8ff129062f6496a8bf1232a5ca47168cbf19aa5ac496e92e72ae224fc221938f24d955c660689791aea55c4b8a538d95ee3fcc95f92c1258625ac30087b12b661d1ca378b81215e2f749658d9510b2303465991a51a0635844bb8fa127325c9c89493e527161b5c86a8bcf172e12a47a28dbf193e2f5c95b95a31fe22fc48ca92d52e5238b465f8cd52d624b74973938d2ed25bbc65397332ebe342c68e8fd51f5a5154a5c8d191a0e33e4b9a96731ff62f8c13886ff0df640ec936938f12f1550e99c896b0e8e25dc30095432536101c4bc893f10b25e347cb8a1d0eba1d6c9b3896d298e015480495a32cb63ed49c7905d24315e364bb954325364ce42038413082a25e43d8978d1b7e25acad988592eae43a46b98601196646946818af71fe64afc96092c30e8e46a46b0949310da5b1aa49c96d161e0154804833d2cb60d3482e94932f7e25ac4b68747237e25b47d0912924060c3418896371f355efe69290072b2221ac6ca964f193e2e048578bdd25963e84894938b298e1de4ad197bf22c24e3cb3c92692aa22f64bb4858b17e24654b20925f259e38b43fd92d5197e33bc9b1538dad164304b718f832b1548667ca926cad8f24fc4bb975712d61d1c2f296c72b6640c49c58fa0aa874ce44b586010e8e5f6caa18a1d24b1550e3a397db1f415dee6b9843f1ae93e4624b93c78692461ab09c5412c254d662679250a6734ce49ac896d0f6225dcbab93c72a6645fc7c8977b13e2550c64f90d30f3a43541898315061e43b42f192932431550eaa18d73278e4d644b68f91107634944bb933922fe015494b965b20ba1ec4bcc8dbf127e43a45878fe9257e4b049618c0d288a46946818d61271a3b6c2f195b30daa2f3cb308af920ea2f6c8ae87ef25964ca45cb8cef1fe22f5cb528bf1232a5da4b9496ef1c5a3654b75538daef615044f885452a8635cc9e3935912da3e4441d8d2512ee4ce48bf8055252e596c82e8cb32a6621a443587b12f3236fc49f90e9161e3fa4b6e91a51a0646a46b08f391b2a51bc5c090af271a179cb308823237a32cc60692bf25824b0c5ee92cb1fe24b54b6e8b97256e43045ec8bf1232a5ca47168cbf19aa5ac496e92e725d64bcc83792bb226a36346be8fad1faa347468596b52ebe33bcb9996c5194e46ecb79538d961e3fa45c090af24aa35cc1a2834b069225b44bb87b12f3236fc87492bf2582303402a91a51a0646a46b095611f2e09c4137939917c651dcb4486c52ade3e0c27e8fa319de439cadc9775263a) (ReplayFast.packedGroup 6 0x5c5497e8483249a5a0c73c903f12da390c89494ef1d564044b7e94df21de0c54802830f2bdd5bf64b694ef1d56404402a833920ba0ffc0d187b11c86141cb7e90991f2e5d14aee9064a827327c8c391a9200a0d2c65392d3024653fcaee96272d62504c92894df2e5e4b746b990ef1f2e4b9c659971d2ac25d8c2718e5717c636fcb628cef2c3144fe99c83ff1e72141cb8a92fd09064934b418e79207e25b489f903f12da0f7494b933907fe3ce4283971525fa120c926904b2d0639e46ca85410a8a2c3c7f492bf25822f3c5ed8197170242bc5eb8bf1232a51147218af92d165da4b208c0d2dde3d3c96192cb259a068c3d891a51a0644a4ade8d251ac621548dc884d1966537c3078cbf21a64b44a3596b125ba4b9c98b92971e724ce41ff81a30a0e179cad880fb0bce537c1ee92971e724ce41ff81a32252141c82e93cd2bc238ecb8c94ff1d563b0412c8f69278a261c7ba89791d92582c8234e3babc24944755902d29fe02147b48e3b246d56c6ba295b0a62f3cac9559317205a25e47cb82712dbe49449e682bb23ca565c85991d12e8a1a0c3d491f92f221c4c79997a0a62f25b481493171e7544fe8c3900506664944a7f57a1af423da2ba2c943127624fc823897928265c6298bc46b20215b7e6598ca719762f3c138826f037e2f8c9e28ba9172e3fec4bc94bb2dbe576c989975f110a4c5c6858dbf19f25d1297ed33907fe12748ff55dd92da57748e89740a9ff06840d1902d2ca35c6476196ecadfb141c4b683ff1f7640440ad92251cfa39cc90b4f3b8a0e25b41ff8f2b20523a448169251057640440ad8473244942de9ff902aab7b4ce42a490ad207e25b42a495bca07f182c3ad9398ae8325b402a97411f753d4619e95fd9d3a0ce2b8ad33907fe5c548949166a77b21549cc884523723e5c8699297277a048c86c576f92d65dbc8215715a6720ffc97c97152bfa5f2c4b5874124b2183c8f2955f2f9a50dc2a08545125a19e499c83ff1e72068c0cb84831ea22234448888b265a4dec78791f323ea1ec494e9191207e42dc79c95fd0e825c54be681a326720ffcbe5896b24b2183caaf8f5126f606848f28f970f6222342418679032e47cc94e9191207e47d479d89791e1e4cb4448896d00aa50dc49685072dfa1d74b28900b285a411c81689430a464a442f394ff252e5f5c79292fca9ff3eec09394fea16f3e448c38327068e0f4485b90170a0e5bf435b913ea5fb1c3c7a393c2aca3594497e909c9ea33d4479c9715090657f4be5896b230e0d1c7c8819703461d04be691e52abe4964a1b85410a8a24b499c83ff0a0e515cb7e93b911ca237c44a8899227e183c3ae87572eae5e548bf893f22e24e0a89fc1a103461ec44bc875d0eae45c489f896d00aa402cb6290471d963c349f4513fa16e44fc80d86e924d53c3694b96daa7731ec449686790e823c3c8f991f5253a464419383d127721de43bf95671e1a3c9cafd8f6aa77324b445493b9216e2074aa24f51832e57f43a091e5125a19e43c088e7261e22a48fa8f3b032e47d47a88f351e1e21543c0892d0f624ee480b95451e92235c80e90b2ae2b4ce41ff849d23fd57f699c83ff25f257f42a497c912d615042a297152672141c79c848321ee138c270887710fe22044bc9567282643bc816971d1ede3e2287bd5fd181a2f3c2a497c915f23fcc95f92c117b6463c587896b12da51148ae932917ae2fc48ca9729032e2e04b4597692dde3d3c79c933907fe068c3d891a51a06365424192c525964b3402a8d250a821514b8a88931122223c4468dbf21ee57f499c97c912d6463c4b687b1032e0154b8a8893111a2154ac6933907fe25ac0d0896d0346340c8d28c0d179e2be47f992bf25822f6c587944522ba4ca45eb8bf1232a5ca40cb8b812d165da4b778f4f258a4b2c96685490f6232cc65f92d128d65ac496e888f11224c9c42a8dbf1b2a015469285410a8a141c8e891bd23a23ce499c896b03461ec44478891264e015428394df0c1e1844b7e937b29a625e4bc8916f289657b28ded399109251cc804947b1f2e54cc19c95611d3a543c82e85e72fbe0afc4bc937b23a646f40fa947723555636a1b91e524b247cc7cb87ab2e2e4e3c7dd81272b1943de64f91a9194e4b4cb1396b125ba43dc8c3925517ee46a464f91a51a0625b4a228b0f181a141c5e791d10e925c7479b81f51ebe3d847b18be32b162e5c6599733262a4accbaf8cf92b42342c6839480a1ef496478791f30c1e184494e83271f9646441e8859921ee3c649858fd0a8ef088c82351bd99664694b458d0317c624fc7fd8b97102659cc8de87ef2f2e4c54677975f19f24c6498d8d0b2b42520668f9480afbf25b4b8c8ec32fbd57f699c83ff093a47fab8ad3390a0e0ffc79c97150952239c47288df1d5e48142a2854103465f244b5918724aa463c4b680551e6e50dc8f292591f2e5bf4b8e90e704b257f4210815b28ee3eec9ac909e9e6f461c28391d10e7a5c7426f96fd2e324e6492893cd28263e5c3ae833312f245c4ab0893f0bce5982b8ad45726720ffcb8a92f8af931d1cbe44e438c024d9aa2bc7bb1236447abb8d05d0671488e7cb9222afab401492a97d4ae2b5c542a08545231e25b402a93390a0e0ffc79c81a309065dc4a1b91e524b23e5c300896b2dfa515cb8a918f12da5dc492c860112d6)) (q (ReplayFast.packedGroup 6 0x25f297ec34f2a1d59a622b90052cd2441a89dc97d204a44eaaded33907fe12749f295bd12d618043a39460ab7b4ce41ff95bd25f157f64b68fbb2bfa4042aded5bd0d8a4bf44b68f392c224ce424e91872b7a5a24283903f04e255c4bf390052bca034406a8326a07f06840d1903f234a340c8058cef2c22327c6068197170252f496092c325fa2c3c7f490af17ba4b2c7f891a9179e2f5c5f891952e5238b4969909725ba3ce499c849d230e0d141a596bf2c26141c4b694452c9634943df83471f2244a4ade83ff17c61b5c3698beb1b7e3004b778ca72c4e5ad46858d1d1faa3e4cb8e946129be1804ab38af91ee65a2c8168ffb1c9659cc7f7971f19ee341c68c94b91f1a15142678e9122923654acc908b1c4a544441c90b29f1b4ce424e83ff23fd5c764b68055093a0684b4491d12e3a09d41f28f8ca5fb584479c9339225256f436296130a0e182c24e968907fe4c74b8e854523fd40feb088f39267244a4ade903f2c223ce499c95bd22521b1497e503f8d8a25b424e9187207e4744b098507068a0d2cb4483ff0dae1b4ca3091d72ace15147b9925529fe593297ec60b263a40feb098507093a5a241ff971d0a8a1b5c8eb5611ac2240fcb2587bf10aa56f439490d51089584681f964b034258444b680550f7e44a4ade933907fe3ce428392fd2bfa0ce474a8ec3205a4e3c7258f9704ea57748da8fa12a9640444bc97ed0a36133cbbf52fd90aa4a5c86a884ca07f56f436293392b7a40fc97e896d2faa0ffc283947b0f62215494b90d510995f56a7783ff0342068c89492fd12da141cb4486d70da651848eb95670a8a15047b996512fa94bf697e9610a07f4ce428395bd0e5221541ff87b128f64354422547bad12152436b91d6a5fb141cb4483ff0a92475c36e86df2ad556f699c83ff2b7a4ce41ff92fd28f6537c8c69166a8f751ec99c83ff25f156f64b58e4322cd51ee99c850728f64bf4ade903f22521d048f28f9712da01549c783e51c865c5499c83ff1e724c3c24e91ff245615042358471299d51ee97e95bd207e44a43a091e51f2e25b402a938f07ca5c5499c83ff1e7251ec97e8e432e2a4ce479c930f87fe1274926820d041645baaded2fd0e824ce41ff849d27ca50dcade8f39267212748c3834b068a0ffc9f28f9125fa1d0481f896d00aa5c5498795bd1e724ce424e9187068e0d141ff93e51f224bf43a0903f12da0154b8a91e51f2e3e641a3834b068a12744b6805507fe0f941999251205a4ef4afb961703b639cc90b4f999f76049c80895f72c2e15148ff530f892615142a091e52f963e5c9878f99216e404492883332e814c3e1a3896d00aa13e4b0b8e91299e4c3c8028e7d03b651ac913530f9ca23a048b750b792da5b7402a8f991fba4ef48c18f649ce739cc7369226a77b25b48088f69013240a27ccce7d244a39d4a35ce6d03a557ceaf9924cab7b4bf43a095bd207e25b402a955f28d6537c8c692590d363e649de546ba6720ffcb8a903f0a0e51ac85b85e7261e459aa3dc127025251ec808530fa672141c97e930f0e8240fc4b680552e2a0ffc79c819722524794ba08f97024e04a43d883392bfa41748088f7902b651ec9268f870a8a3e74254894321ba204a85bc96d00aa4ce479c956104ea57f4aee546ba07e25b499c850725fa4c3c42a87412b7a0154b8a83ff1e724a5c1ee83e50f62402442694df0c1e58b43ce90d327163dc433691e51f2e51ac2f390b71e724ce41ff850703465d143ae8757102a45c447091f50d6e437285bd3491e1e42dca1d90172e8a2052a35c50712da01541ff8f2b213e049ca3d90112e9e40b47b29515a69250eaa3dc15b249a4894239941ea5fb4bf499c83ff25f15946b288f64abbb25b4ab091b504de04a4092901102b649349129599283d57f6afe94ee9cfb39f473981d2a8270e7c1cb559988e63b4c7688471202256647b452fda672141c81f896d2e2a0ffc79c91291c864bf4a0995dd28264bf499c903f12da068c894850700aa2154a3d94ef0672537c74a8e9d271e40b4b8c8f97010a392c8f291b523a25452aeec49d2bee5a0c8c38eab200a4044aee94df2b0647faa09c1a103464bf48058cef207e2c3c7f492bf25822f3c5ed8197170242bc5eb8bf1232a25b4a228e4315f25a2cbb49641181a5bbc7a792c325964b3499c91a51a0656f469297151ac6504c81f896d07ca0f7494b81a103464bf48058cef161e3fa495f92c1179e2f6c0cb8b81215e2f5c5f89195288a390c57c968b2ed2590460696ef1e9e4b0c96592cd1e724ce41ff87b1234a340c28395bd1a4a5c546b191b919663654a6f8cbf25a251acb5896b525ba342c9738d1d1faa3eb4b7e85410906138426f96831b7e5fbca3492ab0222392c8168e952bc23b04b5196731ff62f8caf29004a55725b41f283dd22924aac97696e6adfb4ce41ff849d23fd504e64f91a9194e4b4cb1396b12d6a4b74b998d0b25ce33dc68e8d071faa34647d694b91ace504c2708d951b7e5192a09d33907fe12748ff56e79ae65b9a89fd0252bb54bf681f8b0f1fd24afc9608bcf17b6065c5c090af17ae2fc48ca896d288a390c57c968b2ed2590460696ef1e9e4b0c96592cd1e724ce41ff81a30342469468191290a0e56f469280552e2a358c97e85450a82120c6ca9683249a39e489f9413227e4ce41ff8f390a0e) (q (ReplayFast.packedGroup 6 0x2474996890ead9b065c4b852d3923a53eab4cd5632bbd53ee3e294faa3db1d6ca2f503f92e2065c81f57c79f2a1c3aa3cc60129be51e44b5531f9afa4c7aab8c25b21e656b40ab90e6a21325dc0ae9108a1df25c402a91baab0f561c92d500f93ba0ceaa7ac97529ea491ab49c9751cc653d4b495329a57e25c45cb8b9f26514cde5eb8bf127e939467288e57248d5a4e7318e5b248d51960ef8970ac4f56f4b16896ea41725bc24f815d2682065c9054ecfa96e25c294fcff3257e2e7cb918bd9253e3b3c952560792fa1eec8ee5007878a5eaa804c6cf23a55eb695197acae7725b404f973aa417482c4b7552b810a54aab5ed6bd0e2d5d8e4b68b0f288a4ad279cce0d2016022491d57c397522eac4b894172f85535e4be86d729ad51ce736976f9cea54c28e2c96f23a205748e250ed8dae5d0296bc97d126e5892896c1e7225940fe0eb804d21894aa64b69107278a0124137812f1f7556ee4b5809104b656eab55caf912d625b4587944529755b966ba96e512f14a967f992bf173e5c8c95b90c12ed22f3c95192a52d564aa28e0d689273140e649d903910263e5482e9278ab7b0b9cade574b8c165d2aa5bc2e72b7958464b6897929c63eec0929011220e4ce615e921eab7b56f44be9339124258447a95339ab7a4ce4a5b929b07f247044bc54b7a96e40fc4b58747267212749f29460a07f56f481f92d712da0154a5b897d2a0e43b4bb794731e724ce424e91872ec632cc99c95bd207e4b5c4b68055296e25f4a8390ed28e646a464f91211ac646946819445179e4b145878fe9257e4b045ed92cb0f7634946de8f39252e4024803960715f236545c0968b181a42bcbb48ff117ae5bbc96a8bf1232a329cb9497331c5a589cb58975f25ba342c9738d1d1faa3eb4a328d67297234646838cf719de1fdc7a9576386725d8c0ad9692a8e725f449b896d0f7651cc42a9563266e0ce4ab097cf227641742f3900f23a543b699c94b721da4ce4bb795bd12fa4b5ca5b95070f763ce4877976f12f24ce4ade897d25ae25b4a5b950700aa40fca3895630672558415f809f205a127487150ef893a4f9424e918712f225b402a897d0dae3d4c8779133123655c4b11822b2ec657aa876c96b0e8e12749f29460aedf56f44be92d712da52dc5e792c5161e3fa495f92c117b64b2c81f87bb1a4a36f499c8f3917c61b5c5f7976f193e46a424e90ed2f8e47b4be78d6317025a646ca9167215e056c9b38c0d27ea25ac57c8b972e523fc4a2291872d4a38b41a58345200a5da47fd92d32d7e522cb779673194e3fbcb13971f2d625d7c96f92e72e6a33e46868d1d1faa3eb4a328d67297234646818d06a1db4ce424e93e52b7a25f436b90ed19664ce44bc90731aea5dbc24e91a9193e56f44be86d717c64b5c4b694b72a0e2c3c7f492bf258240fc3dd8d251b7a3ce468191a51ea624ec7f0891b2d9a568c6b18b8128ba42bc80487f71b2a33bc606956ea1db5f244b5576fab7a25f436b92d712da52dca838055207e1eeca39956306724174bb792d712da40fca5b95bd12fa51c4ab1885521a21eec36b950726723ce47a991331236568ca2e90ed12d55dbe4bc91c1127241acbe788852ede55842f391d30fd6204aa2ec96d00aa0ce415f95fd017a3b0c9cc902d1eb9568e0ad8457244952deade9339296e4a6c1fc91c112f152de300896b0c22183ca6f92d712da56f44be87bb26723ce424e94b704e25794ad186110c1e25f4a2e860112d6537c4b682712bca015424e897d0f7625e48c8968308aa115cb3490112bfa57b47c790a3057e5fcc87155a3a30e0d2c802815b2d32568c812932d1efe25e2a5bd3392b7a40fc308897d0f76183c36b906b12f241cc24e8f39296e5a0c22a8be323524b5c5878fe9257e25b4300896b288a2be48ae93291a4a32cc308897d0f76183c36b906b1aea52dc6b18bcf1fd24afc9608bdb17ae2fc48ca860115f225ac96292cb1b7a340c8d28f532d9a2e046ca968b181a5da47fd97292dde4b347a792d5197e3354b5892dd25ce4bac979906f257644d46c68d7d1f5a3f5468e8d0b2d6a5d7c6779797012254dcac9545da04a44ec836878b28b946464be87bb12363d4a7bfd1072d054b5e81f860b2b7a25f43dd93391e724b5c7bf886d12d6212424e9191006a3b1c34e869b27ca4a6c1fc91b712f23dbc49b91e10fc24e0a763d5bd1d8d40fe81f972b24c625b402a95bd12fa541c89483e12672459c2008403237e538c86c5263a07e498c4b5874728c1498eb9595bd12fa40fc4b6950707c2015493180c126723ce4afe8e53093a4ce2729c15b2d2725f43da91c11ea64a6cb4c5263a67225b402a95bd12fa541c1f080c11f76049409392630f6a3ce44bc83f92d261b5c7a9893b1fc2246c912815b2bf958f6869963cabbb5f9cad652638936150c1309262ae5740fcade948f12f940feade9339207e4a6c1fc91c112f154ae0ae952aa07f56f44be903f238222144419566a07f182cade897d0dae25b41f0805529be4ce479c8979207e4ce4ade897d29be58447a9891b226624ec4bc896d07c2015479c972b20ba0af441e880f0bce5774ab0572bab6a25b281fc96b0e8e17e42fe903f27ca47fcb9597410a86151c729897d0f6a3d4ca5b91332d0640f40978131278940fe24e9338a5fb4bf4b5155dd84ea5772b08d5bd0f6a) (ReplayFast.packedGroup 6 0x4b544b99043193e38b465f8cd52d62495430082e71a4a3b3cbe4908d19e225c45cb91290d4a1a847cb8d952d6a53bc02a833f256e54148b39205205640545d583dd2dd2430442988611ac2125c7468f3d1a065a8cbb495e9130e24ec68596ef17c63b5476992e3194e1d747fd90891a26361497397332ce6110c68e8cf72e6a35d47ea8d0726324bac7d68d192b424c7a9c6c5451d8e25bcabf84c9209659d433c854124aa25cc74482e7285625b427184e113e23a1c9c686d712e54e3676797c929ea25c48948ed529de4e349024e81842a439c10c808f2a723a0436b89729d035f24846897122523e5c02a96e9240a3a048a690d92eb657b494b83dd04da417488d90791276556c7d98819086e4112744d42b12da55fc825893b1d1150ae763896f12e6182ca474fa9a3a2514c109557f9d8e25bc4b9969312da182ca475225a44a55b493a8ed12afd4a764b891d900aa395c86c518b92ee49349129275092a3b4cabfc3cb130d4e0e4b9860b237218fc9cc536fa52e3e3cb8b91b92b8240ac8a6936f1ed15a4e49d9692a30325ac15082a71d863da48089520aae70a9c1985693ad26394c744c4e312d613244b987c52cea3a241e884e1012255cc89b95cb223d3a263688e88aae754e44b5809105ce0f4426496750f8a138427189730a82151436b890f1236247493a90e7054249544b894ef2dba4a5c7b295e12ae656e2b49c9730dae5a4ab95d00529dd5a4e763896f1ca61f1427084c909c63b3cb4985491d8e25bc4b98747211a3e5cbe4912913e23b3c72987c509c2132427185410a8a541499596752e5646042a487c51d8e132427089f11ca659d49c1957f11e64612abfc90f122225cc4b78747211a3e5cbe491292a0a218442989711d9e1804abf875d1312237c02a902b229a436486d9005252e47dc8c5929d07023ea28c0d4f5230249d410a8e8727460b9c4b997c9285623cc87a84a927c950ae76a89730e8e42347cb97c922525414430885312e2180448789112afe1d744c48f81130e0e7475b95331c955a4eb3a808f2d26085448e893b121d556e3e2854912e63b1c4b78747211a3e5cbe491292a0a4e0c43088530c0225c4b4689732afe1d74844c97921123e5c8a69223200a5fdc936572b923a24ec487550592e2180483b8845252e43fca824e7786664842736c9730c02435c2dd95909eab09c4af2571d92ee0ab4afb4e539ca63b1c4b784c909c625ccb8e8f551cda39dc73a815b12ee1b5c8c2891d12e20154a399217205a44a47cb80892e564792acfd59f23a23cc27aacf552ab625ac048971d2856394c763896f09c213244b989f10dae0b9c1e892751d4a40448ab896b202202447cb897100aa5b748c196511d8654847b45157a732537c918911106364f948f256d9a0723aa474f833b00aa25c281cc97312d61f1426989f1202225c484cd4df12761b5c02a91b50bce395c7b48f751f7642648318f970e163ca486496612072547c3419566abb73dd48644f55aab625ac048942b09c21324a7a4fe5908a183cab3951f24e5556eaad8ec712de25cc3a385490c025c74a1587c509c213247f2955b2e3a50ac3e28ec709c213242a489f112de25cc3a386010dae51848c2939912e244a47aa8f9700aa3ed4815918b252e576c8cc96d9011e53d27f2c6d728c224ec9cc89712252392c7cb80551f6a4a5caed91992db2023ca7a55dba656491404782e72bb5462e4b9896f0c021b5c9cc875d0e8e5184894957f12762124a56918b2656218442984a9093a53d47f2898921b647dc4bb93612746162c82991fd2196234c7a08f14aab73b1c4b789730e8e1524300971d0f8a15144f886d728c224ec9cc897122523e5c8008e611ed20b9caad92971d62455c8c58e4b2b0f0e9488d4e6192e61d1c3008e611cae0e9cac38e4b92e61804a56881510323d042f190caa00301547548e9f05ce0cfabcbc9730c02435cbe486df23394e167368e75242d5b66b6c9076a3b301544b991d92ac2476ca6f896b0e8e217c7219385233204b4bcb571d9d8e25bc4b9896d0c16523a928c86d2061576e7369005067950ae763896f12e656f44b84ecf9d9e25ca729cec712de394c4b994b712e1394e1508e5311f2385c7b98e151d8e25bc270897313e2470ca1589792bb627c470a8e172386138492893cd1ca623e44798f730f8a3b1c4b784c912e63e5cb8e912927164f94be385e3101d5c76b8e89732f920f444b5571d92e65f244b5809124e9576e9cc860f2ace4e2caed57c792e24a5ca99833521b20c3472e4fd792e201547cb91d10e821c9ca698f31042e21247b490111daa468ca9985e706b239044c38fd7242e092cbe34e539d8e25bc27084c912e60a84729874724c625aa729cec705421f1427084c90a9227c4931896f05423dcc4b9896b0c02394c487908d21965c7493a932b108a43fc800571da6c21c148e95001a8564002729c6d712e5498e04883d124e95cae8e88216a7070224047953920253b1e4f8945d12e159f62538e191c3659f2ac9c3cb24895f86bf0956d1d523a7caf05797a4b63e5c86c4f7f812254b47fe57a5af4a3da27adc25b1eb55fce4b893411ed205b4a9852e98cf24ba2b34d32b248946469ae8f689cb7396cb49531fa9724c7a7fed1c31ff955be0b5947ea8bb0b9ca37517992f2598482e917924f14f4604c93d0ab47)))) (q (q (ReplayFast.packedGroup 6 0x435c8ce4f85afae3dbc3e284e109a6138c4b989f10c221804a6f896b1f624f44043893b21d6179c36b8f852a3e4a5c087880f1e8e205482e83dd1e3e27c42a489731d8e25bc3e294b709c2132426984e30a82151478e95db280255fc7d18f2f1f5e093c7b590a9248e3dd44268f6921fe5f9278fc70f1f2a3c7c89b8f66a8034094996897928024ceaaedc2590496085a7d7cfaf1f463cbcaed968eaa3f3e144b997d709c218044b5808721d6138ca6f8fb10bce547c7ca906320921c9c39689730c0225ac30594df1d8e25bc27084c909c656f402a90ed2db24e14a9756d9a0225b64838551f9f0a25ccbeb84e10c0225ac04390eb09c6537c7d885e70c163b1c4b784c913e2547c78f90b120923e5c02a8fb509061214bf795fcaa3f138c4b9860112d65f5ca6f8fb10bce24ec3088f6f0f8a134c4f88f67226e138cbeb89730c0225ac763896f2b7a20e44188f8509c2021ca6f93d10c1618447b784c909a615042a289f11ece547ca9a89771fca40944bc8ea1243a5fb481c959325513f963e284e10992134c27189730a8215142a489f12afe3f948258fa327463a1c8c55071afe2491a78fcf251e3e55fa7c2c9732fae13842a4860112d6021c87586d709c6537c7d885e712764f4430586111ede1f14763896f0992134c2a0854513e21d047c295a320e225cc30884e32fae18044b5893b09c2021c87586d70f8a3dbcad1897729be3ec42f393d10c163b1c4b784d30a8215144f8904b1ca64094a94812901f203dc07d8f7d2c2154a6308902512f21b5cad189770c0225ac30594df2a521c3c1058f951e4a498490e90d307963e3c9545071a0e2184436b95a312ee179c8129225252e203cb10905d2bce1c3a912c611204a1b5cad189770bce18044b5860b29be48944bc812901ee04947be94aea44b54a4388870f1f2e3e547dd8ea100924df2838d57f223e41c433686e5122a434c7b387110e1e1cb43ab8f95226e4a5c418901d1f0243b47f281272746489289bd031101e417493c55298c22409436b95a312ee1d0430594df2c424a5c876912925f158864bc880f1e8e41749e1962126755f5e3e28ec712de138426484e312e61524beb95392a52048c89b861129be182c3078f211cda25cc36881a10f8a138c4f892952712492c4bc8f9526ae4094bd8957f0dca1c4c3878f970bce40a2790cf7121a625cc763896f2a723c843e284e10992138c89c5137aa5225cc79091b92a0e56f494b94ed00aa558472b94f4a27339b489c9137236a42a4b8b4e6da096394c0aa932d12ed54a60d08f7112e625ac82186010e8e467442f95290b1e39b48dc950724ba1b7c87f92970c66542402a91829e434d840469042afaf3b1c4b78973296e5f5c3e28ec712de138426484e312e615244f88f212d2623fc9c1911d285e25dc9a489f10a9215142a084d30992138476387c52fae3c84b4988ff11f650bc4bb897312de44749c184e31d6a470c02a97e123b25f8402a861129be183c81292052fda404484c8e891f76418c8da4e89aada107490e51d9aa0e476486c96db1d114d264b590430c02435ca948e431cda541c87f9349253a108c87156db854a394275ac977090612148169129054a491c93a922b1d6a5b6c94d94f2adb74cac76894ef00aa3b04b6d94371fae5cbaa17c97312de44749c1888110fe21dcab389792a0e50bc7408485205a0afcb4c4e81a3865a64bf082bf1d1150be4b79507270625cc4b595291c8643fca77830b253944769b0809120853c86763896f1e42447426487c509c21524a178e81090a44a4bcb896b24c63a3cb4c4e819e424474264904b1d8e25bc33c84e32a0e5f5c3e285491d024e0c9a453f7a6c20244821542f8992412c763896f0cf2138ca8397d70f8a15248168e8127064d268e195089e43412c2649674a6fb25e47b4910726f944764b9860f0c224cb4a1557d79d8e25bc4b994b712ea50ac2a489731d8e25bc3e29297296e5f5c8dc860f0c221384440902512ee25e488e8f65009e15244b987c5252e46e43078611204a25e4beb888112ee3c9479088fb13e23b1c4b794b712ea1a6c36e860112d6537c27084c909a6138c2a281a32d1a470cbf69349285e4abcbf090111ed201048f991d10e821c9c9fb871312d60244992977524c238ac12a83cb283d44764ba82a52239507ea0f9204afaf25cc2a487c5252e46e4300896b0c1e182ca6f84e10992134c2a0854513e2559c86997d71ee63e3cb8b89751eca40b402796e911f621fc4418f4312ee25e4a82804f12ea4a5c8dc860112d60244758826f1d1a40aa758cf8f252e46e4a6f8601248a398c7588ed526de507c07e938d24095416a8290c102da4cbc75893c5243e3a7c40c83a7208a3da4a0f8031202a48aa860c97912d648749e28eb1265d5ba62a489730f8a4a5c8dc860f2fae50ac4ba501587024a3a897d12f213d54161378127225e427a9c6ce2b24613a0636b8972aa13015486c913923b14a764b9924724ea4a7499597172a12558a744cec31eca013cba6542baafe412c3e28ec712de132426984e312e615042a289f12cea19e47d4942b12da0b9c74486011d0225cc2a48e8928562c3c7f4896d09c61324763896f2afe412cb3a86791f521f145c085410a8a27c49c693610122023c36b91a9297a4b0433c8bcf17b642bc99b92c325963034b9492cd1966) (q (ReplayFast.packedGroup 6 0x3be2857d0af12e939ae43b9588ab0f0e74ac357e9afd225caa0ec93f2839576e7bc91c6a9b34dac8fe53e7a7ce536451991e6af9f5f3c4be50c792ea0ab48635293832e43fc85557b392e64e469c597e8aa4b25f4b8c93b0a42725bc253803f07a243e417392132a4a0a849c8521f92f2487c4e2921aae273b1cb7cc3ff275d5f7e7799124a3974e8c93a4fe79a2a522c7f3512592da44947b585db2395545e0cb896ea3231d1c90a91909e3f1b4448e91eaa92b25d4156933ea15f0a8493a55b585ea56d2719c04d205544b62c7912ca647048c99154e592ea143c1d194e4a25b075c896517da2fa38cc7da54179f4228648b654659f2a3ed2ae0d5c112f943c6a6f860121e1403e02a900f2bbd5c9672e972524855f1e587897b2c9e25bcbe394652516586ca0b940717522eac0f190af253625f44b987c5292942be85689772892480c1898c9f1ac225ec251830d060e4a2c958948b172e3fa495f92c12586593c4b78b81215e2f749658d952106101c6b98d031e3e09c413a8be312e630345f793f52a2e5f7c805836509ca5b746928dbf15ee5a94b7c97132b7a33c278fc9771eee3dac2038979118a101c4bc929b0f1224fc9368f9500aa3ed2a32d7c7175225ecb27896f175651940d181c1037e25cc78f929b2f6625e49498099220a25f436b92d6a52725ecb27896f17522eaca3297c7038206fc0d181a11e3e5ecc894929312f6593c4b78ba917565194be381c1037e068478f929b12e63884aed896b07a24044735909f1d86104c74c840112ee1b5c49d92c720023972949c97d1f0a25ec4be9105010625dc4b7961b280e3ddc7b5841320164a6c60689730a165944a6281f91e7225ac4a194df237e1d1c94991cd161e3fa495f92c112de2e048578bdd172e4ac457b96a517b22fc48ca897d1286142c041897712f6586ca038f771ed625e4b328dbf1ae62ea45d581e31b2a3b144bc878724da1c04ade94f5074e5982762cec52d521c0cad34ec592de25ac3a3850b01063dbc5d48bab28ca3d9c2c28ec52d3a04b494394f49d8b34944b7896b0e8e250c28580831ac2586c7bb90a5280e3dac5d48ec5161e3fa495f92c125862e048578bdd2596476c8d18eb31dba4d341288ecb25014d364c383cf269a4e8c1859667193e3c44a45838319e255fa788d4f51e2251d43fd966ea69b25bc9a68f11277547368e689790f12569c37c9661074e2074a7a557f9a065c4aa00c9730da2557cbf457b383423884204902d0132576cbd9896aabb725cc89486010e8e518278fc97b1752593cbe38bab28ca47fc188830d12de25cc8948e211e3e25bc4b987470c0244a4a304f1f92d64044046923924624744a6f9460aa3f25f43e295c19ea628cca4a57df8a16023c1cb57c797522eaca3290049c97246cb03508392f6068420a928a9f0b25ec24e83ff23fd43ae04390ea9cd725ec1508307240647fc73581c1037e40b47618099213d415e82e8338acd71274b3553a1a742415c8f84e61811e5c22ba6cd0d25c64b9c97592f320de4aec89a90779b1a35f47d68fd52c8b5d2468f5001a266142c8f550e591d243929bed1c321714a4e1ff8407252625da8ced385042239ec7389216a8571ddca9d5415af6e5054b395339a02246bc99c4ec79d8e25bc4b9942b12da182ca4757d790ee25daa15d42b12e154e615f8338a2f34694678559f92ee3da4154903ca96f4a7cb77542b9d8e25bc4b9942b296e25d2767d49d2f8550ae763896f09c213244b9942b1d9e1844300860f12d64cb41e8809112ee0ab4a5b92749d9f3b1c4b784e1099225cc76783d10122567c8bc95391d9e0f44b6e8ec712de138426489732fae3dbc7b282a1296e49d2bebd1792a725f5c76783d12856132426989f1233a4df48bc8ecf07a250ac47f8ec712de132427189730d3a557c92c91d129a6464c01d90011ed14df6812932d12f225dcb8e82ad093a4df4b2282eb00764a3aacfd4b7248945e676783d1285623fc763896f09c213242718973011a45e4acf8ec712de52dc4b9559f9cba53d41568977265a1a74aaf959ea2f33b3c04683d12dba3b1c4b78973296e3dbca1588fb09c2132426989f11cba53d415682a1074e25dc7b285e310ee45e2767cec712de541ca1588ff0f8a138426489730a9227c44b58ecf2f92390c8ce907712d61524763896f285623fc76788fb0f8a1384264974d2a72023c73094f4ae9b50ac4b5854926565d34156897710ee25e415082a7233a13242708ec712de1f1447f8ecf1f0a25cc72193992a0e23ec8098f652c66013c25483072d1a453491190831cc2023c922508392de3b3c4b990130e8e3da47ba90530bc654cc9b086190e1e53d484190c91c9541de83b90cf252e43fca77805506724f9418397c6ae9b467426484e11d8e25bca1588ff1d9e49d49b09074a6fb1274a9e832f1df221dc754937ca33b152426484e11d8e25bc3e2942b13e223fc7678f8512e65f2434e8e43265a432c4bb8f45055a127442292052656404c72e95389f0b25cc47f97c90d3a3dbc99690cb12ee3d14156884526564d32bebc7c51d8e25bc2a497d71ede3e148ce87c50a923e148dc929712e63b1c4b795bd2a0e5f5c70a8e131c1a138426484e3010e3b0c9e886d7291e0154ba6918d1d8e25bca4784e10992121489497e1263a5f7aba6d0d92e9a57048cc519d92d6) (ReplayFast.packedGroup 6 0x3bf677e8f0523f15c5e3d887c912ea142c89850478a922122898d13113e2411a8dac97b2c9e27c4a2e50cf90be433aad7ce191c4256ba89cd29b128613548e6565facbe25ea939c78b24e5576eaed8fe6af6325e415e8455243d4b469688cb3197d4d5e02a8338a68725bc12d96bf00724d0a95bcff3256d3bd63a185c9125a3bd294ac6012e4d39b64bd84a7240955764a1955caa0325c40bb95009e435d5477d54af92ee1df446291f0a13f395c84f534392de2fdca4e82032685579e5cf9722a3e347c44bb56219fd23fcc58785f715f158ee04882172eea58ea912c87725ad5f9e28a97e6a2034d848804f8f926e1ed448755cfab9e25da930c7850ee649cab08cbef18093df6b9f96faaa535014b374e538626327ab5cd61b2d71462e2e4862a9d0f0f444ba932b0f762122b27d64f12f54aa689996a724e9593e173964eab274a6c7ca843d24d95626ac4897cacfb445c253967d29a23da281cc2bf2bbd55767ca82372ab945168a2896ea0b725b43ad85e520b55fb62f2886d1e8d3f96436941caa6b412c0a791f29e531d6c2f28f28abfb25c402a897102e63ed2bf7c96f0b1e47dabfec7c72ff941464be85232125407e80f897cae9f0a7cba7519990be1f148cc50d783b21ae44b755eb92ea3cc40478e5b2501575e9848fceaa5f0d14a9750c792ea024428590aea16332cca1192d4a0c325f436e92d6a3e347c450891fca67b211c5168844a48f217c923540da20a442694d897d25ae1f148845465a8ca5032a43c96f2716239c33c9486adef4ac4a0396f72f854bde0f08986ac0f16ec92f5173893a124a719c97103ae38caa6ac6d72ab944ee8129588a28b163c8f95207a40e25ea9c9c2e712e23e9cbed896ea35f46bc22e8463299d4f5e96393d72155390e7218972acff129c173967ea38b19e49f054018fa21f4c4b9938b2801483e96b8978a2134d944bc506385ce42b2b8dd6e12e3541c683889750f76418c4bb849d12e207c40f9901303ea25cc3059689221225c44b990712b7a25d2884c96f2942065c4b588592212448c7b68037241e47149c99145227658bc4b8513ba27625e2884c97712de07c40f990132d120a8c88497cf2c5e25e2838d0710f7625cc30594d510da516aa6ad07120c625dc156849d12e207c40f9901303ea25ccb4494d52ce245cc94d91b72c0e4bdc99e87f70ff641844b7517392e645ccade896ea0e3418c4b9860b20e24a6c8b9948f12dd41c6831897712e207d4b4490710802530c10290b1218e3a54aeb894325ae57aa838c9730c165a24838906312ee0ab424e81f103e6404c0fa91231eda4bdc4b590d720a224ec8f350b192e60f444b58e4322cd41c683189770a2a07d4b44896f26aa4b5c4bc528392de129c0ea9282aa5f0a9c1965041893a4102b6ccb971f3e4ca45ee969517b2523cb8d50ed942a47da7e2c7bb1f89418e0fa89730f8a570299dd29b091944de4b881a3009e5a32bf2c9730c164e62923d0d3108d42a67108e2305ce401415e95e0a77735cc2218d74afa725ec24e97d2ab9b4394ae657cfa266145428389750f765f3ab86c6732e193aee4bd91c32155452e0fa90e6a4a3179449f92509c9f1b147274e3f9c7e3aac8a58ebaa3ab25b42f2886d0eb6182c8ea56b9a80e5ae4be14ebb9d823aeab37d1c71eea3f9aa3ac96f032e5502abfd57f12f9438625490e0aaff4cb448e91ea9e231c7c826523b8106026491d5667a26614147a9515985fe45629a6c41520313b76253803f23354b96ade8fa712dd516e1e1945aa0ef33dc68692e325ce4bac83b92e4ad535a24b5452e9a5d225daac4c9372b12286c8f351a3ae3e33dcba65287a9725ddebbb8d1aad53139c8f34ec58a920bd4bd4578192fa5e048985665819e034c93a5195a0263e12aa3d54725014f864b7938b23e5527e4bd82f9293d5e3e4bd964f2beb56f44b750b5ac9642d2bd4c365200d4f9e29193e6a837496492d89711f2e01547da9129033225ba7f0c5071fc225f2a38c3ff080e25dc4bc9471283625caa38c2f528e21e74bd483ff12ee246c20389792bea25cabd4c2f50f3e51c620a8413274a139476383c712e60f04a38860b07c225b2a38d4712f520f027cfcf9f17524b04a5e8b831702272c5d5529f92f225042944fcb92d601047e551918e86464285ec2e721794f9e9f3897caf5b5eb4952500385ca400aa0dc7bb28353f8e7f1929ea27f3b8c89f52158e864852a5bcfe3296d589eb13897a9d0b3a144b857d9afb225ea77acef52f1d3b9e77393e0af0b1b5cbc2568dad1a25c27aacf5512d958b6b16897a9e7307e479c51c58e8e471293ec87928553ea63a08fa89c8f391c4bd4f9185ce3e428ddd1bb12e148f691e8972af935f244b94fa59f4a25b2be5d7cb12e5593eb27897a9f4f0b9c7d3563587aa58d283dd07b12f95e463009790a41b48344ba509392fa424c93e51eb92fa47ac51791dca82f505c4b951cd921a25f2875c36b21d5415e87f9056a7a302f49e8545da8ba25eab2cc4032cb15dc694b9770a8c351844b9535185ee4d42be6d7cd12e550fe17c943e9fcf3f9c6895589ab1225f2861cee51dd225f449b90c29c9b387470c97c2a6bf388c70f97c2a9fb09c4a7e935e9c6b0d0471a83389c8b39147269708a2e725dc0ae84ad22e54b1e4bd90ab139247fa74cd689226623e48eb4ef9893a))) (q (ReplayFast.packedGroup 6 0x5b864b996e112f61b44a9d83ff080e25dc9698978aa775b84368910912f55006a00971aadc325ec4b89273193e5b844bb89732a7625b4a46896f0e8219e4473962121fe1eac3d3879d23e6471497491290c1e4cec02a95631ca60cf2b10d48d2a762e5c7cf927312e6588499497132dc225dc64f93830c02217c86790d1290d4e0e57c96a52a464b346069728a91b51744b8553ba4e625ccb10860b2db147164b7874123895b665cb8f9f26525c4c60696d92a75588664f8fe92c42523458756e1a4e6327c4b986d12e365b849948fe92c422c3c586940127055b864b9971b181a25ec5cb8f9f2e2658fcb9495232dc24fd44b986d1093a5f2c17393e4a7eb2be4b52860b2db15a965cb897112da2c3ca2296a4ac1f30345cb8f9f17c6583cb70963f26524fd2b8dcb971f3e3f64b898c0d2c7e5ca4b8d9522aaf31f34abc5509a5965422a9dd7292c7d5426a84963ea7eb4fd4b944ed5a90a25dab1dcb0d1fd24ca27c8cfe9257d52164ba900d2929548e5ee8bd92d2949ce6068ff124e64b0cb8992cb17b62f3ca91948512e61d6c36297e4a90b5b84a425523961e3fa4994572f961e3fa49945273972e3e7a774cbe3234e5842b1cc2a9230d5c4e9618bdd25954fd65ee8bef27e94e3680880eea9f73e7c5e792c317b64b2ab07cbe325864b2496591a7179e2f6a876d0ed12dd555e4bc83f92f615ee689985072399545eade9516a5474a8cbdc4f3990be180499e5277a4ee25ba709ce131e7141b6836860112d557de24e95f72aad41b64bd82e70dae41b44bb960f12ea53ecb5391330c1625b44bd938d12e25b74b898f711eca402cb1c5713a0da25dc36b92d312f6182c4b689712e265b7402a960f12ea0f44b098ee91d8e4e4ca7d96a722661f14300860f10ee4e3449b94df2ace49cc7b9878b2e5e4e8ca918897205a3d949248f9109ae3e74b1d91d123ca3d74911926cac7758ec8b78ed5299d5cbe43b84e92e5e548ca9d571392f63b1c83689771dd21f148409757258e25ba774c97b271a4414305896d2dba25c2840d5670f164202836c97b07fe3b1c9c6906d1dd225c4b89896f0c1e184481292732eae4e344bd8ec707fe41b477489710c1e184481292730dba5c4c4b797db227e25ec763938d20da3ba41ff8971275e25d482585052ce949ce308956724e643fcbcb95669dd3184487f91c31dd2495aaa1c7a50f5a2132836c97b07fe3b1c9c6906d1ee6550c4b8506d92f60ffc76393930c1e184481287c5274624dcab3906d29f2575444d8fdd209644faaa1c2e7205a45caaaad011225d4ebe9d795f4aa9f57d44ba4f8fa18e3d92a96c0910a1654b2897cfbb252e44ba7cec27507ca3e72a96c1f72a59575689995d51f1e25d2b9dc96d00aa5cea9c6c9711ede1844812938d12ea1ed4aa79133126e5554aa18977218225bcade897aa71b4e347b78e131c1a24dca6f900b265e43fc78190250c161f1441c896d21d61b5caa791332e5e3ec42f39595205e3d1cab387ed0d064ed4824870f2fc21cb478e92011e5e4c147d1532f9ede184481287c52a9e44cc99795671dd21fe47068e1320164e8c04383d124e94c169828f6aa65f4cbc94b8f6f0c2240943e2860b12da43acaa791330dae25ec7068e1320164e3470a893729be1a0c9da8f2b2e32179c824870f12e23e5c39680551f7648049f9904b1f465a3cba98f5b2fe225bcade9440a65f3dbc30890250f8a182c4b690eb2a9e44cc36b897b010e3834709900b271a385449b94df265e41743c595670d064ed479597190bce40bc824870f12e21fb439695b5240221347d79668a65f1f147068e13201624dca6f880f0bce3caa9dac6d712f64b4c4bb83ff12f641fc4b793b5032e25c2860ce151c1a5c64a95538d9d8e25eab49cf5b04b6055c7b490112d2556a698d95a89d4f3a9c926536f9f2e4e62773d5bd12e94fae4b881e712e209c49f556ada7461e04b56524b8296059c20a924a9dd33ba482f8ee69d1b010401f91f2a0a341444be4eb18bca21b440751b3893e065c8d9577799e24c6cbbb4f1792d6163c78b53738d8a1d6c9b95505a25240ea7a1d129240550ce6c28d8711b650ccb5c896f2dd3500c4b8541f8f9e25f2715c50b262744c4763840709ed5adeb5b8cb326254c9604894d2af570f1cbd5526387ca3e72bcbcf732fb15cbeb97897b12e65e5c4bd84e309ce4a4c4b8579792de56f44b8572f92e25cbc4b58975012207e427184e909ce133487f96392fb1447688e89749d0359ccb7dce4d2c365beaa4ac97507a25252857c975223a5c62b1cd639215d5cbe27184e72d1207dc0fc897112f6390c75d4fd792e20154a8054f392f6463485550e392f20afc81b529dab7a25c2744c5e5102143b687691f8a2a70d9c1b7915312e9426617685490925476699d8e4aa08725ac2e190429d6b015481556bb882a5aea8adc9730c02456a889c25b2225554e4b586012aa53b5e87591049d7356f4841900b12e93b864b78ee51dc2239c2c493e0a07b25dc156849d07f257cc81e90052ced48fe93a923f1d723b5a9a4c97d0f6a4b62b06c97b05ce5832828c40720a150be65991a925a9452e0ab914aa23b0f448635693807203babdec93b2f794e6e94d939aa3070f8481c56018246580274ed5b505ea0f8402a8e9d0679466e01f84a7078e0bb48cd5509a66e5ca292ed0e51f7d) (q (ReplayFast.packedGroup 6 0x4a2c9eb8e6712e63ea4ab39460a307568c43b897d0bc64dec7b68f572e315496a92887910f621dc4be897b12e6559c2a285412306568c2f3929b28be45ec4b9929b2bea25c28bdc97506d645ec79596890d8a56e44b58e130a1638ac923843f12de391417392552bc13cae9cc897128ba25ba869d0d31e7145ee1b589732ace179c37b897122f6432c4b580bd1e5545eea2e896ea8bf517c8bd954f1f2e54949bd8f6d10f221ec43b897d12f625ccab391832b464a6c2ee96cd1e0a45b4a0b8fa112e25a248e8945d1eae42a4285896f1eca40b48ad94531f525c4c925920512d6412ca98901109520f4477e86c11c5e48e2b66d17b2a9e3e5ca92937b10f221ecb66887712fa25ec4b995672306568c94d85dd267a563cb4486c52a723d644bd850b26563e5c4b9952d012225bc9c5915b1f424c747d49193209639947338041240a3f7c25491f91e1638ba7acc96b248e25bc0cd8e6caa7325f47b68f571ec9563e9cc958f12dd517e4ba8973253625c4afac97b28ba57d2923d24712e538bea69897312e254c471795bd21ae3dac7bd8f692b063cc4922517b85ce25eaaa7d52526f63db443b897d12f625cc8c1929b12e20154a538f6512f651747ab954eaa4b178cad1518392da1794ad156cd92f60bd4ad185e312f621dc4be854925364b1c4bd887712fa152494d897126f65b344b68f6d230625ec4b889732b7a25ba8c1c97523065492b66c5e52b45453ea5a8747229d568e4bd95a312de5b340cb8970ad9b568c4b7929b1cda0b9c4bd55a3ab4625ec43b897d116e22cc4b996cd22f625d4a2f96890e161d6c4b8896d00aa54e47b68f572e31517eb66887910f625ccab3945f2b4625ec45a88b7116621dc7ac929d10ee517c4be850b2d9a22dcad188b312e650c443c887b2ace25ec7cb875b12da25c402a94a72a723db434e900b2262518498e915b088210fca29821729a625ac90b95e104a65f84a7b4f5992e650c4b308f5912fa142c38594ab1eda1a74759919f12e13ace75982bd087e5314b8b85410a8a3e8498e880f0e921cf4a298217252e407412582552d1e0cf47c08355130d3ace4be8339252e203cb8b85210a3625f4285897306720cfc94b8eb3101e1f24bc085411f424c74a2982170496261c1a883592d1d45eeade8970a33f467cbfd56cd85ce25eaa2fc8b72b4622cca2f897323da1b144b8896d00aa5b34aaf953992f622d4459887b26f63bec7b7880f252e54e419c902d088645eab66c2e712f5568e4b9897b10ee25f4ad1875b12da25c47eb913721de545c9ca8974ab47568c43b897b10f221ecab388b511665b349cc86c529561a7498e915b12d641ac4be963b2eea1f244078221044a3ac494b956112da01544b8506b92ea56f44b856cd92f625bcb66896f253625ec1738e6ca72b402cb1d55a390ee07d44be55a5a836569492d4f2d9e5a25ba895d1c322563d92b70d1cf1dfe505ab1dc52303ea38aa923d38b22b54eb67d694b928a95e8e5f19704a19b25cc30590cca99759b4af994caa5a32facbe2557f8da23b1cabf4fe99fd25acc5cb977caa132e04bbe56e9a54e5c1cb748b80a58b4b14a8451d9a3b225f2a32c87b28c94ce699c8978a2bb3e448ae56b599ae5ad2bafccd72ebd5ac666b96b09e9f3d3c968565d9e9e3302ac8ce2d25a1548e7168cc0ac83300cb2056ef98065bbab52cbef180d3e7e7cf8bdaac7f3e7c5ee52c39f3e4b0a960d2c117b55b669608bdc9fef4b04961568bad163fda7fdd68b1ff54a9eb458bd89fe73fcc95352bf9fe64afa7f4cfe9254d5f1ebe3896ca07b0b9c81e5261a4c23d9aae6d5cd12ed5eb60d291e4a27744ec4be4e89a52e3a22b8bd71712f945ce1739172a16b279485a4e4f9c9e25ca8cad19512f54df69be897a9fc73f8cbd6513da27a25ca925c1a1249546ce8d9897a9d6b3ad44b857ab85ca5eaab5dc19b2d755c4e0b989709cd739ac4be55af9c3e56ba94ad29512e54896912897c9c97392c4be4f1f9e3e25f2954c91b25513a1e1e38e86a0c7418c4bd5323a64625aaaa6c9292a993f167e2897ca26344c44be57fd90da5ff2b54d29b2d5158beb17897aa3931ecc8e45329863a49d2a00d40115f24ca4b8989712db246d44be571392de1b143ad860b27314ca66068ff3257e4b0499497132c7e5ca4b529522ae373beca75527d8f3a1f0c93e54018c0230343a19273193e5004ba18b0f1fd24afc960971317ba58fc36294612e4e5ca4774971b0e0e1a6c4b695910f8e4edaac8c743181a49cc64f96d912fa5004ba18b0f1fd24afc96086c512e25c6c4bd96dd21963dcca30869d17ba5c4cb1f97291dd25644b2e85491df65e8c4bb9525275956469398c9f2b2228b49235401a8023f643a193291fd22c34b1d96e10d9a568c366872b0c7a4e5477d55a39f421a7477d56e18e86496489e869b1df558ee9948fe9161a1d0cb1d86cf0d9a21b4b1e563ba4b658ec31c93b6ac771d0c92c925b2c761a6c31f963ca8032c3c7f49328adb325ccb6c8af90c025c6c9398c9f0b1e1d04368908d2abe583ca0096e112f625c4ba187070e1225b49db95a32dba25dcb2e906aadb330345cb8f9f1fe64ca4b89963f2e52548cb52860b2db144f62fe913ca0d71d0436882ed20d625e49b2928d23ca5324384920525b2568c0d08ed4a51b4e2c9f2928d26695006b70883f2801) (ReplayFast.packedGroup 6 0x527c4ba9177034256fab42d6852e3d5c2eb85897aa30b1b1448e9184ae17101c7d3509995f23fcc4b59445254e3034bc1500785ea401ab25c3fb2c96127484c552b92de2e04a03952a9d173a2c7b355a3973e568a9cec93f273942966b98979238e4294b85542b8f3a1f0ca1553b7a1d63ff2b03c6d112f94a3695394592e0d3c5eb6e8ed6a5a71b44969525fa5864a529d3d36b274d55beab78f68a5871b14961501f92fa101c2a4901eadf30bd42a496f89e730bd4963542d8bba50c276accf12ef15d7eb8f975ea5871d6c961897d236a3b5289ecec327793b564bd92c312fa3b547cb8ed912de44f4300942d12f625bcade89751daa163c4b692c312fa1d0c3008f3905ea0d94bd4885f24be3c5c9b085bb25193ce64b78ed52aee46643a1860124b150b64bc8407285a0bd4a79542d92f225bc961897d1daa50b479c91aca85b25ec4b795bd12ea3e5c76c8979294e4b0c4be8407293e402c76a8743231625dc848942d2e313ce687f8f38a85b0bcca16513d8e86152479c97cb227a180442f879d0d363bec9c5960723724edc94b97aea3331a6c86951cba3e244cc8e55579a9be4962961c97b1daa3e5c3a18ed90eb625b4961872d1dfe553cabc91992ac65694ab2969929c64f5c763957f12ee42b434d938b21a6417c7b991bf12f142b64b7920f2c594f5e9eb843b215a25e2961c601258546feafe91bea15b25ecaa790ad25a625da961c74324b15e6e1e182e52f353c7e4ba83d1010e453a77cd7a72f0147aea039150a04b329c8125109ae0e5bdc95356e397522eac0f496e29dab25ec76a910923d64a6c4f88ef91e3d47ae76a897b23d6442476a8d9512f6327c6818b97258653647c88b9f2b4658fc9658f970e863b642a48ec70a8215146928c0d1b7e180472197cb1fe23bfc65991b5235240ac17395f522ce25bc5c092d524464f944ba8cf11ac219e4bbe909721ca125c7a58fcf261a23bc97b92dd25ce1d6c3ae957712da432c7b992672076529c85494b51dd2402cb9496d72caa2bdcbbc8d0b1a3a3f547d69455297234646838cf728165e0cb8391f9254d52d66b08cb3193e2e5c961963f25963fc48d492d5212e4b74973977d1b2a25ec81d94a721523ba4b9496552ef2342c68e8fd51f5a5154a5c8d191a0e33dca0597832e0e5f0c95892a715ee5b5cb2851eb92fa24748f5888110fe52d48c682e71cda481449d896f21ca477c33c87cd2f0d3be649d897ca4cf25e449f937b0f16499c93688c111d94bde6898d152bb60e941ce92f6acd725d415692432cd63be472e9574a21325ec7219108ad9b5c1c7fa51099daa44244be891d2d9a24ec8135109ac9e44244bd82ed12de3d64ade897525160f0c1b284132f361d6c4b6578792de4e2cbc351099daa44244be891d2d9a24ecb185109ac9e44248bb89791daa25ec7cb8ed90f861f1c4b7938b0cf2531ca3294891df54426b27897b251644246b0929b1daa45dc4bc92d31b7e3bd46788f0921d235cc30094d9172e1d0c4b78b810cf25df4a638f4b2f8e210c7808fcf26121e8cbac878b1e7e5e2c8fe893f1e295f1e4bd82e7235232cc6928d95193e340c5cb94d91f222e7cad1963f25863e5c76c92970c7654cc86c97c729165b2cb838c0d1f6d3d2e7858f0723ed3bd64bd95bd2c9e25ba784c60112ea172442c892d0f623c2477a8f4a9dab25ec721897b12ee44248b354d9961e18f45865025acba5ad2b03c58f2c0e5eca82fc97d20be55e4812548792f63964a37507799e241da946c96f0b1e25ec4ba87432cea4a344bb88e71dc2521c8fb937b0eee3c2ca6c52d983ce4842946cf850606453a8c5d18b12dd5f068d497c0a2ef25ec2039176a31719e48a24f099e123c1c8c5536592f60ffcb164fd3845244c28d8d1b11b2a3f4aaebd5d70b2d490e4ba82ad0a0a490a8a7c975055a141493a4ee58446087c8ed56b392ee441cb594ee39dc63b948a7506b834625c2bcfd79f1acd5e068d497789f0342fcb2155a9ab5252e2759c5210a36261aa7bc1a312e1483e94d83f9241d458e0489162a2130ffc884529d9c42387c70c91d10e821d1cad6896aa3f34ac4be14fdf83ae01349084e659dd22f3c99b4f5992f60bd47235523994e548a8c5c74323154de67b38efb0f164de2a6ec19729b954e61ff9172ab1f43ac7b256af893e5abaad4d5a92eed38be4bc922113de486a77ec1732016547ab89c54910853d0e4bd93e513e23d0aa0bc96d10da182c3ad95c69e0b56f49a8896ead9b4a6c945569b9cfe5a6aaa7c1a512e139166069728a6bb25bc0cb84a726b954aebbe97049cc3090473057b9af7254aab5ad6b5196632eaa9fc96d07c254fa850c96d013e015480880bd214148a624e966b2a924cac9145639868a58e2715c711244650c2b3ad04b0cf225dc2829674a28b25bc47391449e5700ec7b45501a2525402b59c97707f25a0a932d26512f13fce7f996b3172e4adab72cd611a164b8c97389771aea341cb22974d1faa36146c394052dca45ae8b5979eab8b570cae29220a2f73fd4b2196ef28bf42fcbd1579fa97259bc68c55a3ae4651647f4505fa0be5622849d70528b23feaa92c409057e49e28c1d18305ce25ea8c1d18312ea54944bd929b258e25bc4b995bd12e1460e8c188772a4a25f4285929b21261104ad185e326f63db4adf897b2f3e25bc43d887905ce))))) (q (q (q (ReplayFast.packedGroup 6 0x25bcb01896ca0af4b4c4be91b512de415c7c79757127e1b1402a94452b7a25d46788b81297a35cc8d482e725a636fc4be90e9193e49cc6928d9520c627c4b01955f1e4248148b38c0d2e5e2c3c77d90e51ac25b64b0d80552dba0b9c13890eb2c5643bc7b2956120163dcc15093cd252e47ec7b3561bae1a3ba4b949591212e586c362860f20ea178c3748e2aac374dec7b3878b2c36180457c928d2f06329c812974d2e6633dab0dcc0d170252f4b6c8ee92e522f8c4b787410d8a2e5c33c8d7321d2506c92d8f951f2e49b49b5961b21da5c1c57c97832f6e329c81291a2a0c736544b79757127e469c02a96dd2b7a25d41e88b81297a19e43a082e725a636fc4be928b2cbe418c75c929b1e2e44146b08be32e1a3dbc04391cb118a4dacaa2961b0d3a4e2c5cb8efb24a22e7c58797232efa5b64b83961125a230346788c9f24e6564484b90e91a4a5e0c65390252e6641da8fdc5e3101d472e8e591fa9f1f2e04a5e93772e5e5b644b78b97161e5df43a086c52f5a3e5cbab893f20ae5b74ade897525a625f40d0900b181a44a402a944507a233c46b991a905ce36fc8748c9f24e634946ca8f8f090650dca30915b2abe5344ab38af91df63dcc3c5928d225e40b4b4a812321d63c7cb9497c317c65e0c6b095912f6e329c812909723453e3e6068b81297a4ddcb9796d925a625f44b787410cf256f482b81a11f1e3ba4b9496dd12ea44a46788dbf1a4a38b46788c9f24e630345c094bd2e5e5b640d08f8f1dd25ca4ac890972dba25d480591951ac236545cb8b0f2efa0f446b991a905ce43a4692841308fe4414a688cb32caa5de483b940b2f065c64b8393d12f8538b6a6083d10542340c71651a39fde468a7c7d6dd12ea43ac7c74e2d9b2a327c9399591212e0b9ca4c896f23523e147578d611e1e576c96e8cb31c5a4f5282bc96f2c0625b2bbbd77723525b42a0ec975010e56e41b584c724e93e3e4ba83d120163e3a921c96d0c163e92a65d4cb24854b465f191a725a1554e4b588592aa543b62c58eb50d8243b2737c69d1cdd3c865878b972ef93c1e92f8f06a6e7446c7a151eda05a45da9b8caf92ec5580e362875b2fc958d62529634a80f501cb0d9602aeab2c9432d8b22a1032fe43908bf6a847386470d94229e0f3c1ca8f51b392f60fe48d94f079e0e07d48405629adba402a783cf070eb625ec840968912d63b6430593772c5225e4bc789750bca21b4baa893f26e247b47ca8fb526e6166ca0b8f210216044c07f941d24a2417482b8f6726ae50e47b794db05f24d8437086e3281a52a48708f4aa6e758a44bc8f0712f64ddcb27906326e558a6783897b26ee4204b1490b8ac07580cbe14f0792f625ac840896d2dba5e3c857c97503ee402c85751959e3e4652aa6c85d2a9940262eb85b720114206840978f92f60b9cbc75081a10225ec7838f0b2c9e0b9c4b787410cf23d2ca51954f2cbd4206840964f2e163bdc4bd897512d64b4c76b897b26ee5c2c969964f12de25ec17397d326e6182c76c955d1d723db4362875b2eae5fb2aaed55d12e93b5e4b68b0f2dba3b5cb27897b210225acb6e8dbf19e2500465991a925aa425c8418b812e1643a44ba8e45080e56fa722ccf12352327c659896b15f24afc7f996d9288a4a9cb4a8e452caa5de44ba8fcd1a4a25ec17397d31ac236546b990772132502a77bc97b272625ec173896f0e8247fc77b94c8aabb1b14aae907ca6e725ec4b786790e824dcc362875b127e1794bab937726d65cf49b8928b298e4a6c7a691f10dce1dcca6d96d527c13bde77b95d71f955fb677d85e5127e4944bf68e8b27865af27e6c3652f555c2e4bc897b22ee553c0cb896f0e825c2c840897b12f245dc0cb937712de1d04aa7840712f63f347df85a129923eac77b8fcaae173c2c78394a2a10342044bd5687ac565582840d0812b7a593c4b75081ac9e25bc3a088e70cf23d2c77090812d0e25d4b85897912d63b6486b93772d0e5c2c4bc92d32c9e25bc3a086791dc242044ba8ed925164a6ca1596532aba41f43e494eaa1af25b4875827121de470c86b929b07fe104c882942b295e3b0c81696531eaa4abc86290d900824a5c8e293ff0f8e183c7b585d72849435e87792d321ae068cadf50d7a1de43ac75d53ff92de1d049ff90d72f161a6c8fb8efb2a855576aae82311f6942066598af9257e3fdc8d38be325921b14b438d2519e225d4b8589791db24b4c49f964f12de2e043a088e70cf25d5c7f98f4b1dc25b6477d8fcf1dd2420498688ef21220dac1b48d03205a475c4b68b0f21323914bd39781259a50bc685909725c65c349ce90a524ca3daa852c97925a636fc9ce91c71a3a3f547c990a5093a4822932d29b07fe52bab86c6c50bba1c6c715539d92f24dac49f86c5273a3e2c340970d0d6e1d742f188ed24c942966b08d952149475e362875b2fda5cf2848c93f2122142c8eb929b285652bc9bc8e8b1ed641d47898f8a9d173bec74554258b6e474ab43c9752e1625e4969968712d60d94803896d10da4ddc30582f5284a25b42f2875b2dc15096b2f8365200e505c4b693770c1624fc2f2875b0d8a0bd4855929b295e4f0c38b94250d023bec82d570b92f65c2c20392e4ae175c2c76c897b12de19e43a08ee1230a25bc362971f10fe220499695671ede4634a8394a726f946168c2971f880e) (q (ReplayFast.packedGroup 6 0x35fa964cd0d1a3d4b8668592e09fef3fdc96452cb9fee4b2a979cdbd25e54af66de92bca57736f495d55eb9b7e4bca72fcdbf2579474e6df92baa3434a5c7cb91a0a6c34d848e955a5ab4a25caa60d4c112f949c69388e5f2bd544267f491089e733ce44bd56afad5e25da907c3ff241d458e8b18974ae2f1f14b8b50b5a16a25ea737c5fd1cdd58d62a096349dc73b8c4b55525aa4a25e2925c1f724955a2e953968aad7707dcb5d52a79fe64a9a783d407296d5c8e94b8fbaaf6f2f8c6068b972f6d415e82b897aa2bb4574b9152dfa12e4b7abd4c7c527cd415e82b97a90a92547abd4d7a912da3c1c92157a9af52415c9a48f0525ca1054801534992fa24ec9a457a9a0ae25d4bd4896d1e0e490abd4c2f52f52547aab9c3452ae5594e30594df2bc94e46aaf9390a0af415c8da951ea3331b14abb91992f91462e305875b2731498e290827524c5415e82b951e9dc33d547b45057a0ae25bc3a086791dc2462c93e965312f6460cbab80552e363becab391b9231a4a5c83a82712d0d41d682b896f0e8219e4770918b2eae25ec8c1927d1ece559cb29918d0bc641d402a893f0dd238aa8c5c96f12f656f44ba90570e8219e4770918b268a25b4b8d869b2905462e4bd8979080e2e5c4b795bd19e2365482b87410cf23b845c094bd1a4a2f8c3629183288a462c0d2869b2e362c3c7f496d91dd247cc7638dbf181a583cb94954d252a496c57c94df254e5e0c7a7909719663be4871897b034a25e44b78f8f12f625e4ade897507a20b9c8548f4320220c8c91950e39756438ca338cf71a064be4b7254838d9a5f32aa6cb81297a415c4b787410cf23b848c5869b2e362c3c7f496d91dd225ec8f98c0d2e52583c7638dbf1df606948c180550d8a2f8c4bc84071aea2e5cade8cf11b2a239caa68d251f2e1cb43ab875d244640ac8dc929710d2520cab08cb3285e179c84b95d321b6562cbf78af92132438c77c946719ee5d3497c8d60aba724ccae951f3a31625ec4bc84072725462e4b7897b2306015436289792b7a25d482b88e70cf21d048c5927723e65d2cabc8041245e3efc2a285411c9e51847cb8e93294e48c27dfc96f0e821b148f2897b12de460c3a0905711ce19e48f98041245e01544bc95bd12ea3e5ca53900b12de25ecade90571f7e25e2917c05503460be4917523192f2101c1e882e71eae3d94043953724624ef4094812726720d14153927b06613efe4bd840712ea3efc1e8831d22c54d164bc913721de43ac9a250e392da51145878c0d2f6d415e82b897aa68b25e49a290e31ec9490e43692429f1f05b40ef9530a0af547c8da905712f2101c7c796dd288a327c9398d2512de2e04a5e90631e3e56f467891771d8e580c7908dbf181a5cbc58796d91dd25ca4ac890971b2a459c7468f5d1a064a5457c92a72f06329c81296e52e6633da746ccf1193e49cc60694bd2e5e5b6477497292b22425c7638dbf12f225d47ab91a91a4a3d94761900b196642a4b2a8d032ef25b9467b940b2f065c64b83923b2f85439687292049e3f418c3628be3170252f44b7874120ae25e42038f8f2dba51146ba8c9f24e6349489481a126ee5eb46068b0f1f2e2e5c7f496d91dd25ca4ac882e72b7a25d467883d11eae402c84b902d1d863c7c0438d611d1a439492e94d11d8e36548c68e431b7e54dc57c93bd254e387c9af97832c3a5edc65390252e9a3fbcb428cf69d1b25bcade897507a2015417386790e823a34796952f1d264ef4808834b25b141fe37986f5101d418e4b7905712f2101c7c795bd21c625d4875902d1fad3e3ea8f91b512de460eb01896ca0af4b4c4be91b520ae460c4b78f8f20c641fc49f86c5234e2f8c969897d2b7a25d46788b81297a0154b6e9445080e0b9c6df8c9f24e634946ca95550d3a44a48d693e51df65c348b385450a82580c24b8d611e423034587972f2db25844b949591212e472ca6f86010e5a559c57c878b251a5e0c81295fd04de4b8c3c590e5127e19e48c182e727460c1cae691f12a6653bcaf09133119222c41ee90b3087e1c4c88d83a51e214b8e6818d0b25c64b9c85495bd12ea0f4417394992ace1e2c60685451df62e5c49f8f572dba51148c194e90c022be43078d6119e2327c69288391966502c9308cf72d725914bdb8fd52eee4eb2a74d0b329d225d427d90312166179c1d2941d249255b47b2808d09be3bf49c4976f1ed153a6a74911aabfb3d5c1e880551f6a57f48a6912f1dfa3d940919011299e021c8c084fb2825472e4b792d312fa101c17393e521ca125c8d68545225256f44ba8f5707a219e43a080552dba460ca0d925b02da05cc77e8f971d863d947b780872716472c3c5936b225e43b40918127230248faaaad18312de41fc49f86c52b7a25d41e886790e82015417392d312fa55548c1896f20c641fc49f86c525a625f4ade89751eae0f443a080552dba101c17381a126ee40b4bd6900b1d86021c78f8f970eae5514872925d11ca237ca6885450a824634aaf95672a6e3bec3c593bd225e05b40948127235e485c0ee8e7b299e3acc7c184fb2ea2411480e949aaa8b24fc4b786790e823c3c8e588c5116255149e1942caaab58ccb018e4f286e4394a30955f1f2e3a34ab3914d1df654bc3c59554a9d30e74a745063a5a625f44b795bd12ea3d5c875902d1fad3e3e969897d236a) (ReplayFast.packedGroup 6 0x4d24b20897712f60fe48b35349a252456aabcd23d248d4a06047825107464a02a9ec977093a5aca7f5cbcf17023fcc5eb896f2d163facb1c4f7d8e8e3df44bd5639ac8652745e7917b2c86449e9f89406accf1b5c8c755db869600f47ef4f7d85ce12747a194609ddf2f3c7775641ac820b9c4bd564192e259044be896b12ee25ec8da849d07fe25bc9f2915a9ddf3fd4a2f52d7afee203ab20c9730dae59044bc897112ee25ac96b929b12f6390c8b35641ac823b1c4bd564192ee3e164bd82e71f094d564bb851526a950565e78af7256e5c14a0a896aa8bf5f14a2f9640a82b50547778f7ca9af21dca6b5755ae7e5d54aed579f9b1a43a4bcf53779f5a4bbc8748d74a6cb45447fd4e69a0e639a27becbcf2ce63df49515035869659daa56c96d161e5114b4555c790da571a801d0031fe55bd664f90252de949463e19250a3f35c148fc9092ab0f344cac38d14ae47037cb9194aca6034c042964f059fce079497b579f9aea25e46c68d8f1b0a361ca028d7908d25e7a82bd05712ee3c144bd82e7206a415c4bb897b1e0a56f44b782e726c940d681a929b2c4d581e3838709101d47967cb91e4adeb502cb7a553f92da0304a9f4f05a0ae25dc782897b241e0ffcb034f059e0a25bc82b897712f6065c97c4f05a0ae25dc78286d126ee483c4bd5377a6ee3c14368874120ae25dcbe692f8a6ef3c1436887c50e8225d482b897726ee599c893897b12ee483c4bb82e7093a58e44b68975055a0f44af9953d27ca404404695792691599e4bd905712ee3c14368920f0e82599c7cb97ad25f1599e4b6905712ee25e44ba82ad1e0a1b444bd920f093a1f14b33922b08aa57cc80883d10e820b9c81e93e5011a55e49248e5720514dde782937720ae25dc368897b241e557c89d918d25f144ee3e2860f22754dde4bd905712ee3c14368920f26ee25d497c905712ee1d044b686d1241e01544bc950129fa55e4af297b102ee51fcaaf941b0c1e441c81690a12e76386c82c510792f205dc7b982bf1ece487c336910727d649dab9dc6d10e8225b402a89792a0255e482b8977241e5ec4a7e973b2142027c1f283dd2af6115c814851f243e049c19b9648a6ef3c1482b897712f61b44907937722e64be4782893b0da21f144bd8ec723be58944b681232abe1d04aa7918d2f5a44f4abc860f1f2e3dcc8148f670bce3c943759430a2e73c1482b897712f61b44907917326ee3c144bd905712ee1b449078741227a0bcc24e91fea6ef3c143e2897520ae25dcb338979207a25ea89ed7ad1f2e44f289dd06d22753c1682b897712f63c144be83ff26ee459a782c97d20ae25dc4bd83ff12ea141478283d12e3a0b9cb35836b06d240b497c4f05a0ae25dc4be897b1e0a0ffc8b34f05a0ae25dc4ba897d12f625b478290eb04e20ffc803850503460684aa7902d20165c0c8e18f73054a120cba795f32fd225ecaa78741032e415c4ba897712fa25b478290eb205a0a941ff850503460684b818483249a412c93b95f32016470cba79011268e09c402a81e71fa65a2489893eb0466428cab096651ced3f4eaa7896d2af2428c9f582331fa55fa67b4808d2ca6542cbf4879f26793c164bd8f052db625f482b897707fe459ab6dd2970d8a25b44bd897d20ae25d43a081a30342553cb6d900b2af25d0409294ca9e0b3c1449f86c512da25d43a09419011a048c9e68f972d2247949cc92952abe1a6c77d95670f1645bc81890b30bce0e9c1049280a79b1d044be897b0d8a5064b6d896d02463ddc7108e1f1c320154782905712ee0ffc8038975279a0da489753cda8321d044be897b0d8a5b6c4b681231eee388470f8e1900aa3c1482b897707fe401c4ba8505225e3dcc17982a5279a55b472883a72052537c9c887c7216544be4b68eb50d8a557c3a0912f0f8e1f0c77d938b1ee255e49de8f6523865452897c93f0d8a25b43a091b90c1e537c9de9029225e179c3c4878b1f163dac9c595670d823dc43368ffd24ed5b6e4b6812320ae25dc4ba850503460684aa797ad201655e47cb90292db644f60d08e211c3e38644b6913d20595066a0c897b12fa25d41b58369205a415c4bb83ff22cd5066362897b12fa415c4bb83ff0e8250647cb97ad22cd50664bd897d20ae25dc1ff941922ce25b40928e4d1c3633c45878f91288a401c4bd919915f23fa4b6c8ee9172e5d8cb7492d12c1e45747a790971e0a24fc3628d250e82415c6b18977032e553c5c094372f6e36548148ca91a06179cb2e96b525c23e2c973966f27a63f54a338cf71a0e490aa0cc97d12f6415ca655243a12a359c9219419226a474c853906ea99725dc1ff89750a0a0f4424e82ad2995400ea2c95e69cab474c83756f599ee5bd297bd2f71eea3952782c97b12fa415c4bb83ff12ea3c141b58369205a4be28aecc0d2f053c164be905712ee25d4782808d22b95bd69708d0725ce4b24b7a505992ee441c7b4914d270a120c82c4f05a0ae25dc4ba897d12f625e4282903ca2bb25d41e8914ea6934d249244fe99fd251648ae53499cae4d2481456f5a5d63f54b7a5007a0ae25dc4be900712f615249bb93caa00f25d44be836512da25ec2a49006a6933e5c8f24fff9ffe490a853d0a725de3eb48398d72a5db359c92157cda2525f3272acd131a2a3f9c1d2839d1ca94f3e9e792ec9f5b3eb497652439f5a))) (q (ReplayFast.packedGroup 6 0x47c4aef8f3f252e5c4aa79c96f12f653cc4ba95bd12e153cea7993d912de25ecb3a896b0c0225c47c2949f12ee25ec4b8896f12d618043a186c51c86531c4b5897112f6390cabb95c7127e4f64203929b00aa25bcb93924728363e5c911878b2056569cac993bf26d153ce4b589710c023e92a4fd3d912de25ecb3a82e71c8e527c805897b272625bc4b5874327b20b9cae38f8523fe53cc4bb8eaf0d9e3a64a448f0f26f64e9a7d2c96d10da3e928bbc97b22ee3d5c9a59050ab0b0d94bcd53d992e6571c4be86d127b256144bb57df92d63bc4bef53d992fa1b44ae389372c4a25c44bd95c712d64a6c442888327b2459a9cbc96f04b600fc9cb52b992e6415c4b856b1ad625d2495c575fae025d7a9bbccb31df15d7e8d4975ea80b4f4c7ea967b25c2474c8378e5f25d64b9c8d497baac7f58fc95397291a065954bbc93d31faa59eca029377281257aca1994b69cd325cc82b8970aecf5d9c7ea8f93280a39a49645433a8664fea95cd2e71faa4bacb3d95eb27f74b848e9906eaf571524bd55405a7a63f54a028d0723525bfa72ac93f20d15016a02967b1b0a4ddc72a5179ae025cb68d496fe9d533aa4b9690c8a0d325b4305905aa78f12ac9e353e3a7c641a2903c97b05da481a8aad15512f55ade0438fb101f203babb5c12500760d2cbb556d1a3f25b447ea96b72cf6341c970917927f64ae46c491b120dd4106820897a9d134324744558592fa2474ac253cf83ba3da2914c97b05ce25ac7bb85c3200a48a27d2c96b24be3e929dfc96f0b164efa8aac3ff240d446697091191cd24feaa0ad41522aa59ca964cd0725923f547c99095279e5cdc72a578992f625bc0cb8fa72f124a0ab7dd6432df65e8ab77d67b25c139a67348d62ac7f400cb1f5355a88a4d52bd1d6cd1f033e04bd196eeabbf25c402a95df08863ed28fcd3d32e9246948fc57df9dd65f7a8afc7c322bd5bde57b8b97200625ac95a96f72d9954ae5cb8af717024adca958970ae0f4afc7f496d92e0e51649535405acf64bbcaf5906f23a64b8488c8d87280a45ac9fd4e55a5c2397c72a534b83464d2a8fcccf12dfd571eae391f912f63b1c9aa896d12f245dcb33d54f2ccd571e4bc91f92b8e3d5c4b8897b080e419ca4f90832981571e4bd906712f247e44b8897525ca25cab58cd032d61419e9aa896d12d647e44bd974312e617d43ad854905ce25e4203897120ce47e41738979080e51ba833c96f1efa456cabc95bd2a9e1a74872886d2766419cae387c31f9e411c42185a110c23cfc7a28f41260e3ac4859893322ea4e82783d2bf1fd25b6496592a7259e5ca4ac895b3212e344c68a948b204a209c7834fe39fc64a8c65495d0accf599c4b95003a57e400c4b84f9192e23e44ad151199b1e446295ecd8d2579397e6c68e5ea5c3363488c565d99525972af5cd952bd54bce6ca92f2a573365495c57bbaf764b82b58d6b125c1425e84b92e0a5bb5eec96e52a7a54e5a52b83d7072d295adeb5b8cf8a4b3474492c4f7d9efa25cab91c0d72e4555e62fb9578ab8f571c4b6518ba31625ca849d09312e14ad67f48b97256a5ba44b88ff528b25a2a9aad1f926aa4a1c4bc896b12e61b5c4bd840727265f244b78fa712e14d5694391f91d8e25ea943c97112f625e48fc8407250e4a2c9aa908303463d5ca605287a50e2bdc95f8971172e400cb6c92cb12f225ec8fc8d951aea25ac2a49743252a25cc6068d25161e3e5c50e86011c865f2ca94869b21a6327c7f88cb323523df47eb95bd236a015468192d512ee35847328cf117024534b94909722125e0cb7a5529a3f225c48da896ea50f25c44bc897b23f24d54203928715ee4afc4b88b9720065b645e7933717ae47e49aa897b1b2a35d44bc896b0a9215142a08973181a349430092c52e5254a48ad91290d361a74659942f1efa3f5c17395bd236a340c77d8d6117c658cc6788b8117d6125c84b92b72c723be4a0392e72f3e561c97b8e80af3f3494b2093d31faa59ecbcf92ef1a0e44d467b8d8d2816519ca1994eb26914a1e945908303463d5ca60552992e247e48da896eadeb327ca0596f52a524a1a972c40725c950565f18b8115ee5054b718ffaa2132bdc884896aa6ab25cc4ba935512de25c4ade897aa6ab47e48da8970a3f35904a8f89729ef70134af64fe99fd225c2a95d52b1ef647e2884d2b7221156164be88772b0944d6af591351ca94a1e812940719ee4a1a98dc97d2636479aa6bd4d712f94d265879414a09b0e8c82651cd92fa24dc43b891b0f6a473298dca3323bd500ea01896ea2f342548bc931aa6cb0154715531389f6146c98950d3aaee434a943d3d31a0e3f547c9979fa12a5cdc97795eb20de474c89a8d8d2f3e39a67348d60a6374c6c9435749ae924b22a03cd0325c147ae1138be29d0309bc75a53b392da21b49d95127a93a449a7fdcbcf17022f8c7fd896f1d0252ea8bdcaf71fd64ac45e78af717023fcc5eb896f22f647ac7799406aa572e0457b896b2a564d928f5cbcf15ee2e047f98bd712de25ac7f591eb22f53bbe95f8bcf25822e047f9933717ae25bc77797c5280e4ac4b455641ac8225dc9a4897d07f625c49aa95f512e54d264b896412692544c8d98976aa2725dc4b8934912e659049aa896b0c02544c87f962ea69325bc4b9897126aa56f44bd5355ac8225d49aa896f12d6) (q (ReplayFast.packedGroup 6 0x96c24f815d29ba483c3058ea72d1e439c108808b2382482a8cdd3510dae24ec8cd896d282e21b43ad93e2a337129c75283c7007e466c12d8197018258049a081bd02ae43e29a8d35112ee5774b44920f03e207cc998962ca6a357740fa897d0f8a5a247529225263625e44a1817726a2549489155dd9d4a415c12d93512bba25e4a58901f0f8a54fc70c8e1f1c42022ca3695ad2266406475290571c32388412d8e1f2b5a44cc4bc94b126a2407c0bb82f507720edc1da939b28425b04bd45019a03225e4944817729623a949a882f504b6065c7b28e592a4a0afc28f96c1243e0d0499d939b035612941df83b31c7d54fe752953f2bba25e4a589351203e4a14752953f2bba25e4a589351203e1f140bb82f5032e466c9f79557220249e494d8e591c6a41548258ea52bba25e4a589351203e4fbc8cd9101057a1f1417a825b2c3e40dc3e2929b223d40de81b91e1243e4e6c75583b7068141564bc83b7076a0ebcb2f95cb20aa5b04ae24e3592f20af471183411c6a3a8c97d91392266246c8a9956ca50b40fc82b8ea521e63da4942911302ae39a44bb5019818a508480c8f529c7f38fc07757a9aa4a3d9293cc979057a05dc17a9279243e5ea475586dd0dbe0d04ab583b5075e570a734d1011cd154fe4b6953f01823a7402a82711eaa55baaeecea526a20bd4aee96ad12ee46dcb1655dd9d4a415c12d95dd2b123a9401f83c7094e0bd412d95cf2ae625d48da91ccab9f065c9a081bd02ae40fc7b456ada26639ac8998ea50a925be428589752d5a56f4a3a82f5032e412cb2f95ce9cd739ac4be55899c32387c71095acabbb3a9482b825b12ee4fbc0ae849f29ba5772752d6412cea547c4b956758a9259d2734c03f233639a412d84a7032e06f49a0946d03ea41c6838897ca7df25dcaab93ef236e3a94b2053ef92ee25cc753851512ea0bd4b1389709d4f25dc24f815d1d4e4fba8dbd64112ee4a6c1ff91b712fa07cc49b87c52b125ee2752d35112e13fa64b68b0f288a3fa288ec97520164472ae5d5cb1d4a4aa2a52cea522c547864be893b23c13cc63e2897c9cd71f1473553e38f8a17949f14e37a48a38dc79894a4a8072f3ca014f7b9ef63da2741ce831d9a3b7c4c357d792e23ac682b8eb112f5415e82b93b29d633ac44b680550dae388c70f893b2fae3ac44b680550dae0244a2f850b1d8e3d6c9258ec700aa02f405f94df2386441490a92c712dd3d6e7ad92150c0241b44bc816d080e498cb4d91d104c2096490e84d91cea44a290ec979080e05b42859525243a39e473f846308ba46bc84290e7288e48cc7149718ad375a6c717921c9eb7492c763850b12de096c0ab8f5b032e5d4c2738ebaafaf25acae396411c865f5c9128ec7200225bcbc481d5094e07e48c894f0a0031804a83914c9ceb39d490dce7b21cd44a6a9892172252479290ac6d72a0e46748a6912924b1517e3e2893b0dae4c6c8f389772536056ca614eb19d62517cb20897b12d617d43ad86d71276390c91297d71d8e48548e081f92f11485690a90cca8bf415c36b80910eb6182ca2f893b1d625f5c90d900112de055c108824f2f79400636b918aafaf1454beb9000a43708fc1088157231625ba717c4c309b2534a758d5c720ae02444bc816d0eb61b5c49d860b28be1f14758905d1c5e115cb4d89770a164c6a717ce2f24364a6c8f3545fa3a2496aa87cc9f235249cc96a52fda5fa0d44a875403a24e500ca2f4e35868238d4aba5611a5824cdcb088ecf2bcd449e5e797c5224e517a846cf9721193fde7fb92cb234e2f3c96050c18a0e4302bcdc975078a458a7acc09104c2144c10b53cf83ca4f3a82bd05712e54ca64ba93f706424ca2b3ac97112e65e3c4b993d9236a25ec4ba967506ca0bb44b9896b12de1d1c7ac979b08265f6ca3053d98c0225aab3ad1b512da25bcae3896b24a255e29d9c973276625acb3a85c31eee4f644bd82e712ea208442c87b12aa6493c90690fd2ce244cc9d187af12ee0ffcafb53b3a7b24ecc8da8970a76759d44bd95c712d625c49d980551c5659d44b893b312f625ac3a1860127b23e944f8896f208648a4afa81770d8a506aafac97b27b23e942a4896b0c0259d44b78971196635cc4f895f519e22e5c8218c9f170234946068ec71de23bac8e38ef322a246a457b97431efa2c3c6b08d031e0e4b9cb1f4e2b927e1b1438d85dd1c8638aa9d9cef31dd63bc44b5860127664b0c8925229a7b225ec4bb849d055a1414af992289f4b4f647d291b512e144964b5896d10da44927d2d67512d618044bd95c712e23e9457b92bf17023fccb6c92cb2cea25bc8218c9f181a3fc44b58ef31de245448048b9712e25e3c67893d91f0a3584ae3897725a645dc6b9925f161e4a9cb9495911a4a3bac8e391a919665954bbc92df25ce58fa7d2c93f0d8a1c6c7d285dd1c864d9292fd74312d540264b7897112d61804b3a900927b225ec1738e4724be4ea2804c7c720114ea6b3a896b0c024f649d48833106e5f7c73797b2a75325acb3a85c30c021d0c9ec93a91dc625b4bd9d7b31ee65612b3ad67527b246d44b856b1aef25bfcb58567592f625bcb3a89752b7a25c2b3ad3d912de25ecb3a94f313e225ac300874305ce571c4b8893f2aee1b148ad8f7d2e865c9c9c58e432b4a25dc4b68f970f861e2c43c90e51d6a3e549df936b24da) (ReplayFast.packedGroup 6 0x3dea708ce111c2e447295dd2bb1cbe4af2af5d2bb2bd64bcaacfd59f2c81445688a896ea4b7496c4b957cf8a0e5f3c4be4ea9874e3aa2762cec52ce95e6ebcd9674a7674ecc8bd5253a4a64182861d2bf218557261b595c9269d500e82b9402aceb59d44bd506fa58a50ba95dd2bb20dd40c649f9030a667014c99954fb972e25c482b94fa9f3f2e5c4b89057179e3e7a95dd2bb2b92474abd5d5c912fa5eac2a482ed078e25ccb16896f1ea2101c2098415220a56dc9d2929107be25c4ade89750a1641eca7382391cae3b2c9804f5192fa58b42a48f5127613ca6794897cafaf5f5c4be4ec7927625f2bb3d5c92ecd5016ae49404ad635724b5855ebab9257aab33d66712f9397eae48e5ea0a357248285131ab9244c2880d10112f93fde3e2897ca5534aa44be56a9ad5225f2b53d6a712f956feae495beaac7558c4be54c5ab92531293fd5c924fd4afe441897ca4a722144be5301a53e4c049294f5192e625bcade8970ac5b58b44b955c9ab9225ea9c6cec32719567e09181252b3d5726ae48f5112e63ca636b893b0f8a3ca27a8c9731ea259d43e2897120ae2f3c57b92bf258257245f18ff71a4a571cb20887721d246a4173896b1a06015449d8ec70dae180472197852eda54e467891331ac24b944b78b812a0e3fcc5cb8fb51cca4f0495b8cb31f2a500ca6a92cd285e2c3ca9597991df2425c9738c0d1efe101c26a84e5240635cc7ce84a326524baca0a8c9f2e025b42bcccb0f17022bdc95b8c0d22f54b968da89709ea325c476389731ea225d497289711d8e25cc7a889752f320b9c4bb83ff275d4b9697289789ea325c476390831ea15296a5292449ea33d444b78971032e3b1c7d88e1508263aea7d8cfb11ea225bca1f900b12e2415c0cb8ec712e63ac42858ffd2ca243044bb82e727365e14bf08e331ed13ec67a8896f287e25c482b825b0a163ec408296ed2e325ada7d8cf5112de25c40cb8ec71f6238542098ebaaddb25c40cb8ec71c2a104c75d4fb1a87e3b0c7fe97191f613d46173897112e61b5c762918b2b7a1f14758805512763d4494b80912dba0f44857911d2016458c7618f652dda0a9c8878f6f1c2646042f38111248e5c8c7a0880e9ea325c44b986d7231656f40488eb100aa3d4480896dd07a242bc88e900b22c63b0c7b296ed1f76444484691809e5325b43058f28ab935724bd2896f12e65834ade8970ac1b5724b0689792f4a25bc4b9967520da25d4762948f12d957264b98ec72b9225d4bc78970ab933b1c4b895c912e658344bc906d207e5e3c28587c5126e0b9c4b597d70dae4d9cb2790ab12de13949cc94f50e0e023c9b09005248e54cc81855c99d8e25ccb06897920da40fc4b8978f0a161f1449b82e712d6572436b93672b1e25b4138805525ae3ad4b4e884328b625ccb2790ab240625bc27296072e4a5782ac7d48f2c9e25bab4ed2972a665a748ed51a1aa665a748d052d780aa179c04e90052a664b5aae4d7d712e540fe4b9903f2c1a25e483695c9291e25ba877c97121de5b74ac7503fa07e25d44b8896d21de43ac1e896dd218d572617392b903ea40fc4ba850b2a5a25ccb3e95c908264edca76896cab934ae40fa903f12ea142cb3e95c912e2065c4b98ec7092606bca7695aea07f25c44b98ec705ce56f44b7903f2a2e51c49635517a57225ccade896f04b6545cb06897920da0b9c0fa8ec72a82129c7d38157099656b474b8edd230e440c74355af92de25b4a1f92b904b607d44b9960d12f241b4763850b2b5e5dd4a96911721d64edc8059213220a470cba7956309ee452c808804b1dc959f61e8967ca18f431c7b2567d84b659f2becce9f24913a5e0fa834b068a452ab92c3072e495836b0689752c763a5c2038ec706d60b9cbec4f7fa726456ab06d60d12de25ccade8970ac1b3b1cb0652b9a5724ecab03c6d72c0e4e62af0d0ff20ba5782b5bc3d1007e5adc7bf505b92ea0f44173897707fe1274156966d206a5a7c92450c79d2e431a9d8c97d12ea42bc9d84f2992da3ca482d4eff92e63bfcbd2896f0c161b5c4b6897d1d8a25d4ade89709dff3bfca1e893b12f950f6a1e83ff239225daa1ed1c90a923bfc4bb893f287a25e4b258970a87b141ca1e51c98a920bb44b991c912f23bfc307861123ce4c6c4b88973128642d4bf59086a393210477f89730c1625b48f3931b0a92250c83691c9210e559c4b8836d06de3dc4bee531b880e24fc4bc51e792e6182c4b68ec512e9477e285836528793bfebd2896f1dfe25d48c5896d1d8a3bfc4ba883f23be479c98d9133253625dc24e82ad249a481c1dd9494a40f481ca7b8e6729093bfe4b897a512de56f44b957d9afb225c2bd2c9732c5b58b44b8514ba1e6096c8a595acacfb3984b3e511584b6065c88a97a4a4b7518492d8eff295558b6b1691b512f958b636b962d1d4a4d444b6915923361f1482b951f220215249a68f38ac5b25dc90782f52c594d36060929b09ce132ca38934d220a447c4ba923b078a572cb495351a3364d4436b893b0f8a3a9482b825b10da53543058f952f7a25dca8f91010a925aec8c790cd1e463ee49498975078a0d9493a94dd09ce104ca6993a51c6e186c829963ca9bb5ef44bb951f0a923ce2949d47125253ee628584cb12ea4a4e9498fb8af7b4d4436b875b2f7a24ec7528fe129ba5be4a8f54dda0ae)))) (q (q (ReplayFast.packedGroup 6 0x25d41e880911efa4c748ad9193264a54329eece192b8e517495c897507a20244a4e8f7d12e625b48ea875b23824f74b3a92b928ba25e44b9897b080e52744b69081179e3e7c5cb8b0d1f224cdcbe2886d23aa38646ba8cf12c4e3584835954f0d3a1a6c945971b1df65abc6069713193e590c8378f412a4632cc85990131e365d829eed31d264a3da49ee951928c138664bc95c728ba59d44ba83d1012225cc4bd8d75293a42042858cf12c4e3584a7d8f9f20d6349470c8e1f2916340c6598e5b2cea25cc8d48cb328ba4ae468192b12916571c4ba89711aea42046788f9f172e41ac5e78d252156537c300860b21e23d5457c937112da2c3c5c08c0d17c6400c9538ffb280656ecb21906f2e0245e4baf92dd2ecd42ae4bd95c728ba4ae4708897112ea0dac81682e712f2101cac190aa9cb7396ca7a963b22c65394a52839b1cae2f8c60696a52c865f1477c97a7259a50bca24897312f60b9cae3945d257238444ba83d1012225c44bc84070a16537c30597bb26664444709896d00823d0ca2e8035215d3d0e18d9651205a439c7a19534a89351244bd82e712f2571ca2e92b91c2225c44ba96dd00aa42bcb2894a72eea09d4137937326395126a0b9449280954d68729534aca351744ba900b2ca152764b891b512dd42067be945d12ea142c4b9897b12e22fdc840949d2d7e41fc8d291152cea25cc4bd92b91efa5afc4b8908120fe5174bfe94fb1f3e42fc5f196a5259a467c8d2803b2c2630346818d75293a5f0c83593f12ec24ab4b378cf12c4e35845cb8bcf1a4a32cc85882e7200a0134aed95b32bc648445c092e703ca4bacaf592e12cf63f549e98ef91f025df4586966d07ca5a8a88ac96f222a065cb1a803909324d0c7ef8e3306aa4bf47418edf04ea5c5c2038e5512f1467e8cf85e30f8e3df49bf893f2e563d1a8cfc9731efa5afc83f91a526fe4ab4a4e908112f625c48cf87c322be43fcb09803b200a01349088e552bc607941f283dd2d45467e83589732eae559c9c589731efa5afc83f945d12ea469404883d12a325182adcc1f928ba25d42f385e52b7225b283fd72b12e625ac4bd89711efa5afc9ae874720d6571cbab937f0f1224fc3008bf928c21a7477d907f101e1bbc9cc515fa2be41aab95d2ad293a25ec4b8929710da25b4173972aaffb3e7c85f8be32d4a3034b944f7d981a25cc4b88f7d0c161d6c2f297fd233e5f62bf2c9730eb659d430597e521aa211abfecf7d12e25ff48da896eaffb25cc4b587472b8e24fc2f2875b0c163884711897b12e24014173919f2fee4944bfe938b1f413df67118e1d1fce41ac710961d28ba33c4b3a897b2c4e35847cf8b9725722f3c692896d161e3e4499b92c52e523df48868b812efa4ecc7a78cb321525e9c77c8d731a065012886d1b512e14f46a2e897b12e25b749e84f7d92da25c402a97d9a8ba25d40488e211c46142c4bd83d1054e0b9cbec95eca1df51744ba897b1c2243baa2ec97312e225ecade91b512dd589e4b9962712d61804a2e8f7d12dd589eb13897525720244886897b07fe141c24e82ad215e0b9c1e8914f206a4e5c805510d92f625c40d183ff22cd48b673d8e71245951764bd897107fe5172b13c97112f60ffc173962712e549feac191309cc33984ab7511987fe4462b9bd5912a464b72977cd0325dd3e4e6838fd51f264254b9b53d1a57225d470883d127a14dc69b8896aa72f49240aa90e72d3e10d2860ccb32f813fcebd38ef92809446620396eea5df46a48fc5737ae6e4bbc88c95eaaf83327cbe055bb95f25e9cadd8ff2a22b25bc9a09114a0d74ae44bb964120d625bc860897b07fe4e5a835c97b12e641ac4ba95bd12e141ae4b9897b20d656f44b8506b92ee5904a4a906b09be49fa835c36b06d225dc4bd83ff24fe07dcb8c906b221949fe4bb96412572024493f91ab12f6141c82d523d92e659d430594eb247a4c743e1938aa02759d4692940923525ac2b36c35500960f7419e527fac8249fc708897312f6096c4b795bd12e149fe4bb964112f60ffc283849d134e0964130927f12ea52541e894c3055a59b41b5815524923d948098ed120d600d41988eb71d82261c2a29154a4ff590412d897312f625bcade89709dbf151476f927eaceb59d44bd4ff39fe6415c4b84ff3979e3fcab3ac54912e659d44b891df12ea0f141b2850b01225e6c92293a305ea391c762896d0eb642e44b881a32f5542e685c93cb2156597c90189792536104c9d297a51dfe505c4369443248217944b797fb2f163a2418397f6af57477c4ba83652f5659d28efc97112e65e94ade896ea483152449f924123bd5eae85797aaa64b142c9925771a05e5dc4b3056fba00a54ca76ac211139e086a96ecd0325b95a0604882ad206a5a028d2c125027a4752bddd4df0c0248ca839c97729425902b77cd7312f225dc6b090e92ddd4a667ea929920e54b7696e97bb234a3b52839cd6312ee25e46ba90732ddd425e6788d03212d3fce5c0896f1fe64adcb7d55e38696578aa52c9750a16024492294a52d854f464ba952d20164f447b254d392ea024428590af29a54a964b68b0f288a4a9281cc2f32071509e4b7825b029e509a91cd3dd0c2e48e28f6d1ed12f55abea55918aa72f25bc9cb96aea7a307e49e880bd0112142ca529692addf4bacb7795eaadf74f04b7d4f7b85ce) (q (ReplayFast.packedGroup 6 0x5dac7b9956723824e647d486d52cb5456e4bd89712572492c8e18055245a4534a39949d28ba25d4285915b20d6386487496271ac23eb4a4e8f7d28ba25d4b3a897b12e23494bed96ef2bd615040b692e12a624bb49e792f72129456e8ad896b0122439c76a968923a24792720d49d22b625aabb5d2b928ba25d428597191eca022410a54239efa5f0ca11976b2c4e3584b3a8d2528ba30347cf92b9179e2e5c4bd8971032e2e04a5e95e720de4204b218cb319e24cdcbe28ef9212e4b9c4ba81a30342402c1388113021204445f18b0f1c265df481691052e0a59ccb8092ef1faa51744ba96272ab25bbabb5d76b181a3e7c95c8bcf172e3df4be1897b12e2065c5c094bd2bce41bc84096431c8238e4659908125722f3c7cf8b971efa5f0c4bd8971032e2e04a5e95e7266e5f14bd381a10346553c70d906b1c3243a4a4e945d19e225d4b138d611ef60b9caa48e3d28ba25d44b993f7225a25aca908e111d85552664f95492026120cbbd94c4aed732cc8408d03181a590cb3a92b9179e3e7c5cb8f7d2f8625cc4bd8971032e2e04a5e95e7266e5f14bd3945d19e23be4837954f1c3601548358e1921d25274b138d611a4a485c7bd976b277625ac3a39013280a327cb3786752289508eb9f94231c364204606964312e20154b3a897b19663df4be1906b1c3243a4a2e8cf12c4e3584a7d8f9f172e4ae45e78d25218a0f948408d03181a590c4b8967519663df4be1906b1c3243a4a2e8cf112ea589c6b08f9f172e4ae45e78d2526825f4471c8b81297a579c99b906f2f8a3be484b92e72a0632cc8408d03181a590c95c8bcf1f3e2e5c7be97c312e24d045c094bd2bce4cdcbe297a728ba33c477c906f1c3641ac70c90e91e09540ea81917d17c6044c0848111161e384cbbe97052ce65c048bc92ef1a0e3f547d6967512f641ac70c90e928ba25d4b138d611a4a0b9c70791052bd6481497095871ffd4316862953120562f8c08980fd2d4a2c3cbe292cd285e5e9c7bd95db2ed64eec5c08af71fc65ac2896d06b11ce25cc4b8874722593c167be89712fa259d44bd945d12ea589c6b08d251ef60b9c9dd94051e0a561c2a09202a26f3df468191372f8653ecb3a92b9179e3e7c5cb886d161e3e4499b90812f8a4b34a17897100aa25cc659929720d63864874949d28ba33c4b138d611a4a3034b218ef9212e4b9cbf986010e8e3fcc8dd8be32b5251746788b9712e24ae45e7974922f259ccb8291b52a1156a67ea8fad2bd64b8497695a9236a25c2ad4cb812efa5c14b3991792b525cd480784432b493fceb3a949d2c4e3584692945d29f64ae45e78f9f172e21b45878f91266e4204be292cd285e32cc6788c0d2c863be484b92e72f4e3df489b97c312e225cc4bd929720d6386487489750a1635ccb778ff320263f54baa8c9f2e924fdc17391b522f253bcb7d8b8106160c3c92594bb24ea58a457b57f3a10259d495c8bcf1f3e2e5c4368b0f1f224cdcbe28cb328ba33c4b218ef91efa340c89b97c31a4a25acbf9896b288a2e5cb3a886d26e22be484092b9179e3e7c5878f91266e5f14659945d19e2590c77c8f7d1a0644dcbe1897100aa25ec94b8d25207246ec5f190932ce65c048bc92ef1faa54b45c093152b5259d48358e1921d2589c6b08d2528ba53ec95c8bcf1f3e2e5c4368b0f1f224cdc84097c5259a50bc6598cf12c863be484b92e71f5a4bb497092baafe75fcc7ea974922f25aac9e88b80afe7589c6b096751a4a5174a7d92b9179e3e7c5cb8b0f1f224cdc84097c5259a50bc6598cf12c863be484b92e72ddd54b6a2e8975257225ac0488f7d12f625c40cb952d04b65fcc76194b2a26f53ecb3a92b9179e3e7c5cb886d161e3e4499b90812f8a4b34a178cb320d63864874945d19e2589c6b08d25291644dc4b8897312f64a5c70c949d257251744ba850b080e51844b88055252e25ec81c945d1c3225d428596132dba403c1739651087e10e4a7781a1294e3a141a4834704ea261c92a904ca8c325ac3008747201e10fc221941b28c25a2493f9392a26f35cc60696431df25e9ca024ff3a9f659d495c8bcf1f3e2e5c4368b0f1f224cdc84097c5259a50bc659906b1c3243a4a2e8cf12c4e35846928c0d2c863fcaad2d67510be25cc99e90d52b4946ee4bd945d12ea46ec89b93949c3351744ba96752572571c048897312f625c44bc84071aea42047be8cf12c4e35847cf8b9720d62f3c69296131c325f0c9ee86010c1654dc8788af912da2c3c9b88f692c3a2e046069003254a4d54b6e92a32e0e500c92594d3258a42bcb2e95bf20164e5412c8f4f0a8a4c4c5f1959d1fc65ac29eece1912f2571ca2e92b912f625c4a4e89750a164f74b6e90af2a1a553c945816d28e6486ca98528bacea25ec4bc8407293a571ca2e92b91c2238649ee950d2a9e25c4945854521022f3c7cf8b971efa5f0c9e88b81297a579c99b97c5181a590c9628f4f12ea340c9aa961307a202446ba8cf120d634947b4901100760124b468be3251e3df47b48f7512e6571c4bc945d2a1a1a6c34e8efb12f6101caa78971251628544ba96dd215e4f44048850b20d60b9c802976b21ca54cc0f39713208e578430e90b323ee412c33a93892192402ca7a528f95f24a3ca908173294e54c40858f05161e56cc7f193772e5a5d9aa86d45d257225ec4b896dd215e) (ReplayFast.packedGroup 6 0x408a794d2b91e513cc695c8f30afaf4ae4beb4e6ba57239aa763d2b91d8d599e95c9666a9af4ae4a6b51d9a5724762880d2b92201489695c92249c974ae47255253a572494a7fbd2b91fed4aa695c92a8a0e34ae483856a9a5725aa2a8fd2b92a3d3f1695c8fc4ab834ae4ae050c3a572430a890d2b922415a9e95c96a6ac4b4ae4b125563a572558aa0fd2b9283d4afe95c92bea5634ae4798504fa572413a8eed2b923b9508e083810d06714ae695c8bcf28464ac44b68b0d292251744ba967512e625ec95c9423179e2e5c9588b0d1f224f045f18d0303ea46a465994fb2e12327c7cf9337259e4b544b6860b05ce3df42858cf12c4e3584692967d17025df4b668e4d26be5f0c7f38c0d2b665ca497397c127a63f54b7790512b0658eaa48c96b15ee524495a52b1a35225c4b3a897312f632ccb848c9f28463df495c945d12ea142c67896271ac22e5c5e78d2525622c3c305900325622c3c4b8805512f65c247be92b928ba25d428581f504e243bc4b595c724a259fc7305251a4a255e44b7500397c64f048018af701223844b0996dd27a2543c6069719170252f4af3961117522eac726935f1d7a5f0cb9481e31fce5944b2a97c11a06420c96e93d32b064b9c7ea913129ea5bbc1cd8eb2a56325c402a897b28463df45cb92b9179e3e449e08be304e243bc57b92b525625cfcbe1956f2a125b32b84d709161e25b4a1192b9179e3f649e08be3172e25c487791b515ee25bc5c092b72ded5c26b84896b10be21b44b897e5236a25bab84d45d12ea25ec95c9423179e3f649e08be303ea142c04897092cea25cc3e494eaae135c2489891eb247a5dd27eccb971fb2400c7c88af9161e217c43697e4ae13508c95c945d12ea142c4bd8bcf12de3f649e08be303ea44c48f59708a847508cb3a8973226e25b4305886d0bca1d6c8e78ed91c324944a0b91d520d65274bab893f1efa51744ba897b12e24ae48e087c906d6566c834902f1fca40b487f8f011de23de4340905d2fee3d9ca558fcf289a57b41a58ea927564d842d090f32c56551c98151c192e644dc4b6875b293a182c43685e5239e3864928945d12ea4704a29925aa38325cc89b896d0eb65274305886d0bca473c70c925123824752981d303204147064b9875b2cea4ae430591c11efa51744ba850b2af25abc92d896b1e02474499e93252eea4cac92292391cc63caaa11d13712da3864928949d28ba55e4708896aa26f386449f949d28ba25d4285897b226e508c047923329ea0e9c9028f7308263844175935312d6417440c87c7248d4816a11945d12ea4ae404792330a1653d41d3913720d625cca4e8e192eae4814a2e89752572142c8358973293a3864bab87c30f8e3becab3938b1eda5c6498e9270a40b40bc85985e30f163d9c9c595671eda5c6498e9270a46753ecb3a92b9179e3e7c5cb8d0328461f24a2e897506d225cc1b589712466481457b9003266e4204be292cd27b2522c89b8cf12c4e358469291b9193e5644ad992e723da5bbc7ea90c127a548164bd89712dba420cb28523392e625eca2e897506d625c41b4902d0f924ae4a11808f226e41aca4e8e192eae24fc28589f12b06537c300956712d61e2c09183d1103248cc1d3924906020c6c9025423a26e41ac4b9949d1c325d5c4bd89712846553c30086112ace25ac77d8f73206256e4816554f92f6553ca4e950d1c81508ea11897112f63df4b21924b1ed20b9caf18970ac87508c8408d03226e3034b2189712cea25cc4bd8cb320d6527470c975728ba25d42858cf12c4e3584a7d8f9f1a4a43a48e194231c3251744ba850b12f625c470a81f906d60224898935705ce25ea9abd357087e3f228e1d1c329de4d5cab28f9704e209d45f196a52f8a4b34a178ef9212e4b9c8ad93f724fa559c8dc93990f923bec86a8f6d267a3d94747950aa2b74204606964328ba33c4b3a8d25193e46a4802940923f25bfc7ea8d0722b543a6a11945d12ea25ec4f88413080e43a41b580892b920b9c7e450e992e625ec2038d730826508c8409137181a590c4b88cb320d6527470c9757127e43a4a2e8cf12c4e3584a7d8f9f2386441489595651eda41741388efb101e2f8c2f196a52f3a5f1464f92cd285e5e9c8094fc99efa51744ba850b12e24d5cab28fc904e209d4847852b253e3b2ca7a5423a102340c606964312e20154b3a897b19663df4be1945d19e225d4b138d611f3e2e5c95c8bcf1a4a0f94a118f69249651ccb3a897b12e24ae47be942321023034b21805519665f0ca2e8cf112ea589c6b08f9f172e2f3c6928197170252f4af3933720de5f1477c909725ce4e141388113021204445f18b0f1c265df481697052ce65c049778fd51eae589cb7753859efa25ec4b8945d1ed2492c0d1954f270a485cb3a897b1efa3da49c296271ac23494a2e9081181a590c67892b9179e3e7c5cb97c312e2065c5c094bd2bce4cdcbe28ef9212e4b9c4ba924b0346402caa78e7b223225cc835949d1c325d5c95c945d12ea142c9fb927d233a559c98e5119993e50249778fd522325dacaac96eea42f485c738976b1c223902a39d473229a48b47cb8271022604240888be3161e384cb528f9123865f148378ef9212e4b9c7d492af006e2e04bbe97052ce65c048bc92ef1a0e3f5488c915a9f5325cc835949d1c325d5ca2e89750a16))) (q (ReplayFast.packedGroup 5 0x4c8c8d591a1017a4ae48dc90b304024f1c45a92ff2b014ae695c975ca92b5904a4a93751a4a3b1c82790571fc225ec90792b12b82528424e8bcf12f258bc820962327ca2e040d08e432cce4f7c60694bd15f225b458796631fd252b47f592c12b3e5c1c96291271e9e54847618e9526ee340c9e9948b1ef55486b208979294256f4b20896d093a25d404883d1055a548488894972d6601548f2909ea92b59044bd94a12b7a52529bbd3772b7a33c29e9d3d3253256f484b5375ac82413c4bd920f29424dd41dd95bd29293fde8278ff6a6bb590424e935d2b7a0d2c773967712e93fde7fb96411d5a415c4bd91a9284e489483982e712de129c0cb91d912ea0f44a3a815726ba3da4045825b007e5e44a378409271a25b499d97a526b655c4838886d237146a64bd91a92b7a5f5c4ba51a9ac8225ecade897501223ab48d494df0c1654dc77051a9ac823ab49ef897b2b7a25d41e88cf105ce46a4912817720ae42fc68192b119663f9cb20936f12f656f44ba83d1012248940bb803b009a541492c97c91c6225b27f3cf691fce3ddc6069399231625b458790a11eaa5b7499f8055013a4fb4a0d80c1290e35d48d087471a4a46e45c08af92cc6327c7f58eef24e65cdca04902523f25bfc7c9522592f24894be757c9af92464abe7c9792c8225dca50897b2b7a59044bb97cf12f612744ba8f31292a0ab490795f305ce47fc1dd90352c8225ec90783d12f9e52847568f69267e4be44b697cd29d641c494e4eadac8225ec75692b112f605dc71092252c824f9c7508e9b25360f4472589749d5b25e47e2922512ee12741548ead244a59044bb94a12b7a25ea756d497241e3ab4b414fc5ac8225ec1e889751f8a25dcade94a09d3759047508e9b2536392c8ee91332d4e49247568e9f244138867108e1d12ee0aa4a9e4e319c625464be6917ca9af3ab4a4b533f92e24cfc4bd89731dce25dc95894d6a67f25ecb20933f283e0154b6e897305ce4e7cade89752cb2440499f565992ee525c24e96590a2a408c9298e23206a403487996892d52430c9f296832be6559c8b694290e0e5dc2879d64105ce127481a90f312e609c402a90572d025f9c7ac825925ae40447b492812ca60e6ca8e94eb2ac55476b20951d217a0344af64ee7ac820ab477394a0aac7558cab055ed87ca048296bd02325ad388e1738e231c423a7caf6510192e6507ca6b539fac820b9c4b9827100aa25bca509475284e129c01f825b273e055c4bb833122020d14802947920224e3404e96012ac63a54a1191daa67f59044b9897b267e56f4a50912112ed4cfeb20933f12ee4aa4735564192e6547cb205023a572) (q (ReplayFast.packedGroup 2 0x127471082a912f25a0cade8fc529ad3b1e17396411d8e413c7f0897b241e4ac4ae094a1093a56f44ba9495055a57caa4ad641292a494c7fb8ec7209e589495f956726ea25ec90792b12b82415ca50849d12ea02441e882ad29863ca4b41949702aa3b4402a935d22ce4f947b4969f2852390c92c916d1cae) (ReplayFast.packedGroup 0 0x4b989711d8e547c4bb4ec792f63b1cb20897b209e483c95895c12942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000080400000000000000040000040a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000080400000000000000040000040a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000080400000000000000040000040a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 110, 174, 183, 206, 215, 219, 234, 250] 0x4000400088040000080400000000000000040000040a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
