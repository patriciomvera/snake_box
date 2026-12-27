import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x106a0b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xecdd2254)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11de34270)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x107607262)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd2d9e33a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1408d0)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x5602c)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc3d802fe)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12ce52278)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3545a895)) (.fork (leaf 0x15a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11161b434)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe05b924c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x144e82502)) (leaf 0x3d83f0780ed1c83305606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x102a03) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf45e1258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x125643484)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ce12266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12581a)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13ee76282)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x11620c05803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x101147) (leaf 0x101dfc260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcb58f240)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x133e604be)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0xb215422815) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe65c5250)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x149e8c288)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021e42c839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10313d) (leaf 0xf05d9256)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11b806)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121e3c272)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x110197) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd65a5348)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13be70280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x73066)) (.fork (leaf 0x19626c45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf63ea)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc758730c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x130e5a27a)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215429845) (leaf 0x11462126a)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe35bf37c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1448d8)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf85e925a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc05792f0)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xea1cc32863)) (.fork (leaf 0x13e26c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x134838)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdcdb2362)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12e25449883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e003fe)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xcf597242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1378be)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1298a2)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021e43b859) (leaf 0x14785e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee5d53a8)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb5563234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x102159) (leaf 0x11fe38270)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x108e0a264)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd4da2246)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13ae6e280)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x6604c)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfcdf23e2)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13d8ca)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2b452825) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1358ba)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x145e84506)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x10ea1b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12d82a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126e46274)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2844f89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10de14266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xdbdb035e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10716f) (leaf 0x140e7a284)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12222408809)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd212423809) (leaf 0x102dfe3fa)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcd593242)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x134e624c2)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x117e2844e)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe75c738c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14be9028a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf25dd256)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xb956b236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a844)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10ae0e41a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd85a9248)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13d673282)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44680d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xffdf83ee)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x120890)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x132e5e27c)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11562326a)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xe45c1380)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a288)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x85)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12e8ac)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13c848)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f44087d)) (.fork (leaf 0x1be27c4781f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x110619430)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdedb624c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x142e7e4fa)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xde13c1780f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105e04262)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd159b244)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x137e684ce)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb155b2b4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11be3026e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14685c)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10c177) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xb4561234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11ee36270)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e27c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x132834)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x123896)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13a66d280)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x5b036)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfc5f13e0)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12de54278)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x111e1c436)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x145683504)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf55e3258)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x125e44486)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10d613266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x142854)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14620c11803)) (.fork (leaf 0x11018f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1025fd3f8)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x121812)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1346614c0)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe6dc6250)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14585a)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 33 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf15db256)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb8569236)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x122e3e272)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x124898)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x141852)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca15426845) (leaf 0xff5f73ec)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc8589310)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13e84c)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba15429845) (leaf 0x114e2226a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe3dc037e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x148689288)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023fc60881)) (.fork (leaf 0x18622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf95eb25a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc157b2f4)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x129e4c276)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023c440871)) (.fork (leaf 0x13e25c4781f) (leaf 0x154878))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10fe18268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b3364)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x14267d4f8)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13625c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1318b2)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x122894)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1376674cc)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc738e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe9dcc252)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14d69328a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021e434859) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12b826)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xb6565234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1398c2)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15a29416825)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10960b414)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd5da4246)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13b66f280)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x6a054)) (.fork (leaf 0x13623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfe5f525e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12fe5827a)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x113e2026a)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x146685508)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf75e725a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbf57723a)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b8c6)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e615266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15222414809)) (.fork (leaf 0x1a224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1035ff3fc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xce595242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x13666527e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x118e2a26c)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe7dc838e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12c8a8)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba56d236)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124e42274)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b627c4d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1338b6)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd95ab248)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13de744e6)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c868))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x130830)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xca58d240)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13365f4bc)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1288a0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14968b288)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x87)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfb5ef25c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc357f23c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12be50278)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1da3345688d)) (.fork (leaf 0x1662ac51883) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110e1a432)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x144681286)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x106605262)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd1d9c336)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1386694d0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x138840)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14ee9628c)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3545a875)) (.fork (leaf 0x108177) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xed5d3254)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11a804)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11e635270)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10760740c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x123816)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x5a034)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfbdf03de)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d653278)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x111e1c268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x145683286)) (leaf 0x10f1ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x104a07) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbcd722e2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125e44274)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xba15426845)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ce12422)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12589a)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12620c09803)) (.fork (leaf 0x10d18f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1025fd260)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x13466127c)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe65c5388)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c516)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10813d) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb7d68236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12263d272)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10a60d264)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x124818)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13be704de)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x79072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca15424845) (leaf 0xff5f725e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc7d8830e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13165b27a)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x114621440)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe3dc024e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x147e88288)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 43 3 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf8dea25a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc0d7a2f2)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4781f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1348b8)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdd5b324a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x14267d284)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba1340e80d)) (.fork (leaf 0x13625449883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd216424809) (leaf 0x131832)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x122814)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13766727e)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac738e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11a62d26e)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe95cb252)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeedd63aa)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb5d64234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x139842)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xda19416825)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10960b264)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd55a3246)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x6704e)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12f82e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc658523e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12f65727a)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x107151) (leaf 0x11361f26a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe2dbe24e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x146685286)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x110a1f)) (.fork (leaf 0x1021fc3783f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11d88a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4781f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10de14426)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1035ff260)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcdd94242)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13f8ce)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a8d3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11862926c)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe7dc8250)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14be9051e)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12c828)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb9d6c236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13a8c4)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x17627c4d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x133836)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd8daa248)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x13de74282)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2444788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1005f93f0)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc9d8c240)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x102169) (leaf 0x13365f27c)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x115623444)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x128820)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a512)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x7)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x9611421803) (leaf 0xfadee25c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc2d7e23c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13c8c8)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110e1a268)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdf5b724c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x143856)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04406)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd1d9c244)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13866927e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xb1d5c2b6)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1468dc)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 21 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43b869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xee5d5254)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4d62234)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x11f637270)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1328b4)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd45a1246)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13a66d4d8)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5d03a)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfcdf225c)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11f80e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13583a)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12789e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x145e84286)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbdd742e6)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x126645274)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10d613424)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdbdb024a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x10616f) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x18620c21803)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb212423809) (leaf 0x102dfe260)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x121892)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x134e6227c)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe75c7250)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14b68f28a)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf1ddc256)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb8d6a236)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12363f272)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ae0e264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xd7da8248)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xffdf825e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x120810)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13e8cc)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x114e22442)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xe45c124e)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148689510)) (leaf 0x2023c4768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5)) (.fork (leaf 0x14624c41803) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12e82c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12a64d276)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x110619268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12689c)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x142e7e284)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16626c49883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x105603262)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd0d9a244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x137e6827e)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea5cd252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14d693524)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e434839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x12b8a6)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb6d66234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12163b272)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x620bc1682b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x109e0c264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd5da4346)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13b66f4dc)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x72064)) (.fork (leaf 0x19623c45883) (leaf 0x160eba572))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfedf625e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc758723e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13065927a)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x113e2043e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe35bf24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x144858)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438841) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf7de825a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbfd782ee)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x128649276)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4d897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdcdb224a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x141e7c284)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19222424809)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x103e00260)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xced96242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x136e6627e)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be36c6b8d3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13783e)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x129822)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14c691520)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf61cc3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbbd702de)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x125643274)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10c611266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd9dac248)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13e675282)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1308b0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xcad8e240)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x133e6027c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d22a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe5dc4250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b514)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x4e01c)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfb5ef3dc)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f2fc)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12c651278)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11161b268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x144e82286)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x106e06262)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd259d338)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x140850)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12a8a4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14f69728c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe41f04eaf8d5a1ac47034ead80f220544224eab909a1b746f386e09d5320fc188806d01853a9e16782cd1c093a9618f86ab0e593a8e15982b91c113a8666b8ce69cb3396458b4e9f9cb22c5274ece5916253a6e72c8b109d3339645874e4b9c96289a74bce4b14493a567258a229d27392c5104e919c96287a71cce3914313a3e71c8a169d1b38e450a4e8b9c72284a744ce39142138ae71589fa9d0f38ac4fc4e859c5627da741ce2b13e93a0671589f29cff38dc4ce4e7d9c6e266a73dce37133139e671b89969cef390c4bd4e3d9c7a25aa73ace3d12d138fe71f895c9c6738fc4ad4e47929a391c719893e9ce7391c49d4e719072191a737c83d091d39b641e84609cd720ec12f4e699076045a733c8370215399641d807c9cc7095c4274e61899e152272fc54f098e14a272ece0f08f61adc23c4e5b965619545964e599616384c5864e5793fa13244ff4e558b9617342e785d11c161a8c352885e9ca7211411384d90b7d394603680689c9f1d943b38e069c9b210429585290d1e0a2c01f883e9c5f057c2954e2990920a3468782949c5727bc70889f09c7328345078e3589b62142718c9fd111a27fa716ca29145638ee0a084ef1081392e50d8e191439390606889c69c9339244eb89c71c8239247228e3713ae392c4c6899d135e39244ec89b7138139064d088871345392e4e3898310fe2612724ce491c9638dc4cf8e45132239044c08e3d12e238ec7168e311c6a38e47158e2919ca338c4804e299c52243a715ce2b123938e671c89269c6b38d449a4e319c622512716ce2d12a938ee71d89629c9738dc7228e431c7a38fc4d989b51342268c4ce898d131e260c4be896b12ba392c7198e2f127a24fc49c892d1b5224aa725c94d01ae251a724c9b71389391e72389291c1a24aa723ce2f125938de4c98e17132939167218e4112fd390e7218e451c6e38cc717894f12a2252449e893f127224b46d3892a9c8b38fc4af4e439c7a25b2720ce411c7e38ec4b04e419c7a25ba71fc9571c2a256271ec9651c1e259a71dce2d1c6e254a716ce311c5a250a718ce351c6224ca71ace391c6a249271cce391c76338c67088fe9c7738a44864e399c56246a71bce2d1c662502716ce311c5a24c2718ce351c62248a71ace351c6e338466f88fc9c6f38a44854e359c562462719ce2d1c5e24ba716ce311c5a2482718ce311c66337c66e88fa9c6738a44844e319c56245a717ce2d123e38bc7188cdb19b223da718ce29120938be71589129c5b38b47178cdd19b623e2717ce29120d38b648a8e2b90762442714c8371205389e00488bb0015389600488b90015388e00488b70015388600488b50015387e00488ad0015387600488a10015386e002886f000d3866002886d000d385e002886b000d38560028869000d384e00088670005384600088650005383e00088630005383600088610005382e41e883910b5382641d883710b1381e41c883d10ad381641b883b10a9380e005883500113806418800a9bff20b40054dfd904a002a6fdc7d9001537e63eb800a9bef1f540054df58fa6002a6f9c757001537c63aa800a9bdf19a40034ded8cce001a6f5c665000d37a633180069bcf19840034de58cbe001a6f1c65d000d378632d80069bbf19640034ddd8cae001a6edc6390005376631b80029baf18d40014dd58c62002a6e9c62f0015374627280069b9f138c0034dcd89c2001a6e5c4df000d372626e80069b8f12f40014dc5892e001a6e1c495000d370624980069b7f11dc0014dbd88ea000a6ddc473000536e623880029b6f11b40034db588d6001a6d9c469000d36c623380069b5f11440014dad889e000a6d5c44d000536a622580029b4f11240014da5800e111c0024da3800e11140024da1800e110c0024d9f800e11040024d9d800e10fc0024d9b800e10f40024d99800610ec0004d97800610e40004d95800610dc0004d93800610d40004d91800610cc0004d8f800610c40004d8d801210bc0054d8b885600226c4c4290011361e21380089b0b10440044d83881e00226c0c40d001135fe20580089afb10240044d7b880e00226bcc3b7001135de1da80089aeb0ecc0044d73876200226b8c3af001135be1d680089adb0c840044d6b84e600126b4c2710009359e13780049acb09b40024d6384d600126b0c2690009357e13380049abb09940024d5b84c600126acc2430001355e12080009aab08fc0004d53847a00026a8c23b0001353e11c80009a9b08d40044d4b846600226a4c2310011351e11780089a8b04b40024d43825600126a0c129000934fe09380049a7b04940024d3b8246001269cc121000934de08f80049a6b04740024d3381f60002698c0f9000134be07b80009a5b03d40004d2b81260012694c0910009349e04780049a4b02340024d2381160012690c0890009347e04380049a3b02140024d1b8106001268cc0670001345e03280009a2b018c0004d1380c20002688c05d0009343e02d80049a1b01640024d0b80ae0012684c0550009341e02980049a0b00a40004d03804e0002680c025000133fe0028023000d33f60028021000d33ee002801f000d33e6002801d000d33de002801b000d33d60028019000d33ce0008017000533c60008015000533be0008013000533b60008011000533ae000800f000533a6000800d0005) (ReplayFast.packedGroup 6 0x1eaa820c695109140fe4288c870f9a322281ecb7f05762e0281dcab10ba62aca81cc8430b9a131c2d75037979e1c2c5e850359ffa1d3c819c4bb01b540c6424828d1ac60a3a817c67b0e5140b62af81931c1640ae70d8e08a0532bc47fe8aeea04f2afc5608ab115662a9444f8a9ca04b16f4422502385222122810c83f01862204060501f8e7a1ce442482790519407631085f4a03712842fa50198c0a17da80bc849052a40564398290a027095442650118fee1fd442f500f909e1fe43fe884d04aa0cf2806cec50e59402e383870310bd402623f9007907e032c43980c6a00b213c12a83ef0679400e1d1813506f5400633a84550d253ffe27984fb1c0d3ff63128227108d3fee42382011ee53fe6423820103e2391e0d381a51c09390626c85409c6f1f2c76e4e4585fe1c2c4264e438556212a724c50b0a1a381a73ec84f064a0e0c19e4e7f9c1a114a715c50709fe381a71cc6b70d66381a725cb7f058e2e02718c72b11d61c9a7facff51c62392c71c8e87141638ac73f8e7d1c92390c7228e3713d6276c4f689a1136e39044d089db12e602a441f4e4192f6263c72089a113b6033c4c14e41933a262c4cd89b1138239044e94e7d9cfa26ac4db89be9cff26dc73f89c113aa39244f64e319c5a28d27faca49148e3fd451b8e3114713fd67438a071d1e3a5c71fce2d14653a1e7438e3f1c7a27547fa8e7f138538fe4f48e3d139e271c4f389dd1112276a71ecff5136e26fa7fbce7b134d3fd673d8e7d135939ee73d8ff51fee38f471f8ff31c8d3fde7f389789feb3f844c44ff3928e3e644a44ff195fa387457f4fef9672386c59d4fed968e19ec5a44feb98161d3c6044fc7909e31f47d18c7e9e53213c7948ca71f8e3292794cf2910a539de6638e2519913fa66678e2719a139fe73e89b11cfe3f84722898c9cfb39f47f48fe71ced3fa67f0898a9fcf25cc42189751dde20fa716ca291c5a211c2878a2a9cb7396c4284fe5837621127f1c84509b2186c2e24fe193063bdc4c24f01908a136430d8f009fbf385c7044fdd899e151a7edc5ad10853f6662e834d18bd3f5e71a8ef70b7606ea7eac5a510853f4e2a08dc90a893f465588ab30bc2210a7e7c19302c13f3642281c1037634e47344fcb90a61fa447687ee9f9307144224fc787e2213a7e2c3df10a53f0e42988110eb21fa27e0c525108138ee71d84f9108d3efe42482951c52213c1a2833d1ad235047044fbd86fe0e1c42e4fbb8c0a182441f8841007603127dcc84f070a0c9c19e4fb7813e02847024fb586620cbc7024fb38d421aa47054fb19c3636146c182749f5f3a8c1474fad8dba21327d5c3ef064a0f927d4c71b0e3a382a7d3c7a30ebe21427d2c3f704b20cfa7d1c3970f7621227d0c849109a3aac36e8e631ce13e7e42382251f3b04c476b4f9b8a36059c44881609f3301444254f97956207545594f95974a1b4c5d34f938ad2159c42f4eff8d963bfa7c8c66d1c0d3e3e364866d0e513ca66528ca71e521fec4264f8d8a9222fc2a34f8b8e321c4c7054f898ca621427c3c7850f12217a7c2c02d107d3e0e3ae875b1c0d3e06154884a9edb1d447b64f7f94c629e27bec6531ef71bfc46186f89ef31b944264f778dfe231437e4f758ca6381a7b9c1f1108d3dc61a9885c9edf08940714f6d8c5a20ca7b5c4d50ef13da66488e2119253d9e44c81f09ecb08840714f63908e087c78b4f618ca61de27afcc5d18be1e3c3c88e0a9ebb08a40714f5b9c16190c3724f598e9a3b527abc87d01b93d5627687a89ea72e8c5db4f51982e387c60c4f4599623d127a7c22501b93d3645583e09e97171c4224f49864a0f6a7a3c84b07460aa2792cf2519753d167928cb89e633cc44264f439c46217a7a0c4e909aa3b9a79fc80d100a217a79ec3ef07c53cee3bf88509e7321246f48ded0d213cd642281a91e6a210a79bc259109d3cd62e685c69e6713dc3d54f1d9e3a211278dc81d1e353cc617888a705e53cbe2a885489e5b15442aa885e9e57210429785370a493ca665283f7194d3c9e38a885e9e4b32d47118cb69e4719b4364863d0c753c862c7858d1c0d3c7e76687e89e3b204c78dc4d90b793c4e3628f129b8b37147054f198b1616247034f17908e06747834f1589da1eba789c6c31c0d39ae7358f118caa2142787c807101e217a786c341114e0d0a785cab103962aca784c1f3108d3b06760884c9e0f07bc4234f058b0e17f2781c6210bf13c064228587102616f277fc6c91c0d3bf633887a69df70ab44254ef99c46104a77bc07b091a211277ac1f9108d3bce1ee88529ccb21142468e649de309ec13b8e049ddf01cc23f884c9d7b09fc75e4ebb80da3aec3fc884c9ddb210422b85530a553bae37a8de10df53ba642288150b793b9e708857f098a12fa772c8530afe3b8e3fc87ea9dc3211408981c49dbf158c2b38ebe9dbb13542a04edb9c22131427984be9db3194c37a4ed783f222740f94ed58dfa238c37d4ed389d23ae2768c7f70f7e20ba767c7f90ffa0bb2766c7610ec6381a765c847083e06940a981ee9d931d1c3a5885e9d8f0ff441188449d7f1c1475f4ec58e761cd442f4ec390a2202432887890ef53b0675586e11d7f1c247054ebd84fa381275dc06f0b4d3ae626a8763097d3ade2a588cf0a893ad6422885307b234540dd4eb381ca039c7044eb19006)) (q (ReplayFast.packedGroup 6 0x40b28cdc60f1c4a1d0c3df8801105d46664158490a32f20ac2325195905219228c9c22d010146461d583a8a31f0eac165518d875604328c5c40102353ca621181d89cef10841ad4fc788420c227f0c421032d3a1e74389cb1fc23f1c4f14e919d0e3a4473b89cc9ed33da4794515b9ed2456a8abd15722b5462662d8c6ca30f3164636518598b631aa8c1cc5918d546066198c46a2ff30cc622517d97ea38ca8bdcbcd17c545e65e58be2a2ef2f345f0517597962f828b9cba3177145c65bd8b90a2df2df45c9516d9d062d9a72ccad91cb145ae56d8e58a2d32abc5615167955a2b0a8b2caaf1589458e5408a96a2c32a0c54c4ff59fea29c273dcff514dd3a1e7438e7b13513a1e4d289bc9d4332fc7504e85997a3a82747ccbf19853a5e65e8cc2a2bf457c52c4e3fa2be295a7fad15f1fea296a749ce931481457e8af8e3f1d2e3a3c7428e871411457e7498a44a2bb3a4c5214ea199823a82792ccb31e493ca66518f28a2b732847945045993e41128accc9d20893da663d8f68a2af31e47b44ff398ee3fca8aacc751fe539ce6398e72a2a731c47395151986e3fae8a78c289c67301c7194e75980a39d27a8cc031ea23fac6084f519ea2307a8a7d14d229e2ff47f58c0ca29f3d4460d514d97ce452e5e99149977a451e5d491459732450e5c1914196da44fe7f68b589d072ca47414e8b964e3a2a746cb251d19396e5918e8c9fdf2c7c74a4fed9d323fb47f78b1d1cb62cba7f7cfef16793fb67f68b4a9cb32bb472c4e9f95d63a7a74ecae91d3940a65738e9c9fe32b8c74d4e99a27a3a647f88ae120522bca7f8cff1160144f6565913b956a44e654f9137951244d653b913394c23a065268e899c5a28ea748c9e11fc138b67e38e2d1d223a2450089df1d0138b67168a2c9f8f272473bc9a5137139e649c8e789fd324dc73c4ea19d423fa473b8ccc9fd33fa466a4ea19d423f1c73b8cca9f8f3fa46694f699ed2323c7e38c849ed33da464c4ff39fe632347e38c829fe73da464b4e739ce6322c7e38c809ce73da464a4e339c663fac60a4e339ea2308a73ace751fd6304a73acf5118413f9e7f38feb181d3f9e7a88c1c9d073a0c7f38e5b166d3f9e7f78b449d073fb45a94e8b9d163a0c72d8b349d073fbc5a14e8b9fda2d42746ce8d1d16396c5994e8b9fde2d02746cfed169d3a5674a8e8d1cb62cc2746cfef167d3a567f68b4c9cb3396474a902915f53a567f88b089d3f3a7c74a902915f13a567f88b069d3b3a7474a902915ed3a567f88b049d373a6c74a902915e93a567f88b029d273a4c74a8e85140a3a32749ce2d14613f867f08e931d163a0c5014fe19c5a28ba73cce791fc23f9c73a8e331ce63fca898ce3d107d44be5fd8bf9225e2fe41898bfaa25f1cf4426512d863e212a895ce11028e045407e5129908e04fc7fd4fdd8a9e3f72893c8470c42406a892c84f0ffa1fe480983449e73383c04b807900d13f3e42080391f9d3db67138f6c9e47384c7914f35833a3cd272fce5f1081394e1108e529d73384475c4ed39c223b4a7fbcde9109237b47fb8f389cbb128c2bc8e5ca2471ca44648730a243210c2d788c10b59447e4278d631ad20d0288ec85307c622741ee4f579eae0382786cf0d109d3d063b18f40a237385c04a511987c2214a88bc3d910a544561f18852a227171442251118b822112887c5ab108544362d48842a21716bc42151098b862112883c5bf1089441670e8632a20714ac420510185da213287fce130c7543f63bd8850a1f71e0c42850f98efa214287bce23104d43d670d866aa1e71de442850f18f022142877ce25084943b6063883ea1d717ec42350e98bee211a873ce1709314396371884ca1c71b7c4264e6f9dee39ba734ce351cd143867098244a1bf1b8442650dd9c2a11ba86dc69b1091436634c8848a1af0cf442750d59c2203f2869c2eb10994346177884ca19f0bc442650cd85ea2132865ce1f0645432670c84e6a18f383c03450c5819620fa861c0c3107d4306062883ea17f032441f50bd851a212285dce0d005542e61458848a16f0d1442750b58676213a859c341109d42c619f884ea15f0d0c42750ad82d62102855c165108142a670a805ea14f058442050a582ce2102851c1691081428670884bea13f06fc422509d8382211284dc1bd1089426670e8236a12f070c4225095854e212a849c295109142461498848a11f0a3c424508d8a4e2102845c521108142262948840a10f148c42050858d262122841ce25105d420634b8848a0ff0abc425507d854a212a83dc7ef10a541e67138832a0ef1fa442950758bfa211a839c5a7108541c63f88852a0df1fb4429506d8fd6214a835c3db10a541a60fa8846a0cf07dc4234ed79dae211a832ce0f08f1418e2fc8846a0c317d4423505f9c4e10b282ec84109da1ee42934ff791ca1a5a71ec03f007a212422c88409d0b3a1471e89e513ba276c076883e9c7b38f441f89b713763fdc4d0809d1345416e11081faa0b32f3c7c58bd0a0af211c2fb88d70bf541560b18840a0a70a041418e04a0a315ac75f504f8e4e2394396504d94ba155c52f4f3387063e8c3e58f32a0970ca47024e618a9e39827e9ceb71fa6154c70550498f96411e3d588e70f453fce7f9894a9e533ca465550459e5232a271ece3d13a13f9e7f389769fc33f844c350438f8a) (ReplayFast.packedGroup 6 0x395e61291e7184d46e642789fd13fe46e472b8842a373042442052559fd220fa927d24f24aa2132897c83f225e46e442452c5998a3a82961ce9322bd483e907884ca58312742429064a44f080491384ed10814afe04d813d25414af641f80a1040200bc86152bba09a28e26e4cdc921194ae60a5814d0f494ade8da91229f3f211c04d8f9ea56b204c3ac87f2a567381c71592b1893e117c73f52af8c7a193c87f52ad93ba03b44ed4de39bc643c2955c0a30e514aa624e849f1c0d48b6422924709b248b4715505d9082154c276905ca54f381c7c184d71db5497e424873924bd4a9605d80b522014a8602592a09bcf379c6ee86fea54721047038fff098a36d2950c02f21754a7e429881520dd4a763dc8f149bcb3e8c4275041a0823794842529b806642ea94ccd6b252f0c147044de39bc643ca94ac3e707c94a4e4238201027e3c22948cd431c11436686c90daa51f0af4704528d9082153c2638e5f117a440a945c37d10b948de423821f246d4a262a78e0aa50f315c8c49221250b31a46248c50a50718fc87f4e79872639e2886c8430b9e11f48865281908618342e591209cf30fd4877510f975e2f0c5ec510d90864434465910e9d0f26dc7434fe99fd238f473c527f971249f65af8b72a4f729742b28a5e9a1743b468590c2a4f329740c18a5ea4ef210470491c9006a42b293ac4cf21e2373c2a452738e12120437d5271987a3142937c7dd0f4949b6915908ca44f081c1009226a4d73a5c74252459c821364922526994ba157c52f5267950e2a3a932c845099a444c6e68548a4c737047054fa9979e3ea45e852618f721e9292fce631b6d4976103820110821ee472f525b8332066c702525980ee446a7edc8430b9a3f6a92bca5d0ab2297a92acb191e6e2c6a929c81110a1494675990bea3732fe48dc8bfaa49f2c647318b1a9b871bfc6e186f4a49b08140ff885ca4973acc860524989824282923c4d90f963904922cdb30a9148fe2e5923ea1b322f486c51fb908a17348fd4fdb9086081c1008fdb098e2102921d0a11c0d490611280d8a47f174442f523d978e2f7291dc06b218d48e64238225246f052c783523584ba4382845c841245621048458846a467088478b52319ade21726dad0871b6a4222917c7b30f6e217a916c4892049417682e922b91963f02914c7cb1c81489e42084570f72154c7e052259882315463352239c8a3822910d15722aa3c948ac8e971e8a3a127cfcf9f108d487e3e790789f3f08047cf4f35833a21146e588c51e6948762e78e0aa4371ee490cc4ed0f961e9a90bca8f1549422e845908d040e38ec76b5215a0822384840521388f64192908c47d0dcd3d6e4238f07112241a26e5c845099a17348894dd19ba2372c8894db7a10a36dc86d4ec1909a3b0475f847d1eb5483e75f8e0b0c86439279ac19d1e6a2112906c3852005482e2439064a4130e741bd520789da14247fd8840a40b211c0ff82171dad480e42381ff042a41a279ac4cd1e69480642284d90916207481251bf900646fc42651ff90920e2c01d90bca3fb381c8f78e7ea3f7134488951f98f621eb28fbc60523eb13ac2ff51db87de476a856c8412156222c85651f38a0a04fc83051f1a0c2234c87551ef8a0213f470351ed827638128f5c4f509e2381a8f4c4551cfd479e3af8850a3cb423c4529090a3c7181427b85fea3c33d2c4689108a3bf066489551dd80e620fa8edd1bf20d9412e193904aa3b3092487051d7a1d217fc0ce861d108947560d181a11c09474e4248033238d474612690e0a39f3ff410f9060a39b092c7028103065a06848e5c11521a9429e853888f20a947260bd817f1c11471e4248255072a42f28e2c32d23870fbc1f251c1843e080409881faa37f0fdc42751bd8062053c85d51bb893641928dcc3170e8a21328dbc6790e4d46d68da873d062621328dac741109146ce39e8739109220fc1c5803b211d376e6ec8ddb21e5398e7318645109146c65d28baea35f211c275860520e93b464238501094a4182712c73f1c4a183c7684ff1907e431443d90c09d3b45148b38abd1d2a39645688e9d1fde45b45548ff116c23a648b88abf1d1a2e2c89a8f5315aa2e7c5d88e9f1d162d8c5bb8b8d17422ecc8bb8bc922fa2f748bf8bf1230639d48ab8c311e4a31047478c551d42319c7a2915522b139ce6308e72a35b30e462951ab987231327f3cc2b17fe3f9a8d4cbd517d1469e8a18bc4a34b2eac5e251a397562efa89acb85173544f67f68b6e9d332d6c5b74e8d96b62dd27f8cff11d193fbe7f88fee9d2b2adc5664e9b956e2b4a8a0d133154145165458aa0a2932a2c5534e819d0229e2716ce2d14a9453e51e8a54a29b38b45275151947a293a7f5cfeb22a2313a7f5cfeb229a453c6164feb9fd630ea8a6d14b1fce4534600514ba28e452c5f55147a28e45245eb5147a286451c5e05143a28645145d65143a27e450c5ce513fa27e45045c3513f9fda44fc5b84fed9fda3a6c74a8e9916413fb67f68b5c9d3744ec74d913d15c944ee89c913b159d44e689b9139157144de8999137154544ce8999135151944ce740913314f53a067448e8114c93a267168e8914a139467078cef1d4e3942716ce911c5a28fa8d0c14b108e04d40a890191081467e6758ce91c1a012c778802aa33b383c04f806d033601a2816c5590316))) (q (q (ReplayFast.packedGroup 6 0x4ce442388430af643549ad9056a653129c99a92f8a6c74d8c9948843108204ec33888470af64cfc79b8d6d0d7a384425284a31c0e393c7c490fe9adb415c9ad8d32a67f4cfc4205329a6c62104994884904aa213a699d33921a94ca641f901990920c448ff5363908e4d8c80c860510854066421884709ee41d47fe9019094a128c41f84a70d7a4ca4699813b1a5e4cb47408fe51b0a3bdc86b9005215e0b746b288491a8a38249468e151a163e2c6a68d6d1daa2142994c84709ee41d47088e071c9e19dc9948d2d21ae40149a58848a65343549a684c9109e040c9948d090f72422429887aea6534ca470453638af6210a9b0c65310a14d7e3298850a6bb20fc01b8311217d4ca66b28d6b216d342642480371aeb0c4498b5019908e13dc421857b203135b6896884b008a3e046b682c310b94cbe423857b0c0a415a687c7cb26a539de33c86771e414d4e338929ca66334cc6969330a6b734cc69688471086181430493319a1a428c69b93449cd74d0420f841508360ef41e783c907a60f441b1836106ba39ac86a93311082384442386bd269a4d6c25384a1094a128c41f8e0726a6384486a934d1086211c9ac84a3094a381c73b88471ace3824687932f266539de73b884ea6a7210c2bd884f07060ce473b884910a24d4c6b38d750cda2044766931f1c123acc1818ecf1a121be48a69328a6b7211c42093591086181482b53299dee038273bc6bd07060ce442488510cda204476687f31d9e45344258f811cee4ca29acc57b10854d36080884e9aeb35b46ba885c9cd7210c9988841108e15ec9a193451a5a213c1c1837d10924d2c858934f0d7a33cc7088e6b209e4d343985357908e4d562758f029cef011473b53538ca621429a8ceff0fe54d3e8da873922014d3625284a31f214d2e35e88470c0a15ec7088f3710a2415c25284a32693381c7668653268f19b487f532da65a211a9a2cd2d1c1235946b590b0a687211c088932d10894cc61c2884ea667129c99a90c4a3bb0824981532b9ffa444a9a0c365268139de6af8e089f8f194437c4e6b9096360467c8cf71c2a44b4022907d1f0239ac15f885104c23f1c73b830706b21e447c553299096390c43b907ea6830b841de83cf2682107c42383bd079e0f241e993292592210409d88430c123434081884ea6530b84994932b21ad4ca6423932905c2477442790d7020a41cc3ef87db266a0b84420933323ba435c4278105221634b44218e1526614d0642790d7216e0404987533fa672435a99ec61b1da14cee4088850a673040c427533790221fca99ac0e7107d4cc64239057094e4cc2999c04510954cc642384eb1e06211c8d78ffd1d02038c06e8dad1dee44b4775532f908e35346a39097265b186c8d7532b8206213a994c57b10854c9e420932321494c9630286092155347606e8d1d01b14c8e084884ea643129477f531f90223c4c3f94deba1b636dc6f58e0aa417127490552c3a586067c4224d23902641da861d0c31a46430298ec37d24114c6e52e8a5f0316064c70453199d9e09544275317909209541c190bca62b415469e90aaa62721241279092a62303a4075885ca61f35ac7044feb8c4247da7a4c85307de3d2272bc13d20a93c7e42988131e3d3a469568e909d033ff430d9096a29b46d489687309e07128478152879c32382a81fd03f250d3fa68dc8a4b107e3fa44db914d1efe4aec7405221a07e4882897d12f1cae495492791b91fd545f6897917c9fcf395c8978fe69ce740fc7395153a07e454a7a8d12f1ea145768dc915c9fdf493c7f74feda372493c92a8fed16e9396e9278e5aa27346e492a913915a53a2e9278e8aa2db493c8b64e3fa37238fa749d1b91d2538b692a91b91c59457e8dc915ea287495492791b922862efa89ed2552372493c89e5141a37249548a05137a372495489b513fa4aa46e4927913f17354c3692a91b9229944ee8dc925522754c2e92a91b922722b32984d1b924aa3a02744d1b924aa3a22748d1b924aa3a42743d1b924aa3a1a74ece57249e40fc8978e9ca26746e492a9133154d458e73d9162a2c339ec8b051a7a372493c92a91a6a2af40fc8ab4f69a07e3da28add03f22b53fce81f8ff2a2ab40fc8aa51819cae46028bfce5722fd39d68978e749c6744bc5fb8e32a60f395c61753059cae30c279bce631e6e2132981c83f01ce00d48624d0da0aa34348515301828a0524702501da03a211a97fc15302aa381297ed027150a2a3a6d6c5df0bb6382a6edc5830b0a186c42884d91bb6381c8f78dad1c814bee31085030bfd4be685f887121d94bde87188e121bd4bd63cf90e8a5e7212401891e4a5e3212415c803721214bbe3d592ed8f962142777ceef10854bae24186f8a5d3211c09c8ffaa5cf211440984d922254b96423814b043e419a971c8470442026c83452e1a4aa46e4744904d1efd4b7e8da872ea5bb423c96dc2b5056e217296cc67325af1ce439452d596d6212c5c68b8f25a740f45b98b5516bd4b4672b912f186a2dac4258b6116e62e3c5d08bb3178e2f745f88e75186231049668c3d185e3d445f68bd917862ebc5cf92cf97122e2c81e8b551d314b3681f8c57250a46248ad915525973c948ac8f4525893fd688388d920494b0e2ba8842a59318144214e7ba37239ec9648a4b258e4b0c7fa52c99c7e3fd2963d279146d) (ReplayFast.packedGroup 6 0x44428dfd1bf10854e4627f87cb0eba1eaa9c7d3791c0e19dc393538d8442037a9c5c139027a381297cd2f9107d4e263e58e2b0f453abe75792129fab23647ea53879ace38229c2cbcf25322f429c1c845153640ec9c0caa515753a4641f89b71d214b168b68ad522e23a7c7a98e8b22ea2d8c8be8b7722fe2e348c18ba122ae2ecc7928bc7258a2f747a28bf122b239d4912d155260a48929bfc73910913e5e7cb8f0b10b949667599258a6fb153c26685489e373c6c422537b908a12242c58ee8a6f31aec35f8e06a6ef19dc35d8728a6eb1afc2449064a6e70554674827f006234229b8c03121794dbe4238e071e42128c830536989424da2945c38125154db605c80bb20623aca813cac1204e2a6c5524f8f8e721ad496c8f8f1c0d4dae83388831e0d4da635e874d209d4d9e89686bd209d4b5e35a92d6a6cb092414b4d099c0a3edc85d4f039e06211a78fc5731e3d3dc662e8c5f1fb23dc26b6cab11b5a2aca9afc841040242aa847c8492046228c84753379d9a4cda9a2c84907063eba794c383109134de0c6819110b94c8e99184c910814d5e04b80991c094d8e1aa88511c121e3c9b15251861a21727d6c7f91f5933de9828c409cc71814304884102764d62998c83f109e0f441e983cf077a107c42393311cc633dc3f387e524a2210409d90d526ae415c4218841070a182468690a31a6e38249b08f290f3a1ca299fc4a50946381a9b0c84d04a63c8a9abc4a509463b3442852518fce107c421884724a2128c99752519b0a3b344284d3381b2220406d53419dee1bd29a5d1b50e72433a6c2c847094a361267bc84719ee12942518ecd10a133de67b884ea66b1bb43734cf7820633da731c3d1077a107c42393311c22398c99084a509460f3c99a934aa02b20543f9534b9c22381c9a5867721fd4cd62528e110946381c41f8f371e46190442793350202212c424884f070609e475190151f7d398e41f8e631c224d0477f841f108e210c2bd933b0fe53c8e42690cd10f64342731d331083e0ef41e783d307a21f8473187f91085398e4268e6310f64344421884f04a64cbc7914e63909a4334421884f04a64cbc791c84f108e210409d838502063c3486a8d3b1c1234347919056a6834cc420f8847077a0f3c1e983d126821f843ef8e6326821fe44214e63909a398c7d6883e9cc721243398729236a43344218d85109e2104081825302760e1486a8f0d1a7638246868f2320ad3eb64268fad04aa213a9a0c41f108e210c2bd93409f5b213418890cc9b0b364c6c78d85108d4d0635e93409a0f18748125341a6761fca7a3c04f1e8d4c7e8da8728a667214487d88cf21f14cc620f8847266215ec4215331907e4cc4999931f2682213435a8e11083e0ef41e78d0725b2381c42687390d6a210c3fc932f08f63eb44208e63109d341e20f931f26622124683932f10853c160228f569a0f211c420813b26b23c8c82b5331a6664c7c9a0884d083e213c42393310206210c23d8d8510813c8e30488429e531ce441f935910913bbe777883e9cc70e1473190d6a6b321041c59358a67b4cf44234d858c0a47ac8744d0b8af61fe43f953438b0e204c3f94cf790864cbc420535980764152999d31f2682213420f8847077a4ccc9ac876110a14d6633b9341109a1ad49a590fea667213c35a8dd7266a1ca436b93309f5f212413c8faea63f4d04426841f108e129425188511d9a4c7c42153358c82398c73e8848a63f3844423857b0ff24c7a99cd1b51f594cc608281031082210c302857b26b71fe483953639c2a382a735cef71e014d0620f8415077a0f3c1e483d3268239ac9b1836d06d64d6c41f9331108e129470884a31c0e4c8499c8d2d0cda435c79b88511d9a4ca299cc84721aa4ce442384a51c22128c703866d0942129c99093352666211c7089321094a128c703866d26b233dc70a93430206213a9a1c8412686342c1078d85108608442bd932d1e5246bc0eb8ffd1b5a3f943898ef70c9a1be43f18f229a17211c27593431d014cce99993031a16341c420914d09d64d0c7ab80dd108a3ff47825339a672210469988431a7e15ec9a64d339c1235946b590b6a66321241888d48a6b74d8c1b68e6b083e0ef41e783d3108e4d6c421884720ae4cbc3048841266234ca6a4c849109e09547df53298ca643fa9acc847107e129c9ac9329229a3524928820926ae210a928c84326064d5a994c847107e129c9948d0b1082182c6a684eb1d014d5e9a688409a934cd425084a71a9a35249998d0701b94d6e2bd8842a6c739ac9a0841f082a106c1de83cf07920f4c9b1837726b54d0e3028842a6b74d6c42186bd10824d0c70888470af618149ab8841268634b442388410c0a15ec35e8e1109d64cbc99691af1e06129c25284a31ffa20fc9288e0726c23f947048eb31dee38549ae8849251a3e2c37e912d267e212a9abd0d526ae4cec9a28e15200a435c42482dd107e039c99784a7094a128c85f8e071a0e13ac996928d108a4d7c7c58d6d1ead4d2e32988509d03211c74090750b0e427e422909710fa427a6b6d12d0dfd4cfe02280dca4a335946b590b6a69b211c74091aea687211c421857b26864d3486a535ba6b6210c99c883f108e15ec86a934321ae4d1416e9329265d4d6e423935b094e20fc99c90d52662435c857887105ba359469d9250a6b7)) (q (ReplayFast.packedGroup 6 0x4e22757cd951d5d496667e9258a38720fc0739357217d4a763e58759253949d693a88509e6b4b0c79a538d8d6a342a9ecc6af27b13eb68df8faca543026495052078a06481a8ddc57908f646ea8dec27f23793cf63ac88530ebe3cf44275001a0022122728cce91ca14f1e6cc93c6a6c70d5c9b1536ba6d6211a97bd2f71099485690a8848a3e347c442353e38aee131427890a0a3cb47944244e719e6e39c28a7d15d229d4f4603b80dea5374a6c9e882df1a4e3484694912d0e9a4f8a876c671109239e49d553e3a7c607740f390eca7c7037c04d883ea793384470253cb8ae24f2a94dd3d105ca349c6908d2905a6212c94d8843109e212c3a6912d23a6012c9e493e320d64e343ac88509b773ff41108ff59fea21129c6c6ab27b221149c6809b107d4f7633c86771c0d4f8e35591e7279e214c42887f92083204483851d381c2221406d529ba7a23484694874d2536077c0ed93b6a5370b7c6938d2925360794876529ba7a244b46908d290e9a037c04d883e9cf30e4c1c6885c9fc31fe48374e698af641b29e4c0a5218d36364298fb520d54ee6429841f20d5482e7da90e0a78713148394e3797e239d2772d1e70eb241aa929c6b1090e3b529e8cd291a420c0417c830527a2494c33c86770ce2212c77288451c6e212435582e305be0b944288ed5090e381c42193c30446085490593b9082e43bc1cd8fbd27214ee642e93ab06fe0e449c853c39a4234ac18082f905be0b8c92993d11a520c1433c867710963b944228e370d56214476a84871086067484e83fb2786214418286ab1a52348469593d124a619ec33c867710963b94422819d213a3b1c37f8fc91c6a0b8c71b8ed5090e210c7038e111f060b4c9dc88411db615dc6c681ff107d36364208d8d21324f240b7855719f633d473481951fc204629e1d20b0cf219dc703867110924f0c20b8e79109d4f0e338884910ba4eac1bf83912721482e33c86771c0e19c4424884b0cf6482c42086111ffe13149e18205107d482e101920a9eeb013485d53c99dea419c9e483c524694ee60fe9099031e05f471587cb1f19482e338884910ba0e3c9d553c390ba4b6c9d5909107224f0a772c6ab10a63b9442988451c6e482c2c08842a4171274355920b0db61cb2772ce071c9e3b944214e379c6e4ee29e8d25305c60b7c1828d271a4234a41698e170d5619e433b93d11eea19ec33c8677109619c4424929b1c6e431c2448e071c221aac46286ff23a648d48208e04a7a3214c40a93d11e3212249f151d3a53612247038e11109e0cac9e28851218e38148e98841278e210a94dc6ab1daa2142820c83f006242fa9e4cfb7107d3dd6421867b0cf219dc338884b109238dc355929f25863dd4462848909161bfc70393c92586479c820804b01c6134c0f1929aa79348d472393c90096038c7158ffd1e6a4fa44284f758d564f9c37d53e390a619e472790769c6f026c41f529ba5363b6c420525385c60b7c172830505f20c046938d2b1a4234a41698e1724a54a7e94f8852a7b74744702529f8d5e1fe42b9929ea7a31abc40a86faa7cb1abc9f25253a4a620fc9e886ab01464f6c4218e37083a227439890c721da1ce436c86db03ba49344248031109e081c9e793e29c6f210c9ed80a30d5638dc42180a30d563dd442180a30d56127c9ee93d90eb221427bacf750b0236f46dd920b0df620549ee4f758ff2028c3558e4f27b221140ce92f9108213b44278f7523863eac9768fa69c6f38dc05186ab27c21bec24593cd1c1a43b44278dc903b6037c071887710954f3635593e10df636f424586ff279a15bc7c48e06a79b1aac05193cd27ae1aac05193cd27c24f4c6808e471c26381c9f6887110824f1c42853ed814643b29ebd3d725f2210271bc84527ba0674250849d093e3f1497c8ec710821bfc37d8851095a12bc3298e071ffe38dc4278f631a063722929c85324a61d64428525390a61aac42187f924a641c29f5c80121054fa632892471c154f9e40e8850a7cb393c9ec53e390920e3486b90b7264635dc7ea90931f9234b4778884a9b9341ac86393cea083069c9e7884e9a0338f40188d01005e212407188410e721ee47fe84ed208241747058841108a17342638dc922254f8640e8850a79b36f49e653dfa16242dc9918fa3210d3dd676386ff0fe621442bf8f74a7b31fe49ec53dd908a3d949c6887710954f6e05190bea7b315cc80a53d79f8a3b1c42886ff0ca64f569e38e06a7a73d949c6887710954f463558726a79f0cac1968e04a38b470c8e2832b1c093f564218fd520e54f3676a8850a79711ec9ba53c980923dba9e3cd951b2215bc95353c5814a029c70253c3a262421a9e0c09d107d4efe06f887501c145f68be917ea747211c30d86790a064eba9d0d3a1274621729dece8926123dfc93c8a4aa7770e2c96d908ea74f4e9c81b884ca7734e3443b8f64a76f037c43b80e2a76b2f649d9d30717da3d429d8c07710894ebe9d49060a75b09e49bf902e9e9f013c7a752898aa64a229d5c8490cf6424c96d884aa0a3297452f927b20a14ea62c285831c0d4e9e5e7830517a14e9683188df21d14e8e5bf939f17014e865c08b7f0582212a9cfc2c5109546a68d48fe6a73b211c275861b20e94e6e3608726a73319dc7244f918ce63e429cbc4a509463e0a9cac50b0eba1e8a9c9d109119a) (ReplayFast.packedGroup 6 0x3c96a518f249e8b528c7a254cba9422e7aa64d49d14fd531ea4e8a7ca98b52845d054c39f06135c87954c1808242ea88ac853222a226c83554bfa586067482b521d8b9a4872a5ec033233d52ee08190d4a973044486a5231a16648c46bfd0d71afe42ca89fd49d2942502c5b5913ea597528c8ad92caa96f2af45439144a96b1d6482454b3a28a3a6e74d9028a963210401d8841020652be1ca9054a95b35ac6a28e08a95718742b691e2a953115c70554a781fe4352a52c849072a42e2a51c851195a207c65754a1972a1b045cb5161a93a29fc8b050279556409a7a3cf471095476e1f78853237e476c47a906ea93f174c0e98844a397040c8e5549d94e64b0c53a52fd908a2a7455492fca9373444704549999ee3152a45c78f109e0e0ca455131a26242f29b8c31126e15216421859129093d563dc8f54a92f140c824548d86225232a4ac84f04aa39f28f6c14323d9524e74a8feea68b2124704803726895246427825507de42daa47c2552125523601b82969bdb468c8d44ddf9bbe37b4999548b87de095419290b6a9132ac40e78ab2a90f074ca42ca8515662a3c9c05483907e01c418892f89bdf088409f82010136107c0fd4de19bc237bc9995481a392041c852521f8ea2487aa3fd40b138e4ab4744547d8df223bc37b50ff9c0e4de487f547b90960e8c13c907ca8f34f743d154779d22502e4d093c1134537a65488aa5288537766ee8de926654b0e961940b108d51d671c9122a8e74c1c5bb547187de0c947a4889b22294d1e35d9346a44b38dc912546fa6223d5aa36c66f0cea381aa35c5770af2381aa34c84d0e723de2a33c71f275951964239463a5864ee2a30cfa70bca4592a2fc50b21413cee79d88e321e1480642286292401395e420802f1cad517641f80e72899516e423857b20ad51668148abb15a1515e423822104023b5c77a884325863b8aa2ac10321ad349e8808d27219940a68af9028a297457c8a54fefa2be3fba74fd15f1d3d45ae8af916a9cb3457c72c513da2be44f289fd15f227d3a768af8e9ca49720fc98a924aa8a7140c3108544a8a3412c1c1837aa07f3a0c81f8c351879513e1f690eea5cb211c20f92e4a89b20fc01a8ff0a58b457c54a91691552396493392c4a02b1af480a544b96f24b52771c8530d6a3b8aa24c04f2481511e42986bd20ed499e55f90272076499a995cf091ece4caa91bcfa323ce435a6d6cdad10854b9642392e5110648daa22ca5d0ad6297aa21cabd150a4512a20c56d265950fea1193eca87b319461a91aaa51f317462f879126c5392e5bf8b811c964a3aa1dd103117a4222991d3231085483e6cf8da3241d50e675c8850a6db46d439c91fea84715442aa8ec89b5315ec7f552e3908a088484e8d391fc950d605c80bb21794fb675f93ed09063b526acc84f1cfa0e0c6abcd41216d354e22f8d00a84f38d484f5433a64618342a88e2ea7a34f4441f943310a220444259427108a0f2c1e083d707a21b04166884d1aa6355c6ac8e1310864f0490388490eb2342ca1a884725c648cc24f8da91f5608847d3820106ce4f7c80b94231a823a8c9b6943780ee4eda9e8c85110221d641e583d707a21b04166884d1ab2384c9e88843283250d29e8c83f286621444088759284e21141e583c107ae0f4436082cd109a354c6ab8d591c261f2c4218d0b286a211c9718679236e141c110809b0e521ebc89691b5282a42f47df80b927a150d6758942d0fe550ce41f88510ce20b3442692d7278220443ac83d707a24a743e5920710821e8c894938d1085390e9ca933ea83319e4a0c507f909641fc43b8e42a863180430a9074a85f1ec43e387aea85b15fc2c08e06a84f1b04a1388430ae64ad4428542b96fe3ecc5c05429898e17342a790c8a84f0b3442687f91085509668d93b6a4a30c649285423909e435c73e8fa31b91508626990a0a83f135c850541d89463922a0dc5732569506624f93d2a82f46fc1f7907aa82b3e8c427515f95be3e9c56e5181a302457c6e38a52a2bf457c5354dc794ba297c44b8a4aa6c731749b18c5e9b7f36fc6e38e06a827211c30d850520c150464248383049642f2a07c1432541408641f831100764082a06d3571ca1502e2be8842a81306040be885ca80f1bd447486f6a80b1eb446a87a2a807391c9e790d4a803299c82693fca7ff2ecc6338bc718aa2f7471b8cf6a7fb28e48a7884114ce29a493c8a4b22a13d9e4238f671e114fee426873d21bd4fe640c9078a46748cc4234f1f8c8238e487f525b9c26365c723925b10a63c7c4224effa7823bfc39353f79c5615029fac6c31db14fce81b8bd89e4f1c3479353f18f964a24276854ca7df214426c87cb21e54fb675f8e0b0ca21bfa680c6291c814f4e35e874d0e4d4f5e33b86791e3145964238f73110a419a8b4d16922ca2ac45598aa9153a227c54d4f89a79e0fbc88e4dc98cf21e9272dc19d25c54c169e090e8a5bb21247de92dca7bf4f7c42753ab8ce24eaa719ce33260945fe719917ea05340a472d4e3f9c7e29aa8c0d15f14d94c1698291809d074c146214f519ea22f545f7514b9fce493c92a91b922953a2e745924f1d062da29e6ce8b16c94c1e7458b629ea33d449834e7597e639d2717d1311c5d4f863e588509f4f3e9c106883e9f4f21043088842a3af15f427b860523ad3eae6c98d8f0cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x49fc1d082a1207a0a8c15a94cb1a662ed403b8bc71d462f7471b8e332296026c0fd94351ead452e563930b1fde3a6489a884f186a35645d88cf707d60fbc5e18c551f2e2e945ec91892296420aa81c84110a235a442194d1107e0d7c1b890171092140ca7b9503278212849de884aaa0718146b8836906e60dbc831884b013608841d082b503f6540c9265209908a186c9be856d29ce369e9cb94fe9fb7212c4e389b726163fbc41f90171ae22d5c4248c4907420a8481e82a3056a3d5c5c48b6b286a532c74c8bb5226a2f1c5d88bdd178638dc5ec8e3327663a0c62a918924d646a48d19143174a3e5c188944ea1074ecc93553bd86be0dc480b884906d20dbc15082b305463d5c0748eb3109e356496283eb2779443696191e310853cae22a8f2b23d13f5626a93e2aa0b1ce433887329b6320043ff885ea65719bc94051bb890e46ea80ec621203a236c831513da27a44fc89a9165a07a2d52a80c8c11d8153463ac88111a1535a66b483a3109535a66b4885109b20dc441f94d11082211c10094f706d20d7c1b9836f27c22074a80916525864804421809b1dae4cac7fe8dbb0b9a3bdc244884b109e4afc7238e13245a4fdc90e93ed1f32386ca77912d216636c4070516586e60dbc8b24db1820e3acaa80c847033a37ba6b4c83f29a2210442394f7108a06746f74d8b9d3244d2940c64126515346a6883a310955346a6891bf29ee20fc1b4835f250213b4a68885127c2362a940c84310021ffc74888c1109e42dc991884706e60dbc9b5819d108a4b0c940885109b2210c27693e11ad2207431594ef2a02026c3ca8ed725263e9c81c91210b9e36c26b4c4d90a92508c6b44d8b9ffa211c1108843108a20043ff84d91ad2508c2a454d1a9a20e8c42554d1908e53dc428883f06d20d7c1b9836f27c213b4a688d8b108a1364a8287951faa210c886908301363b5c9498fa71fb636c46cf8851103a3afc32894ef28fa42cc2d98da6a107362c42294d1221a210ca82879510a213b49f08e61248a420c7054da7a64644827eac8512a0a1e546c5884529a213b49f08ffd1cc24914421910d1c16420e42884d90a9215542a88d691d861d2c7628ec90c1e420aa82cd8b108a5344a7b883f06be0dc49f093531092405ca828ffd0c52211c1b9809b1dae3f6c0ff820510a21364276836927c22074879884b228e213c9de83e71ab1541642884ed1cc253fa6c5c84729ee20fc1b9836f033a08849b554d189da53444238851107e0da41af837106e60dbc9f092c326d63ff46c5950509b248a42a48f990aa215547ea8795109e210c2b88f8308be369c425920901364594a3082191ff6081484393231fce48c49888e1f0636474c77b8dbb1032202c76290831e593f5627693e106e620fc1b792c326d63ff4428950509b2152473088430ade15c49ee87af0a2e14547ea847d29f954161b9883f06de4b0c9b5884704422112a81d2c5109d5406423837306de4dac0ce884510a213646b793e11e76212c1a9878701360e8442f8ed71c3e49326d8d2891c16422c6d88546a9ff21144288f1b090653f6428881d27d24fbaa7dc56f0ae2381aa7ccd9b1d7e12047ac4d69903a398492293eca9a3211ca7b885129a2210c3fc88510eb235a440887f29ad30dcc41f836f26d6214442394f70fc2210ca0d82211089401e41f8849202e401c6b48eb29cd3214c3fc8e68a9ef214c42888110eb2210c3fc90709ee73acc7ab549f9562527c5594edb89aa3b6a783cf071a8e3dcaa77c8510ca253baa7ac62320f14e764238587273953ce42384f70af643a2935cc49187e50f4628926a9ce73d147399044a507193c94154f189a642827e9ce611c1611747e9526b98d249aaa77c78f21f953b62eb885ea5d71c2497554eb9012217aa74c851099e1e4479d54e78c3617faa72c84709ee43a2a71d2c3033a43a287ac78f21e9537652594dca9c3451474a527f96d6212c4248b57207a49faa6ed30d29b9537e7f992caa4c7527c7045265a4ca3f8c6f19263204953767bf92bb29394b3e5b5884b16c22dcc96754db8ea641e2a53c111294d53662ac855f1c15535e5588abaa9ab385c70554d38226425aa68d2c3033a210c42287f92569419e8338846a52b0fe494a54c19f0a5302833c1fd042a419aa67c7870f1a217aa61c8512986381aa66c3eb21dd451e15082a31d46385c68e8ffd27d146e63c78e0aa1f71e1c87d526b9fe6456c8ac8f251e8a49aa92ac48b103a501aa1ecc4918a250f2927d1591e893f9e42983e7068e35ec88c53bd87424b6a962c85307ce0fe488c54a387ce0fac42e4e91a37e435aa05d40b1d215286a5094a3258940fea51903ea93b5274a0593bca2975284a05949d2295457ea50940b293a457c7f3924f24aa46e48a38be8a59b528c96652d1a94652849684fe9a81652747f452e1a93a502c9705221a9464882897d49d281652848af912ea26b528489a4feda93a502c8af8feca273502ca4e9138a2e752848b94f53a9423d4a716d40b1c59450ea50940b293a457c8a1513da816527489e5141a81652748a05137a816527489b530da8164c3289dd40b293a44ea985d40b293a4c2a984d40b293a4c22744d40b1d113a1ea058e869d3b528ca508e9c9eff52747bf5133a93a502c8995163a93a458a73dd49d1cf62a0454c51a7a9425274a05915f234d) (ReplayFast.packedGroup 6 0x2eec51c8e931496294c5648c49206e4604a64916118de43cc6f1884b16d640f404d957b28ae14243d1956d0cf65484811873d06220acc5d294d914ce531c54a91691cb245b48b88f5322ea502c8a88f7f1522409c56a8e9f260e2ddc5c694c517662f1c5ee8e371c66213c61a8cf7259a315461e91892766455c5ec8f2517863a3c5d78ea129963d1493f9159205245545688c671bd2317454e94e906ae54d48a3557b907e2b2464d8851255a2124425903d16d62f94420803b16ae2eec81b8a391d264604a64916118de211454d956b2076271c8b38e871cb24ff48b694c722e22a54554926715aa3a7c9838b77171a53148b991751fd252dc568902924fe532c5da8bc717ba38dc719884f186a0e5467b9521259a0c448878c3caac3532c5da8bc717ba5582a7ccda129f1443e5d2910eaac338dc5d78e3317862f6461a93b32ac155e6542930aaaef040c75355758e7219c4398554d9ffa36ec244954caae71d34954872ca08b45548225571861a3dc2ab7d21d222155b61ca884ea7df214440e86530eb64fbaab5c845103a122c314956989b23fd2852d0a310e24292ab3d3fd298d55965c594caaac330f474192cc9f7720fc01d8fbb2ac1558e7fe9074aac3430410090749cd3214c7278e68aabf4e2c82d555d9082080409c94b0aab7128c9ee54e78a06539aaacd5491575555e7518296a90f3dfc70d9487263555564ee80f313b541167b491531e4a41147478f451d41554e42790b7111642c2a5ec0a72979554611281faa08f3e0c823554f908a2144281861b09b24992aa6ce071b564fdaaa5ce191c95552681d8a9caa7354e47f74fdf98ba317c7af835706aa3f7aaa3c84726d63b5c0508e46a4c72ac455981cf24c5472e09791caaa8b08a406c510fa21e4ecaa98ca9d1576510ca988d6caa870d5485b554195622acc6b681d3039e40aaa9fcab11566074c0e78ea2aa7b167c2d090dea037187480d526b82fa49aaa9dce8318a937de62e8c5f0f1a37dc42f5539aa1e3a52a9bd4d9226d54d668084b909661cb285ac10706ae42ce85988b1216954ce5ab884910962dac81e8d8aaa6349a47bf5457908e026ca2b552f96e65492a96c7390ce21ca2a57c841007652baa95cad51d3d54a653394c6aa43548485e4f9b83163e6a989c2b32625549e42387292782088476b551988f65462a92cb892995548e01d935eaa430a6485c551fa63e42f2a8ed1511efd546e8968730aa3315c49605517a26a317aa8acf7f1521544e8239237a46e1e9aa88cf1121e5543e7bf9144aa1b376c3d1550ba08a3d12a84cb6116e5541e8a294929e5b2e24a658bae9c3f4b3ca654f3f9e7e1fcaa6cca5d14be4c6c70b94d8a96f2a44a5b52cb99ee326c9655265a4ca2142a5bca9b27062a94a5b523195a240a27f3cf7f15222a92a30c84900720ae481152cb98aa319c8aa92caa10750543d5514b90a650b477155039b0221729ded27f299544ee89d8feea26b0d541ab8e089ad335a41d1884aa4d708248554da7809202648de5401843a0372a7fc4c30996517a8e5c1a123954cae2639120a21b1fe4a0d5209a6224edaa7bce13267d467e018919e9ad335a428194f710a20da41af93e124121ce4338910d0e521ebc398884f265650bc252933f0f6a135479d884328d6517c99184c31d22435c85983ef0f1a3b0476486150ab61522904cd690a06214441f837127c248249b6910d29fe20fc1af8371202e35a4904884b0546212481e82a107422dac80c8ba523fe0c641868d7116ae2f9495690371776502c8ae918122c253245258a532802531c54a91690a0653dc624885106de3e5c6d392c3033a449c5638843150a271c72c94d1151e3fa48b68c9b204e45248b88ad515763d4c74f8ad122ea4c1c8148b7724fe2e34a6594c5176a2ebc5e38bc317ba2f6471b93b31c663a0c62a918924d646a48d191351d323fbc74a9145153a06b40d78d329b4f20fc1af8371202e35a4904936d1096212481e83a116d640645d291ff06320c346b88b5717ca4ab481b8bbb281645748c091612992292c5299401298e2a548b494f7189221441b78def1f2e2b1c72c916d22e23d4c8ba884329a2326c6d3861b0c422a7497e89c715aa3fa474f8de9260e2b445bb9029171a49fca6294cb17662ebc5e38bc317ba2f6471b93b31c663a0c62a918924d646a48d191351d323fbc74a8a852289369e42585031b4e4f0425093bc9b4f1ca49bb8da720c153fe422861b103a49d4421856d29fd44363ce8fdba72e1ca26d3c67928d548266b4850310a24f8442092092586369c90492c316ae502c8ae918122c253245258a532802531c54a9169146e4544420904d1efe2a44813916b22da2f9441f92ad206e2eec6b4850329ee21444db835f06e20dbc0ce8ac7224e210c5428ad5138e5344302944122923a7c89b8c9b297e2a749838abd27824c2c89c8fef20522d84746944b16f253148b7917322ea3f6a6d3c8450c364df46d3910ca41321046b4850310a24f84421860524122a144288d691086534464d8a4b177653dca818ffd0c36188454e903716ae502c8ae918122c253245299401298e2a548b48a3722a221048268f7f1522409c8b5916d1bd22b5c74f883f255a271c4db913920524f345af8b7922de512ca62917322ea0d7c1b890171ae221245f28c4906d20dcc1b7884b16d6)) (q (ReplayFast.packedGroup 6 0x2dac81e8c4922c24f84977950d2a7e4e8c9f09071109220fc420803b2a42543451c8e9323024584a64873d0e5a1d344e38e8727fa531c54a91690cf6408c15182b3255a518433c912d06222e945f28a4b16ae3124428903718de080404d82211a3a03645dd88431c124c6c77b89b71fd25344a3593151d5e2a4464d81eb27ba409c89984d522d63cec4278c3522da0d5c62e9220a747210c61a88490e7a1ca49bb93a3153a2b1c396874d255a271c33c874b0e8e0c445d28be50a062d5c81b8c6f29a251ac64d8fe920c243a454886150c0e2a946fb8a851d39376e2818851108a207430d92471bb64992974c61b0ada4182a50cffd04424182a2bcef71a6554364288845103a54329eccabb1d355566aac8de8a0532eec5e153ff9dee3b52910c849207a2d5c811953f16d62aec8b88ad71ea63a7c8ba930722fa2ddc8c18b8d244253149ff5139a27240a2aa7cd1d1d4554364288503108a186c923950d2a9d53f61f78ea7222936fe42493e10f4655b433d90bca0e321448388841107e3e7c6df507190a620443ac90710ff2210a77dc84b1d46382412d8efaaa0b1d34a825275a4ea53f26dfc84310a236fc3ac881110824f843fc93d90fe621142c0857f27ba1e8c2849457107d36fe4218ac914723a4c8c09161299221446df875d0eb6528439c9573138e3a1c9fe94c7152a45a472c883f255a2f944208847040230d48f38c9b10a62eec81b93e118de4ba45648a391d2646048b094c90e7255cc4e38e8727fa531c54a91691cb2211c04d92ad0ce22f944208201186a326c4298a4b206e4f846378d87113a105ca968731136e3fa43a3874b15222dac8138ad51d3e3a2ca5b82212a4e142409c813d1dfa50543da87b1150a45249048a9d1bd245145689029279a2ddc8b792d5298a45cc8ba917d1d221424427885327c20fbc75395531de6544c6b783f91b793a465d28e9125a14ba672d88451536207426c903b15522afc56a8e9f1d164ba40d28a85151e4e0c5689029279a3fa48a28e951fde2d84a258b79298a45bc8b9917522fa362479e8ba517662f1c5ee8e37207e4ecc5ec8bc3175e4b3ca6552e990a2211c100875d0eb61ce472d884509b2207404d92e9240e3fec7ad813d1ffa553477292470e5a373c6d295009b9f214442284d9103a3fd42a484830de6373c7054f3d90a2213c8f393e11e79362642382011cb6211440e8e0d19da04f47c18d892a8d35ee7158ed71b1312246dd4f3d87de3a9c79e95531b1235ec1ff8d6f080646441d25501aa02483a748cfef1d2a53b65588ab31fa253b2904cb6b10964ab44e38c35193640dc81d8abb15a240a49e68b7722de4b54a62917322ea45f49048ba525a23fbc74a913714ba495c93481571d223b02904c84f10a60fbc75395531de635bc1fc81b9241152de5b5884710a6105c44e8d87013619c41008c35109e326c56493e118de211454d94b7103a136481d8ad12a9a40a477a93cd0a1204e409e8b7722de4b5454294c5228a45cc74a91751fde45f49688ba507de3a9caa98ef32a2635bc6bd8dbd82b64c447f84fc7903a487475f8fc69dcb213c1f78ea71dc9373e6e790fc9b7f20fca50884110a621443389281108e026c100952d20923eac9c485091b7e36f4a2b8ed71ffa3c6aa36d46d2502381aabdd3cf222955de42983ef222a55dc86b54a1908220fc423820110a6292c5648be52942396c42988471592292cabd883f17ca52844288a85186a213c3ad875d19362eec6c3841710962f94424884100762d5c51c8e9323024584a648a9322d239648b683951892214481b8c6f207a54845b5873d06220c348b89573174a3d4c4e391751d0e45f49fe9151298e2a3c8138ad51d3e4c1c5bb8b8d298a2ecc5e38bdd1c6e33dc9668c55187a46249d9915717b23c945e18e8f175e3a84a658f4524fe4564814915515a2319c62e8c5f1fb20d543c78f9729b22aec6b8cf7f229152864208a391d2646048b094c910a22a144218c9b177640dc9f08c6f108a2a6cab5903b138e3a1c9fe9151298e2a3c9c18ad12052212c61a8b57152645a472c916d15522afc56a8e9f260e2d7c5bc916f289653148b9917522fa214426c881d109200ec4278395189240f4a908b6b06222e9496894a11fde317462f8e9529de0d548a294d91efd55ee429884710a255ec26c8845033a135471a8849108220fc01d820127c2026c72d82211b0e105c76b85092ada1e8c33d8677204642f44258d7105420a8c39e95731a3a0374751931107f2073484b557b908655ec4208847107e08045ab88491936214c5dd8ac910a240dc51c8e93230253248b08c6f17ca4ab472d8845153655ac81d89c710962dac8b38e87207a39649fe916d298e45c454a8aa924ce2b5474f930716ee2e34a62917322ea3fa4a5b8ad1205249fca658bb5178e2f7471b8e33207e4ecc5ec8bc3176254cc7f78a8529c155ee9f088511092210441f803b16ae326c4298bbb14962b24423903714723a4c8c094c922c231bc6c3889d17ca55ec40f881d108a2a7411094570a1204e43d1956d0cf6408c85e884b16d635c4159953f062240f41d29167174a0e9ca058e5923164ff48a8916d1f9a531c8b88077152a4bf47a9931b15aa45d47bf8e9f1bd24c1c5688b7720522e3493f94c52ac155ee4238be527c2214479d8849108220fc01d8b571936) (ReplayFast.packedGroup 6 0x181442293a50ada1314a2f91210b6241d294ac079034608a47ae90c71a664a5407480eb016a02dc059831d299a4b729d2d3dd0d56210c3028845274a4cfc4288f79a72e4ca2872d0e50b463de27b9cebf1dde438a7e3c6ab108615b4748912120ea36942d98fc710a151b63a684a11eb638c42bb93dc9bf71aac1d18287216a49fa800c4f72002213a92fc6ab0c0a3a5488a88510af6361487484a3266d400642487b90e721aac90688431e6e19c4800925f21b620fc6fd84c50e52128ca3688509bf71aaca828843233619c41d187b90c0a3cdc8448dfb1ee60b64a3487071dbe3b2493f4f73809e1ce435588431e6e1ca439893c1225a42d43508e91108a3a547b99211250d4f0e2bb93c2a2c33b0475f9160a9c306848954dcf829e373a86cd0d910913e5e7fe91faa4ff1ce493f5159a622217410e93b6a4ff19c4398539f809e4e7c1609400a6ef0a6c9bb8ea2a19703ac86553a589ee0dec0a593a49f273e4c7e05107a20e444446f88449e8b122c75f8651103a1c027d9cfb305914b3624386f4a41f1814a3590e8a7032a3c9c09230a3230e2c8014d63a29e4134a945099830a4262a28cecd2651548639c8f912a35356e6ad9520a37b08a402791bd04f20e8c12894511d6601e49db4f739ee6356e6ad8d63056150de0729436aa8f356c6b19094a493132c92455019ab6358c83f5451849651446e7c1471c0955362bd86051eb548265428a8f2412210a837d06f11ea41b27add0e9118e41d2982c1ed26093fee55d8e9ea08f39248235207a3ce1e8a683c845103a341a8f0d1e1108951fe41f89b728fd532e5c694c49d43524c81d88429b83210c8a0903b2925548ea918840a46f48dc3d14f1d90a21d6478e5025908a214426c9245204a370488950f1890644426b4c6ab1ad14b9e04d92929e3b2114428881309b23c7497392451b8337048784dd18c363e9c83a4de39c96385ca155383951e4e0a838c48b0df554be4258b6b207a54ba83cc74b103618ac83c4d699ad241c2878d0f11bc6374470555079536541c4224f259e4a3a82967c6710f4d54162509504a07f3bdc6994f3da66e128c3964d8990224e3439487630ec24cfaa25d2c30af6445a74ad1bf0ff244526e5c8450c3615b46e555499d36552489c52d19d3e45aa6decbd91ce9554604d95509adf4f345bb554baa9650aa79cc1a31e71544e105944e9b97211426685cd1b9548463849210a48747bc9214f4b918a3d2a748c56d243a4482904d1492ab1549e98a8e089b9b373475f4e8589b2378a74bce971d09535e26790fcaa6354c4a6b54b784123fc26e5cf4b118a372a6c3d3832461499623e848321cd554610081312aa13a7674391509bef2e34a6452219776468aa83c843150a40eca8352ef96aa4bbaa30cef70b914e8e02290a8aa1b2f245ee52ef9d1a55945b58e98a8d31ce4a349161918243929bbc0771a65510e3a684a10e59521e0c49098aa632a744229531290e510a8b9cab115663f442eb8ec8a7174e2c76b53d7a7ae4052745ce0b1d7e439a89fca85227d500e6798cef280550366778cf128193c7e3368d991e3d53fe3ae857729fd4dce6768ceb26e545ae8b58e8a9cb33964745516da2d645b2747ce5922d93c967928e8e9d2f3c9474b54c5a98a45ca6edd4c517695326a628bb29c7f38fca645181a302532274fcad71d3d531e53494c6aaef55dc42753dfaaa64f7aa7ed4fd10a53e267c48852a4b7364c92d52b3a7ba4aca80dd01b108d407680e8846a6e34dc44244def833a37baa38d47110a542d6425912d009e3e026d4c4a11b51396e72d8846a4b333ec92c556d9f4e083aa8cc6b72a31472e19691caa33f02648cf521f8c5a487a79dcf3b10a15106a2088469c5f4c8c7174e6d9f3239b2733d3231ccd52b669594aca97b04f4a5e5071a7c22144838956d216a376a7f7c03501ce05fc02190a8aaf355e47f754a1869e0d44759546d9f0651b285ac671272e1294251939528d9376ea96956ca8af4f3ca7e50b3a166213aaafc19d2abd5006988940110b94ba628192e89d5f21142c284890c363c6a782c0e71e09341e26b8d06a64b186c93ac851103a49d2a67d4cf18bd341e422848b1a0d3f6e12d90e0aa433acc06e53fd9f4e0804874556d9096210442488512ada213c1ca907127fa20fc01d95210e7a3f6a9fed3fd109621e4420956d10922144421884f072a1d6c3ae90710cf61e6c9928845107e00ec80b952105421cf49cb867927ba55cca358eaf239e515a992c8430eba4e5c9e593dca42712249094dbf826604bc702530ba6163fbaa8bd51718b955b6421884b27fa20fc0b8817502ee05cc8388849108200ec28193e12ada1e8c6df935f21564c9433d8f03017602c481182a101b955a6422881d0c3655a273bc61b1f9715b42ff4d1f9fca347c84b54f5902e53d29fed07110a24f8428193fd10a620443ac8fcb1cee1e8a9fec83f20e221449fe9397278221044288503109255b401d93e10f4619ec811884b094219dc15982a105464cfc26a8f3b1bb63d5c75990b5109d4ff6425884110a241c428188492ada20fc01d95210e7a1cb4394912d0e9a19e433d902305464ff47c188430af239749e58ef7108a528469953fd94723a4c8c094c9109220fc420885120e2140cab6803b2a421cf4396874d138e3a1c9fe94c7152a1ca433d902326ee))) (q (q (ReplayFast.packedGroup 6 0x2124800884f0706405c15a82b307460c9427b8f7910861814ab0804f0296345c7fe928b02960ad415c82b3064a0c7414d90e11b9e56046ac83e707d6456403c944110894a2e06e80e91d663564a51841b20be0feca2088449d8f0dec20d841f20ea3ff492f8e27856a013ca518e271d46350c0c28ec72165389ea1b94411089497e02783a32afa3824a1b9441108956067598e0900ea4eda8a3c8430c0a451c9e0809b20ad451e42186052ac2013c42790010746451cac091471086466c39c86052ac2013c4279001074604d471d8d172482558c7fe8ef701d203ac355925f1e8e41f46ae91bf07de3c447598e191d82389c1f394a3251635dc85993231dd9497e07580e91dee38ec09a919b0c0a41f46ae8f111d6638647138e3b026a052c192925f264654d2ac0c4f72482558cac080d3237e0fbcabf5581809e0c941d192412ac6034cabe8d5d1d6555fe3dc87390c0a1aac6ae8eb31c32350c76084570aa63f041c28107216555f66a190b11a7a3b1e69a81789c4f389c20d905f0f723b1c7c9947ca28f44b4355927e9b9b1aac6e68ed510a1497e1928d570c0a0c946f283631f8e497a6abcd5721ad497e92f8844aa6b435c8588351251535766ae8f469a87350c69d8178a9a73b34a0f5241a482534aab0c4a12ac2107c421860529c95586250884f064a0e8c42191a11e51558e0278f4f2ac603727e6cf811abb357483e518b9e2241f26aad07d281635549ab540b81b241f468a8d551b9d4a1e04c90ba9e531aac1bd95051e514846422822910924f0499f883f1c263de480b94371b9e0ad4751807902263f941fc91589f9718747e554ab894252aa7b9cf5322e93de61bf82b7202d3ef696d8fbd24fe405a74ad12d1c61436e09a91c902f14eb6a078e04a10b1aac6fd4db790921ce44218747299a210c2b68605109247ac3208db7210a4eb486d503fa07e51f29bfc67b04f24dfc398508d8aa642327c9c7071f254bae40e92eaa37b38d479d4d19a5b63ef48494ee390a615ec77154e190a615ec7f0c7f920dd400680088530d5e21444088fe110853d0e03c8f5c9f271c0c75f84571f253f86429857b1fc14a5603c8dcea9a7558c06c53ad8a224484748869f247d3546080810f28054006275900104f2212439c867b0d561cc43a6804f225a0e8c4278325108620fc6a88605275a08a4699807920a6373c8e581a1022a534c89553ad90864004355827910921ce433d8731225a1d3402793ad27824a549208ef72ad22142a69c1791ab74c8c2ab943aa52b210ca208844aa43071c96d4d17829641d29cfc37b02965392800d001064a213a6e9d12d1da9400627b9001083e210c79b884f1ba622941258251107e4e7c68b92c30ada15dc2bc88452a42210c2bc860528d954869d288450452369c0278251049622943558f37074654847029295225612949ee81011c6244b46ad4d178d56107c4218605260a41d46c28f5b21d23ff42518da71a2e534c94a8f4322421314a904d17883e210ca208844a73f213c6e982510496229480086ab083e210c9cf8d17258615b42bb857929c24c8c8958d191b4e08a49ab95211c09538642190010d56213c6e9939f1a2e15e42bb856d04a2092c452841f0c0a0e8ca7085790c0a51b2a70c04f1b4e08a4a7082290d56051c6e793572a415386a7080972a4153861258e05239a0454a7054cd89464f2a9d2c229009e0e8c9e09357225604049ee8e31225a42d49bb907ca52b381470893dd0f2a381c99488509a33210c2bc860528d95386844855702f1345e128824b114a107c4218605260a41d47ad90e91ffa128c6d394d31a2e4c8c262952129c2381268bcda71ffa094412591211e86373c8e68d16aa43013ca1b8415083601e40d193b71a6603a40758eb32a42346408992951e71345e29990889e8701e40d193b71d66073c77054d3a882210a9cfd001083e210ca2088449ba721243dc90010d5621246fd804f108620fc39c841508363cdc1d18dd32002210c20f94409ba721141148dd3258615dc2bc8f912a42436c3948f4727824e7c6ad83f9039a534a6e9c6ab109237ec421919b107e1ce420a841f0836181479b930520ea43a42518dd3098a3e44a9090db0e623d1c3a3874b0d4e4e7c30a8f429ba7210c302841f20ea4c14424919b107e105420d8f37074644846e986ab109237ec39c867124fe436ca8d90b50e8e1d2c3538f43273d373689090891b6a373268cc845016e02cc96e8faf039a3b826fdc74d0942413a800c83f0746213c80088a506f6052c1258dcf1c1e13dc42186051e6e37ec68c8d171a2a51b49d28795299a46f4114811328824a529d2c8430c0a0e8c42784f7200222941bd814b0496373c7078dfb28da013c9068d151a2e1aac79b93a5237a08a40898d33225a3a5426293dd1c624cfc7bc8850a74b0dec0a588432882211294acfe51dc20ee46a28d3f215d3a5668a8d191f8e3f9477083b91a8a34fc8574fc79b6a3f1a6fdc84f07464004452837b0296092c6fd8dcf1c1e051c27b88430c0a3cdc74a879528da013c9ab929529993a5642783a3200222941bd814b049637ec6e78e0f028e13dc42186051e6e51b402793571d2a131494a93a49d2b092c1d188a506f6051c9ab814b1b9e0954355920d10863cdc6da8fc7108a3a548de8079034638647b990c6a99b0dec0a584f71086) (ReplayFast.packedGroup 6 0x15ec1e993031b121c8c20f88470946129477b8ead00f21bd44228dd9267e134c77485e91c9e50826c4d40d109a1fe499b8850a607213c1c2841f108e212c1e883bd07a6105420d88b3260620fca06884d1b12214269bc41f108e20fc42583bd07a622cc33d83611a6e107c423867b10960a0c1b08e2707a20ef420a841b11664c0ca2a8e049a6f5154829940d109a36244285455a8aa213a981c83f278201d468993031b122142981c84d1e464404185955321ae35ac6c08d411c1200d498180451a6e082442e8d771d6642a2a5bc83f013200bc42e9311296d3efe6938fbe9c4f107c1de8e271086512c4238cf319e2212c829885121321294a3650998d7a213441f9019209e1d1c3a588470af6415c300885110221af484c88d70ce21d64a179034a133211c2bd850320c140d680887f29d6b122426c93750b2e1722a36c57b1c264cfc251876328d9512e713884d049a213a6aad2590392074442e5211908e180430990eaaac31854311900a9f773acc7dd5315908e15ec82b932f1f4e4c52713c8510d6a107c42394d1108551b6abe93231f7155f626a9242a08b312461f8c51287a31a482250219f4e181481088409dfb3bf472ac8f30f493a46748869d1ca951d69ee94749f3b211c1008f9c9f27479ca0287cb10a1502e2b794f09eeb4c047ba5267951e4bf45559266a717211c100938a9a87346c69090d09a4b34ac69290d0a0fb095417b4f29a8ee45745299529152244ccaac8842a4d749ac420529590824006275928ca12b15e483252159dee1beaaa4d1372a9137ae9048e9ea6172a7498554cfa99e3172aa2c0792a8942968528840a5d7094c8e44db7938e4ab498650718e9a41c298dd31b209a2102a4dcef7096e0362691c8530b0e348a856d0ad262a526a86cc8530d7a3f0aa23c8531022511a6bacd751091356e8f6838b06f5345e4218d1723ce3b8c192884e9a2f210c4288d1710a61ad4a704d179a2e09e44248843107e181414083a30d5637ec9bf912d009e213c6ad8d1704f221243558dfb009e1ce433d872927824dfc3a58747225a2144421919b107e18142b6881d21b23a4489084c7098a36dc99f92412ac619043298ef701da4bac37c8deb0f7a145490a900a9ab721141148d3300f2414c6e791cb022a068427581791ab6435290ac613220936de3a585131b6d3a4691f869f1ca943662b6860510921ce486c86410c864cfc2628e912242115c91f87bd24293f2e2508fca9ac3358484a4d179a2e214c42188510d5e538268bc83f1a2e213c192900107464a54794804f108618142b685770af22114114907d0746213c68b92951e52013c421856d108a08a42bc85770c0a0c9480087b92336350c35c8f910e721ca439893c10bda4cfc896874b286e1904a058d5d1c32044c86d8f9328d20fbcabe4d438ada211411485790aee013c19283a3228e3e4435587390e521cc49e0912d1eae357407480eb0226350c0bc81871a7a51b283ec6ab10923de41c184f7202e0dec9ee841b083e41f4114804f278250dc7518e272af941f674a951f20c641f49bb8d430a6638bc859546da94642c26aec0dd1aba3aca794d2951a2e213c19283a3108618142bc8f29083e13dca3652959a2e4b0c427832520024a544248383202e0ae415995612422210c2b6857b0aee15e442282291aaa4f0499f944b286e384c1dd83b91c12373c0898eb4a897484468b88430ada21141149295109240044278383202e0acc15c8325278250dc6ac8e089aab2114114804f074635549ee8e949aab051c6aa5211aac2345c250874d2736210c2bb857927b9558694a88492002213c1c19017056a3de40a58e3b1a2e4b0c19283a32ac2052c68b8e3b108615e4302946caac3210c302856d0aee55841f383eb228e4844a51931120c60de42bc856d108a15dc3558229009e405c424944b27ba547c7188e95206a41f47ab81ab26ee02b484c5561908615b442285790aee15ec02788490706405c7bc92c3064a3bcc83583fb07f210549889561053643846e793a51e8555862b688450452013c1d1907d1ab24dda8a3c56d108a106c1fd944aa52b1ce468b9085009e210c2b685770af221147c882290d561ca439893c1267e44b406c8e132529345e41f88430c0a345c9e0809b29c9345e27b8d17228e210c3029561109e0c9480083a324be345c42186052ac2013c427832520020e8cabf91470d7244b493f557fa482558c069940b1d6655f48df83ef2afd497e4248383202e0dec15982b9083e0eec83a8ffd24bd502e02783a31ab9345e8a388430c0a5584027884f20020e8c71d8d171ffa502c4248f790706405c15a8fc707760ee41f383eb20be213ca0588490706451c7e383eb07ce0ee41df91bf2002405c15a8f791086468471d81350d721814ab0912d063a3ef48ac93111dee34546e78e13267e13148398dcd20121e546a69421284e517a82fd05f28013f1eab081350296502c4249001109e0e0c80b82b9056638ec42186051a2e3ff48d083251ab239f47519581264650dc6e788451c263f1c99f91210b621e549f14ec786920d3c988540b9086451c35c83a32ac238ec3028d171ffa013ca05912d24fd451e4218605109e0c941d1914710920e0c27b8ec727824c149cf4ec7a28e2124800884f0706405c15c82b307460c9427b8f7910861814ab08ec7228e)) (q (ReplayFast.packedGroup 6 0x4cc4702883f26ae1af41de88b30cda3e14428884f19f2094c85891350ca64cca7c2ce091d663e1485f92b720fd490e427884109d6384c126924321ae14b46f29088a7634c7c8804ed3908e13ac7908ed3267e483c42154b7883e211c69b884109d634d4424883f1ec21af41e883bd07920f4c4598843296e4ec42bd8d850c0a36a4a20932f1dee4c149a68845094638d479c92431c2619b49c6881110a14e369c687f3109e2144a288ed91e6e3e948968f231a7635ac862507fa29a4312839ceef259241ca69ac3bd292a3d8641f8f611a6a22cc1de83d11a6e210435e907f1086107c423857b1f1e4c547048e151d66357c99893571cce463410990eb0c0a10548678311006e4d7469f90c11dde3aecab690732216381475e8d470fb635248008dc4a19f21246af8f6126624d5c7c7841f077a0f4469b88410d7a41fc8758d35108e210c302857b09d64e748d7928d1dda21147fe90cf083e211c69b884110864cbc2518605273a21142758d5f1ec24cc49ab8d351f1e0ef41e886bd20fe43ac2bd887b1e72212c8298d67218a4534a1c8f90a19f433c7778ebb20e6442c3ed8d64a62b4c547918d6b216e0d846b34dc59c123acc02080dd1b8a038a6b2c84b20a6359c7048eb31e0a4edc6e2d12d1dee1bec7758dc4a19f3ce486791011c0a35947048f8523853d8620f8d37108243ac42388430c0a15ec41f84eb273a46bc98288451ffa50dc42554c1845250da9d8c8470c0a4e749d894b69f1f107c69b884121d6210c7c793c1107e530442588470af63d8442294371ffa46baa60c41f1f1e20fc9e0835d06d60db469a88431a6e210483f8d5f07a20ef41e988b326623ba470494c11c0a503403c9441108952de42386050af64e748d78ffd21393ba698a8f231ad642da98ac253109d3e3e69b8841083e211c42186050af6415a875c847108618142bd84a129c934fe1c1884e9a6b0f2469a841f1a6e210442183d31a7e211c2bd934ca6df213c12a8d589ec32054423858727c2214427584d91ec24dba862ceb31a6e210420f93311c1238147c28041218a3d5c7d390eaa0271d3476c50eba73a21129adceef26b6210a83fc41f108e210c9c6881110a1357e6af8e131a6e210420f88510fc2211c2758eb9267e4cbc421536f908e53c499e861b26dd357e20f88471abe15ec4214d5f8d7a1fcc40888509a6f34dc4214d67aa023c8c6b38d5f20fd389e03892f89a6f212c69b8f37083e211c2bd8e2707a20ef41e483d3082a106c459883f21d6404c7c7884d262a38d47748e2700da01c4a5b4ee9909e0e1412a88491dd247b49d68e11266234b499d90af26f601dc4288ed10d7a211c2bd933d0c3606cca1b93c120ae3ad49a44ed19da23ff446b9437213a4c146958fa70c0a433c05790549da3211c2bd8ed123e6365c281936ea6f703944248f37108e15ec4229441267a186c8528ff522264dec6bc8ef70ba63e4488d82dd1b020be497c885d27823bfc1048d4b031e415c9b387470e96415406d86071d2238f47cc923f210237d42a153159f1e2134459841f107e389c1e883d3262a47b49d694bb109d47ce35e93489dd3503479c8ef7108a186c7745315908e01b4a068f391dee3c044284f8f883e34dc809883f1c4e0f241e988510ff21af479b884710224e3442787630ec24cfc7c783851e6e211c2bd803b04aa094498a91ed23e6504c04b8ffd108a01e49db8fe5213a34e47594f8f90921ce47c7904f1cba11ec99a5315908e15ec82b8fa7265e1fe4a58931526ae3acc80493392495404e423857b0a06449aa5bd331275943ae875883f1a6e107c71383bd07a6105420d88b310a21af479b8847109e52dc35e936920262122a5bd4b70af6213c1c286bd1c22472c0818845205e1af48278671094a128ca28933ea05f212480792b4a96f4d5c80988490ce21cc48da8739109a094ca5b902f275952de9ab804f108e15ec40886bd07461d64a5b87f31dee519c33b9328a96f4d5c9df80eb108e213c1c288110eb23acc9c68107109a42bca06834b06a252da817c06d281a035497c5013a9a2404aa5bd4b71c0943ae1d1883f1a6e3cdc20f88470af6389c1e9912d0d7a1d34027954710a2204442790eb083e214442783850e9a1d2c3a3912d107e34dc79b83d1077a105420d88b31c224cc48e58103108a1d64408804f0d7a211c2bd9343271a403c426884900e219c4994933f24224c7c80890cf1c42348417c8301205e34ca875d3570eb24e343f9884d04aa2124338932928ce3bdca0693ada0a64eb2a33c8470af6519c7fe82291fea442442284d70b324cfc875546781ba34747808eb30226436a817c21d10b934de4258d37205e2134a33883ea05f34dc8da884b1c4e0f441de883f28ce4404693806d2662414ca078e04a8cf1ad49b6946726fd34de35e88b3083e212c69b8729205e213c41f83bd070a51543968e2707a20f4c86383d307a2389c45983bd109e0e14a2a93571096503c702923b2aa6435c6a0841f108e15ec20a841b1d5a01e468988450e961d1c908879d0fe64e34808884d1e464404710830b1ad6360470491dd10b9431ea0793571c0a211c2bd940d218e213477787f921be1e7437587f2a47701d491d4d379096389c1de88b3107e34dca0793031c0a3626427838528a94c0e45983bd109e0e1486b9323083e211c41f84a3094a) (q (ReplayFast.packedGroup 6 0x47a66c78f9123d13ade22e85531d6d52a642094a924d9535e3c894d6a4034b0c0ce9200a4cb487475f92651c154a063ad9280a71b19c485f534d9ffa0894923507f8c0a4e5ca734f75814200c47ba52b7908e13dc85f84a10cee19e46c050bf89ee3952809c48b103a404a999d3b11ffe535433c8e54a7631d6c33b87aca9ab3ffc7c187aaa233214c1fd8853083a067488c527ba4f6535498d52d99c8e0f92735c6bd2081452e33b86792295349627687cb0f555286a5093109da706749c1c843150a4e0a877c20521dd520e41f80e5290549b642084ed251249b278ed0591c2a488aabac6ab2ae93c267fe861b1e115546aa88850a64b1cdc91f5551aaa2214c2f985eb0be23ba441f84a3094a37bc7c188451e36120c3e59324aaa320fc77485f10bd617ccaa88def0f963c729a5cecd288d55462f88759288d4096422881d204952ce4228a9b207652ca774cee910a14af695e8ea69dd3213c7749551034e069420f8385064a212c7c2d05320055546774841f2aa220faa5dce05209652ea889c84509ae507c2ce91129dd317c42518853094a3b34a234d6582f6041c0b64fb9909e09347dc4e4584a639148694d3b8f963982740d4151caa0e0c42751919a2e46444204dc5a0963522820c8112082237483b5243a76648869108bdaa6b74b0c9b551e989ea47a2839c7270e624f048da8e26a96f0fbc4274f1f9a2e2102713c83f1d66389c704506d9082041c0bd90a4a9bb51dca6e52e1a5c252744204f55903e21429fdd3fb1e6e42f2898c84904f244c271fce3f14ba46047498a39146e225452f4f2990a2211441083fe9f47213c7d187c09a3309e468c5549aa92210aabecd912af94dde14f9376a2c345844264dd19ba2211a89cd30922713c666c88f18a6134c247944f7599da3dd2a69cd9129a54e76984939ca8a3365ca2852ed864a479c9768f54a8cb15cc2b69464a22f1814421554daa9a211a7bcc2791ef135466758d50a32309e48c85513862a544a909c6b1242553d63e894f4a5d34ba442352818d5a4a02a68c6af29a1500e67594029e9b214c7a69116a0f7214c83d88f120d94e4e9c98844a3e747cc4234f39859e3ce275cc4fd1d714b0636592c09e9721147a59112a9373ff4a4d518ba25a462a7adcf5b108d503e141940ea3771ac48dd4d939b263c7a911d223179d358e6b19566a0cf211c0ce9066a083410442950bb99f233d498d546fa82a39528fcc7c523f151a6a34884c9a1b42bc68690a29e7f404479f54f1907e039403592f8a86350c442350a7a14e210278ccf1929e138a61c18e289ae739d45ec8bdb206e2e9c8d1520f908e13dc9074d81a41e211a767ce1920b15376a6e951ca0df41bc4294fa590221bfa8f5c84723d6483a69acd37064a483284dcd2b1a42426a911cbd1274e488a948c13510813dae7b588509a1b34349484f61866e041c19a8f231a4e4c3a847c38b211d54163559504a66300dc85c51f3a0c6236c8304e559caa1e9aa91c8410716548a9e2c8471c8e4f1491c520ba416381279cc06d1e71523e4248383291d4786422923f0ada4782930c4f724c14346a94904d2acd47c609f8505108d54765258841146e4134a8e4f6b8eba1f2c7b553058e1e1c5c42f52c18b164b0269bc41f108e34dc2bd8842aa03212442595010566405a7abc7cb0eb24d4a8afd1432352457c893d037174d34de20f8d371082211c41f86bd07a2210c6c2932f0946449c7ab9127083e211c69b884110864cbc2518d850d7a0f441de930510a23b3499b8f4123e21fe486891f29eaf21247d6933710a1434679b90d0a60b21343fc933710a1449e4218851109e107c4238d37108213ac893884b107e18149828f571ffa5104422943726624cbc2518d850d7a0f441de8415083622cc76693371e821fe499f884d1c263d848f88d3526463ce44248e0523e63e440258f371f4a3b3c86b8d81229a35cca374eb98b1a3ae27abc8470af646ba787c83f006e039c8605559aab2210a9cecf2924614b26427824b1cf94d069a080e2a3e3107c69b88410d7a34d44248847107e210c2bd91f11ec21314038933100da4b2499183bd1166212c9ce8d35083e34dc420884710921af4421857b1c4a3d84262936709463e44a8d873709d646bc30a8f0f083e211c2bd8d37108246bc311861509d61cdc2628f91285e4042787c7f3285e3c3a9ced053108e15ec6c2883f09d64e749979305108a128c99f8e131c0a012c7ab80b321760d8c86b8f3723e6214269acf6126460ef4a4a4f619ec21af469b884107a20ef41e483d3083e211c459883f1a6a2124a5b8eef259201c40369331108615ec42790731b0a47c49ad910b0fb613ac77691af265e4a3425192431c0a211c2bd91af1ffa4e7442284eb260a3714423932f09464e7442284eb0af636140e788511d023d048f98d3b1f4937166e28d6506ba3ba28f8c8470942413c25d91f0a96f52dc69a8849107e1af469b884107a20ef41e9841f108e21447c288471a564d2c7698d991b2e364c33691f325023cdc6924ed39da6129433987289f0b3e14a068f391cd53e1620f83bd07a234dc42086bd1ec234d4424884f10a23e144238e13049a3b4c25292d90ce64ec27c2d4b711664cc47028f851c1a351476990b11b32365c79b91f29f0b4cc4428841f1a6e210469a88491ec238147068ed31022) (ReplayFast.packedGroup 6 0x15ec421529990920e0c7668f37064a4cdca0b86d5109a0c446e2520b9c0a4f449054dc5909a21246ac94911b8a4a648694f1f8c0a210a906d20d1e3d4d0606e912d2681505e8df94171d6a2132930c67b1de249844244ea19d424c2a79ec84904aa4dc26d7c75927ea3aeca4b87cb0a0619ec6d788490f56505425186bd27ba1c8c390858d1d723cf4991884f26324f3c889833326e22134a688842a22742cc12a884d29a2210a98cc849201e210a9a1c04f2a89342e6d08d9b27d94fd69fa884d0d5e204470784a51d9a342c42153f590864fd440886bd1e7221143ac9343094a4c649e091131e722114a6894b700da33a46778ea71e263cdc880831110923c043ac86bd26861fdc3fa858719e233a4723850328193c067808e50a227444c99f540da4963b24300861320e94fd679c884519d233bc98c875900da3a9c40893f51dee50341e1884329a2129435e934322264cfc7898f3727ae44029facf391c1e20449fa8e49108a161c3ac86bd267e4d0c26b94d32222167442153d7a36a1cc2889c8450b0e1d64285861b22254c663ac806d19d233bc7538e0f10221af433893dd1092163418887f32632210a821c7b32085478630991e0a5d721044278103025e515497590a4a7e746949f954bba3da52ea882c60d22094f2e86992990df53c6604d8221286d452e3ce914a9c9f4bfc9b5545181363c127bec6ad1ef93c4e6cc8f1328a13bb6420928909d618149468e0b08ae3bb47e093231bca435aa93c841049e0e2ca934e999c7a00ec8435221974e46949104d6d8ada18046b650e788fa173c38490e69ecb026c7598f64aacb55945b58e98a5834b0c9608845033a211c4218e4f1e324f2c4284f1990821814a7253cb909e4b04422819d108e210c41f867b0ce2471ca68884c9c9f20fc9608845033a211c727884110a2213c421867b0ce2471ca68884c9c9f4b04422819d108e128c42193dd1e822142960d2c1108e20fc33d86710cf219dc72784a31086483c42093cb109a471c4274e4fa582211c9cc92c30c3641d442188470cf24e6433b93dd1c9e3c642d093d6a58320fc1e983d7079a0f541e18843258219c442493e525b2383477353e590a2384c9608843107e4b0c33d867927ca4a9c9d7884ca5834b04365884307ae069c0d292bf1c0a0f5433d951110a14b063388848a3b31c8c37a5511902613643ac910d0f962134a8891d8a57f210c41f83d707864afc96095191dde213433888490622440412a884ea57f210c0ce8a9b136e51dc8ae91811cf640ec8b38a8515262aa455f89c7107e4ab471690d11be645ac33d92bf146e4b84a5993cd22de21048268ced034e2f9472b81e902aa4c045648c6f1496541c3388e1f10922d5ca998b6b25aa376c81e8bb1298a2f248d3917b17be38dc7198bbb22862f6c9d98e8322be30fc62b91892089395e41f919f0ce22122773c67727ba393c4278e2b1dce3c64420932304020e5472b53af909e471c4204d8f9b2e363c6ca88470a064cfc9d75467a30251dc8ae502f9f4e1814834524b8f8a1ec43d74f019dee01e47804ee789a63b9a6d6cda51b594b565b592d4a2cb2dac425916f22e2459498352d5a79a2ddc96a5339a38e213a958c5070cf24ac27b3c13f1ecd4026723841f22514cd6525904d1bf934e6933952a9de72a149334fc59f8a22cc77954dda9ba4512a09c5030f961eba6fac65321fd3b3e76792229fd3271c41f92ad1fd14c169828bcea89f080c20b8399289d42068a692f8a2df45bc5b58b769d232a149335151a8ee4542841c7cb0a06420aa98d53124613b4e4238ac91da648c26feca532a5137cea958e9f1da62b1aa59c843150a482491894b3033a2b1a6ffcdff1be637f442f4d4ba7ba3e0c75d5355a6aa211a8fac61b23e93bfe424827f26e14d263ac94969d6b204435787f29da30854111885ca15b430486190ac9c5338a442450f990a243e447990fca6f72aa455f533ba0021cb435f93dca8531334a1451c394ba297c2ae856110bd35b630985fea4f7511493d51ff9092027c7db8ebd049247fa8a9cf550de941068208852aa172dac9e68b7722de4b547a994c9178e45ec8be918317ba38dc67b8c5518ce45547b48e972a16454c6318c51187a4ecc5ec8d6d178550e6a0a838b0f553bae245874d1dd5359e705921d09061722966c6bf259935b65af8d6ca0031cac47787289a8f2a14aa453c9a7ba3bec9e454db902e189c3e494da9f9343dc2f08fc89adb54bc5d75305a60a2f42815d489205635b2ab6c09b107d3aee28187cb0f454e363dc938c9a7f212412a9093291e51ba9aed41507061eaa867d0bf10a141ee8df83ef20f5471e42483110076471a875c38307460dea8c6c84d07e60c048694e67a02e20fa89ccf83283d3f6e1238fda9db715dc3ae8eda9d374b84542914528ee358c90488431d3644e4a4f8d6d1c364c6a9e1d3c31085550e39e90bca9730404a5c4e7f8cf239fa816ca5f14ba2ac4559949f0bbe40b289ac84f07de44d4aa18f0d020e3822aa1c84f04a6550a6afce09239200d49af4e859d0a214298ac20503f53e3e9369492a88f511c4284dc5909e4c5c4248383006201c46e2526da93e49b2a26c83f108233d467c8035215a5132862ccfd1c4d3b669e08726a95f4c8c26294aea75f186c9d75121839e4482936d03b1ada211470a94891c11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c80d551d958e51dc8ae9181138e4fd495690d12672527472c856d2a56379c970932d147137a6a3b915d2302292c52990d126722a546f48ac71cb254ac54292669bd351dc8ae91811496294c8688a95267237a49b488532a3a3fa494c8b571bde19c428190010d1639544284de9a0ee4e0c9684fe9a8ee45748c08a4b14a6434499c84a11fd2379c90492d0aa3b26dca3b915d2302292c52990d12672210451b951d0c0a41342758de715224b446f49559153a3f2c8994d9388ae1a343439160a267271c9569132aa9b4de46fd549da6725272a93ca53288a54a29b4d369108e15eca9384eb28ee45748c08ac7136e553499693f51b264344a4e5527a6d22b1c51c8e93230239ec5428a9322d23964a95926728ee559a69cd1691a7134468618d112a4e555aa4ece59293a54aa7b3c2011ecd4da69b4875910a1519ea338ac926722a5472c952b150a499a735d52b1cb14da604d9369150a39ac94c8b57219e400c961857b225248e45649467146e2a4c6c98e931e4d400e8b1884f200636a44e38e8722ba460454991691fa23b8c8ae93351dd247dc29f93529dc7499c96890cf027e080401d860507062a1404d8a8f270637bc82d8ee30332066c4268ebd06220954aa8829723ea2a745528abb2a7e212a801d1631592519c54991691cb254ac83b926704424b9c51b94771ac53f4654291631b52271c743915d23022a4c8b4904d146e358c933916b1d3e4824a3f8f7e9cd74a645ab9369219e107c73588509e4f4cd469ccd391cb1433e2768f218f7219c43d25369a6d251dcab35369a6d22b2451c8e9323024ce454a8e592a562a14933549d952a4bf29b4d29916ae4da44e392ad14723a4c8c08e872ace4ce442089b7293a48246f392d099e73a1c8ae4de7952a2a448135299a5322b1c7478d93230251dc8ae5299a5323a4c8c08e7b150a2a4c8b4916d24ce51dc6b15077908a2a6c81d937aa057039403880cca88b527c85d94452055534e2b68d9509e21314a6953218c0a15b48fa8f412642161c409933f1b5e1d8483b511784a2405a94cc84b2532445c51c8de7147233cc4298f21147228dc867947722b9433e99a92792a5255b433d8201007626dc9fa84a1219e472c42750cf9de23aa4426874d1c613c864228f211d0e271ca5588429e4345748688f211085379e6f390cf152a4ce48b68a8524cd379e6f3918128ee457288bcac91d1e445c73d9169150a2a4a94cca3928ee45748c08e7b25323c9c4258a371fa20e2c801929928ee45748c08e7b1c4a43448ae94169c4b2a548b48ef322d9400e429841f20060c944274f27a66a2a548b4916d25fa499c8138a87152215b451c860529ce12847f45117a30251dc8ae4d939cf645a45428a92a19f46048ae8e87138e52ac4214cf399e6210ca3b915d21a236a44db93f499e733cc86789c71b26271c743915d23022a547794d939d0e45b48ae8d9299e733cc6f3ca9526724bf48b64cf3a30251dc8ae4d93a3024ce673d8a9522d1433ea558842a82f28e44db93f51b52210a6b2c3951ac9348e3ac8d229fa34a6451c947722ba460473d8843150a1814549916922da499c8688f21153a2aa455f8ab115663f442eb941709424bec2bb857927ba433c718884d26722142a0bd0d122ba271c95689b71c59433e3a88749245e433a99cca39146e4e3499c4f218c0a15b4a7389b709424fd64e392ad1c594a66a3b915d230239ec5648e8f22d22a145494ea1a7ba1eba948cd1725213d6e7d382011eb544de89b8ea0a9e71814a79543ba8762102825c8af1e7a412a6d7c83f109e12846d74ecd9f724eb26d7cdaf108212942518ecd0d7a4a649fa8d9926514fd67038f4110854ca625193289b5f12942518ecd0d7a4a646d7884b27ea204479093ad1c224ca2790cecd1c26381c790957d266e505c9918fb9109a1fe44215329a67e4f749944d37a46a4d0294cc8110d7a4a6469b84a3094a3b3479b8daf064a364c25184a51d9a36bc4088cf31b321634abe941726460c9428194f50d7a379c79b90d7070a37944209117251215542a88f271c4a210a679cdaf27ea212c679850310221af46f384a3267e3e447098653275a370c42092890f723c7c3984d939f4a194c99f8f212afa505c99190d7070a343c420511790821af478f87310cfa445c7e04f1f90821a1478f8fc099e7204435e8de7094612947668f371b5e0c9442593f51c2233cc99f86531b26370c42683ef26163bb4421529d9c2e545a94cc4a3094a3b3479b8daf064a204494c87231a6e128c2528ecd1e6e384c3298d93109a36bc9fa884b064a0fbc985929d10814a6699f8f21282e55f499190d7070a21047a08842a61736249d64e7184f2373c8754d378946129476686bd1e6e36bc192884b1a6e4fd440893c110920e0c13c901705720acc738912d2616505c94c8e7d1ab24c8c7598eb91c26194c37c8ef701c2012c1518e051a5e0dea75cceb9267d39c6738884b10923cdc6d782790706405c15c86bd27ea46d438f90bd0062482c79b884907060c94366884d07de3712905cfa51e22194c99f8e11241539c642588491e6e36bc13c8383202e0acc15c85030d7a129425193f5102239c494c8f211bae1cc2738c8110d7a379c42484a3094a3b3479b83251f4a3b54329933f1e42505c7388e7d1ab2192c9918e092332534c70b8e6ea617) (ReplayFast.packedGroup 6 0x54466d18da528553a365aa92ef1d1a376a6f9ca8522893a466a38e911be54afe099919ea65b453c9968a38a94b212401d831104aa471c45494a49b8f21142b684830b9e371a6c2cd85241d35c66b89230a75f55945d74d3d94a634f28fdc845103a47ea953d23f1e953b9e098813723e547060ce956d23814b6679c93aca7cb15ec4294e7d953a39f2a1eccf31bd6537c93c8841146e453ca1e53d78bde1e8a728c4f723e55036a6f903b1ff553ae3ad946aa9bf5454a6f4e019c0253aa678c84d07de4e1a780cd6b2aa53c4ea928ddaaaf7214c1f7957aa1d34f04ab690e89a5334a47984e9fa88a453c55254df953a2a94a6f8e9e99df526c9c954b784aa0fbc6935113aab24c66426831100da4402737cd6f25a5466633d8ebaa88b5164a229230a19f2d7c86753179092213c802815d262d4e1e426884904aa4334a478e291a4e4e1a73ed5151cf9375ea8a8d709bdb0bfc98d50cfa672433aa1eca9d154a21147fd8e9f288a537e542950ea3130d2442e5455865a51529d9c61d1a3d4336426825507de4332880c84d04aa0fbc8804e75aada2b1a9f9c61f0c2636c28bdc4c52af93716ab693c129c94b8e0ce92e2a82f213c9e790b6a11f423c4244d03a3ce14241ba87a29a0b1abc3f9520b82aa050c420814f146e3a4c99a8e3b149645446ac8ac71a8e5324a95920b16ae2d7c99c8849109640f49de916f1cf645a48b593071e4e34146819417108e210c302901d1b8a2e945d78bc922f62134428945b193630d45f2917d1dc654cc8d293f317be39d49d98cf7187a315c942918929be50f45dd90371bd937164278d75107d482e0aa8143108221447068843108e18146878eb9272e15e497a545ba8b6211a75ccf831a1d532697e926728822a1a969cdf725a653226acd04d2a2a4134563884328822a7473ecaa524614d2e991943aa0bb115c82e4dc38d563b02a0bc1551c1a38eca0b8dc326962142776d12d1e093c7e12a82969b87055442988470af6210aa0bc1550286210442386051085511e8f394469c4b2d845b58e1f16e62ebc6ed8bc922f645fc81b8bdca697211c9a584a321d1407642384a1203941be6d7906eaa7f21041c2906ca3eb19ec8968726a6a719ec8da8728a15305fc02390a89dd341dc5439266aacf2d7cab352099f324822771c83f255a26dc4e38ac71082413451b88432af2510454e50eb864a43aa7e8ce071c92507a98ac417262947c601d831904160332895cf351acd4a564208605252933ae67591d52255404670e9010a4432d8474653f3a7e648829fcc7c927f141a64238ef5112641a271dce3b23e22102a15d42b109240f44254e4b9c96212a793d5572989400ea3b933514715276525949ca4f749eca8750cfa992555e5b58b72a26701e40278eb3012e3d727e5c4a127a555667ba8e049fd321241c18f90a22f21241599116a047212496d90229f23212415982512045421e20f832506f544e633c913927b9371e884853b220d46e6991884f07de5252a6bc85121fa535c8dc5477a8ee54a4a638dc722a148c6542884328b248c481d8a9d2a1d52162b6932ca4e749cc7e9545b9b5e516a781c3f907f64b6a69ed529258e3a1aa91d5231a7a4d62904c04f0a8152b6a56909ea1a33afca3e4deb9a8e4bf26f3c21b039201dc84e52d1a1ee1c543888e0aa1633bdc2448845044206747f250afa15e2294858530fa922355c9875383954a3fea743ce872a52531c6e38e9ca93b33cc52994c7266a28e474e4d39a29e54548268a38a2c7458c69c4e6ba292351c8b490771cd53dfe8a48d4722d24bf473553c98cf64f22716ccf31c5953265c794c89bb72e3c6ed54c5971e53128b7cb8d1bb54f369e6916ea6734f345bc5307a60e45baab3d30716f13a7e55e8e9ea4632af49184e3f9c7e2a4a9face3f152939ee71f8e7aa30346045494d47a3022a528a4d1811cf54b869709148a28b4b848a2514fa5c22a42a3bd477229d4576a3b915c9d0f3a1c8a74d199a3221226afc1311abd4c269848d46a0ff15b483f5025a04a21429a5d34b10a543ae13c90ea9c8b39144265549a6125522abecd992af9358e27586150c0617fa8f4c6b522194c4e9898848a9af535c4284f7584f63dd26c8cd9123d14b9e97388469a47348c42954f3a9e6211a873c48321cd3f167e28852a89f0c3ca2752cd8e9a4b32940c66f25013de67bc88489aa305146a852138ae2484a6d6cd9d1b5937a6a3b915d230237a46b1927927ea28e4ab393391efe5274ab68de9293a358c9b4885325322d5c9c1819d2382107c33884a10a06214472a868b20014e0e9fa947722ba4604ab38a95267241dc9c192d09eff51fc7bf8de71bd645aa9fad3f51ac652749b4885325322d5c8688def271a2142868d4ab10894fd66b1949d136e51dc8ae918126d2214c94c8b5727ea434454a920920ee37bc9c68850a4134da44298de9293a358c4db947722ba46049fa90d12672089404d813104024a645ab916b1be607ec20f938d10a1358e4db947722ba460451b8d6326724824420929916ae1814781856d153a51dc51b8d6322ba460499c8a9525fa4b44a42949d0bde15e42bb85f1210e3e42904c9c7255a4b846f3920925a13e467c89000a10f1a3434590869e07210431084a123ed52764db951d28ee5274ab3860509d63c0aa4ed47722ba4604563949d0ada)) (q (ReplayFast.packedGroup 6 0x4dbc77f935510960e8c13c84f7270e352416782cd1d4e373c73891d5022a421c83183c727654d56a558844a8274c4c8d088530c0a504c20f9354a827504c8d09313109e2134a3886c11bf5504e98994ab10894c4e429884f23420c9442683ef0c0a212c0279313109a214c8d0884b2826214488a857928c613ac3028d0f256e3e0c8e08d910a6a33aaa31d1150af2213c42688532342214419283ef28c64ada989c84906220e0c12a949526de369c13c9313270e352475982cf059a3a9c0388e711a5a34c486983c71a5634847a1856d213d4ade68792b70eb6394429e91eaa22b214c42694132342212c428911509d6213c30283250f724adca7291e3238214cca1d8fc1264638f48ef92871d4d4456427884d0c0a214c8d0941310a20c941f79115083e4adc82b4ceb859a50ec9918ceb1d4e1ee49438e3d1f814ade9cb8d0ea1334ed461e92859aee4a148aa924f21323c92a09c84510a21ee4338907f28254b1e9638dfc9f8f493c79252cba2f22f0c8be8f7525954406426831122014686427884d10a60fbc27b91a109421d34428938d10920c4412a8fc70d820b3c166939b109619ec33c8677256e4bc4a358d811d4e4dd470893dd090e4a5c7ac4fc7909e21348d08851271a212418884a109ee214c86694b72632212c7e394151caa19e433b946b1fd54a5e8f090d31c8a4a5a8d0c84f109a214c1f7860510a24e34424831104aa468403894b701ca434c3608d211096013c7a185770af215b49ee884504523d74699912d1db146864268851271a21241888853109e46844228f3920be1b04166884b1c9a19ec84893cf24c24bcc6c28ea2a0bf46844228853109a3ce454e8851271a212418889c719e613dc6378be50c0a213c8668a85109652945dd8a371d0e37ac5478aa51f8e505472a867b0cf219dc82f91e72105417e5d388491bd240f45b591711ea6213c426825506224bc4a8b94a510a6440477790cd108a08a41f78c4920be51ac4228b571092214c61a8e1929123feca398df722f245f48c191571e4a493c8aa8c67293238dc91e90591b6a4a8c99186bf0946419485794e31dee35147704f4389ee37147a180e2a12319dc33c867b271a213c16688451e72212412a831109ee0fbc3028d49282a3614751909125e63a6475391d52646131408a90d52ab64c049074d85909e181433c867728d64e34424937529ca4e5c84153759aa25562726c04f0452213479c884f271a212412a831109ee0fbc72a8de524c23f1c6a490d3115242e405580b31d7603749cb91f49f8f213c424825506220fbc7e351a1909e2134428938d1092095418884f710a60fbc302856d278e468416782cd10963934a0a8e550cf619dcaad937525e23614777955921a60cb46a8905e9c9b213442794a50c0a15b44248255062213dc1f792611a9240146ab88a9264642e47268037261e38248698e1b1dde442c2e79288a3434f1c2b6884f109a4e344248255062213dc1f79101219a4c64777884b26ea39546f28fc6a0bf3a8c70490911ad638f49ef4fc7a4c24c3c9b8c037057242e2930c84904aa479c19693cf24c24dc29bad55b26ea4f7292fd25f21a549fe5e18d9d1e5955fe74392c71c59497e6908f43276d4b2e8c18e3725954ade424937119d2505495b546d987a51b27a1cf6f1ffa41d29d2ccf7259548968ab923d244a3c9281ace97247a4896912924ea8db30d46bb928522aa493c74b90999ed2512e6249186a30b4ed48aa8c3d250939ce61e8d769ea32f647a854c794a6531a897d12f1ce546ae8d58c6499ef33dc8c24d7799ee315a7bacbc917bd45e65e39178a2cf2f1c5ef5149a292459a73dce7b22cd45a673d9168a2af326c8ab515b9936456a927cc9b249d37c63938df10e5140ce8968ffd2065478677790649c07380c8f04df59bea381a7e8cf831fa145ee2bb917aa4c3414c9304d5f9abe21026b2c1311ac952dea5b884ca5c74b8c4225447864a511aa8ed51d108d55f66ca957ca28710648a15513882a544a96ad2d5108d379e6f38844a15f42bc4275485a90a211a970d14f25c133a66748f749b2312946c84e6f9cde212a8a7d477229d3a7e4e38a371d0e21044db947f1d3d344ea428d12a843181c3da93ea9bb3039c0219340aa5326dc8a7536189124f52780cf0126c138b67169528a60753349ee53b39ffa4eca8eecf5322ed3c7e1ca8f1e9a2728e4a3b4ead8c0a5392953c8450ada4a9a8f5cd9123d5470620f91c09a830e8c8008731278244b49a190531ab948ee25093c1286d463675192db00e246326aed12d1ab94a1e027814f05064a1a994c4a526f24ca2863c74d094246ec9ee8e30a08b12843a6850b0f4214349bc87269d074c3c86651e1a3c22112a40c84910820e547c89480a8ab51544275383908a2a6c81d93829dff212412a8efea2870e041fa831521dd5206a408e0899d70cc46754d4f9092025c9ab8ebd1a9e42f293dd27b2925544e1c49512a7032a149c051a79472271c7438a85151e2b1ca3f8d70aa43548475152d58a064072854c84110920e5488b906d007642a4751927701764792742c7cb1d09555eaab8ddaaa0f0ae47f74e579d764e5c9744ced89ee1edc72a50a99d4642a470454b3a94a213aa97d49316c254ba6b2c20100763592725ce0f27b936b65598dad156133fe67f8cfd1c9536766cd8d9d2855) (ReplayFast.packedGroup 6 0x1d1c91f881d0ada13dc35591e31ada4fcc764900b21ee1be43b5876f28094426420885122124f0c251939722f6556a9e1cf0110822144884926109ee181433c867728d643a4425938d109240f46f48b6b22e219ec5f2930317762d5ca68804f138e28dc74392ad18de40dc3558c35109e1cb46c091e3136e51fc39e8ce9287a51cca65917522fa4f0c77b949b1eba0c7418d80e701d23124a8b918322ae3c94927915518ce526471b923d1bee2e941f78f39220e4f3c73c909107f244729e1c6050d56397476a93dd0d9e1b449e152618cf219dca6693d4a2132f94425930317762104428938d109240f46f48b571e02534402789c7146e3a1c9568c6f206e1aac61a884f1db242fc71887311bca26dca3f93970e7a50145b591711eee50f4a3994cb22ea45f48848ef71eba039ca8b8c492306455c792924f22aa319ca4c8e37247a37dc5d28f3924c246649205109a72e1aac76a86cd26524f8c3ba8777280d3dde71884a3278e3dda883c84f24c2490642783ef1a914c0e428884b009e210427b86051e0221142b694cd103a4f1c874930319da42fc3d98f77225a1d1c3a59241247e3bdc88391091c064fcc764900b21ee1dc43b694049eef1aac7188731094a4e5c99f8df50ca61b347bb4f01909e3c048d09447064a4f928d0d1a11e02213c42891e710822134425949729493c064288d231e024684420884b109a213ca52946f23f247046fd86bf0d7647bc80e4f01a8de1d3425091a110822134427884b294a19c49cd8f01200246d4694956d25a93c068d08841109e21344288d2307de51bc250874d10965294338939b1e0237ec35f86bb1c923954a0a8d5f28de4684420813125a9357e8368d5f25a951be8fc91a110822134427884b294a2144a378385281e19c486d8229009e529403b923b1a664d9c42991cb26ad436e86d92eb1a45436e42591a1108251bc09a884f2a7e47e4899940f07460e14114804f10a2213486d92771c120454104820b1fde4eb47c282bf0586093469183ef1d4e106ca0b95031e4551be8d091f9109608a40278841109a213ca5288510ce2348c1f791cb1e724d5ca3782531e02554c1668ea71ad636fc70692a1263e4e5ca4b531f8d8219c4800931f23ea434c6998eef1dee4f8484a9395208e3e0c6fa8683276151be4268851109e4684420884b294a51bc9cb9496a8df21348d088511096210442794a50ce2348ca3791a110822134427884b294a19c48008851026e395434494151dce04bc09991f907de3ce47538dbf1c2609346ab934f1d6647f42bb8579229147f633890011caa1a2402794970a7a1d7473f91fd26f24784819904ea8df4004a3792771f4e0804a4b850320ae1d743ad8e5523e615e43449148a6af0fbc1148071298248ec9ab546fa8de41b2691c8530af643628a4c53d23f940ce77b9032a30b45e48be8bc31eea38dca4c91872596455c62f8f250f22493c78e9184a8df140ca37535781324d5c8008ea7049a4d3a8fcc8512ad647e48d088411096213442794a5070a19c4a078851229221142b686bd23b6348c3ac92b51b5e34d4a8992eb0fee1fd49b38ff5263e0a049088cf5218a1f1404b93571e62040c1eb8f0d29761e1c8de51f990a221348a4884f108a15b435e91a11082212ca5286711a461d6495a8daf23f21fdc3fa9367242321142b687271be23b2470192111dee55b4a245149a342212c420884f10a645241c2940f1b8e4bae427884d07de210467e8f0125d63a9a6e3c853109e4684420884b22922134a528135070a19c44288845103a013c6e395132a7e0fbc2b68eb3255e129425193c1272e472467a90c51a86210442794a5026a0e143388cf5218a0c2c038831d21021aec9bc8fd11c224c8c7668f0d214a435c03a940905ba360c88d4d4381c2350c03a82cd05aa4c2a957d1a1109e45244228ff5109e4684420884b108a2134a52867119ea40048da90c52ada4ba28e4c851108a20742b691a1108238248e48e15006a4c9c7e886bb0ca64abc6ec8f971c153cc6426807110820e1409a804f1a4e3cc41268d2106020be49d68103214a502418e822b1a653fd642081352a7e0e146af92e89a874e5c9e08845103a03740708ffd1dee350c7fa8f3709ae4ca28a4d1a114723a4c4e38e871a8e41dc54d8845207645249568841109e212c4db914f270645ac552947f17ca31bc93c8ba7186a395c8d08841109a213c42594a50ce2504c428906d282a140c72a4e579cae33e467e9517244631245dd8b6b22ca3d4c54291752a1e45f49ec91832449395e8d08841109a213ca528671009e21144288eb32ad2395c77b956d1edd48967379224a82746844228841109a213c42594a50ce221440988e569e03213442782531e0134a642680711a524be2862ccfb218941ce67d8cfd20e546868d08da9234215ec35e8605109a213ca098849062221448ed884b29e6213ca23884f109209e41c19117009e213412a83111aae352427b8eb300e243a492f54f3a9e6468442894d30af61af427b875921b24ad48218daf0fee1fd48f18d6d0c3e3b248db938f0e5a12246ff8ed4a9e71d6486c8dc5108a3ce46d78229286e53cc7268ce90cf64f3c7998d48a22733a44268ea72225504e8d08f5710a14c4e77b9448a24b0e0c89251a18c0a2134427885307de468419293130942504c42483110706))) (q (q (ReplayFast.packedGroup 6 0x49ac96e94a3066e38d478181d121363be28a5c85322963f2a8c2d2cb230a3172942cc3525094e662db85b90de9348e9818f01109e214469193990452212c9488d17009e54fc42083852396503c899804f04521aac39c86711a8144ce4248279007642a488b80e500ee48ec89980db239a407c7525399a606213c4288d23064a3c0435588450ada4e644208135070a41b442583a3009e5074425804f26060e8c4278f0110a221149cc8841070a04d440e94cd0ada348c19286ab0076464413c926b082a107c20d9507278254b476c856d0cee19e43d093dd1fa24ff4a574ed99db23a54a8f9001231642d4a3d82850e760adc15a92db1a9e528c71181032422398c85787c525ea43eaa83d30310a23c04425884f273221041c28135007609e4a8383a320da546ca8094811d66504442793031e022144422939910820e1409a906d109609e41d1951b2a023acc69183252322106c01d926b2a0e53342b686770cf21e849ee8fd11c224c8ca5793271f4e0604ab1910906365604a5192c927595046a08912d277e3bdcab45411870a1aac3938731272e1cf480f941129e23cdc9d68e11265150764248671250255d4a96933f283a44b43a3874b27824e5c26b941f24964c8caa38eb32ac6181c2f192a6aa8f551c88f8d612165546e425930304f23c044278851009e0e8c422939910820e1409a906d0ada1aac39c8671250255d4a96951b283a357485a8fcd1ffa0a247dd53999a2e212a981cf01109e4c0c25095050e9a46ec4248e310cee19e49ee939928d621447c190a71e024c0c3a684a11c6219dc33c946b23764e649ee88511a0e473c7c194db0d5639a4a21873b0e6a52ac8eb91e327c6410c30b900d201638046d88e351eb21bfc77b87731f91429e420839500763d6c85393232af94c0e78086ab109e4c0c67d8cfd1096013c6e294c11e3201dc114913327820264699952d1d2a3a948fa88490cee19e439e946b241e21041ca803b217a092c7028dbf29623e9c82b4dc597ca212c0279303293e271c67992ad18de3c0481b8c35109e211454d856d1b8a49e442894d11c9221245ab94a51bd240f45d292bf278255b473a8ead1a262dac51c91a71a8e45c4a3f9529150a4ef45af90771ea6543c9c18baf2672524c737950d2a66389471b91a521314afe6e28f011096013c4288e49109200ec4278395257e2114a66929f0ada4c0c0728cfd19f633d49308d1b0cf619dc33c93dd27323f447089323214e3e9c104820b2212558cac0831d279e38141258d7e9a37213c7808dc51096013c4288e4910924c0c0728a85294a2e9481e92791a363c04355884f1b8a212c02788511c9221249818a85294a2e9401d903d24f20c7418d914d1776430c8c0820904163dc268dd3bf01ba2eec68d822b043a46048f8957125f135fe6bf9022a4c315b430284f724c2558c8968f769b8b21142b6884b2606039478088410c0a13dc6e29563225a21449308f76a0fb0fbc83e53039e021aac98194e110a14c0e4e38cf3255a31bc7809037186a213c981885129a2212c5dd8be51aee21245ab94a51bd20e5481e9507174a545c716867b222e2dac7049171020e35947a98ac722ea45f4677884f109219dc33c946b00760e5478094cd24c24e646e890a699df31248c191571e4a493c8aa8c67293238dc91e8df728e654ac6f589b72afd38b642793031e022144716884b1aee212495f803b072a013c8e582290d5633bc8968d3300f23bc47028e130496547c3e58e4299df3c0471893971d7535de78088510d564a04a969397283a412289ccb811b3a19fc8b04e2d9e022144981884f108a15b4a66884b009e392442483950076541c716867b2732498489c9481264604c46e890a69c5b3c0498188511096013c72488491bd22dac81e9171109e52945d28f532a0e545c5f28c49108a15b4a689279138e33cc9568c6f186a26dc7168d4720ee35dc8968cef1a660894563932d1b0e54ac9de8e6f175e2eec9654d779e0238c49cb8eba99df214477b95689c93211440e94cd0ada1aac33892812aea54b4724912d0e8e1d2c9e09397267e395492584d70f6a48fc67792a6a303271c679918120ee2f9461a88491bd22dac8b88f531e0240dc8ba917d16ae211481d8a9b29a24ab463789b71c5a2a3c9c18aa528e637dc91e8e3719ee455c792924f22aa319c6bb8c3d276a2f0c5d793bd27b2451451c907f1d7544267fe822520e94c0e780884f1082181427b884b009e21449c68849260608a4884912d1a663bdc03c8e5d19da19ec39186770cf249849ee94e328d636047c18e11098a4f8c874956319d25144aac8e3501d203ac9e793c90496448484f83fb07f239e46ab8e67056e528a676c84b108221449c68849207a37a48848b6b22e24c0c114804f225a34cc77b874b0e8e2f945dd8b571e0253444e38a371d0e4ab46379037186a213c67690bf0f6626dca3f91731ada2a74a1e9473299645d48be8c491d164f0478295172306455c792924f22aa319ca4c8e371be648f2745cbe5186a40dc9c68849207a37a45b59171299645d48be89b719da5344637884f1be648f471b9499230e455c792924f22aa319c62e8c5f251e545ca6787910f1e366c23e85d528a23a2c6ea8e509be74ab44e3914f154a212481e916f277a37cc9ec4d6d9dee35b49cb8eba9adb42fc3d98ced0e96) (ReplayFast.packedGroup 6 0x4d02723cf1726d6211454d81a5034e391c81d91e917ca26dc427914521d6524c6378c35229640dc5dd8f011592271c7cf8a371d0e33cc6a388470136089454292672a56519c5478d87279a2d8499c8f2722ea45f4427824b109633a49e78ef110a2211440e903d0d56013c5b58e1f22de48f471b946d276a2f0c5d78ba51d4e48d4624952f2681542e7b8950aa1e74ab474f5035938e3c047cf8a371d0e211c5429227153a21144258ce9028a2f940a58c6f029a40f45648cf31a8e499ca959467229640dc5dd88511caa19c433b867916d645945ab9473299645d461a917d206a4ef48b7923d1c6e515c887c7f90eb250b475a5457909e515c887946ca06b4ab474f522790963c044238ce9028a2f940a58c6f207a2b244e38f9f146e3a1c6798d47150a499ca959467229640dc5dd885110824ab481d91e9244e1ee44278c3516ae4c1c5b59473299645d48be89b725c251649de916f247a38dca3693b517862ebc5d88ba52a66515c81a52279e02212c428914b23d220747cf8841278e40ec4238ce9028a2f940a58c6f029a40f456489c7146e3a1c6798d47150a499ca959467206e2eec9568e550cf619c49ee8b6b22ca2d5c7079213091251ccaac89b70e46501ca6592e122ea51649de916f247a38dc719884f28da4f3c12591b0a06b524c54d9144a3634ed491a8bc31d4e46c2a2bcf3928ad48561128f4f276e44b490a552f9d0e33cc6a392672a562a3c6c38d6f255a03940739517136e460ca97915722de40d26d3c8412016183476f9088a4733124a4c532b8b9a4caa8a5d14b1e02211c04d82251d96107c91c81a702963b5c6d3922710a23c04423914b0296089404d841f1e2e21144268ecb1dae48e40d3884b103a414c02784d9258643cc36082cd1a1202e49db93411dee1944ab750f39e02211c4258f9f108221448a5814b044a026c20f8f17108a48e40d38ecb20a6213476b884f278e369c3dc90eb07de207402784d925863e9c8798325108a2074423841f1e22194432991d1243a4f148888e0d26c143ce87c90f31cbe3fdc426809b1c7a11546849379049a4a949a04ff79fee48748788e0aa1e71e7c3cc90f29d7b026c18d80eb1e9d369e4278325109a0fbc4248da706223af49b78ea719e1452e4278851109a3c047cf8841108e089404d914b0d7a20443ac884b1a46067479c8f21240a3b5c7b19315083a0f3c1e88d371e023e7c42888411eae452a69bc8490622440469b80bd1aa246343e591e50cf6501269bc04f109a0fbc112809b04aa3bc488992a51a6d3c864288f011f3e21048a5884b108e348c78c884d1e72013c3ac88110d7a0fbc112809b029a05140a493011e423a9c9e7824d10923c8c1888ef11fb648d4978934128fa382407480eb254a386472d841d1f15348e4288f011f3e21048a5884b009e204435e884d07de211c112809b108a15cca0d8d23240a3b5c7d38fad10a23c047cf884122961d6433887cb28093eb6424831104aa33a47d6809b07ae06940d383d51c8e4a947788d369f5b4dac20e83cf07a244047d68d27254a3bbc06e80e3207244b418d8ef71daa3e2e12a83ef1f160c0c70a93029a471af4a0d884b0eb2204442683ef1e02211c0a6814502923c84753884922024c64188825522263bc49e78e13246a348c8ec926ea2973c047cf884109da3c047cf88512296210442487b90ce23952a3ec6ff28fa44b4989514b90a221341f78f011f3e2104423822501360c4412a884b009e33a48a592051dae3ca47b18f391e3210746be86c1059a3a9c1e393751c22045475192190cf619c49ee92f123ca42c470480bd017239146e980dca4333ca47808847109633a44268f39279e452c7cf884110a2026c90282251dae3d8c20e8d7d1e320b349ba8ea304aa0c441f792191e023e7c42888410f7213b472a521989da3a0485c8037017a4c3c8694d7d909a3ce41028ce9009e095418883ef044a026c88090cd1f124a9405e8d7d1e06037418d90ed1cf242e43dc92189e533c0442382250136452c76b8205240a212c6248ce9009e213412a831110a20fbc7cf8f29059a0b3c5f28e4726ea2eec9b5841d231a461433d867125e2479405e80b921a603740718d210636382417e90eca30b2e9c7808ac9138e28dc7438cf31a8e2a14933952b22c62a3c6c393cd1ea62dac6b792d318de461442087b909da39528c2d3bd175e30d48c24f29909a095418883ef0136433498c94b71f124a946be80dd01c60c747948e64a31b213412a831123193ca679491930809452e780884b189240f44238ce9109a0954188885118de2e9c4e38cf31f3e28dc7438d4710822b240a28ea72226440498c94b71f12384c1958277150a3d547ed92351776499c547916317ca54ac5b591651ea6452c3388b5725e251cca8b8df723b2211454e9263154a51649de8baf186a4b2a8a5cf011f3e210442683ef06220954423884b19d205147539113065609dc691814d1caa21428ecc679278e4f54a7d9379091247648f04d238f7237947df53039cf24c3aa97ce87151e211454d8d8720764514a97546d986a51b2780cf012606348c8a5884f26063c044258d1710820e14691874d0d564dfc1d1929109420c94843920d2a0a1cb486390450e4e105420d884921521cf49b691b30aee41847ad901b0f3a00ec15b82b51ffa4d64a5788452142)) (q (ReplayFast.packedGroup 6 0x21044289467108e107c0a68efd22961aac4258225013646c468586770cf2443c7c48f4f276e44b477b92391da93e268a590371776212c81e8b5725323c0456489c71f3e28dc7438cf31bd654ac9838b6b28e6532c8ba884717ca30d48be884f108a3c6454e92ad01ce545c74f9556a473452c81b8bbb109640f45ab92991e022b244e38f9f146e3a1c6798deb2a564c1c5b59473299645d44238be5186a45f442788451e322a7442892ad0e124a3c74f9557986a2d5c5f2841f18de2d7c9de9557247a38dc67b91571e4a493c8aa923918cd4fae39d860f27d5342e7808f9f10822144a338847083e053477e8b5725322b244e38a371d0e33cc8d88deb2a564c1c54e8845109640f40a4814522962f94637903717764ab44278c351a163d544088f89174a3d4c8ba917d16d651cc6fb923d1c6e4a1461e93b517862ebc74f93bc9a173c047cf8841108e519c20f814d10a239544278de51dfa46c442588451e3205240a2914b0d56107475e804f0136342ca3e92151e22039c074951725c644b49a18ef12ab24f3c8c5824b1df60e7ca518d56a5c730d4780884717ca452c81b8bbb109640f45ab92991592271c7cf8a371d0e33cc6f5952b260e2daca3994cb22ea45f442788451e322a74355841f18de105c20e889d10a23af40278225255a3b5474f8ef716be4ef4aab8c49247a460c71b949918ce45547b48f25249e0f3c1e483bd25c642747518f6504a23ec48c490b69f133a9c79c8f889a173c047cf8841108e519c20f814d10a2395461a8be5229640dc5dd884b207a3bf45ab92991592271c51b8e8719e646c46f5952b260e2daca3994cb22ea45f442787b30f6e37944228f19029205143558417083a013c04d92ad0e0e342c8968ec926863c1470e8ede9a17210420f8c35138e28dc7438cf31bd654ac54e88451dfa2d5c5f28c6f0e623a7c7ca93bd219e2ebc91e8bc31c6e4ed461e92850eb21f2c3d151b19e023e7c420885128ce211c20f814d1dfa05240a2884b22964f1c40e91b11e32342c6f2884f21ce19ec9ee8e0f24261224aac93cf0e46092c80b9406a1cf3c047cf88411a16213c6f2884b108e46c478c946710a2452c40e93c702920514355804f0136439c425903d1e023e7c420885128ce211c20f814d1dfa2d5c94c809b044a452c02791b11a161ecc5b59171109e379478c881d029205143558417083a28dc9568ac91bb241445b58c3523d22d5c3558be518de40dc5dd89c719e63a1c6a386e90e6226dca3f8f95229e3d4c81391752a5645f4a398df7247a38dc9428c3d276a2f0c5d793bd150a35c26eccdd9268203b40749399225a4d0c76f53998e0e20743558731280e4e642da93f8a1cf51f490a86510ca603b407390e727e244b49a18ef12ab24f3c1258efb220a48d29f8c6ab1c623b5424485bb0b6e381c6d593f0a02f405c91a8ea3220b0eec6ab4edf9de255649e7824b1df6405c6ab83e725b54fe69fc8ec51dbe4412685c84b1e02211c8d88f1928ce21448a591e9103a3e7c42093c7083e053477e8b57253240f40a481450d562f9463790371776271c6798a371d0e351c9568ac91caa19ec9ee8b6b1c1e484c24491712ab226dc391914f1a16501c813952b28e6532c8ba884f186a4f3c125928f22fa48d47538ba51bee48f471b8cf722ae3c94927915518ce3124a4c4efd8f7219c477e51b190a220747808f9f10824f1c423946703c205240a28417083a212c8a58225013646c43dc8de5109e3e4c33d93dd1c1e484c2449559279e1c8c1259407202e48d415b83bb282e355ca508ea3284a401a7c9cf011f3e28dc95689c715923e4c6c389b7229d3e4e7808f9f108246c461a884728ce2f948a590371776212c81e8ac9138e33cc51b8e871cd6351c83b952b0f722d5c9838de516d651cca65917522fa213c42891e9103a05240a286ab083e31bc04d8b5f277a555c91e8e37250a30f49da8bc3175e2e941888ea707de095478b82f70e164a6c90a80e71f264c3a78bc311109e01b40388e479de24f3c92051b19e022b244e38cf31f3e28dc7438d4720ee54ac735884728ce21448a591e9103a21049e3884b207a05240a2814d17ca107c637903717764ab472a867b0ce24f745b5916516ae383c909848928e655644db87232996453ca0391751b0e2d7c9de9557247a38dc719884f186a4a149e7824b236230f2a33d14b206e2eec4288f01108e212c75e804f138e33cc7cf8a371d0e351c420822501364ab45649467150a499c547952b1c8e21245aa884f260e30d478b8f011f3e21044288e47109219c442387b90296053472a4f179dae3c5c9b58fa7108a2a6c6c392c3034a069c81d91e916be4cac5f293391e4e45d48be957516d644b44db94491e9e34748a28e6501da039ca49807f21ce3a34977918f285648f46c58e3717622f0c9da946d18de0e8c19290531e8e3f3498e8fb29c8f452c780884b108e026c1128a8510a23e7c51b92ad138e2b246748e47109640f4780884719d22b244e38f9f146e3a1c6798d470136089454292672a56452c3559467206e2eec4288ebd009e21040a5814518de2f949138845153a067472d9203040a40d43dc8de5109e30d45ab930716d651cca65917522fa43cc9de916f247a38dca2b93d1108a013c79c954518922e9418e950aa7a33bc4aac93cf04964f4491a94351022) (ReplayFast.packedGroup 6 0x3d6642894071eaa519c7808f9f23621aac423819d25ca087c7ac94671e024b344248f9f0e9a46c43558847033a4b948db8e071c222144a03881d1022205c5f2821f109633a45dd8ac91ffe3e7483e884e9fff1c2c381884916ae4a6481e8f831ffe2dac8b88e071c22410c54e915d18de40dc51b94d528ee37943db8deb186a3c5ca76952b174a51cc7a98df722ea48f48be8e37250a30f49da8bc3175e4ef4a2c8aa5150a2a3a7accf591fae1d3435591b71f063ffc8218809102e1f2c25a84b1096e40342a8854ca80f519c3a691b10d5646dc42894071b32365c33b875b0ca63df487f9474a80f3c04423946723622f9496688491f3e1d34355819d25ca46dc10f884b19d221445649407090e381c7088f7b1f3a41f44274f7b890e3ffc7038e111892122c77b910f0d5653e46378849207a40dc5dd8a371ef6381c3778f6a9ef73dec32893911bca213c6d38ba51d4e0c4478b919d2536391a6d3c84916ae4a648ae94771bd654ac9838b6b28e6532c8ba8c3522fa37dc91e8e372932461c8ab8f25249e45546338c5f1ebe1dcc3b7845d251212dc2a65391a722381aa03d4671e024b344248f9f0e9a46c43558847236e2144887884b19d23d64a0387031b4e3654707849d2a3255cc393873d0e763e5433d884f2a8628dc098803b072a473485e5543a36240dc5dd92cd10922d5c94c884b207a2dac8b88f5322ea3c044238f9f033a4b944288a9d28ce45745f28c6f159251dc6f5952b28e637dc91e8e371c66550c3d98c35250a30f49da8bc3175e4ef490f8aa5150a2a3aaa1cc6f186a34943b593a49b4f46c478092cd10923e7c35594670e9a211c8db821f1096381c7088da700763e74aa1884e9b4f519c78092cd10923e7c3a691b10d56211c0ce92e5236e381c708885127aa2a747ff8f8320862d5c94c884b207a2dac8b88f590e161c0c887915d17ca31bc674903717762b2451b94771bd654aca3994cb22ea53546f287b7186a45f478b8ba51bee48f471b9285187a4ed45e18baf277a487c5528a85151d43fe36690fea0fb212401d9542a74b312462f93a49e2f213c4248ea706223c5c83e54d59c0e13147ff8f83208653549f587c91b4d487ea2c921f29d93e7e7808f9f2af5550e1ca9542aaf721148d8885128ce21049e3874d0d56404ca8c91b71c0d4b368d894670e9a55d299dcc671fe546c67808f9f109a212c78088472362087c0ce933b109e0fbc966884919d20c4412a957b1bca4dc479182cd059e3a9c9809375279e3a1c08a83c71a3e4c3c75190d31dca42e2791c84d109e095418883ef263252dc79193cf261d55ee780884723620674972884110a255ec35f87cb266555ee78088472af64b34424884b19d2213c99d91b1033a4b9410f884128ce21344289113078e0b341678ea726024dd408a8d1f1fca3a8c77b8f5923ca19ec2768e54a3cb21344248311108e47947729100a2273c04423957b259a212c99d91b1033a4b94420946710a2444c24387cb2665444e4278847033a4b943a68f59222621341f7884904aa3c8c17d830305fe0c44a5b9319082e10740ce821f0cf643b49788e0921c2044c0e38f1122a6425a889c4ed1ca94dc69b888489dcb02ac05e8ed6aaf7213442792cd109209541888f01108e212c67483ef23620674972821f1082519c3a688511d0e4dacabd8ee51d4e444c0a686bd10224c64a5b8f231c2609dc19590430f56372495c91c5246a1f24a168d9507f63e9492493370e1e40447c552cd9e02211c8d8819d25ca210442886710f7213b472a5527953a37aca93937aa1c333a49e7884d04aa0c4486690e105fe4b3299dcf01108e46c40ce92e51082519c425874d10a2122c40e93c720264aa4427933b236a39144248ce92662383c35f857120e24784393867b220139168278efd09f64de2880c849109a09549789100a6632134424884f04aa0fbc18893dd1ffe4e6c72a9319219a52dc6f293cf1f7e4c3c4549330a203213418883ef04aa440472290d3059a0c14966d3751c11404e35d9012a573213412a8ce9028a4ae475391130cf64f7419592cca3632144ab59466a59b48d496651b7893e46daaa1c8492782027c7db872d1de2092caa1557b908e067410f884d26d63a1c0a48ea7263255ea7c5c2fb1f153a1e4238145034a4daaa33c8511e02211c7cf884128ce107c743884909da3bf2743cf011592271c7cf8a371d0e33cc6a38847013646c454292672a56458c902914b28ce2f9420f8c6f082e107481b8bbb10a2212c75e903d1a16211454e8e9f0ce219dc33c8b6b22ca2d5c8879473299645d461a90f322fa4ef48b7923d1c6e3e2274fc84b1e02211c6858845153a40f456489c71f3e28dc7438cf31a8e026c8d88a8524ce54ac8b192052296519c5f2841f18de105c20e90371776214475e8841255a3a7c9e68c352aae2d5c5af93391e4e45d48be93bd22de48f471b8f890eb21f2ca024f89986a213c7b88cf722ae3c94927915518ce3124a4c555789da3bf2685cf011f3e452c4289467108e026c8d88c3517ca40dc5dd8ac9138e28dc7438cf31a8e2a14933952b22c640ec956884b136e4b84a2c93cd1a162d5c5af93391e4e45d48be9205083a105c75e884f1ee247a4aab4d0b9e023e7c4208851108e107c2768efca3633c044239467083e21447cf8841029a3bf44248f011f3e)))) (q (q (q (ReplayFast.packedGroup 6 0x38dc8938e7328963d7c8398f25249e4cec6318c4924e13d7e20f8c5d18be3d7c3c88da29bbf400c525930d1bbd4d463558730a5c3292ca3292e0a85b50b49a852bb938e52745258db71bbf377c95d8fe6a8cb4ab4a6e4ed3a93a2b24769528d9bde4a3279ac201027e44a47848f34a11b115c8464dc38e72370a769d4591da644a49d2513fa55a271c564913e9b47211440e84d91b36368c9c984831bba4b0ca328dbb25ca4daa946d295013638ea7eec4ed0f963f7271dc221033a48cc8178e3b25193e3e7898f8f2ac9393e429819d064a51c47a682cf059a06d47274d7b8a1235ea834d5191aa63e0a7f9cc351fe54976a33925d1a76026c784505da0ba2102797c6191e5d49365aa9467149628dcab589c71d3a21048268a9b15923d94542950e9ecb3cb47c791ca9fb3026c78c8c5d18be3f64a8b835506a60d5c02294511eca0c6c18e81af249a41a2742d46710a2026c4228e851ca633a493a4e53908a173c24193931ca64d6a674d4a924ba3c229d2d49d1496210451b904d1d3a3f9a78ed0372a193dc618d8f709fc3214c35a8fe0a4f7317462f83550f1e49ea6d6cebf25ed3fce8d6915b1e4a46ae92791ab1fe53db64068f6ca2d34b1c8b44f81a7ea45a2963d2c727e934f669e93f4aa9f553c7c052319bae48c2a03c7cb280d55ce91e9029206e55ca9ebd52520522f0c6b94d259c6e3492a7ac74b29e942ce7ea8d4a9c97481c72593ce9f8f3c4c5ab95331ae23f1a87bd0f70f1a42caa75d4eb27ad46568ca84629a4b38cc6f553dba79e3bc475393daa9db33dc73994ec9d0319ec7404f95a4fa36929ffd28f1eb21c249ff93b6a99737dca65917d1e5a3e548148bc3251e38dc9d38d24a05b51cc61a8df7299645f4816945915622acc6d6949f0bbe3c74947923d277b460c71b93bca05b30d48678f4524fa317462f8f2d0f220d5c8148bc31e3a40b2a74d4e91bc2382a9ded49929db455c8bc9285a49e3c926d2cf1329963e548be8ba7230640dc6d24fc7a05238dca658bc322fa449c7e34ded9ea63dcc8678bcf17a24e9c6f68e7c9a4b4ed46f551cba4424eba6f5cc3522a94fee71b9154a35731248d5512b833a211440e84d925863ff49a6912aa05b38dc81651559ce6512c8ab91551e493fb69478feca05b4ed4730cc351cc143262ec878b219151e63d587a70cf23e0aa05d40b28f13a26261940a9cc339cca2591571d2e45569279155189249c27e3ccf71ce63f1a7eecfdd117e39827c7ccff2a223e3a6a3c62128d6478aabfd15d2afe351c97e8a9d1d12377ca6f902d1ff53d16a39927d1e26532c7a2917d174e460c81b93fa9e8b3cb4a6290291e893e567898f2d298a40a47e85573974e3cb2929cc631fe553165dd94c49e8b45f48c18f449fa345f471b8fd0a68b460c6d2d23d22ae38dc6d28f249fa3526467b8fc7a0e645e47e353fba47a3d168ab8e371d2e3696a4c8feda2f2493aaa4d549226e2d847f64d9f9b3e36947a252c7a2ba4b1c8014d3da93a33cc69e515b98d2456a8aacc6922a93fce6348ff2a0e7319c8ad4f6998ce3da28bccc6722a946b661e91aca6732d8499c515798de455aa65d4cb22f15316a6291789ea73d4c8bc5175a99645d26edd4c522e945dea659176a04f53148bb514fa29e409aa8ad515204d5596ab28dda9ae355945d85525aa4a2ec289ed13d109534e669c8d709bbb15b46ee4cf599ea41ca97bd2f727f53fe64598ff8a6534e5c99453a9a7523f42849d0932689549ea938844a18b33d486253eb8f6e4faa69cd57f1a71365642794bd072a515470250798f9e41e287ac84f04aa0fbc1ca9455297a3a9a871cea31e3d4fee9fd90e2aaff55fc8014f9d895e3f4a74dce9b24d24c22aaac9c721765552a3bd15d28ee351c8a790272a56433c6fb8f9d2739377e8a78aa4a34b362c8d25127a76a449c8d250df909a402c86f4e859d0a2142970d493205a55e26b8cd71209a40b451c92e0a727211424185cf2725377640e84d90c36359a824d2811c56412286fcdb121bd490e1f483f91f894b4686492d0a34b46949215029a0523dd27accc5d18be3f64a8b835301de3d62849c849070609e412882b3212541f615c907ca0933e0c8244efd89da3bf26f0cde11bba21443288ddf21e93d66078885ca80f38ac6a950b9a6a642e283ec0391e3d4b3e28187b10f8e4b3a7ceccff2a225362aaad555226d4b9616682cf25fd34361298d0ca007457480153bb909200ec9dd4f9fa7ea4bf2682c7f90ae6204c682546790a2519c820548d8572523293dd26d24f554e65e78bd1274e0bfc389931b2a714b3612a884ea083214c35e8759208146c695493d2aa7349b4a9c4ff9865e0cc44238fb71ff143be1f590ee9e8b1d343558f44a5c34b84a2c52c7a58e51da8aacc6f22a9519ea338f01108e212c8d892cd1f3e087c3a686ab25ca21047ce884f10822124aae907ca5cb3c044238f9f033a4b9442894070cee1d6c3e59404a80f501c780884717ca519c8d892cd1f3e1aac428874d033a4b9410f903710962eec7ac8d9524a655cc381873b1f2a213c6f58f9d239641f26f5c84916ae4a6481e8b6b22e23d4c8ba881d153a204440b915d18de3c045648a3728ee37aca9594731bee48f471b8e331a4a1ecc61a928529da30f49da8bc3175e4ef4a2c8aa5150a2a3a692c81118de30d469287692749) (ReplayFast.packedGroup 6 0x1ce4955912310963c6c3988ba5138e1d1c3a58bbb1dd2214278dc279064a0e0c20f8841027e3c6c1bd824b1ad13ba6a338be51cf62b249568a9b10a6107c422903b1da62dac8cd9037149634f4a4e8ee92a5639bc91e8d6f19e639ac9e6903d22ee38dc71984ed209a1364940881d0f963cbc61a89b7299e33dc6e09467040204fc9498f0927ee36ea6e0ca371b8254247968bc3276a39cc7f991a923462a1489e4f1ba97a402273dce7b1e3615ec89f884d0ff2212433886b525ae41bc4284f1b90a23c6c73d88490ce244fc42687391d764e5c8004f1b909219c44298f1b1cf6212489f884d0e721aac39484a5094637bc42888411d72212278dd13f109a1aac424867110a239ec424913f109a1ce43989467108a186c2b68dcb1e36207437694690c8619049168ddc9fa3486c4285167974a433c8b38f531fa1459e5d290cf24fa2e94426923d22ce49fc7d44e7b90a241044288849227e21345b5884b0d5640dc5648739174a2d545f29467149639ec3389575186a486c80192ab22461d1c3a5884114724fd47c089c704023a3c95691cb1e32088476b8509296a39544db914f2a5651cc983947723ba45f489c8da124ae552c94651398f6a213481b8ba5149644e4915928ca397212489f884d0e721aac73d867122464ab45aa8ac928ce292c8018f811d1e214490d88410402271c9fa8a392aea1d2c3a392ab186a4a045b59037174a2f944228a9b1dd240ec26c881d221a54ac6bd9473260e39543da89b728ee4aec8ee945922fa472c92b91c2a397213439c86ab0ce2448c4e39037174a2f946e091cb2a1a38dc8aa93b517762f0a946d39d24fa3cb4a868e3722aa4ed45dd8bc2a45721348e1d26923861ffc7604e7b9cf637bc9158e7ba27e21343558e7b10a244344224e7b9cf637bc73d922ba27e21344248841109e0c948cd819d083e1aac39c86712aea13b43dc92ab245608849469233205e3b048b08367237e1ffc79b90d728464d2a73dc41f10a2212489f884d10961aaca33884509b2207404d8e7b040204fca07929322523c246dd925b0f964fda73dd13f174a213481b8b551592519c525884520762a6c73d8e8f10a255ac4e38d3d293a3ba4a959307083e026c76990cf23ba2dac93e92ad17ca4934a868e371c6621344248841233641345aa8ba5149655ac4e38d3d293a3ba4a9590cf108a136454d8b6b206e2f943e5957520f213b461a87471e5e26dca678cf7189245029fbc4890d5655d4a9693f70de636aca61522b9082115c2a9922b211945065aa927d146e45047b2950d1c6e52648398f25249e4cec6319271276a2eec5e1513fa27e4104428513f909244fc7a486bd10a220449a485031fc637bc7ab88409fc736bc2bd88451fc639dc2cc941a9e9321448208851227e21247a48f57109e21049c58f49109244fc4288f5710820804a5a8811108a136404d93ef1af53d267a48def109244fc4288f5710813d2689f88511092213c7ab884125ce212a846d08d108144fe424913f10a23d24a4b86710a061d749cb90011caa1a2499292b12a994c96a338849227e21447a48b6b0a0619c472a94152ada4e344208201109e4c94a4b91e710a60fbc83581eb289a4e5c8008681109631245c08bbb149626dc8b492c7186a28e49678b5517ca271c78c92ad226a545c8a7916d0ce2400439f873729ea15b430d84d9103a48fc87c85c90de21bcc827516da2da2a74abf91711d3651cc7ca4e9b94963a6a835c853033a55b483582cd059e557a7a4cb5528ce292c424913f10a6107c992819d109e3d243608dfb138e52747c082cf059a4bfc69e8ef322da37bc420904d146e3a745428dd7281a4c1c4288c35064a4b148a183ef223255b482d81ff27424a549568bbb18922f943388ecf0f72343c4db8a9d20ba4e5c74d9059273654b4ab39175225a212c5b58ba725a645f4a28927d2ae63f7caa08f2d1c6e460c89d8bc32932362c9da91a323523fca992c849227e21443388845103a15b47f194f50a064c94a33884510a244fc6e5861b0a06491c6ee956909064fa43e588492aa619c440e856d1fc6172c26c94f52aa2539c80090fd0c0e1cdc7c35325a59e525c72a93970f6a4c948005553909244fc428884510823b3e83f8d0ea27f44fc428884f10a621249dc88411d9e4e2e3e582010ce20fbc04d82211e72396c76b938b083a105c2848d03049a554c91b810702b63fc47638eb29d9f37bc42953b98ce2214c0ce83ef24364bb420f93b9059a0b3c97f822126d544fe425885128ce21243388b551592292c422903b153639ec747956b138e34f4a4e8ee92a564c1c04d92ad103a1364429884f227e0804973921b186a28e462493ef136e51746bd92bb1caa51643d887b52ace3b3c5aa922129262a14a6e4ecf977626dc5f28ecf18ba317c7ef95170f1a366c6ce9247218a532c30c91b5174e3b249a84ecf9b4a33fc5258da51b3a544476794d91bb645048be8f8f26894b9e10094670f96026c422881d09b20fbc20f940f25ce0e148948f3527de40247fe92c3034e35ec12692471ace53bca0b513f909219c45aa8ac928ce292c422903b153639ec74788512ad6271c69e949d1dd254ac98392ad10a6213c1f78be5108228dc9d2904d24364bb43dc8e9d28b230d482e9567150a2eeca8789b7292644fcaa495651ae253148148bc322fa)) (q (ReplayFast.packedGroup 6 0x48f471b86ab236e214c20b841d186a45747bf91651ee645f404d82211dae05649c08f5919ee455c792924f22f25264625884f108a39ec1ca803b153a1f2c7ba867b1f224e8ca2c8a85242d3dd6a028f751c614e8ea4492631d664e8a9c0d49f27013dd624e8f829cb7396c4294dc39fa2519c8268f8d1592292c4e3949d1cfa26dc6db4f599eb24e8ca8b4fd1977621347c68ba524ba39eca339037186a2b245f28a4b10962dac81e8fd10e9a55d48ae9003258e2d5c7bf92fd24fa45c4a958f2d1cde3d4a7e8d03717ca292c4e38cf3293a34f47bf92fd22e254ac7b98e6f22fa48f471b9155276a2f0c796927d1fa22d5a7a9cbc3276a3d4a82ec7b920ba370a7a9cbc3186a3d4c7ba917d27f54e9654e88451496210451b93a51d3a5112a8ccc49277b2f948b88e6f27793e36a33884d1f1a21443a686ab2a3218a43e59255202653e471594071c0e41a474493e8a77b3d4c91e93bc9f1b3e3473d8a3924ba2b245f294671496271c956949d1a7a3a7483c884b207a49947308a5d14be42ec92b92690aba15844268bbb0d5640dc61a884f174a2144624881d27da3f7c3a38b6b1b62370c5ab929922e23dcc8be918322ae3c949279179293238dc91e8df71a0251ca730cac9150a48c299cc84d206e30d45d28be5267237dc91e8e3722aa4ed47308bc2a4cb39ec425903d17762134355925d28ce41e452589c71a7a52749568c35109e3e3451c8ac917ca2144624881d24ca297452f90bb24ae49a42ae85611fbe4fb43a38b6b1b62370c5ab929922e234048b352659f0228e44e38e9d1a7a4ab456495152a5639649e69265136e2a1489b52659892214461a884f174a4ce46fb8e611e353406a9589b7229d370e6e1884c9cc33cb45b595089fdb31244288c35109e2f945e18f751c6e3fb47304e2990a24fbc7144f8d9f1a21427e8c6711fa1367e07393a29f1b30d4426903724ba519c9568e7b109640f48268ba515922f945258efd1f1a367c5ab93f5138e26dc94c930d2a2a54ac9838bbb1ee62dac8be94731bee48f471b9155276a2f0c796927d150a48c26cfc7cb09da18a46cf8fdd1a023adc25592649c531f2c27695191aa64f527c6c4d90f9613b48268a4b293a37f44e38e9320d23e3451b851b0f553c6e5e18ba5109a2f947a98f7522fa38dc6928feda9324ed48c38bcf17a24e9c8ab871d1fda3c929ded17d27794976429925d064a213a92ece7b10a6497478d8e29108204fc1c5803b26be0c444258279262d38a678d8e7b24ba38a4422884b109e09e4429841f033a3d341fc8311070609548a18eff291e3de4a7e82b502a63b449b54e299c5221429d1c03705724e8a804c3831dfe471c13e90089c53214c78d841f1c52393c4274e29909e39ec92e8f1b109609e4ab5809b0622214c20f838304aa0fbc8a18eff291e38a49558f1b28ce40ecab589c710a6107c54d809b1da649745ab8ac9209a2a14525884b294a28dc74e950f2926488469e90772a56559c73d9299260e5594a628c49207a4ab45f2903716d654cca9290291c6e38cc5dd8bc3276a54ec4db918722be3fca955d2ab06f60e848438f0726de4632843c3ef070609e40d281a727b60a7414f829b26de421c0f1954e9e37214c426884b1e3648044274f1b9cf6026c78d884ea403214492e8b5728ce41349008ac91cf6214c426884b108a37bc51b8e93266a292c8a88e7d174a4fd497e8a9d1fce50348678bbb207a40dc94c8be518922dac8b88f7324fa3cb4a868bc31c6e38cc9da953b230e519c525884d22a240dc5d2925d10a6107c5648be5186a3fcc93891a922b6468c74b9533249e494c542927a9dd32a747744f0b9e165224a4f92512125480642788512402214c425841f013644a4426903717ca2eec73d903d174a49745ab8b6b28ce413427688530f9649cc4e3949d150a2b245258a3722a248c493e8f2d17864ed471f92672a5651cc6fb923d1c6e4a648b88f731c66107c6248ff92a762a6c8c382211fb241cc74b924f24a630d4938520190a6519c73d884b0f9649745ab9299207a2dac8b8903b109a40dc5d2841f17ca06749008a9b150a271c04d8cf3293a3b4c5dd8e91219e49f47b9923d1e5a38dc7198bc3276a3fe65dd903b28ce41344269037174a49744298ac917ca292c624953b230e3fe404d946709b220749f584ed0d56107c100813f25263cd48958f09269a3b0ca1f85489ff328dc8a8950f292654cc8d191a91fe549ce40e86ab0c521d346cf92729dd32a1490b525d8ce2214c73d925d108204fc4258ee9297a3fe2774ce7b1dd24974425884110a6214413c884d289e04fc01d8311083e4b9c0ce90671e9a3c0c78f884ea5cf4b9c427525d9dd2213492e884f2772214292ec84f1cf6212c13c8ee9109a214c1c18255291a4aac4288845083e0c9473d838309da1f2c92e87b909b221341f79491103a4b9c6d18e8529de535a955c84d10a60fbc12a832507060c440aa81531d4e52dc98790cc9dd33ba4427512b8136107c894912b25253ba642983250e72107c73d8ee90d564aac3988f67246608844208e3b0a1205540a9919b29fa364c3dc905d21163b043ff94229dd31aac4228853064a39ec1c18739083e4aac77483ef10963c6c42884d90f9620749738d0f292253bca6b8da11b45535e3dc905d10a21364a6b94a90ed650a2774ce7b10a6) (ReplayFast.packedGroup 6 0x4df49628bbb153a537c9838f7322fa34ec30a85eb16d6417470c84c70a9e397c26790c921261e5c3d98ec925bd417682e91bf0ffe3ac488c93ff109e43bc6f78221225a1d1c7649423245e3884844931126464edc06e92c900f206dc02592ff280638129ffd00d27fe26dc71093091e1639ba69dd25d109a519c281956910a61aac4db88511a7630d45f2884b109e2eec81b8ba526c62d5c73d8de9149637bc51b9151209a3a4c99a93f52a2a4df4a6f93071ee645f48778221255a09e481e956d1892271c78c8b6b28e641746fb91bf247a446471b9499230e4c2493e8f2d17864ed4938915b1e4a493c7769252a5f7128497d874d237615dc8db938e9ddb545c77693fea6c7343c9cb952ca0bb0e0c4269037146e41345d28be5149641745ab94731bee48f471b9499230e26dc984927d1e5a2f0c9da927122b63c94927925326c649cea8b847d0e1200dc97b537da8ce4974275861b2ad2213435587cb26fa39049228f9924e63afc40e8ddd27da1944110912d207d43be18c8393082e43ba8f1c61b0ada478c25184a5278e352aab4d25d2ad22104422856d0c36478c25184a527dd39be42690371082413451b8ba5149639bc91e8e3719ee52648398f25249e494c93893b517863cb4a848a8522754fbe42893ef27a94a16839925325094dee2cc92f6aad355a483c884ca58f2e94426903717ca45c47b9917d2306455c792924f22f2526471b923d1bee292c963937b2006485c7fd93bd28e64f645ab9465210a271a83cd46724ba140c422861b0ada214426c87cb0a92533483c90251e9651e49cb87930b9617446fc8ec5200155a6426946724ba140c3558dcb027e0804422861b1cf62144425956909b22074ab587cb248e377477b92090a924fb470d907f225a548c75991d2a0ff1f2c281861b0ada478c9e3907f0a36128c750525d90a239ec425925d0f964f9c7c6884527162104427831110a63d14abc874d1a564aa40388417083a09544228311253649640e881c927564b6c8658e78a55350143ad875d255238c49cd94b69a574974a338e7b1f1a0c449f3884527162104427825509da212c90d8e812a2e2b245b5903d186a2eec6248be5149628dc7498841209a37f49fa92fd2a562d5ca398f7f260e369493e91511cf94a6e42280770442067494d8d2b296e0f1c84e5175909e0fbc6a48f3d279d55e673d925d1f1a0c44427825528ce4f9c422938b108213b4425921b1d022b245258a371d2641346fe93f525fa54ac7bf8b57260e40f461a8a9d17ca271c78c92ad274a2eeca8b956716d649f47e389b72af13d1673d925d1f1a0c44427825528ce4f9c422938b108213b4425921b1d022b245258a371d2641346fe93f525fa54ac7bf8b57260e40f461a8a9d17ca2eec6248b6b28e63d1467d93a7293e45d48be8a8528b13d165648a4b146e3a4c420904d1bfa4fd497e952b1efe4c1c61a884f17ca545c6e18f44a8b32d5c5b59473189230d44278be5242e5164816927d1e8a2e9c7898fed22a2549493d95329d034bc47409370a7172144429938b10953c7e427839504aa3aa47788f1f05663a8c8568d031aad4f9e9f388531f1a212c7ee925d108221449c5956aa57b01c495e8d26a717213c9c594a49fbb519c9f384ed0c5221449f787cb09b220749e38fdd1d6e354ca7d93791dd6359a9f3d3e71f1a214c42783ef1cf60954188809b1f022104aae820100760e54815884b297a43d498c90cd1de24f3c83e930e9f03214456494671496271ca4e8f81209a34f473d885324ba3e349f3884b25da28dc74e95152a5639648b28b6b174e31247974f539e5a3d4a797cac9209a52745258d3d146e3a74a8a952b207a2eec956884f04aa30d41888be51e5e19ec33892f116ae51cc4db939d24fa369494e94ca9e5f13b43e584d91e5e2b24525949d209a34f451b8e9d2a2a54ac81e8bbb20f24ab45f28efd1caa2d5c3d987b728e64c146fb8f73247a34949da8bc31e5a49f44db939ca5db213ca5286710136213c1f782550622080401d839528aa529487a902b25da4c646ab8ef121c54f9ea3393e7108238a46bd50cb8636432a6bdc8511cf6519c564925d27ce210451b89c7255a212c81e8a4b1d2641346fe8f8127ea4544a8a952b1cb240dc61a8be5243626dc5ab939d260e559c5dd917522fa2dac93e8f13247a38dc8aa93b5178654946c58a85226d4f9e4278e7b007608047c6831124ba026c815884b294a2144aba912d0ce2213c42983ef27ce52f41ca825528aa1f2c26c92811af63aa4a2e92071b2a3bc49ed8d571df60a7c9b2521b8ce2486a6e1ca4b108228dc82691511cf93e367c68a9d1592519c5258dc3108228e47499151298e4ce4a988a85242d4ce661a8be5109a40dc5d28ac91b8628e47498f8d28ce292c92e9151298e3dfc9fa92fd2a564f345b58e6f23ba45f473d884b207a4ce43a6957516ae49f4796950d1c6e45549da8bbb17854ce65648dc314723a4c7c69467149649744269151298e3dfc9fa92fd2a564f3473d9037186a211454e8ba517ca271c956884b16d640f473791dd22fa2eec99c8fd11e3240f461a884f2176545ca8c4fd1936e55e26e1cbe51776213481b8e7b109640f45d28ac91f1a519c525925d1b864b1c80192fd2a562dac3a68845153a213c7e8904d1cfa454451b82011cb655d45ab94731bee))) (q (q (ReplayFast.packedGroup 6 0x4d2473d8311108a212c6d48f411e32352c707917520813d5e42094a5109d501673d8311109655b4a028845109e214492e8f571cf6212c18892cd26ba36a478c87590af60e0c849944720f6355aa02c841040200ec1c5813f2a4642aa9aed25d10a2213c9ae94050cf619c433c8677238e443c42654059cf6213ca02955d1a22497442891ff0d6a4434422819d0ff24d7410087cb0eb23ad46f785810f464e242848e131f6e088477a54059a22497442891ff0d6a4434422935d0f961d646f79404a3ff39ec92e8d1110a2213c9ae884d072a09541f7945523fe0c4401d82010f96212c95e809b1e3d47fe3e587591eae501418891ff20114d76425884f10a21f2c73d925d0eb22104276935d1e823d5c688881128ce21142b98d0509b2405442691bf06224b34892867b25824f7479e8e0f09124f3c6dd900f1f7e0f447538d2f26d5449692e88411cf621443ac9467108a341442692cd0622026c2b99015237e20449c9884b109e1f2c276935d1eae3444a028279064a449477f94e91f7e4d347658ea6a8cf214492e88110d7a212c42787cb1cf61d6442084ed26ba3d047ab8d1128ce19ec33c867727ba443ca168e0f109a46fc18892cd22ea3cf49788cfb1e3201c4a0b874d090e4f2aa33d25d0d7a39ec425903d28ce21444208f5716ae213c3e5875909da4d745258a371d2641346fe8f41186a2b249b48be5280a09e488b8d3f0ff2443481b91511d6a370c54e8ee91f3e1604a06930724e6497469f87f910a21d6475a85811a22213c42087cb280a0c9473d884b04f23c543db87b3102213b49ae8f411eae0c4496690051aea490489894331e324acc7b68f7ca4e72e9486791dd22fa49cc40886bd09da1f2c3ac874d28324f4c8d891231bea194c94186cd0e0212047ce5273938e3c64956927317762a1491e89b7226e38dc9188cf717864ed47398b6b2a66468c8d491ad24a6318c7b48f25225e52249364f7da0163df269fcd11109e497442887591082519c3e59405064a39ec4258279102213b49ae8f57109a0c449669491248234fc8988de11c2e3c6415d92891fa653a49e988bf21b934468208850a15742ac13c8d11218152265599489293e164c84991b51d55437625490dca4e72134939928ea463292c82691371d3a52749188ba51e5a2daca84525da4ba522c8f388531cf6519c42887cb2ad6212c7f5884100760804ab68311109e09541f7955d294a19c484292bd1e3d3fae3e584a11fd6351c2bc92b108be514c999556b90a24974a4591e710a6107cab5874d20d6128476d8feb0af24f749cd506b9082213c1008853083e0fbc192906aa737213c9cd9470a917479c429884b29163ce41108e7b0622213c12a83ef297a4dcc92e8851271a2d5c73d8de928ce478c82689c7293a292c7cf884b23ce213ca528a371d3a537c983948b1e32140c18882551d02545c5dd8c35207a31249568be516d651cc6d2927d136e4c22a5ec8412aba00eca5e83951de24f6c14b93cf1aae4dda9b9c84b29163c648f388531e7249742818e7b26e637bc7da88410c0a46e413c8311109e09541f7838326de352475187b91d320a5aa45d25d10a2026c73d91e70622214c422948b23c62104100803b297a520ca2e8ea9109e41e487a825507de4f3c1ca8e82a917519c422861b10a2140c92384d910a6372c40e8ddd2916194487c537380964dca859c4a509464e5c8594d4789421f2c7f58d470cee53aa8f3d1e724ba519c73d884d10a24cd4ab68841007608043e585030d56531c250862125f6510c3a691bb1bf6236c8da8e31236e51e46a58f8321863c3c33d941509aa517c818854926463e6aa63c84f186a4cd44208e7b072a519c5258a391d2621348a894c727ea4974877861b25fa2a7435588512ad2212c78c8fcf2a5a2d5c5b58de9207a45c45d28bbb138e4ab4ab6820118924d4c88b931b29be51cc6fb8f1b1e5a49f44db9308a1df213ca33925d109a214499a8e7b10a655a4110884b1e323f3c87786ab2a5a53d442587cb0a0615b4a6684d9103a39dc720924528f248242a486071bf23e8c3e191971cda19e474a8df11a6648fca3050ef977655b45b58841040243bc61a8395109a2a74355952d16ae40dc6249353222e4c6c8ab5353909a1aac81e8de911524d4c85c8f0f136e498ca8b8a85258d3f3e73d884100760804a3387cb0a06129425185eb0be24e5c82494791a9650e475d84d528be19ec42785492646445c7e78f9b9f36382285cc03b072a445c12890b8a3cf4cd442088531bde55a299ac8510f9649742818853109a39ec9f5884b2ada4cd48f38fd522f2481c8418fab2086213c33d86772ab64f7471c8e4b28d639746dc8031009647dc6b194f52936558489692f70ffe403299ace7b10a62144a339335109e43bc92e938d16ae30d48f1884b2ada2134302904d2ad240dc35592fb1e322dac8ab5179864a213aa29c51928a5455e52589c71a7a527497e92ad207a21446248ba51bd22f944db8db729be4c1c5dd8f7322fa51cc6fb8f1b247a3cb471b927d29324c248c38a3722ae3c9492791792a2e3c146cf818d063a3dc299ad5691096519c92e884d0c0a214c0ce841f0d56214497d8f19138e41346f78a371d264cd452593f522a25454a7a903704424ab49b18b571cf609e481e956d27d631242818ba51bd22f944278c3521de) (ReplayFast.packedGroup 6 0x516c76d87cb109640f428195270d824b5485994f5138e47cc82b93a50c2a15e4a53956726664f743db8be51be2533c5dd8ee31f8d52364278b571cf6211c4248de9158e3c045258a371d2621048268dfd290a3e7ca9593070c0a2144a2d87cb109640f4281952704f20c941c1948d0d7240dc5f292fb2a22370c7719567186a5594813917d24163d545dd9533247a549471b8e73174a0c4412a91b91aea524492091311d32440c70b87950aa653a2905ce7b108e2144424884b0c0a549c90594bf186a40dca2d9485207a36f44248383064a09e41888255291e0b6c169949124823d3415a92591bce105420d8d831a3136f65d28f2d1e3a36f45f2903710a239eca2d9533177639ca77fcf3726515236424884f07060c944258279108239ec42394850c0a21443e585032a4e213418888ab04aa46e46ba948d1dfe44c474c94bf1d4e440c9ef8795292a49042a98d2d1c2e01c4a7490d31eaa52b2847ca391cf6211c7808ac7211d356ea07884904f20b3c16695131ab6475420d9018a94f3b8c910508f950a4b8280cd40f10920e2c01d8279059e0c4416690191d4e423c8f682d705a20ad415b8d55294e3eba6decdbd17762f0aa93ce7b108e3c04a9388451b1e15b499e861b0a0647cc83a92d510a21f2c9239229272e3afc6a58e7b108e3c04a938845288221042b6850310a21f2c75f884d1092186c8f993972872491c26c9075109600ec13c91fa9a97352ca058ebb1b3239b42cf85a10e4a1c848ca8fa09d7f39eca9388452882210442594a5109d47ee8fd86ab1e963afc2cb937aa2e3212481e8e7b108e3c0496a89c7293a4ab45d28de916ae292c5638bbb29a240dc5b591711ee63d4c9748a9d1f3e54aca398df7247a35cc61a917f1d3a39ec423850323e618547fe94f50d564b543e586051db64faca72857928f24f746a587b30a36147c28e8ebb1d2a558473f8f990a72116c6998ef71daa1d1c7648e011b62432486886510ed6382c2ee92d09d3b28e474e8be51c6e45549da8bc31e5a49f44db925c9ae72eec81b8ba516d62d5c56392d5138e5274525884725d23e7ca9594731bee48f4a6893a524fa30d4796917f178635cc77195329ea739ec42388491bd240f48b88f0114964b544e38d3d255a2d5c56390b3108228e44db914f2a562f94a39930d1bee49f47a94d73977640dc6b991a31ea24552a93c8492a4e39ec4238f0114964b549978851109626dc6db8be5207a213c81b94d1138e34f4a4e92ad288e2e946f48b57158e2a149338d392a56433cab3930722ee31245dd923d1c6e38cc93d8a3916d633fc61a8bc3276a54ec8c389c71ce649c4a99915b226e55547929269249e3f7c929527b909240f45ab8e7b108e37a45638f0114964b544e38d3d293a499ca959307206e433cab39177247a2f9471b8e33136e36dca689441153a30d45b59499289649f47968bc31ce64ed4a99927124f64a12a5fc6051db652faa93ce7b108e3c0452592d5265e2124428884b136e36dc5f2903d206e53444e38d3d293a33cc9569447174a37a45ab8ac710823b8ca2095271ab2532491093af186a54acab3950d260e45dc71b917f177654cc739cbc3276a39cca2591a3235246b48ad91ab1e49482e905919ea97f52fca7b91d4aa23271c5258ac7274a544267fce9d1a7249f467f530d9cf6211c7808a4b1b6e4ab44e38ac7150a34e2a64cac71a7a5324a9590cf1ab226dc98655119dc6488267fcf2d1eca33fca889536a88f212ca2394a5109d511ea238e7b108e3c0442887cb25aa40844298f391496271c69e949d0a062124425903d062237a45ab8ac7108228dc8268605288242cca648edb1d3a39f4a72884f186a54acab3857904aa0fbc9838d4b28f24f747408e0d282a481ca0b8ee31aae4e1491095651776376cab9917f2a6635c49eb8bc31bd62f9489350219cf6211c99794d110a1511e425884904f2511c01d908f056e0ad4997901905d20b8c173824910a20c4473d8847281e40847f088531e72544c8ea8d8d2486106c9dd93111aaa086c1049520a88f39ec423932f10a221043028fe110a63ce4424884b04f2511c825884ea88f39ec423932f10a221043028fe110a63ce42758849109609e4a2392c3228e47cc4279175070635d41f78e17292240147e28e2f1eaa14c429694ef2511451e73d8847265e214442086051fc2511c961924310a6451c4258f39109209e4188884f22ea0954a47947124760ad420a821b1a31511e73d88471082212c99788510c0a3f844298f39109209e48d790571ffa48ec8bac8490622213c1c191749fc3211c2bd945b1fc14cbe425884d265e5294427532fa65e214ca238e7b108e140c4258849109a0c44420860510a21f2c8598edb109e539412a83ef219a52dc2bc8e8128f24f74a0a9207261d4cbe425884d265e5294427532f9cf6211ca238841265e42cc42854479cf6211c424884d0622212c13c8851288e214c79c884f070652dc8ba552190920e2c7d79521290d511e42688490af61af442782550706511c8ed8fbea4bb377ca985243a486214a73dce7b24ba4d7442885030eb21f2c425956d280a4c848f48841109a50e4a598311108200ec100813f2a4642aaa59d3492965501692e885126ba5014a68884ca80b4d74425925d10a250149a48f5726ba49744288759280a3aec33d90831f56)) (q (ReplayFast.packedGroup 5 0x4cfc67a8e1325b247b46c481031a1953f642794fd2aee384477f4d5586160b746aa4eb990a239ec423884109d63ff430290750af2549c8f984a51d713ff64278ffd109a1aaca93873910a239ec42386230c2a235c68783850ce24a04a10957520021d1c2f39397267e50bc26a945f2ac2217c86f8e011b624c8c872859b1e6e43da687c8512a4e39ec6874ffd9776213c192884b10a239ec42386211ffa549c7cf86ab26c60e143e59575250254b4896933f278248ec9cb84d51e0a44d479d53639cf6211ca938f9f0d5621449b188409f3f31244258be5186a39ec4238f010c42271ca4e8ac70c362e9c5258f9f2a56549c46b89b71b6e33cc7bf8f2b255a2a7495d9531279a503c8028b551bda45f4867884f10a2188c30a945b274e48f471b949928962dac93e90732a4e2f9473d8ac718ba317c3c783550f220d5c93694d91bc63cb47398d8b29262a14a875073a0e63c94927925324e24ed45e18f65150a53729d3ce7b108e3c04a9388d70c2a188c428884b28b62f9461a8621138e5274563861b174e292c7cf952b136e36dc6798f7f1e564ab454e92bb2a624f34a07900516aa37b48be90cf109e2f3c5e893a70e32552c947918316d649f4ab98f2d1c6e2f0ca4c90731e4a493c9299271224e362c5429538a8b719c4423857b1b5e516c35e87590c0e37c4a178f3ea00b213c1c283ef064a0c4413c8255200a524483e94551d4e3d82795c8511cf6549c687c8471082181446b86710f72343c9cb875b1e56483aa93ce7b108e549c4288fc31cf6211c780850310a21f2ca4688451b1e15b499e8f830c3640927e1c8530af61b1c7e1548da91a214442591711ab228e473d88471e024b54a9386c11092523401d88511096140c13c838b203221345d2884f136e4c34a7f95271096523473d88471e024b5480c884d206e2d5c4248de9158e356451c92ad1496271c69e885129a226dc8a7952b260e2e9498690cf23ba2f9430d8a9d211e48849d78f1d1c6e38cca998c35177639caa7fd1f3272e53fc5dd8be5206e39ec56388471e024b549568a4b138e34f44db914f2a562d5c867923d1c6e21246f4930723ba214461a917d109609e401d8fe929a24ca499f863f29b22a1489b953324424ebc7395171a2e2212ca52884ea2e345c442654ff909a1f2c42385030aee1354a7f957d1dba41d42a4859f0b4236cc6d65019a81e0b3c16695131f6a475480c83a11ab5356673d88471e02212ca4692d510a2213ca52884d1496271ca4e8ba5177626dc6db8d5918922a1493d548d908239ec4238f0110a2523461a8b57109237a45638a4b146e3a4c8268dfd290a3e7ca9593070c0a) (q (ReplayFast.packedGroup 4 0x3ce496a95270d5654b425184a52092214296acba71cf6211c7808f3925aa271ca4e92ad2a4e19c428192cf14962b1c9a48be5136e36dca8e938d10a2525c90d94f51caa4e5c51c8c350f6a2dac97491f320022a74abf86150e6e1a2c3408ddf22ca4c14a678b55170254c4a3990cf24fa45dc796917d205238dca7692e123494e364238841271a21429a4ce7b108e3ce4a93934910a14b8654e92ad1cf6211c7808ac7150a4b8279cce7b108e140c79c884d0d56549c39c8ffd1cf6211c42894f50ce2508494091f3267e4e5c2bb942f2afa41d4a18900b2a793ce673d88470a063ce475c884b281e3ed47fe8e7b108e47cc80e93c1094a21446d7884f07de0e14a7e841b26f244b478291af258651ac70992d923da52ec6c494b904a6389c70482d5286e06c47e251af9cf6211c7fe91f327824074782884f07de41d48d78fa72a26384c7dc933f26461d74abe5513909e0e141f78f39281e3ed4a8992d923da47546c481032972094c78690a320aa389c7048d79017e35529bcce7b108e3ae4425940f1e723ed47fe91f310a2129442783ef26f215dca358e1325b2362479b9328a6f339ec4258ffd23e62144a9390751f4e19c473d88471ffa46bc75c8f39109e0fbc9bc8e111d9a4c8c3ae957ca6f3213c1c283ef094a3ce4a078fb526f2) (ReplayFast.packedGroup 2 0x27ca211c73d8842a7cb4f947808842a7cb4f9486c8850a7cb210c9f2883e9cf739ec41f4f019e0220fa9f2d3e51e0339ec4238f011e72211430d856d2a4e372c42884d9103a3abc7a59393108e186c2b68503248e4fa483a933d1bba16547c193a90c7a4d1a79cce7b108e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008804000000080001000000000000040044000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008804000000080001000000000000040044000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008804000000080001000000000000040044000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 86, 90, 102, 156, 175, 206, 215, 219, 228, 235, 250] 0x400081008804000000080001000000000000040044000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
