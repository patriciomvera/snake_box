import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba2140cdfb077a37f213fc7b50f7a1eaa13ec7a915361e9a0b5ce5102d6394a13dc7d912161eaa13cc5530b2109de4eb81bd040509ce4468272833f067c4e840c78142031c0a842758fae1f644f640a381460542139c897113a276415c831e84e31f2c54d87c884db272c38a826c823b04744ec42038406275a049c0930a562752105c20b13ad09be3a787a884db272c44685590b2109ae0a8825b0ece1f42133c0850a222762132c9d102b610340d24229850e08a2082c84b020a2142131c15b075109860cc89d084bb1b0412dc7db0faa054212cc9d708e20714101425589821f6c3d642538b2a272a128c36d049f114c216424b88ae26344ea423d90b608f2124c335063e091e16182c50295047608e8833047b217c0a842378b32272a114c283029502060408684844f114c22a86aa844b043c088814e844725ec21942218fda1fc40a6411d93b220bc08e8832843f01fc06e41bb850a06ea10ec2c1057e052a10bce731d0506e60dc8ccc842306e4665420783723322100c1b9198d07fe0dc8cc482e305c45f041fd82e22f7a0fdc17117b907e60b88bda83ef05c45ec417982f22f4a0f9c17917a107c60bc8bce83df05e45e641eb82f22f2a0c3c187176907a60c38bb283cf061c5d841e5830e2eba0f1c187175907860058ba483bf06a45a641dd83522d2a0ecc1a91691075e0d48b4683ab018c595419383262c6a0e9c1931631065e0cb8b0c8363065c585418995fa06c40c48aee83a306c457541cf9392182a0e6c9c50a25072e4e484d28393271c13341bb865e0c7a083c107139906e66608001198506de5db8603177106b635986b50d6e1ae40a887e70fd227b20d2c19513a1064603f8078831f2c8c592818b8a1e274a0c3cba902c22eaa0bccbc7179205764e8815d13b905d65db8a29177105c65ea816517ad03362ad80cd13ad03ae5ca8b9316ce288c5b4406596fa03ac5bf400b80162e3c5be8b7f01e6002c0c681a9171e019459e8b4d16be002c0d48063171e01945c88b7516ee2d9c5b48b5b169606dc59d40f396a2287c5a9406596fe2df45998a111669002e0dc806503522d3c0c68b41034a2cc40c98b2101e605d40bc8187031605c40058e811cfe2ac2005c00b157d05c60b88acc8317063c56b418783162b920bcc18715e905d60ba8b0481e706445894065835206340318193032e2d8c5b28b5116a62d3459e8b3f16662cd45968b1b161a03cc0c4817915da2bbc5748add00ca2b6a079cafd15ee2be407981ac837306a40c6806316f22dec5b38b6903662d7c5a68b3f036f2cac5918a0d164906ce5b48b6716a228645a941b183622b640ac8ada836305e456e41ad8b4a27320d4cb4302c62d120c6c063034a2cba031c1a9035a06340c4817915fe2c0457c8aed15de2ba456e806315b506b60cb8b0e8353064c58e41a5834a065c0c88b10834b064c58f4197960e000c5844193962a057c58b419182ea06345814175830e05d457941878316061c571418b831e062c56a418f831e064473f8e7d155d06460058abc831f05c4565418d82ea06245784175830e05d457041878316061c569418b8316063473e8e7b155906360058aba831705c4564418982ea05e456f4175830e05d45684187830e062473d8e79155506260058ab8830f05c4563417982ea2b3c0bc81871cee39d4553418780162ad20bcc171158505d60ba81791cf239dc554417980162ada0bacac502e3271c560400b93862aca004c00914c6002a0b6c00914c2002a0b5c00914be002a0b4c00914ba002a0b3c00914a6002a003c0091476002a002c00513fa001a0b2c00513f6001a0b1c00513f2001a001c00513ee001a000c00113ea000a0b0c00113e6000a0afc00113e2000a0acc00113de000a0a8c9c9138a27a20a7c9c71386279a0a6c9c5139227920a5c9c3138e278a0a4c00b137a00220a3c9b9001505164db800a828726c400541419252002a09ec927001504ee492800a826f1e0400341358efe001a099c77d000d04ae3bd8006823b1de4003411b8eee001a082c773000d03f63b7800681f71d1c00140f98e72002a07bc737001503d6313800681db189400340d98c46001a06bc621000d031e30f80068187187400340b98c36001a056c619000d02ae30a8006815317bc00140a78bda000a052c5eb0005028e2a08006814314fc003409f8a7a001a04ec53b000d026e29c8006813314dc003408f8a6a001a046c533000d022e2988006811313e4001408789da001a03ec4eb000d01ee274800680ef139c003407589ca001a039c4e3000d01c6270800680df137c003406d89ba001a035c4db000d01a6257800280cf12b40014065894e000a031c4a50005018600384a30009017e00384a100090176003849f0009016e003849b0009016600384990009015e00184950001015600184930001014e00184910001013e001848d0001013623f80088093118c004404788320022021c357001101061aa8008807b09fc002403584ee0012019c249001100c60b08004805f0294002402b813e0012014c09b0009009e04c8004804b01c4000402380c60012010c0610009007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x74610081d1070a32aa0e8c359197106c60d881fb016e2efc0f841b197c62fa20ccc19903f207bc0f28bbc83332f8c5f3418f83ae06640c781d3036207441af44218c0a274a1b9c37313b904e671082f51c4502be0b08155027101e60af80af012201e2158c9e1087e0ac220fc16102ae04e2128c25113c107760ee89de883b274c3468a710d15106e21989e0883310b44f04417886a27821d4c3a913b9105635689d488231a244e9440f8d0e274a203c68d13a5100e35589d488031a9c4ea42e385c62762000c0010e910ffe47589da87fb00143c140e181c2272a1fbc59113950fa62c789ca87cf164c4e543e58e02275a1f1c6fd13ad0f8641a89d887bf20c44ec41cf82ba073a04ac093138e025212bc00104ad0f7641989d882cf059c4624397872e276a1ecc16102710b9617289d885d70bac4ec40db81b6272a072c0e51395037606e89ca81bf037c4e540e381c6272a016c1590059066e0cd89d087330e644ed43b1876227721d7c3af13b90f5e1f389de87ab0f844ef43d387c6277a126c1610be1001e003824c87a30fa44ef43cf91de276a1e3c8f113b50f160b689b487871c0c4eb43c18d0a274a1dfc8e713b5040e08189cc877710bc4f042098412275a1dcc5b913990ede0af84fa876b16f44e643b38b6627321d6c5bb13990eae2da89cc874f1c144eb43a18b6e27320f3c6ff13ad076637d89d680130024243419793b6244417d82e6816f079c05b8b9d173e2e545c980eb03b202dc5ce80eb17262e545cf85c9139a2dfc5c18b6d032e2d440668b5283b3272c08b8b7d17062db40cb80f396a203045a940b7874207645bf8b7d01e607645be83a7074202dc0cb8b6f16aa075c0cc818f03a606c41af81d115ce280c57443a783b22df41d089cb16d22db405b819681e72d9c5b680f3032d02de5a880b716a503266c082dd1b05031606480c502950d961b2814a821304244e643a593be0f9c52483e486bf0d7c57d41d983b22e1a17fc2ff1c8d0e8e17f8e44874307645c4418f831e2c9a0ccc199166d0e7e4e9850b073b274c35b8688855734c41558d32873731a435d8c6a872b274c35a85fb0d190e466c088611b050e2e002814e870b329c0c38ca4870731dc63c8c6918d6317451c8c5486f334c43ee8d3286df1a944ea4367863a285c19343319396037450980da85eb103c4ee424f82b60ec2028c05109a22732121c9df06e208e620681dc8463142c44c81e184b60cc40a8419d833a27420eec3e714860f7a0eac85d10b227b20d9c7f30353093c4f0418d9396039450080e0830f061c0c6824313a1063639889cc830f275c118823913aa1ccc4e6417993ae084c1024175838e07140a541718a4e16ca074c2f510c2276206ac159096501964e9868d150a1a22031c5f90d09002e0ba836702e205e40c98bc5030e07740ea800b00c606340d48ba517262e9c5a881b300ca2d4c5a88b9517262c8c59280d50ade272a032cb2b167e01945a98b51172a2e4c5998b3501d216744e64065969a2cec5a58b6116ea01945c541d583aa2d6c0f080eb16e107760f080eb03ba2dd45c6800b174d0d9e5f18bec82eb30045ff836717de05d21b3c193178207cc0fe81e997c62faa0c9c1e906ce07645c6819303ba2dda1b3cba303b22e1c5be8b7f17422e545128b9283b3064c5b98b710366065e0c48b56832706240ea8b5c831307641b3836f0326065c1af818886df063c594436783322ce21afc35f139a2bdc2688af886bf2bdc0288af886b332cc0038cb486af33b40028cee86ab33ec3c58cfc86970d544e68db5069636da1aacdb5117636da1a9c35313b638644898e1686a7385c1708e1885ff278472182ff1c810d3e731816d1cc9077e73580091cd907760ea8b6103be06640c68b3c83ab07741a7818f03a90d3e0cc8b3a831f2c8c4e98b25031e099c4e5434599be1db4670434182a6068c0ce404593a2069c022826083332ccc0498b34832b2e4c5ca85df0bba0542018c9d1032a00c40cc433d8986223413e433b911a130c3c687a886631d543d840fd8f561ec426080fd02a10cbe44a889113d90c8617f843486371adc35a825a862f1a2c4e943158c021a2a189cdfb078637f2061c9d3010e054406180d90d0d0c3618186c304e90c2e41689d8860f1a0c4e943038d8a1b2412d42ff88820bec4ed42fd8862278217dc97913a50bde4e685b7011a0bce2e1815085e302d44e6405180a22742177c37b06f2052a176c3ef07f227aa046c9cd0b6e02342d942e9905e2762173c8e913b50b861fb89de85bf1e340a642dd90da21a40a842db9456066a16cc25b0f550b5e60e8c3285ab146c35542d394d616f2168c85514ea213a085c10b13990b3e4ef836d08160ada166c83713b10a5e1ae82968597277c1b682c9881a0ada15fc85514ee214a102c20513ad067e4e8819f145a098215dc9df07be29541f142b787be277a0b4ce2b02d238b215ac08b013616fa159c9d7045a09da158c3610869043608689cc855f05443aa8836855b0c84526831c8127024c29489cc8553354c6b442a79b82059c6e1429b9c9a0a6a152c75b13b50a8e1b6842c8543293c219429f8d5e275214ec361085d05ae0b58e56853705ac72a42898512276214bc43f0869097e12f829685331efc3dc87aa852f1d7c4ed428f8c7e030c31e428d8ece214a144c2e7147e)) (q (ReplayFast.packedGroup 6 0x2e4c093812d029d035e06b83168a271ae44f644f59af2363a279cd8f1b4113161a389cc855f13144eb80bf055e22d44e6851113a10abe15789e1098a106412583bb13ae02fc4e889d309ea212c159876d06de0574279451193ae08cc10144c593a227844eb81c7038a277c25084c480e701cc03583aa855f0abc4e8450f8ece215409987d289af135c269c23d10a109de1178276855f134c4eb80bf055e22d44e6823304050abe26989d7017e274c4f084f5055d134e4f089d7038a071c4ef84a109a62742282c25b02a21d9c3e944d794ee147c26b450186660c7a27dc7570f5913e631e80750c8513de6f98e0289eb275c159820313aa08cc29389cc89e7277c0bc84c113ba275c102840d04320ebc10183d7046624641c089cd13b6133430084af075513c61a38366898b13144ee40e981d2053a277c443069605ac22681e9053607f2276c137077d13ae35b815089d30c8c522831e89cf195431d44e58f562a543d644e38a060eda262c9df081a0ada157c9e10832092c15784c4814727342938851020a028c1dc44c593aa1314270c6b70805137e285883889bb02ac20e44db8d6e147c20144d7847a05443b3885489a70b2c4ee44d189fe0eda265c0bf06660c8a043c4c10f56021c31f44c781ea02e420a42af8352277203bc7a900ee1ec208ec9d9023a08f428582ae898b275408284030d6a054225ec9cd0b8214741dc44b793b21d6c4bb82e8896b130c48887a88967272c44b84c31396143438d83f685f725ec17d89d8817b0f0404e8316817702ec05e814a89631c342548706895f01ec31d44ad8386070425041318bfe240c1df40df939600ec09680de825f04c409789ea83b3076454383e489570b2c4e844a98c5a18ac0a643c7897603521b2c15707b10b6e4ed83c7079e1d5c2ff815082570f3c09582e6839b17fc207408593b202140e6402387e60f52010c0210046038a042c0850317062c4e5426193a20b6c130436386c60d92253c037017a00b214bc29713c10dde0e181c1029505560aa83d886eb0ddc1ba814a894b068c0d3814e888b08b4109820c85f70bec22289da807300e401644a38aba0eda19fc33f11322762250c2910526052a000c7690001127e4e580e51416037a23ec9cb024e020c07044419bba37ba0fdcdd11b5a07ea21ecd871b3110d66ae8d76886735746b844319a6e352a217cd0d1a410d666868d2686ab0d641aa442d98de3212215cc6f19150e166218c5886af310c62f421d843a30ca0f1c1e3181d0d165fa8c0e83ff078c60441e597ea30220e8c1d1088236220e8c1d1087a35ca0e8c1d1086a357a0e8c1d1086635320e8c1d1070a34e20e8c1d106ae348a0e8c34503a207940ff8cd6868b0d1468741d1885207442188c9c885310942178c86884b10942168c70884b108c2158c5a8847108c2148c44884708742128c34843b07dc2118c1e83ef078c0fb8c0a8323057c008821d0321078e0f581e317ed0d3645b834c82db1c740b68895122e25d44da44578e6a184a224c98f119d0d4e4d7891e869f26bc30742459356145204bc245012d0bfe23e84488313062422b419983122e0c0cc8353173507ae0c481eb069e2e120b4c16905fd113e0b4844e8887110c227449d9bf2382224dcdf71c1112666fc8e06892f37dc70344959bae37a2249cdd71bcd12466d28206891f35fc6ca448d9afa3652245cd7f1b2512266be8d92890f354c6b544859a5a3502241cd2f1a8112066968d4288ff34bc6a1446983f234620dccc910371119e64981b888cb319c63d446398ca31ea230cc6718f9117e61d8c4e8017002c615445d801630a222bcb8303d5062622b818916b1115e5aa8b6e83bf396c0ef41fd9cb2077a0f9ce5b1cbd07a672c8e5e816f02dc60941b1816e3042005c0b7001630520c9c1b117f102de22b81e903fa07cc05b81931785115e0d88bfc88ab06c45fd41df9cba077a0b5ce4f02d50bfe71f82fe889f38f417f43a39c760e8a226ce39074505a670a81688887384c0b4435f9c220d7a1a5ce0f06bd08467068210840f36cc10342019b620802153cdaf054e0d2c6dd42a7854e371a220cd6f087b356c21acd49086734d41c2cd1f06af0d1468541f999ba07e20f8ccdb03e107be66c81ee86ab33540f2434583fe0d541ab8cd3068a338a1abc35719e10d561aa8cfe8373328c0dc41d79942075a0e9cc9f03a50d6664d81d083ff10c40ff835919320e14654435986b232da218cc83085f31b4216cc5708573104214cc31084b306c211cc0703ef078c5f941eb973206620f1c353084607dc0f58bbb172e078a211cbe317c90d4e5c0834f96aa2daa0c7cae9031d085e573818e83bf085c0ef834f1cd1077e0ef8e70842f085c1a9834f1ccd0d4e0ef8e6e82d305a471483531c3d05a60b48e3286bf0d7c71383531c390d7e0b48e308423084471283531c3508460b48e2e840f081c1a58dbe840f0a9c6e5420184020d2c6de4201854e37220fdc1fb069636e20fdc2a71b8907e60fc81fb068a33aa0fdc35719f107e61aa8d0683e307c40fc834519d107e61ab8cf683e30d5468241ef83de07c41a28ce683e30d5c67a41ef86aa340a0f2c1e503de0d1467241ef86ae33ca0f2c3551a0106e60dc81e5070a32c20f2c359197d075e10881d7070a32ba0ebc3591979074e10381d3070a32b20e9c3591975) (ReplayFast.packedGroup 6 0x74c0f741b18362309205bc0b7184d11b623684948acf11b46f241f9854e361c6cf41f183e214b40fc8d1a8acb07c468b455783e23452153c2a70bc508066d18200878b033c1e2454f8182153c4e6445b931a116c4ea45198182159c4e644fd8e3e274a271c0c10aca2732251c05509c504b6109812c843316dc4ef42178426086410b863c888f164c4e942c98592277a127c6650a06128a01cc2870071008e4ef8285004506464ee8453049d0036006819087930bec223402d809600b2189cdfb1bfa0c4c1e443718aae275a1b2c37106c90f761ee89d8876f197427e8519076d07660ec89d6849b198c2fa862b04990d1622a8344880310044ea460b916a2732304c9e108e20eea177c4bf0f5d095e17782568c0f17d41e0457d9b4208021e2c0d102950dae4e580bf01c10da64ba83c4865306f42be430786d20dac0a5410b93a60c1c1e040cd868e0ca2060c0c1019a272a084c9cd0212281408546058922124a016c0b10059049e093839113b117166c582f98bc6367415340ed81da0542093cd8105f2360a08cc01d00362e545c981270232272c2e489cc8b4b37646ef8df5093a110c0b585a5053611342e2834a83cf079c54783e289e735e427982008bef34c45258d32887b10f40fd42df8f1e0b7a17dc2fb13a5134632e852509a108be4e6822f0211154e2a984ff0cba17aa2e8c5d11395138e11084e2860f2a2418345f393aa314c1cd8c5d18e516f626185bc8a67272c5b485328be3380c1a543418682274201ac3a9006a0ec22f7c9d30e360e52051c9d50b2e0ba405145ed8ffa20040a645eb900214941db438398f20e0c6298c5c8aaf082450a82028a7b155c29e815087930f244f545d998d2176463545e988da378a2f3c711121a0f122f2c9dd081a0ea22b5c9dd081a0ec21e5c3cb13b90bce4eb856b05e510864ed8421077d16ae4ec82eb14160b92179c053009e0bcc4eb42678e560dba0c5c267031516562cf8003029d0bce38684a907c506764e8819b140a0672136c9cb098609b20ddc46f037504ce3d88077026605420dfc5ab037e275208ac5c105e5044e089811513d50a764f0843f053914ce07581eb0b322df21e3c55f0c5a133c1e3419793b61d440cb41a393a2054c0d1819a89df27642ca83de827304e46fa849d0b8a13ba298c1390a6514be09c84ee892314bc24841fb8a6214bc0fd421182720842153c52f054d11560db845486ab14b41aa41ef8a5a07ba212c1b7031e109464541f18a5a07c2234c52d08d106c60db81b0832706dc0c941e3831e06dc0f140b7836e02da0ffc18f036e07fa214c1b7031e10a210ec1b7031e08720fbc1b7031e07da0f5c1b7031e07aa075c1b7031e03aa211c1b7031e108c62f445f8016117a221c139088505a609c8168889f04e4227435f82720d7a1a5c139069512562988494892714c424942018a5e0802103c52f1b4e081a2f1c5311ba511b62988dd488b315442aa814c8813226c1e2425f8eba097c4ec423f88b210241a4823f08da0022105c9d70412288410545e1870630f462345d98d961b1c0a845d793a619642e9c6b700c9174607189ff01c10f761ef8a9507b9173e20681570349099e13389d28513276419982888b932e542e48b9281e72d445a980f30a9e272a2e6c4770375171e4eb822d041117167028ded1be116f638d863c8b7737ec2cf8dfc8b73063c0db8c05043916de1fd85b587aa29641e945b391562212155c2ab1a4a34246884573827237d42b9849d089e0d2c2d8c16b089a0a6c2d2440188022a241b745ad8f0a1e240a645ab8cc2274a22ec3cd13b900a645b88ab0559002e0db845d0b56300c2d48029001516ae0d8800a8b5315045f7453193be37341b98dce836f06dc4e941398272277a296c52d0a622762297cdab1b5214bc2d3c89d1395169673081de8053064c05b40278052009c07045a3817e14022cfc903120205422cec9d313aa1adc1ce808b080504c609889da8b332e5408b8b92826b276c3ab87b1026a0efa26dc4db13a900de4c68416805b00dc016407b80de01ec1d54597877201b41d944e193aa146c270459594de0b322c9c58d14da073217bc9cd02a2133417b4591939a170428d83b88b1f10341f541cd93a61ad40e6458d93a61ad42ff831685c3244c17089da82371eac08d87a88b1313344e88233139913ee12d84fb02a114a612d85288aff096c0a887570f61145e28b87b08a6f1f6c29b457d88a610da287c9d7045a080a047c08f01420eaa04cc84b0a1e215404c81508ae7380c70282811bd637c22b7c09b01160eaa2b6cdf11bfd06d660b81b51831156e0ae84148aaf31a435e8c6a8a9330140f242d593a61adc285819993a6103c54084108313275412d831b05a903ae0c480eb03310e361c683b08a8f132426180dc842f18044e9418f842e13240c74545982e193460c45439bf6240c6fe4541982e06ac60c412d93a6086409685fb01b2190a29fcc3f188d14f663486bf18d50ba620180ad06dd027e166809f05d114ee3e68a990f9d14e626687cc8a6f130448c84e48a6b274c35a812c8a6727746f68281092e37cc70184ee8a63333c12f8cd08a5f36a419f8daa8a5b333c3ae8cd08a57215404c884a8a271acc289452982a207843aa851794d21eba18ac219062a274a28ac2670a1a0372096c9d304320c5c2fd4127972a))) (q (q (ReplayFast.packedGroup 6 0x10e66c78d8b0afa19821ddc5f30a450d4652d83ba869b274c331870f0871025e1a6809706a119d610986748d1703ac0f246899a521a1e69e86648d0b35b4219406393a6198c03146838402081a330c2f9027111066ec844086b334241ac837907450f8653883e08b2b217c42944f79bf616546fe44678ace16946f982811c06127427b429b85362732153c1c500220a9a0f8c46703e118b631681f088d3119c23441f38c5a11a20b5c16b03e507a60b581e8890f198424346678cc2359a332c6611ac906c60d88666816f02dc333462f991e18ba32ecc230cc90c1e18389e08c17222445b8899112e0c8c4e580b50c15146632e89d680031fb400042778a3209da156c5590559182630489e0854b0fec17083f5054a09f2249c4931399128e02784a28d030d6c1fa858e8cff0dcc46646778cee275a186c30d13b108260df8208846f08dc4e543c78f120f1a2e7c5cf13a107263b681c88cfb0ae424a44e985720ccc27444dd815a1372133c9d50a4e099a031c06313a50bde4e6872b05ed19ee63f85228c2331cc1c9442d885a1842212cd6d1ae9074e21281d28cf3019c0a64303892e0c0a33bc54b0e561972335c5e90cd510b62168c72823f2e5408f8b928ceb08cc10641238eaa1f543d7412197260484091460d8c1a274a216c39b18a90d5621683548ce7159c6f941cb80a2072a183c3070ca110b61c1842c82f3275c05f81788ce334941d1466f8b8a04e2334cc8d0c5d171e6fd85c71bf9197632c870f07c919566108664874734ec334403f899200fc3d441fb912e07ea0dccc7f03710b5e16b8c4887070b5c1c2429b8a360e0a108c21107460a6a30ec0050329148e64481d289ef0d2c2d84123824627aa1e2c3c5041910a621483548857125c2f4830389ee14ba0fdc25b03f502c625f87aa809737ec2158dfc8073012c058803881ab183c0a684cf01a90976181825c886325d44b889ec849f148c127442f885e10c230ac65b0cba05322c8c85f07b915364f082b90c1107b663481ed18d514c64e688b50a4e0ee2296c9d7019614421b8c18706e113164e98977089b180408542778ab2153413b89cc88731434031c97700c500063a98000861b143418643b5912e1d6c3d4438380be017408a83b514d616420fdc4e5097e07820b1c16302a1075e4bb844683a3278421c844b082d06de226829a827313142b381390a621872060c3830caa03040eb418f8706030432a861503f614b40c781b703a236620dcc383098a06e22d2c4c50b4919b626281388ae713142b945b98caa03042dc466b898a14c2297c4c50a5d10c61c18430884b030432a8424890f0e0c24342a987060aa20f1c0c103c507fe06081fe8853030432a8428843b030432a821c83ef03040fb40eb818203aa16bc65505ad108e32a80c10845117e32a845e801719540058c3b18a105ae262816a8537131414d46698706353a333c6551871199632a8c368cc30e0c6a8430d912e12da169c2d307710976186825d04e9197e4f08417146a0eea32bc54b022a166a193c31f143a0c9a1a3c34701960c72275c6b509d504fe09f83d885ef27342a588b5097a0bda2d8c4c5089e16c2215c5c702c6167a1c9c42b03a50e3e1c7839305c517de2fb8d1c898b2774724845b1c950e0e6a283831a8a1fcc6a3438393b20af46a3425398c60e0a11bc25314ce08da156c4e30a96131415640d781ea035a0f6c6bb03da2752063c3c1018e104232acc2d037e30ba329c9df07f60f522f0c9d518aa31842f0465193c210fc15c83ba8c9f02fc19a831e8c93278423782b9053919062f48df28c7310b41aa4325864a29241914637818227345bf859903ed168e23985a28c3f213c54f884c8a67277c1b0846f004507ae446889d064d03ce06081eb0a6503065a88b5301e603044e646119892317430f41bf837e18444eb46358aae34a2318c9d9112e14341854609887e0d8414e8a35082d125619980b50645107e3318665029907ae0f580eb0b922dfa1e9c9d7037e18221d0c3fb07a504be089812f0741082627e86d104110a9e1ba841e8223272c088803a805f0b8c01782ea83af185415381b70a5a063c0e88d9e83a718540e941b98c2a0f9c63181b918ee11a4646848503ae0aa42ab84891a52181469e84971aa2125429743558c2a0d52317c61503ad119e30a84668c5b18540dc450f93ae11c4287403b939600ec24f453f98ee0e0c1cd853e8c53274c18d841c8c4f096c0f084c109c9171e1e5845d029d0dce1b989de8a1f275c2e38a150a1d189660b86551831188e3b3885b057d188669887e11a65187e63a8c3d070918766ec8dde8b2b11742ca40ed89f203b4321461b8c8a29a43214619872e180e30189d28c2f00140a845958796165230acc9709fa325205bc0b7180a3032309c46f0b2f0ae428043ff8a4e165a10fc9cb029602ec10f42a38cb219a44ea89e108a60ae423782a284c727742298262879f276c1ff8a97079d184633489d28c1f15742af814c8c1b27b435c89710821178e4258a9d109916de440878b063d164e23b820c892b35947018d791be6363c2be85e884ef09dc4eb44938e56152c1dc4491830e08b420144658722362a230c751096908264eb8205143608221f3c46508c231a46358c6118aa28e4629409b87ce026c1fb446d892211b2103c20708d907be103849283a7) (ReplayFast.packedGroup 6 0x274c23a87510eae05340a885f9097e1bac08541c989d20ab44e5415985c21ac20a5c04913c20af423b82fb13ba0bf40e281c709420b2a09fc9e102ea0bf2024c04908e22782024c9e113b601242ac89cb0ac62734109823313ba087416540958d76025204bc3fb0452163a04ac18b00c901264ee89e1006a275427182b90b9a01244e582cb0db2009c4e989e10dde1e2c148829302ea0bf417d858d04b602543a8847505c2194a04ac4590bf20f042b885750f56024654b87ae8093278415c89dd06da00d44ea84e30426168c27484cb05220a4c45b81750b2608344e686c30a4e08d42a5884b001a1da40a581610c1d010e15c81590abe15544e689cb0b460a442c94035806a06f44f0404187ea1ab201ac9e113ba1bbc36c84e308e20db4229844513a6272c01a82b9058a276428682230782180c05784a100821a0201ac9dd09c611c422289cb0a96273413b823f045a08341078215081a0db40ad8453006a06442f283470652012404b834300860d9c192809105220a4c19581c9027e025204bc2ed0d6102561e482ff04d1010e4e68343064a010c1174041858e0ae4186402793a6141c2eb400d858a071c4e58333001a01fc265802706d602540208096827f052c1b1813e89df1f6c29c43df9112146a06ec3df09de062c06e452f9ac235ec2478605092e1b242974685939a061c11686a3076519ae17c83518d0a363217ec9e106a20bf21b7c15d02b60dba330c4a90c79194e4ef840d06da0f5a1d0c2850741068e02881a2844b272c11286bf029d11d636987b088b7116c4ee442389861c542cd41b18362305c05b819317de28c460c431993c211d44d3409f866a027a0d2c1a513c1047608e89d8839b111c0e6421d85260c620e9c1d3043a108a208c0610d390d5e1ab89d2863b1e1c3c5841106390bc645582f08bfb17f44ee43d38cb20f4a07ac0b901e903b607689cc87430e844ef45238a462782099c13313b1169e32989de85830bd448d42a193c20a8420c4079858201e220ac9d50cc210521d6c3ad1399079e0f389d6849f1fc412742a7801e0a9a074c0e91b01104623789de8033006400a81b4811f27742d38190811b023404786d70dda1042190c9db1bb619aa125c24b06411be60b280c887c712a41f146f18942184a33cc0a50cf10bc645b88b505e20c92074cd83024e03a209bc13710991b4636889d28dd715d43d546dd85f60c5a36dc5f50b790d1e23b828b068d1b564ec833300fe0b8a369ca670f591a0634089da8da3141c1ce46cf8766045c2df437b93be0dec0ee425784ae052a03cc07f00f11b2e6bd848f0c0a125c221816b036e0d2c364ce031be617a42be86c7884a3642362c86710d627b2361c24b083113a605f84e8857f22ac15f46c183160f02252c9d1094a053c0a9819c8a5714ac12d46bf8106174235ec031029d1aa603f85d08bc3066c0ae826106732754395840081af02f406b8150835b1e1c31341258d521f8c0d640db9396020c19c812501b513c622a89d1180a3034278454f988e1784631853e889b274c38d844c86cf0c741b3854f139510b62868897107100ce0288032884703cc22a8c0d0caa3124211842d13a516c6701834b0b61191e26189110c8d033619980cc8d2b276c4e980d70d29142644b8508813f2264199809e8d63277c206836d074900062d6800085df1f6c17746af939a2dfc2cc81fe8d5b277c1ad840d07ad1aae684842e8b63113c2d881b70d3e07a22d3c36d13bd0cde19b85a68bfb0db42f241b5982e30644e881b50bf9119e1ad89dc855b0a2c15644419bda119c4ee43a982ba1db41d4435f9bda37846f88e05089e07a40db835f0ada110470044d385d2134a354c5130fca06b2120c28b04810fa64e5889709860fa220fc46f083d06964ee819108a60e0420d403380660692263c10509d509064f0824106da2772120c41308de0ada004c241001103d607a8661098d190e38686010c851a9e28581fc8d4b1c940ea46a38a4e2752331c5fb06ad00ce019819a875b0eb453e83aa8c43225c261827c8c0f27740ad856a8bfb06bc0a7456d93ba37b4140856c8a93272c286826c87c3198c303411d823a08f41f044f182e212d62d48654883f0a2c27842df85be12d21f1c70d083e0f8a0b8c3450a921972076c72b02e101764ed805d00c217f407683be8a7b0d941234331987a311c19889d28903347424284811a6234cc3108d290fbe155c29e86a198e618ba34fc47913bd19de07580f316fe19dc5b446898aae1a2234ec05b0bfe07f217ac2f513bd1a6e4e889dd081a277a31bc9cb16d218da318ca9d0c6105e614981788be734f424344399aea10e228dc75b0f5110be68e8379085d0cb619a832686470cb41a183228973225c25c827c853f311c2f941df8a360a7a0b5c16b03bd1a6604981088b2705d433a4179852205e218cc291063205d42c9469785f6197a124c03904911a562ff83be82f3275c0ba81788b230c344e545218a420eca090c121172904ce4bb850b0b21027e04f8133059906e668481b88d27362c1004675816619d2329c2850ca5033605a80cc8d231594694468f9b1a080203cc1c300f11a3621981f889bf217c26f466194ee0a7a284c50910be20e21abc65909d61072198c357085907362c681cd09fa062c1984523838209420fec65909d61a3a0f4c1e903f9)) (q (ReplayFast.packedGroup 6 0xc0c69281631a220e0c308428d851a05422dfc2f90392362a2dcc9cd16fa17240ff45b38caa16a40754595870616a41c2451d8a3a16521bdc9df081a0dea2d8c8b50bc5169632981dd05c20c6c2d1c75b11121ec22cec5e905f2014a2cdc4c3111a1eaa2c8cc5d0d410006000814c81d703ac32e8c050d15162618689d889070d1416b848317dd0c363ad89770c620c321c5c4550a120f9c19b838a86d70dac4e940b18d6e02c20f1c36303c515d669f86648ae334fc33344879a7e121a2b2cd3d0ccd10062b284008aaf1594695453f8aae100229cc5571a5514866318c76836306c4626400b8362002a05bc0b71895142605b8c4c88ab02dc00543858b720e121a2c5b9189103ce0798344879703cc22a40eb81d60d12046c56f0119004e00983ca89e729441654179949205e208cc89302310e961d289de8023071c008425d84ba277a1b3c7fd06cd0e4e1c989d684d309a44ef44f192e6179a0a5c06102950e861d089de880708cc34242d385a6273200bc01713a103d607a89d486431e1c2d94249850a11bc124416798fe30140d889d518a6059c33b862d09e20c821c5c6690c590c86190866886c703ac22a433793aa314c1cd836286433134630853e832b27345bf859903c5059e62989d50016118c1f3839b187e312a08fcddb09161814279832082331f5c2ed816681c3272c19f80e081330cdc04c40d993a61c342fd841d01b2191204ec119023e0e2c0ca408b81160274201409184b602441b844e98bbe17742944465886a1192208c41113c1132e29388af109512961e18a7f074d0e961fa83a4893335b46ed8d631aea36440f7832104020d441c88d8a86a3356421a83508797272c05d86a8866f0cdc3e4409b9396130c04d41639bf637f448083cb02c5120e2a089d088ff0884284425d881a097221bc70f0a1a195a1e2c46f06da10da008c013002211cc1e2447b9bda35e42478d910c0a15f409c85e905f20c0c6c58543019111de44b82ee88eb244427d43eb9b2e0be2029cdd91bbe169434f866c803f0a1423783ea802f007c00d8017081a1292027c053009e244425d8660888b07a423d816a8253277c142812888230db417f423f8bd208fa205c9d5082a1cb435244098df203a2161c2c31b01100623f84830bee34a21f0cc3d0a9d079607981e48793149c45a85be8783277c1fd8652873b1c3c286897708210a1e125839c85070a0c14382128773092c2c640b18d6a0c6c058439f85220a4c10943938ab214620edc45b03b50dc612d80b1816215fa14bc2b9052d0a7617787db097e0a72109c1750cf60ddc10942f5981a1952111c9cd0c1e14840a6421b8cd218bc1118c7e84330bd415b40dd93b20b3444c80dc8253277c23b82188077086c094803a86d71c3436085d086cf22ac3b4884a86c7318463b434d9a3a0de433841638c4a058a1a3c50d0b35076e0ae81db04cd0ce63ab8474866f01c43e9433193be102c19842cf93be0a2c16741058a4e22bc082433185160ada195c70f004d0ca64ea872b0a4e0ba2192c4c30c750bfe4f0845305410bb63ab815085871b146c1426f912e09ba15fc507046d0af625489110c0216f2156c1190a8a18740da42a789fe0fda0f6c62b0db5074e261863c82e316e461e838501e605c419889d30726074c0f685d9000a06d214fc3e113a502b66c5857d05f2081c22040ab815602b214eca970f5502b6056831684ef01f40a8426988de194a12ec35b074908fe6f984990b6104f63e4813d0fa108d64e688b501d9034e05f80d3096508be4e584b30e36143453c83e884530ce41b88400844b273429388af0e56158c1dc41638a8a058c0da4223837a084e4e98c3d053d083e0df81a8841b1d9c2f141c98192000c074414b847a1d9c3f582be801b00344e840a788b60a8204fc88713d9025e23b89e105720122044c9d300ca09744b9890d081101264f081750539010e26d8504801b277400683f508ee1ab201ac3330449003623b89e1008600344ec89db006a27544ee86ef0db2138c02482c5058602244e6854b1396084c04f878b05160a4c250817502c20a9c45a820d0c1e180c31187690c52025c1ab409f8596277204bc5890fa10226031859113a5018e2c9802d852600b2024c9dd008600344ed80630dde00344ec803513aa1b644ed89d312ee0e7c4ee85630a96272c02481590eb61a54109804309c6085412d809f0f5a132428a84c480c727344e9830d139619d40e281c709420b2a021c043139a157c00689d913c20b1c4ee836d08ee276c01a86ef0db2274c4bb806308ee07140e384a10595018e20c845b04ce088405380630bf220440ac82e680930a1432740438086272c00689d913c20b1c4ee836d08ee276c01a89d50dde1b64271867513a607140e38977012e16341cf875b0fd612840ac831f042a096c19b87b0808700344ec89db0aaa0d34110400d93b60124111804910fe052c22d89db009211dc044803513ba138c15e85cd13c2010c22881590392085410789cb0426168c148829302ea164c4e6800d094205841b2860f0c061d4407d82e6844721fc4f082bd08ee27741b682230d8607140e384a10595088e23b82bd13ba0db411184e30b9a08540ac8043011200d410789cb0b460a4414981750541088e17d8416841f275437786d90dce16342ce825b041d08563c582ca841f) (q (ReplayFast.packedGroup 6 0x54411f81a702ee05cc00280db029d031e1d8859f05b5031628180c510b607f2062c5030fe20f72055c04b0a79028614580cc80970a4c253403b9396012c01d83128137111c1b8409980a205740cd4093876e0532037c513082901b63878461095215d2035c88d057a07b43a882de80cf0d142d482d6807b02ac05e8150805f122c2a6400380a2061c001865913aa277c13289dc80072784001846f13bd000e4f08003030e01444ee819f0ca605ea014c76707f9000e0c380510986277c00189d9112e0c344ed80290dc21b7c033862b02da12cc1a3822101f216844e680b5022e04340838093116e119c2518023095216b413d87690bc6214c0a381d48053000c4ec830d13b6225c38789e1005201bc036861b0aa217d429984590b5a11da014c00313b20c344ed89df13c20d8444b850d09861c3c014802f09860362017c03d02c217d40f6853305c20f543c582930246091c14f8357005d00a600189d9061a276c4ef89e106c2225c28684c3030e014425983470b42273405a8117021a041c04988b7094600a426180d8805308f401482e112160f54299878b060a14a408c80a1033210c40174029830e168402889cd016a045c08388b7021a024c00189d9061a276c4f088970a1a130c38781ed0b5a14cc091862104fe00a4429403d8aaa276444b845904421d3c08e402f8d2e2752014c80f018d000e00189e0804b224c3eb87aa8007277c3178d1d180a16bc2618d6d00160d8c60685b303620f9c38782b91c1638dc00184e30ab2154437286e70dbe06ec6cb8c7f03a634244ed81f3087e182432489d518a60cdc10d863500520de43178d1d180a002c2d78363181a16cc0d883e71a1207cc24285f30e5a1c941cd89df0e1e074c4ed83611bb6382c5f7868b098635b4170890b122e0f54161878b073e122468886051a4a0e8c2b88d791b1e02642be85e90ae6377c17c8d8b1aea35846ac850d112e0754091860d05de00940a8402983da01ac14784590b5a03241378d590c59009645381188007277c26181870e1e014400189db1222180431d85e713ba08541328239033e275432686188007000c16c89dc80070ae44ef83610c12275439589cd054e0de43178d1d01361b8c3708167090a14cc6848c050b5e0d8c60685b303620cdc324821b0c6a17cc158845b087e38dc70584c31ada061c38780510bf6000c0648029073e344469283a30ae2186401240038e1e014402c800300e209542f381fb0b361eac12f86030c022274072802f07320e5c193803d07b61af204dce371c160ae44ef862f1a3a30142d783791ada002c1b18c0d0b6606c41f381870e1e01440e989db06c214cc30486491a12275419b821b0e561c9439684690c6a14fc2f9809b05c2242c48b83d505860e7c6888d25074615c4012409b8572277c38781d313b60d8430489d50e5627341538379180a002c2d78363181a16cc0d883e70a66342419b84690c92086c29f862f1a3a18d42f982b108b610fc71b8e0b098635b4035828f019200a41488293073e025c68881e71a4a0e8c2b8809b1156166c43e852a8137365c08f4025852227344ee811f0b9e365c25080c5061200940814099987a15141c186390d561262014c2b909861c3c0f5827304fe130c387827300520a643d4809b0132141412f85010fd6147c16e80e483d7130c50e80b503d6026a153c4c30e1e1e2c3c383d5064e0b8444e833303da0a9a2fdc5fb0c7619340cf89dc8a571ed429542dd85ba187a317c9e113be0a2c25589dc8c33009c27d42838c6a1a441418d088a9f30f42a743498c320322004c45106920022155c69105550ab616b82ad068918b6334853f0c6a0aa408f86871a621f74699406b80de01ac31f46198c960b0a2f3c06f00d618ea2d7cb7f0b5e2df22abc5570bcd0d1e44b8346854f0a9c2d644778e9e11da297cd590a5d0bbe043806f05de0b8430d825f0c3108e64ef836d0471182e2f6832083a718040e945bf93be173c1fd406d80da01ac1a345ab8a822dfc1b18c0d0caa273433486a118fe3174238859305ae2d9c0ff45758c02191a2a6cd7b031910c6396872508610da638883688a370d8c6028c0c892b35b41c88d751b1e362c34143f79ada0e4434642eb88de1532172c5bf1bbd0aae34382ab0ae908fe228844b13d5063621a84651b2208040f7823e81cb0bac2d582e51396062c44e870f07ed03860c680e501c2132428d442d866e30fc2a743478e1e0d1a195c32b13a5099e13381bf0c910b4638684f901ad0b36216885505a2272c45b88ab0c16273424a82cc86ef128416542d985c21ab2057c4e3063d003e0078377015d026e04d82d886432234190461d80d61eb2307c1870e56080a232c46506a10ffe39583fe85fb0bec17e432d850a0cb22fbc59903c616cc33486a1043631fc62e867517de0d121fdc46f0b99007e1fd801e890f17cc2f284868ab7274402281a7030e156c0ce45e78d0e15d42f2c5f71a49177607486928bb713f438682048bb3050428941d39222074a176c9df06da103435b86b50f0e194c0ee82e1111a04943d587b1097e0bb22e6c9df09420b2a079c0f30cba30140f245b18a4e16c2065c9d7019608cc101445d9bb235e4247860513b637b46ba86c70d9615f46fd8dfd0a86110422e85be82c712243028ded0d0e35e423d8d8f1aea15f46b085e90746) (ReplayFast.packedGroup 6 0x17cc6cb839b18a6150416483a5073e376461e8d111a4a0e8c2b880e51a3a272c00089cd009603e468489df16fe2da41e581950b660db4164839f1a2234942848337043618d41bc83a30ae210341d28dd90ca60fe410a8005001211541f381f10a7e17cc05a8d971c161d6c038839109161814029867d068635b46f6803b1af2363c2be85e9060638da029c3911bb2355c6b08d7b1b1e15f42f48e3700a60be46c58d6d1ae903966ac8d611af61b1c247857d03de38dc07286390706301435740dd97de1c343008911068a179c1dd8c051a2234941d18571020a35646b08d6d1af61b1c6ba80dd187a123c2be82f9070a081c2b386390d5610cc71b866d1bc2041e21e818f00321022082cd091a22244438680b51b2e06fc4bb8391091638dc06b8d570c261e2c02a40f9816a277c124824313b9012e02582cf13b901de6c58d6d1ae9012e4ee80771ab234740008b7f16d2272c1e581950b66142419b821b01f2342431a83790d0e11541f381f10a7e17cc48886010e1a27541cd8c53139a1664705810513be10341b6807713b227340288653059206140bd8183033a055c025410597de179c60280851a2234941d18d611af61b1c2478e371ada35d406e8201040e004463f8139187a040a008c9df038a07d4119801107f5040e1c283791a12347431c80c10d560064219840903f103766c5835108121aac00c80dc8097272c199804b0522087a07cc23913b901de38689d5000206fc4bb87eb00ee08e44ee407792221e1c444875b00ee137c2c681e081cb277c70582390ca61aac1fa83511bb21672070c88b09e1037661e842881b714241f0821a81b318e435540bb86ba10fc14b80370175035e6b685571ac235e424a843880870ca402140cd8d6e077a063c57d1c6e10aa062cdd90a5d02ee113820d09d502e616b8c0503fd02ae1ff89cc815310340d0401f881a0db400f409393b2194421f830706fa1b52040cc53070630140ff40018002277202ec5ed012500ce32c872b0652136c2bf815110e60412014c3cb0caa3014606400585c2194a000c0050066020438689110c02179c055839b16d20f2c22a808117de03cc28483e713be001412083790c0224443868c051a3a013c2f380331aae1d6c4bb836d081a382c4e58391018a000400289770066020438686011222179c32c89df00ba235c014405d819a37645b483cb01022fbc0798509066e314c6f6800507220e6c30089110e1a30140f289df04820de468e804f0bce00cc6ab836d1c1611544e580511c6e35b402e89770eb60efc32c872b0a4e29ac07a80db047a1b0c1638133051901764e68b7f039616642fb84d9068a112402e82c5058e13cc18885bf026608e46cb82330b7606e202ec9df04820de468e8b6907962fbc0798509066e11541f381f1090a0aa46298c5d1ada38dc6ec839107360db470589cb0d8601743f58d97065a342431a8c3d02c5017648889770eb618041df86590e1a0174054867f0ed20b3442d823d09d607f447b80b901ea206420586e109e101761df870d00ba0b4411e87670599000617388f3000214cc1de862b049a34240c8815d18a60cdc1d7856b08d21db46b6845b090a16c415489cd16fe12242fb86350d0e35e46c780851a2234941d18d61092a35d46c582010cb238dc168813902960faa055c9d51222277c20680cd011e0e1c134408596d2272c2cc8c5302e100a63ad858d0c520d5c11e8028810300cc002875b13be0db42068653056e0e841d282e10f1601c406b80050eb6277c20683a10ca60b841b682b70f1601c41d2803312ee020422981b304c6181c09980c6810318044ef836d0cb200143ad840d0742194c17082b70f1601c414883f907de0e940198977139601443868183030202140558365139a106405d84a10012112c040811301c1035e4ea80cd88a60db420681b302661d6c4bb82630c0e031e3b6859f026208f40a8825b07f901c6038861c810b0b844bb875b077e19641b680510e5629ac07a80db047a1b0c16380ab061e05fc06e4033800a277c4e5808500a2036401989d4810b1c3448886010bce031c19982b905e2180438684c5010a0d5a063c9d50821021640a862280ab0b54262858d104e0782002c9df06da276400286508067277c1b6840d1396194c15b804b052200cc130400593b20ae417e89df05460db420689cb00a200144ec89df018e27644ef841113be272c4ec82b90666036438682f10c02013c48885e706da029c17e82a301b6072c26a8245010a0154072408593be276415c82fd0546136422484d5048a19fc05e810b00ae0212063c9d5082100160638653056e012c002829101f22752063c70d122218042f383cf0256035a002c9df06da10344e580510ca60adc025829101f2277c15c865305c210341b680a705fa0a8c00280c7019a273207cc2610067272c199816f02ee05cc01940c78e56149c266836f09c2031a072c0bd010a042a06dc72b0a4e0ca427081510eae1d9c09b83be81b30364229800481b3277c1b682a0819b277c15c83c5087610341b6865307f20fbc4e58333016a002408985d100fe0ddc0ab83d90c060daa019c365043d00164ef840d06da194c1fc83ef014e0a8c4e583330896114400289cd016a044c2e8807f06ee055c1ec817d02fe127a002c0510e56149c0ed84cd065200cc0d184e10bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x1246ec403993ba008423c832d13c20a14279402193c211e44ee836d066227544f089dd06da220443a887908f2196401085a702b200e44ee840d13aa27841b6847900420adc2d3888110fa21d4023830113c2056432c89770eb6168c26f803f039a096a023c9dd0042276420689d513c20db423c82b705260a4418081590ca6169c440899910ea19640c2818302f606740ab83fb043e057c036859b013601d407b896f01b900e607682250002160438780c8805f38dc6ac8d61187a35ec07c80d9031900864ee89d513c221e423c891102fa24444ea89e113ba0db4206888110fa21d443c888308f202d401085270e5608e415b8301005e10344ea89e106da11e415b831104721cac3868601009e2444440887510f2220c32c8077094a18ac0a38071079205cc0b7857f056a175a017c9d90b1212dc1ef80710316132436780e28043275448889e113ba21f443a847916fe00844bb875b09be065402d81ac804327744ec807718fe0ccc4ea89e1057211e42068009016a2444300870d06da22044cc8875133e21e44418659180a008401c80570ea208e403585170f521ac403887d90fae0494264806f080e0c5c0ae818b05f606742a380e3082e011c026844b025d008660289d9066627544f082b91ab22fbc0c980eb0a120cdc05a85991222180438683791a3a27742068ded1c1638dc43e888308f219641cd8c5318fe19a41c58485055200e411c84a51a120464254815f0aa617ac1db85cd16d2062c61e8157068a047400e819d0776376431c817f004234441ac86ab081216ec6b0802e82fb03b4000823902f905be4ea83b9065104166b68b691a120e445f7819316fe03ac284833713aa0e6c6298085020a05bc688814f06b21aac29c84870036358421a846507ee122c6bc84951b22080409c419586da103414282b680ef27544f082b912221804386836d110221e423c865900221bdc37480a705fa074c27c84db0b1a01da01ccd5906f234745f7819301d60e2c24282a90a120cdc33485991222180438689d513c227747058e37110226644cf887908f219641cd8c530dc21c940e9861b0c7a13e45b48071010a0d24029848b00723424688834d1ac235ec3638c3d003a18e435583510402081c09c8d6d020500e64ec82b906da0a141bd80390f460f543e882950eda1d9c12b84eb0dba1b52037c9d50cb201ba0c7cd11069a35820a0c2f307c5027e2b1872b03b10266446837080eb275432c89df081a29fc0d5809911561a7c4f08787000a0f044cf80e10d6e0bb435986b90d6a0494038826b0a7601d40a0809f0f55026620a815d0132067411a4181849602f20bfc4c109cd05f62a9806a82ef09d44b7831682e713042574171814e1384194826a80ef01c413540199ab20de468e8bef032611545bf80eb0a120f9c19b8469090a0aa4629839b139a38dc4f08e0b122218040e984f916d202142fb80531a220d346b08d7b0d8e123c2be846d02720be41a8842f02de0064204807682df27342cc8b7f187a10a20a9c153035e0672076c9cd0ac603b20b1c4cd0b860f220a7c9d518a60e6c2c8414d86f2347431a85f31bda276c1408ddb1c6e34441a6801b0a5e0e446b6811e8297226c27841478656156448884c3111a166c230811b029a13fc2f78277084504de17083d681370cac04d413587da10141eb413184621452086c3f305c20432095cb7f180a1a2a091cb6901e504761c7825c8233342468e83790d11045e395854b073a0a6c0fd40fb81f6065a086c889035904162a2839d05ae2da435740f9939a16645bf86af0b290396688834c81c3266407040dd8e5a09d2064c0b100c901463ac830a806b15143128050803b07dc2ca401b8aca17942b84015803a006c00a89cb016a00d2030cb950bbe2e4a02dc70d00b6018433140539a3a1a4402940bb86fe0e32038c00113c1014e1bc868680770e3c356403393be10341ad83a4800327744ef8033000207040e183fa8067277c019828b05962772019c9dd1a3a08e4684803313be2da41e5803b180a3034029800105960e7c6888d2513aa0e6c06d828306f20e8c2b8850907c21154629846303e2100424384cd1b2e382c0df807113b235646b08d7b0d8e123c2be82071ada35d471b813908f60be46ec8d8b052e032422d832880e337b468e82391a1200cc4ef8b69079600ec6028c0d00a60004165839f1a2234944ea839b01b60a0c1bc83a30ae214241f0845518a6118c0f88401090e149c53584cd1b2e1cac70581bf0722122c0388d6d1af2363c2be82071c6e035c1818d570bd20ae405d8dd880e325dc4ea85bb05a9014e25a80f2806700cc4ee40518c2e06d2019c9d5000200ec300870d099a277c16582390ca600cc165878b13be10341b681bf12ee169418b403393aa2764170878b06da180438685630e5606fc1498311052205d40ec887500a2275414b845b00650146019824b062e012e09a84ea807700ec4ef805113ba273411d8264807727344ef80011396012c01d8413083e0a2c21382b6807727744e58001139a275402580f906f22da41e58b7f032a16cc284833708aa0f9c10d81f11a1214fc68e86350be6365c1cd8c530b32382c4ef801118fe037400089cd0096004463f89df081a0db44e589d501f20de45b483cb16fe06542d98509066e11541f3821b03e2342429f8d1d0c6a) (ReplayFast.packedGroup 6 0x442017c02d13aa27841488063003a000432c81d8805b27541cd8c5317de064c22a846300421c343008911003a0a4414987871a1227644f082b90b3227746ac80010cb2382c016856310ee15a42ac8b7f02562da407580670a12148462e8c3d08d217dc240859502320aa43088d11069a35846bd86c7091e00bc00886f50466087402482fd09f2012c18a402f987a19643868e3712222fbc1bc8d091a3a35641cd8c7f094a18e460284a90d561d441a8827d040218cc1038441183235b4060402d93aa196438689110c021e1c4f0836d057222ac206800107ca0044119821d014e0bf429a831509b60c6c13587d102fe1da40ce802d096100764ee89d5081a061c395801d008a0d040748d5900420a4c4ea89e10b323014148839b16fe0d8c60685b30a120cdc62985ab02320de468e800b08c6342423484850552122c0318c7f13ba37b44ec8e0b0066376438680390ab22da400a81ff00ce171c1dd80e5005d00e64ee89d513c2194c149829100c627642068333000219640f3818305e606140bd862b033a182c0ab821e803b008438689d50e562fbc4888d5906f234741cd8c53180a002c2318d0916fe0d8c60685b30a120cdc234848505521c94396878701c22784705803910ee156437386df010e2da463f8643010a17dc1a48d1100a6122c1a68d611af61b1c5b48d590b3238dc61e801d0c721aac1a88201040e04e46b68102807327744ec89d513c20ae40c380390dc618ac300870d0e4a1cb43c380e11156196401d87690fa20c6c0bb403b9ab200844ea872b16fe0d8c6028c0d0b66142419b8c7f0cd204641bc8d1d0736314c00584631a1211a424282a90b322fbc3868601009e00043058b69068a0eec688834d1ac235ec24786591c1624444ee89e113b20ae42068ded0666050402e815f0bd612840c58157007606746ec817f0b7600ba01cc9110c021c343c388ab13aa2784000865909f2079c008821d05fa04b405e826a8043277414282cb13c1000623c89dd000227841b6833080032774010847913aa00044e6806f13ba11e401c821513c100e64ee8001007227544e6872b0a4e22d432c80570e1e152c24984bd0b0216142c380910d6a019202bc00113aa11e403882350dae1bcc27189cd116a149c1d689dd00720ccc39580210cb227841b682b902de01ac02b845b04960234135825b0baa1f442e8876d00fe17f40ab837680df01442a586d700e201bc19a828508f2138c18f89e1050a13ca037c9dd08f2278410a89e113b225dc4ea865902b201b44e688b513aa149c39589d9075a01644bb808d04d5016603e805880bf27544e68527116a13840c4826b00b301cc272405193b225dc4e6872b0a4e22d411a80ab05a601c42c085850b0e0e7421b823d00a1015e4e689d5046a157427188b50a4e0eb4395865909c2062413587d100e617543b480d50ba2058403f86f0807311e411c89e0800300044f040279ab235840138d7500b211ea016c52506dd000601c800108f227744ea802d0ca608540ac80b5030a060c29b870d00b604c4262402d804211e44ec82b9016a0c8c33e800113ba00e44ea8006804f35e424786051ab237b46b0852f0d8e35d427b857d024e19ba003c36d05920a4401683330572194c1fc83ef042a05642068009016a19643868185030605ec013804705f6105c225823f022608ac003809501cd011e226858b0135009e10f849f02ae03bc07880a8800302d44ee8001116e009c3c584f30639009e4ea870d0c02008423c8001116e19f44ec8977007224443ad8255009a16240388d57116a22cc54c8e0b00ae08f4294815104b6050c1fe853b063223d44d68353058100064ea80390e1a27741b6840d08f21964013804712ee01b4000878b056d011e1b680b508f2276415c83330b6e01aa013ce0b0072277423c8027008e017c3c584aa80bf00e46ab805f026611e4488875b0c4201c412a826b00ad009e01c83791a3a27541cd8c5317de064c22a84631a122dfc0758509066e11a42428e0b1222180438680b513ba10340108d9708f219644ec8d5905720ccc15485b71ada01bc2de832509861bdc37086f302a631fc33481191af2123c0138d091c6e30f462383bb1a220d346b086c71aea15f4236813905f2362c6c181c9107e20f4174402789a20af43a8846104aa162c013839508e901be01080b513b2184c148829308f235b415c803906f234744ea839b18a62fbc0c9845508c634245bf80eb0a120cdc23484851ab20aa470585991b2e2da431b85f7068a046462e803e80031d6c4bb89110c021c3412a804d000101b62c689d480d7275439586010e1a19640b7800103021382000c9110c021c3403585e70002130c27d406b8e5609ac27c81730de60f2202fc39100720de468e89d50736314c5f7819308aa118c6848b7f01d6142419b8469090a11e4488875b0c422da42fb86350be60464245870d0c02013c0108d97044238dc31584f9180a0214688834d01ad015e71b89110eb618841bc8d1d13aa0e6c6298bef032611542318d0916fe03ac284833708d212142a28c050209013602f86a6808f11e4488875b12ee1c3405a89d50cb20ae419985b704aa015201fcd79091e35644ec8d091bda38dc61e85950c2234441a68d610d8e35d42be846d02720be46c583511b02360c09386ab10da18e427b8c7f0a5e)) (q (ReplayFast.packedGroup 6 0x311a00fc9d50a3a0ea4066401d8e56152c0b140198712163c0aa84a0802b273405a89d9021e020c084802b0511004e2778042801f34240a6400d8a7e0532000c00113bd002e0f18654800f34240724001800211bc4f04001800227741b689e08007158c057400180062734000800d13c2277420682630eda090445a80070b1201c4138800f09e608e4005400f93ba09442568218801b276400089e1000f277420682b713ba0ae422984ad0831000e4f0891100061d6c3008977000e0dcc1b082e6800f001c001800113ba12ac005c97713ba1034047845302b624443ad878b095a0a4c14882550366002c15c82470266003c2cf80bb0841002e4ee8250800f0a1425589dc800727744f089d90572000403c85cd0a450006000846f13c100064ee800105160b2c4f0400193aa000400189e1000e273445a872b0a4e25dc32c89dd081a0db4005875b003e04dc10a811700e20eac02c800d13aa273439586590bfe03d402083be801b09ac02f85cb019a116c4c5898102ba17f43b687d1027a09d419783688017275400189e1000e273445a872b0a4e25dc005870d0c0201442a58071075624440b9804d001a27544bb865900d9003610a826a800f277410a89d50006277400381950b1201c4000816d12221d6c300870d12ee196412a804d001a189c135825b047a05444488a99116614ec1fe813b0a261072006c9d50006016a003c3330572001c4ee800313aa1c34488875b12ee19640ca825500a9000e4ee8003059e2782003c78b0f0e0c9a001c9e113aa0e6c629800316fa0d8c22a8463139a22d4395852713ba34744ec83331ab200041b6800b0a82007c684821506f2056400c856309c6152c2af800d1b2e01c463f851b075607cc32a84850a120aa419b86690232001c27e80df08fa171c71b8c3d188e0eec688834d0029001e4e688b513aa1cac29383ab06da0ccc32c83c3000e088c0b080a50de2105406680130d6a175413540198572273445a89d50e56196411a80ab0a6201c42e085850e1e05bc27d40159bda277470580330189002e1b689cd116a27543958527081a000432c870d0c020adc3c58293050a0a44488800b0a96157403883ab02e6001c25483c302ea05c2005c9110c021c3415c89cd0e56196411a853107ca01c42e085850b02161c0ba832502361eac17e80c2800f0ae44e688b513aa1cac32c87690fa20c6c0b780650ade096a001c9dd13b200044ea8659016a0054005878b05260a14148800700e2000c4f082b902b2007428c817505fa011a003c9e113aa276405a80150016001c142878b13ba056400e8d5913aa276405a801500160a141bc8d1d1a12001c00c800d18fe0e6c6298b690796115423181f3090a0aa44ee8c3d016e0cdc33481190066376470585411ada365c6028c0d0caa311c1dd8d11069a009c71b401d8cb21c3c00e401993b2005433e801913aa000405a800b000e0a1414882930f16365c2cc89dd0cb21c34488801d16d2008448886010e1a0ccc15c82f106da275432c86f502ea13e405382fd09b6163413540219c1635641bc8d1d13aa0e6c6298bef032611542318d0901e6142419b8469090a0aa43868d6d18fe19a4602811903ca35e424789dd06da276415c8d09081a35644ea86590736314c71b8c3d188e31741dd803f1a222dfc1a680ff020205bc6b08031039235d436380ac803327846ac89d50002276405a801500160a1400386e718fe1cac5bf8363180a30342d98509066e19a408c83791a3a059c24282a91ada35e424786cd0dbe1e2c4ee86590042056400e80188043276400a8d6d1ab2275405a800b050a2dfc1b18c05181a16cc28483370cd204646bc83791a12365c2cc8ded1a3a0e6c6298bef03a618044888b6909f20214688834d1ac21b1c2be82071c6e30f407c86390d560d4421982f90ace37cc24e810706bd00762bb857b01620192005c59713c1001e4f089dd13b21e2c14982850522001c005800113aa19642c981d88017275432c8001081a0ccc38686011222076438389e102ea0ae41b680a705fa0bc426d858d04d605fc12a819d0ea20dbc29284a8800f27844ee800b13b2005405a82b90cfa0c8c4ea8285000d006600a8d59050a27541cd8c53180a34245bf8363181a16cc28483371b2e277401982930b320a442d581190b2631fc705800116d21abc6ac8541180a2da41e58c0d0caa0b5c1dd8d11069a358468e8379071612141548e371ada1172005c9d5050a1c34602872b1a1200546cb800b0dc60062005c9d9066600044ea878b050a278415c82f112221804386872d0cb2079c005814b09860c94012801d095213fc04480650bb214ea005cd59050a27543958b7f06c6301460685b30a120cdc63f86690232278470589d9057200545f7868b06f234741cd8c530016118c6848469090a0aa414882931ada365c2cc8b69068a317401f401d8ed211843e8858b011100564ee840d0002275432c89e106da00843c3801500e215643878553111a0c840018707026e02c43fe86790829005600a89dd0596278200acd5900420a444ea89e1005a018c63f801d00020e4c5b483cb0a8200a428483370cd204641bc8d1d0716121415489d9002a34244ee80b50b3237b41cd8e0b0066194c6ec802f0ac62dfc05c8e37077630f46888081069a18e46b086ab1af6123c0c685c70306) (ReplayFast.packedGroup 6 0x277c23880bf056630f44ee82cb02f22fbc148829302ea14b45be80eb188e0eec11c8d09004e011c19b84690cd201746cb800f006600044eb89df08e22774165865305c208e46cb8179017e0acc148829302ea14b410289d50c1e32045f78027066e19a46848c3d008e11a402e8b7d01d6311c1dd800913aa149c00089d7116a133c25d83b300d2085c00740099ada0de468e86350be6001c00f804f0a4e0db470588b5005218543b48009109500a601989df0002275c23889dd05960a4414981750a5a02fc15989d502f2183c6b6823906f2342461e8bef004e011c19b8469190219a402e8d1d0c6a17cc5be80eb188e0eec003801f009e365c1b68e0b055e0ae44ec8d57072200a201dc9d50a4e0b8445a860105fa0134021803d0cb618541e98221007603ea01ec9d50216062c17484db007a15fc3b3820d0eae0cfc426838f09d9010e26784bb076601a410b4009814e27646ab8391001100fe11689d50a4e061c45a803f01460ba40c4807310ee1eaa00ac1ef002900460218010805334740038008803337b424d89dd000601146ec801903d100266f689dd1ada00a427a857d040e35846ba8008809b01ec039863a807f131c2484035916a15842678402806700044eb803308e2277a019c001139a275c059823313be14440e382590072277200fc3790ac9002600185c51bb219cc140800880330a0401a40159aea10cc00640039ada37b46ba80510afa190424d8003002900366f689dd0d1e190424d804503d200fc1a58e031c0a37ec6fe85431be20f346ef81c900a5002624b8056800737b44ee8e031c0a37ec6fe85431be20f34172400193c2277c237800113b6000c00689df0012008c3f589d50a660d843c3872b0cb222bc4ee840d04ba14dc017810d09ae116c00f400993c200044ed89df001211bc011400993c2275400489df13ba00044ed840d08de0d6c1eb4009801a277400089db00061e1c299853713be0fc41f6840d139a0024237870d06b6006405a87eb05960c440e8802f0226043402a850b050d00664ee81bf0cb227844ea846f08a6083c00c841a805b16a417a4021807e05aa00ac0450041004601f81e8801f382c4ee89e10472003a005c0eb0b52002a006c9d913c20ae400089db087e000c4ee835d001a277c299802d08de0a8c4ea80370e560b2c16c832909c21e2c14882930312025c04f887510fa03f4265400d93c200044ed89dd13b20ae46ac80031bb627345bf836313be382c2998033005a19242378d0917de275400880a101d60e6c63f850907c2086c60281190d160b2c4ee89d913c20ae42378d6d1ab227340508b7f06c600b4629804b03e6192402e82a9009e0a046f68309073e005461e8d11069a35846ba804d03de125c02281e9007e0d2c70186410d261a3c6c0800d1b05016608c848909ea18140634057808a380c010c02103d100d62f8803e80430d2c01f400393be000c23789e08007000400180570042276c011c9df13ba10341ad802313be277402d86ac804701641e8402193be00d44ec8d5713aa277c4ed89dd0066090412e835b0046103415d878b0a6e0b641bc83c71a121cac32c824f1a3a0e445f781930e1a382c6cb8d6d00be1fb411084a90db6048c010405f93aa149c45a862309a613ac22d8415003e13740a8405793be015c23789e080af00044ed89df13ba103402b825d0576016a02ecd1d06f2121202dc9dd081a0d6c4f084ad034901664ef89dd081a0d6c4f0819109e60e0432f405793be00d400089db13ba00cc5f7819316fe03ac28483370092277c00189d9048234741c88d5705020d6c6f68e0b1b2e376c0118d0906f211a424282a900ae31fc61e8c47029e04642458605092e0e444ee82811bda35b427a857d0c82380c1a58169088a00fa02bcd6d13be00044ed89dd06b637b41408d971bb6000c4ec83911aae00cc1208d1d17de064c5bf80eb0a120cdc02480231a1211a41bc8485055219a408c848b0c0a125c70584f50afa1904701834b02d207a4108856d1bbe17146ba8d61069a34441dd8c3d188d00d623789e08007277c120800113b6277c001802c802734240c7400d886621b401a8355085d000e4ea80131a3a277c4ee82a3066600044ed80330e1a2fbc206835b1c16365c4f0864908de10fc29982b906f23424006872b056e0a44149813f07ca059c242800280ab135c11e88b715321a6442740539b1607e2028cd7b1b21013e6bc848c809b35e46c8404b88aa118a024c45507cd011e22f83e6808b38dc22140439c6e113a01fce37036d00ee04989e080730fec4ef403181d60ab2004c46b001100be02d89d2805b0bac4f0402b8b6a277a014c2ab00a5009e0c98c3d016d004e4f0869f13ba277c00089db06660ae415882eb05461924178845b001a099c01289d50d3e0034395832913b627740198bef032611541cd8c5308c627844ef835b00460de46848d1d0e1a382c6cb8c7f03e6121400183a7042a18ac00981cf028a0d3c22b89ad12460c640a482c0804b071c0e285cc800727840c989dd0a96000c5b48293052203cc06d8213029900364f089db13be27741ad80231a1200cc5f781931c16365c4e68b7f064e0044075839f18fe0e2c06d800c80330b144ee845306ba181c1c08018804338dc4ea839b18a611542318509066e11a424282a9023e1a1c31a814f187a))) (q (q (ReplayFast.packedGroup 5 0x376c4ec83911aae37b4006802900462752006c00d0f161e1c2798e0b1b2e0052006cded13a2008c6b6828116ce0f2c4e88c050012142402489cb13a619242c48ddb13b20e4444b850d1aae1c3c1bc8d1d1a120cdc23484850552382c0208bef0a9208bc1f484e903ca365c5bf8b9309060032014c64913b200ba009c9d10016011c4ef8c051c162d9c1e580090a1201244e989cb13b61c3c2c482b91bb20de468e8d0913ba085420882a305fa05644ea8c53066e1b442238c3d073611a404c81fb06e2311c2428d971ab2299c0a78c5d055213ec08c8061003a00d45bf860503fe000c2ca8012802b0a041bc8d1d1a12153c0d48469187a121462382a9001b053c02c400b93a6002c4eb847313be19244ec822f01a6273428889d08017276c64089d7139611cc005802713a22764065800d0566033c068803f13b900364e589db008e009c6ac8d1d06f234245b383cb17de03cc284804903e612141548b7d13a63014015803104a619a408c803513a237644ea8c530776001c6b0803b03de382c4e9839b139627342e489db004e35646ec8d6d187a35d401986390d5610cc006400b93ae11cc01489d913be002c20889dc801700a46ac804713ae11cc00a89d708e630f46b68e0b1902274c4e585c9001614b44e84015939a14b44e8400b9a3a0de468489d507362d9c1e58c53009607cc24282a9016e0cdc3348119006a37644ed800b13a230141dd8033000e18e46b086ab00760052014c9d708e6276c4e989cb13be00a42c4841113b900a64e589db13a627744ea89d713be1d6c4bb88970a1a11cc1b680290d360adc09b878b076a1ec425c80b10faa0134085840f09fa15e42c182090416061c298404d8eb625dc2fc85ff08fe0542023c9df051611bc4e882cb13b9010e4e584ff04f100fe1ba82fe807b10d4335403b884a014201acd6d009d00b64e585c10059002e4e589cd0b922df45b38c4700162742019cb6716fa00ac2ca402d811608da015cb670b72272a014c129112e12fc14e82a50f1600aa013c75b12221882009c6110025007e0a689dc801f07fc1c14009805a03ca000c0090002275c23982cf13b9002600089df001e00244ea400f93ae06f428740098066149c00489df0002275c23889dd0ca60b84165878b04720db405f831102f20a4414981750a5a080c10285db0c1e1b0c01a83670452185401f87eb0076276432489da801300044eb89df08e2277411c8d0905961e2c1b68653006632046cb80bf02f20a4414982b3187a2fbc0ba802713aa0cdc29682050bb6011c293860f0cd211a45be805d01d6311c1dd8009058e1b0c114803b001d00260008c8113ae) (ReplayFast.packedGroup 4 0x276c6ec800313ba27844e889cb13a600ac38789db0016275410a8005037e00a4006802f1ab1003601083791a12274c4ea839b16ce0f2c629804b13a230140048509085a11a400589e101b614fc68e86350be627744e5802b0e1e276c01682cb073e001c688801b006a06fc0148c3d1c1631fc6ec840d06da37b415c8d61007607bc00681650d6a150c2c68497049600441948e031ada27343208d750ab61772006c9d10a82278401089dd1396274c0158215000a0de468489d507362d9c1e58c53009630140048509085a11a400580db0a7e347431a85f3004600341b88d97002e299c00c809d09f61aac00e800e8007004c0138e0b0596365c6ac839f0232001c01a8d610c0a000a017c1d703f500b64e889dd038e07142e6402b93ae002c4f081c5038e28dc4e885cd13b900a628385d2801f18e45bf800e80471e1c04c402193be278423789e1059e2772009c9cb0986274c387888d0026010c15e4011808a0d2c008869f0041006601d80350afa081c6f6803d0ce6006200ac91113961c54261800b037e152c395801d005a0ca427d401392221d4419d400b80162782006c9cb0e1e273417b854b0672272c3ea825b022a0afa005c00b08de277a005c9dd008e002c4ef801306c235b45b383cb13a2301400485090092272c4e986490b12)) (q (ReplayFast.packedGroup 3 0x27442068d0913a627541cd83cb18a6012c0048509085a11a400580db0a7e30f4623802518fe0eec00f8d970a920aec180826d03160b8c12f82d9067900166028b67000a2fbc0f289e113ba272c010802b0572000c158845113aa0db421f803703a20de468489d307360f2c629804b13a20024284842d08d2002c06d853f1a3a18d42f98013004e085470582cb0ca604d46cb8d59002a0e7c149829107e204644e68b7f187a001c0ba81211ac231fc2ca80d9003100164ee800300822742001c9dd00420de468489d313aa0e6c5b383cb18a6012c4e88c050012142421684690016278406d853f1a3a18d42f989cb0056) (q (ReplayFast.packedGroup 2 0xc4f089d113ba07040e18038800727744e58021005627844ef846f1c16274c001858913b627544ec850d07362d9c1e58c530096002c68489d1180a0094020800918fe2fbc06d81f304da08bc0f2853f1b2e2dfc01883bb0299000e4ef89e108de382c0028c0516ce277400189cb004200ac4f082b9087e) (ReplayFast.packedGroup 1 0x4e9800313a200044f0400393a2277c4ee840d000627841b681dd13be11bc4f040038016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404400080a000000060000000000000000000084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404400080a000000060000000000000000000084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404400080a000000060000000000000000000084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 173, 174, 205, 207, 215, 230, 234, 242] 0x404400080a000000060000000000000000000084000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
