import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0xe21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d875) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xce595242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x19623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625449883) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ea3945a8a5)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1181cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc71873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x106a0b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb6565234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10216d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x10d197) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x17e2844f81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ba354668c5)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e2444788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x5)) (.fork (leaf 0x1da2c45682d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xba56d236)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x17e2c4578a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10f1a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11518f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d232462889)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1962ac45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1422741081d)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc758e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d61bc35863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1da3ac568ab)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x10f18d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb8569236)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f871) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234466851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1141f5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16228448889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x115197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1101c7)) (.fork (leaf 0xe21b43582d) (leaf 0x121812))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x116a2b)) (.fork (leaf 0x19226444809) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1da3ac668cb)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10615d) (leaf 0xd219c32863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d638c658ab)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xbd5732e4)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43d85d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11218f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x114a27)) (.fork (leaf 0x1822844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1de3ac738e3)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc53827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ee39c5b8a7)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39471865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43a869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11b806)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224446889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1111b9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762b45582b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1101e9)) (.fork (leaf 0x111197) (leaf 0x138840))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x19224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10f1d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374688cd)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12581a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbc5712e0)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2744d88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f43683d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1131a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x14224447889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb155b2b4)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1181c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3946686d)) (.fork (leaf 0x17e2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10e1dd)) (.fork (leaf 0x18624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de3ac578ab)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3346584d)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x11718d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb956b236)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21e434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043e841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e234466851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x10f1cb)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10e1a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb5563234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0x11e23445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16e2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c436851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11d80a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0xf21a433865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6604c)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10218428821) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1da1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b454831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1da3ac728e3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x17e2dc578a7)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xba15426845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43b869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xb6d66234)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de3a473867)) (.fork (leaf 0x14224446889) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1101b9) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827)) (.fork (leaf 0x1722d452895) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10e1e9)) (.fork (leaf 0x110197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x15224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394668c5)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a23346288d)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2dc4b837) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x85)) (.fork (leaf 0x17a2b45288d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbbd702de)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43685d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x73066)) (.fork (leaf 0x1de2fc588af) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61dc39833) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x1121b1) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x10e1c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x120810))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4d81f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x14624c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x101163) (leaf 0x17e2ec578ab)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c52865)) (.fork (leaf 0x11218d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xb8d6a236)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043f841) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc5788f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x10d1cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110a1f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb4d62234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1111c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x121892))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1922a444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea35469855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1141f7)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437869) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbdd742e6)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e1a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11318f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x15222414809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17a2ec568ab)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x124818))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x10e18d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb7d68236)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 2 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10e1f5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431823) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0xe21bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f63bc768eb)) (.fork (leaf 0x114197) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1141df)) (.fork (leaf 0x15226444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1111d3)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1d22a453889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3446688d)) (.fork (leaf 0x10616f) (leaf 0x12589a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da39452865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba15422815) (leaf 0x87)) (.fork (leaf 0x1da2b44682d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbcd722e2)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a26c4681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1171a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224447889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1131a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1f63ac5d8ab)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239452865)) (.fork (leaf 0x13e2444788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238460881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb9d6c236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c871) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de39c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1131cb)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x132834))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xb5d64234)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13623445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c457891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2644b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c434851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf61cc35863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d88a)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0223ac8f308e911de15088cd08eb23dc16b446995fe133c04a81ec88c7040408182c288bf134424e445d9142229416042a1960e232415088cc88b30b4c16c82c288af3e3c7cf43b1876237ba229c3b11bd9110e1d88dea88730ec46f444358762379a189c3131a0110ce1898cfe885b0c4c67e4429862633ea213c31319f105360a68cf2884705346784411829a33ba207c14d19d910360a68cea829f053c66a440b829e334a1fcc14f19a10fbe0a78cce87d7053c66643e7801633121f2c37718e10f8e1bb8c6e87c30ddc63643df86ee31aa1eec1cd189d0d461a88c3e87b70d4461e436f86de30c21bcc36f185d0cf66108379067a304a1ecc379181d0f5e57b8836878f2bcc34243c595e61592121c243104a2c221dcc09b01e90ede12e82c68767380c702825f84be2c121d8cde3000237921c1ccd70cfa33621c0c7830f0a1e1c3c482d7112e226c58c437f83462bea1bec0f5005603ea1baca3b15f60174582434792be2584160403196060aac01882b2868b311c624833f8b762bf20a7ccc905da332a0a6cce719d2052e0a586a50d4e2bfc0a78b0a82972bec0a5814d15fe1aa4585433199ae2d3c66c431399ea0bcc67b43018bf62c0217fccb519662d2464540eb81d2327a005c00b195e327c0e8800b06860ddc65780eb18c231c4641800b06ee073465780eb1962325c64c8c8b18fe31bc1be8c5e83a331d45a38c7681d7327c62b8b3d18b1002e1bf80eb06ee31cc1a18c6506ea31541a88c4503a20c041898331067e0bfc0058f9d1f362f52005c00b17c50bfe17f8bf0867f0d145fd4331867e3022189c33118310c061808c2883a30d1c61b40eb86ee0d0c0e6835106de321c6448c7518ee31c46308c6318ae314461f8c3101d60cf41898c111826303460081d117fd03ae61080eb18350dfe1bb8343039a326c64e8c8b06f6320c6388c6306fb313c6238b3918910dee6458c75168a31da1bcc37917fa0b745ff4379862630021bbcc6705de31a21a1c1cd06ea314a0e6c37706f20d0c19e83131846309460e8c111826303460081cd17fd0de61b78c3286ef0d44620437586ea0dbc1a38c3486eb0d44621436f9856000c616435198720bac61d434786020d0c613430186620c0460b4331867e0cc4603433f868a0cfc5fc4345868a0d1c7cd8f9917a50d1e0058be0868b0bfc5f7434386020cf460a430186620c046024331867e0cc45fb433f867e0d0c7cc8f9717a10d0e0058bde867f0bfc5f6433d86020c4c601430186620c045fa433186620cf47cb8f95179d0cf60058bdc86630bfc5f5431386022fcc18983311f263e445e5433180162f62189c2ff17cd0c0618083131f2a3e4c5e6431380162f6a180cbe905ff2bd45f2400b95e22f5a004c009170e002a17ec009170a002a17dc0091706002a17bc0091702002a17ac00916ee002a003c00916c2002a002c0051652001a179c005164e001a177c005164a001a001c0051646001a000c0011642000a176c001163e000a175c001163a000a16ec0011636000a16bcaf715e62c52161caf515e22c4a160caf315ee2c4215dcaf115ea2c3a15bc00b15ce0022156cae300150a9e49e800a8547213400342a1908e001a14ec845000d0a6e4218006852f202c00142779012000a13ac807000509ce402800284e3200c001426f8ffa000a136c7fb001509ae3fa800a84d31fc400542678d86001a132c6bd000d098e35d800684c31adc00342598d6a001a124c6b1000d091e3308002847317b4003422b8bd6001a114c5e9000d089e2f28006844b177c00342238bba001a10fc5db000d08762d280028437168c00142198b42000a10bc59b000d08462cb80068413164c00341ef8a92000a0f3c5470005074629f8002839b14f400141c9800e14ec00241c3800e14e400241a1800e14dc002419f800e14d4002419d800e14cc002419b800e14c40024197800614bc0004193800614b4000418d800614ac0004183800614a4000418180061494000417b8012148c00541798012147c00541758012146400541718a2600220b7c51100110596286800882c7142400441618a0600220afc50100110576275800882b713a4004415989ce00220abc4e500110556271800882a711fc004415188fa00220a0c47b001104ee23c800882730e0c004412b87020022094c37f0011049e1bd8008824b09d4002412384e60012090c2710009047e1368004823b09ac002411b84d20012086c26700090426132800481e3089400040ed84320022073c163000903860b0800481bf057c00240cd82ba0012057c159000902b60ab80048157055400240a982a60012053c1510009029609580008147049c00040a1824a000204fc123000101f608f800080f7046c0004079815a001203bc0ab000901ce054800480e3029c002406f814a0012036c0a3000901ae050800480d3027c002406780fa0002032c07b0001018e03c800080c301dc000405380e60012027c071000900de0378004806301b4002402f80d20012016c065000900ae0318004805301840024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x299c58645178eb62bf224fc97d16110fe65368b0c87c329a4586436f893e2c320e8c2eb0b4d011e0048516808b011c0228b030ac62be205bc3f9016e32f417f8cb3196a32fc3248c9f1946323c1b78c75060231da05bc66307c2327c0e88663016e0dbc6488c7907be069c1a283db06f2017c1ec8c0b165e30320e8cc8b191e07441b740b798ea02dc63b454b9d4a152c753429196022eac3d6428985120a4415d4681961613645858149068519de05f80bd057519d63dd85b90c4119c657d817302860dfa337cafb027a06c40d6466d841a015c07a466b9a721cd469d466987260aea333c90b12222c6202fc05f183d0f861f08ca6896b12d47b14665896a3d82331c3e119510d161a28c4a834f069c62d466195fe026c10681ec8cbf2c1c40f8921119118fe57e85b70c7118ee4448b028c732bf43c3875e8c6f3cf479f863708de2c2a31bcf3d147a3cfa319ce5905b6396a317cd8b0f163632315cafd0f0a19d43b146299d4a23e47534619800a0b0a30bcdc9042a371a30acd991b36362c6c68d7f16be35da309c77715fd18361a68b4306ad0abe1578b028c1709741fe460996060acc59682ae8bf72c1c23e85f3960e0d8418541ab83562bea2f8c2150faa2bec236805d06fd17be0a3814515fe1f5457d45ed94ee29cc58c45eb86a62dbc1a645e991ea23c458c458786b60d5a2b3caff0b96121a1fbc46702d610da1f3c6cf0dae0b021f1cad90acd085658082150fbe2bea1eecb030412085c4424341868223e4583437b8dce1ba4160437787ee2c2a1a1c46d0b0d0cc618b8e92864b2bf43b18ba10ebd0c4e57e8a7b039b19cc3ad414f95fe1a6c3c28778829b0ca41928b1681cb39641748e5a80170cc42f48313029a0d44672814f07c60f7400581cd06860ddc6628cb3198e31d41bd80e518ee32d43008c4881cb313c63183e718ea32cc0728c5687cf31c462f8c6f190a325c0758caa87bb0f7463f83e705fe324a1f1c3e705fe0f8c64b8cad0016331a2f4c5df1a1d0cc66918d210bd234441988d128bd30d4467084230866102e2ef8d0c86a3102c2f483e1195a0d441f18c988bd3330c1f08ca7193e330465a8b4b19650f861a88c9519260dec1b7c33d18f50d4619e83dd19010cf61f085e90bd60d441b7805f067917ae1a28c4c8bd3069c62e405f9836017c60e45e79baa001c6eb45e59c22001470945e3960a387c1478e208a03178c2808b091e6a28b479945e39606178c2808b091e6628bc79a45e395f23ccc2268f348a033ccc2258f34896b12d47af85811eb912d658485011ebe12d47ae45018a022c322f0cf7f05fa3e021f2cf8700123e221f1c3dd190a0f940d3834318c10f761f185e1068a0f722f0c1a718bd177e6818b010dd507b60f68afe8bbb2bf453d867b0eb5176e09f81b10355175657d81b500a211ea0d3cc57013a31620d1ccb3196a195432782d681532bec0d180a9034d174e17782c28b772c3453d8a6e8b570954144822c8b4b247448b8b188b4712d452a84a68b43000414082350459167e3b08afc882f3c5c20b8f188b3b22a42d785a68b3718b431045998be217cc16045979612260c5da89848b2b231c58345938eb22bf22c8c0930585163e7528ea70a5a244c583458d975a283a25ac4b50b022c22251c4a31619162e5868aa912a6299a08dc31902360c722c4c37501e9161e12e83f28b0b252c4a682c08b071b545804581951e2bf22bfc64305ad15f658182b300622c241e983cb024603341614405880a101c161457b874e0e9415d4579912a227c16b4577960e23345da88ce8aeb2324583457392fe2c222b8c6510ca62c622b7c9b9136a26cc4db82d70c96193458c456d9e2e26ec78c456b921e245416b4245897609144bc83cc8897112c5128b028ad304cc27243d19612101c09983d08acb0ff45a983f680bf017c58241ff9b1607fc6c6455b8cae196458c45578b5e18722aacafb160a147c2338505058e068c086855181520b0a252caa9155a2c2c2528afe806b00d457c8b010da5153e7b284df1ecd14067ae8f5f0a0229fc583454d96021f5c3d6454b920e240416b454996a206a22a3c5f515aa1eb22a2c9bd13822c622a1c4e914cd15064ab8955058114fe429888685970b2c582453d9a7e354a29dc6450a33191c28c453991a22c1a28ac3890a2914de41982c0845308a4113861a8a6b107458b453395f606b45a9847a8a632c2c5548479135514be7a382f71e9114b6752832d1d4d14ae78b8f19138a271c16b452985ae206446845279cf63a3a292cedb05ea3b7228ecf690a39148e3bf8afe8a430e3c24f451f960a119c16544f389e63dca28ec4f31ee1141e2838b068a3726d44d98b188a332a9454d8b188a2b12cc2534513935a2c2a288caf90da5143612288231611142e2f885a68a1312cc2504507860e2d9c184450595f6119c23d45039e2e102478c45019eba12ec7af44f39eda0bec7b744e9915a13a20f2c14b03ca121a276cad312a6283a275c21d058113a645582c0835b06b457d44e78452098c16b44e5879e2d9c1e841f99b1607e46c644e392520d52270cb010da511de23b8b06859b0b3458244dd85f613b226acaf90da513062508b0c8953204c443427f84fe09e415d44a595f60524230837e890f2bfc556877688ff05241f9447d86560c9c161447b834e2bea23cc95b12ba) (ReplayFast.packedGroup 6 0x1d2644a82db16050fbe585840309860ff21ecc6f70e2a365c37e83b11b520f6437f871d1b060fbc71c85e70e4636642f18e650e02149c6d68e771d120f6c2078e3b1ca2399c73c8e8b0e523a7c3978eaf0e623af439a842d0e0a3bbc2798efd08463c3c1f28f1f0a3a1c0c38347459dee3c323a0cef71e1110a67758ec908511cfe7548eb88e7b3a0c74d470d9d063a52380ce5f1ce50ece1d98e488bcf38cc72445e39c66393a1f7c5e707dd0de61bc85e28dff179c2f146fd9b22369237dcd911b551be62138d7a8def35946bd46f59aca36021f5c3eb1aa51bce68b8d30806700cc69546f19a2e34aa377c6ef0e023a5a377c6ef0dfe3a12377c4350dfa39d221ac3df0df639821efc3b30df2392a1d9c3b306f20f7c21a8df887670ecc71a43798dda0de437b8dbc8ddb1abc37a8da68d5f177c3798d928bbf109c3788d7c884f109c3778d66884f0fac3768d5487d70b742ef8d4085bb00cc2138d2c806710341f58d18801b003c00682dd00b209fc019450b915a16b417585c70a15079604e821503c9176649c85d88d5b2914357468795721e5232ecadb1071178656d87928a5f2b6c356450195b21a1a27fcad90cb9114627f8450867b0cf438641a7867a328c0d385e11975103619e840d0a5e329225ac50109691c2628087088e0b1c14384473b9e2a3c9239ccf131e491cde78a8f228e6b3c4c79147339de23c0a398cef11e011cbe76084388e5b3a8c75a472b9d423ad2394cea31d651c9e7508eb28e4b39ec74847239caa39aa390ce571cd51c7e72b8e6c8e3b104471f43b19b620ec238dcdb307611c666c48d9c8e2b361c6ce47139b12367a388cd5d1ae5002e0058d4c8e1f002c6a5470d9946103219ec70d067a31f2386cc7919210f967bb83e488673dd41f244239eee3dea205cf751ef502de05b8d3486a302dc699400b816e002c69b4345868a346a05bc70d081610cc21180b706a2338a386c3451a3d1c2e1a28d1c87cb3de41f244f39ed613ca25acf5b09691c267ac84b48ccb3d5c33247079eaa1992280cf310a011c16797850088a73cb422947039e56114a221cf29088510e67678438885b3b3421645259d9614947688ed48a4b149477047019d021bfe73886fd9cba1bee72386f9876638c2208ce010821103e6ff840e87df37f41f745e59bf60fba2f1cdf707bd0ece21a85e30bca37d41d98e068bcb179470a45e38bc6388a1d8cdc507610f6e6e183da87b337041ec46179b7e0f622f3cdbb06f110d637b84350bce36e430b8dca8bcf179c6ec46f79b461bd66c786f39af21bc66b186ef9aa21bb669e85df9a52109e1f58d14881b32e40d343eb8bc2177c213840d19b632dc1f545df8bbe341a2f0cca10a5f31e4646405f981a017a22bcc0b00bd0f9622b83e50bc23e121f2c3e51f19115e22b852f0bc23e0a297c3e51f1514062978f450a023cea297c52f1e9d114e2298f430a023ce2229c52f1e99110e2218f410a023cda221c52f1e9510e621c8ed11db110e62928ee4885b10b47688ed6885b1494771442988523b4476944298a4a3b7a208c41108520ecc70744298bca3872208c5e31c55103e207841107663832208c5e51c35103e2f18e2887df0fbc20783b31c15103e2f28e1887df178c71343df87be0fbc1d98e0887df179470b43df8bc638921d8c3b107be185c6e943df8bce37821edc45307b6185c6e843db8bce377a1ecc44307b2185c6e743d98bce37721bcc43906f2185c6e643798bce376a1a2c345085a02dc66f8410868b177c68541a7834e10a420783ef19b9069e2ef8d0880bf0f7c0d3834507b60de41ec805e8cff19fc57e454790ae0d320b9c2150a8d04b61768173028604b2375cb0b0ed61d9c4d342fd85fa2b1c56f460b9616133430545ab800216aa1c6c2ed071a04c4096407f85d602c404a807e8b3b0bac2ce45098a122c322b8c2eb013201fa2b4cb09080e15a22b7c9b3136a15c42b746e385d6021403f45578bee155a36ec2eb0a151b6e10a87e68daf0c745b5831e8dab187c5c886248d9f2bf43b18b930ec112862508b0c89cb1394584449d893a2c32253c4a716190fce1f98b0a8d971df457f46c78ef22bfa362c75f15f91b0e3ae8afc8d831d8c57e46bf8ef62bfa181c303160d1af6000880c85ef0bdc52946bb93022c2235cc9a916151ade4d88b0a8d6b26ac58542fb85f62b12359c00510a11ac64d38b0a8d5726bc585450f85fa143a354c7ad16011a9e4678b068d4b232c58346a382962bdc355422d800208b22e6c09d15ee17322e7c09d15ee173a34fc8cd160d0bd617a893e8d3b223c5814699911a2c0a1e5c3cb16111a5e176812c860b0c145834307860e2c1a185c30b160d0e1617a838486130c24583469585e61b12349c2eb00fd0aae1558b0289030b7401941a983522bea154c2a916050f4e1e98b0887930f2458443cf879e2c221e6c3cd16110fd61fa8b0a87fb0ff458543fb87f62c2a110c2f7090106960d28afa8317062c57c4185830a2be203ac00300e9061e0c38af88313062457c41f183e22bfa0f9c1f315fd001e003822083eb07d457f42c985922c12159c2b316050ac61588b028d23260c584468f930a2c22346c88516051a2e4c38b088d13221c581468585fa2b7a341c88b16050b3e1678b04858f0b1c582466394d62c322d3ca6f161900260048ae48ac7))) (q (ReplayFast.packedGroup 6 0x114e22b84528e07115c38147338c6e1cca398c6370e6110b6485842c8873242c761843892ff18dc776497d8c6e3bba4bcc5f70bf20b02286c9270d09090e121850d160d25ce2fb85f9068d051e0a3869692db2c0436f4969960e08fc1b0830292cf05240fa49658c2a357c6b449639426286458c478d8f1e1e3416b495d95fa1e1c192495b81f603e404b8059057525663528bb10d3d254645388a90581253e05a80fa8a0f2c1c23e8506807f2c0c16c803f05610a0614082850575251e5868aad0ac524fe1b28352927b2c1c1b28506927732d43248cb292732c1c73f852d112d24de4a187c70d1d24d678f8f210ada3c1c785493380be0e0c16e853d07d619ac693492d9c8a2c147338e69125718cc7268e2d1c6d24a61b28354924b18dc4858ef5161239145828e391c9a39a473c8e8b1d3a3abc75e842d1dde3bf448e8ef91dda149475d8eab1d323a1c73b89219cc639943198e2d0bcd247622b8f1111661cec3848703122f13cc383851d1211244e05c829485ff1f5c17f491186ae0d4c14387fc920713ec5868ad11601211e4dd841516151c3e50d8a0e80170e0c38788471a4a20f4481800a908f0d44005483d9112344231bcee707463ba21c1ccd70c6e335c66c883d07062bf241ec13515f118de584867f19b1115e31b8b0480bf20f402f855f08ad20f657c883d00be158422b483d9606115c024805e905720ac583883d108e2c0a485cec706e63b12484cf7d07c9240e1a280b69203299452f86b086870d0c58548fd961a133428a48fb9c8a393247cc9cf139a0b5a3cac1b10f29049e093831c91e3222c3f582c291df2aac4a98a7091d7094c193832091cb203c41786bc85370a6c35548e3902a15ca470c25d0641170e2e18afe8fcb00e424042a396122c0c16b87e510360a8c34e4663961a2ab433148df955a136c19048db8c8615644108825971e187a2e0caff0b82209246cc6450c8e2c6246bcb07048616e42ba48d5972214e2468c33f0b72141a026c035009a12022cfcb0915fa06740d086790fca099c2cf48cf88c210da466c5c50db91f8e57e87850fc5232e50089fd0ac52326516844b16110bf650f82fc918f08dc460429d8c760a7434442638a2e098c36248c184ae08b21b9c8c112520dcc58148c1924a2c1a046c03b09010206046808085370a6c35848bf8516183241cce771d1a3a7441c48b785be0b0a045c08b010122d6788873b105a22ce78f8f210a063c1478548b190221af2457cf0b1e35071e69c81c71a75226e3358d270de1137625b84dc912f3a1c74c8eaa867b2bf43618b9d0d890bfe2e28612834f0cf417f81a6912b398c447ce371c99223678b89cf1e31222e58380870656141a444cd39037234ea443cea506763a9a442caf905861d6c01e87ee86ef2c2c1bb8b6907f521fe77c8f0a90e3026c07a4863881610ca430c4db099a198a42fcd611ad1215e4af884e8ad73a942b58ea690a31114110484f90261af2426c28d050e0aea425ce7f1d0d21265858f070a061cd47878f1f1059211e6f8850d1be520ae6f882431be5100e201882a8acf2ab42e5856704b21afa331c3f91792198a41cc72d0e9e1cbc75e8731085a20e241fc783107d210e4218b0a908b19e44dc849e8fe72bfc3c287f29087096c2b24841838a088241fc789163102060408692907b37c41208df29077016c3ce414182822c5a41cc7351dde20b441bcefd1e1e3c7a1a0c341058520b6382870309e61c1c205851d086520ae2008b1690531e1c16b48278b620742412c7870d7d170e3c385c30d7d200e58185590c76200c10b8b8f0c45208e2d681d08b6f15cc132868a8a53099c13086ca84232c0c50d881f0d12084434e4477960e11dc23a85b70a5120862ac86430c4520365848a1b12821ffa405c43d07ed2026583881f151a15d2403cb030aba28ac3444805923e15742dc87c90c3912ee54884bb160d200e10b82110c3d200628b82270b3d1ffe58487c70fc91f763ee8afe8cbf2c1c546865e8ffb02e405d82ba8483090c1208b068ff72c0c220804305551fe60f88b5103e51fde05c80bb0eb91fd60ea81d305291fce34d86ca8fe3285450747ad89661eb23f7caf9030a2d340c547eb960e08f4193830a8b3716bc2cd86dc8da302d41ac46cd8da21b3416043a392c62c341d1895916151fa60b386968fcf16d432086208fcb2c24345868f103619e416b47e38cf21b0a3efc945128e0b0211ccb070b6e1b1411c869e8fbb17043c387d18a462e9435f41c189a2137c2b141bb8376070423e47c7936e26e416b47c182d62be42c147b394f60f823d8c2150d511ebe5838b09047e0f2c1e980cd0bf5152657d854908f51eb625d83e08cd30e4433447ab96162aac57f47a9840e083c58b47a7960e1ddc3ad80870a0d1e96119822c8f3b00e405d816909011e6612d822c8a2b14545864795826606223c9cb0d09a212743bfc1d503a60aea3becb03007616023bdc23704591de63e987b50d511dde0d881b508f9081610286a88ec708d43b0c2bb02620e5c0e9875f82861a5a3aec3a1073e0aea3adc1b1036a0b0a2c0cb03047e112415545658aca2c2a25dc58109762c223accaf9008206d40c347578bfa074214ac293052a0aea3a8c94f12a20b0213bc27104ee1ac2139c29704e61ac2121c24310422c0a3a7ceaf1d6214b474c8e7d1d0d) (q (ReplayFast.packedGroup 6 0x396472d80e5116d2abe1e58135826a2bf2066c0cd07a52a9e3e6851692fb2c1c479897c93ab2c2c0a489d4954739642bc8e5a953b2c14236805d058d11fe585846d08fd113625d84b30b4d112e225844d1612287457c4a9981360c6254bc6530ab2186a325c64b0ca214aa415cdb70f9a36d205bc82b016e2a5469740b7816e351a54acd391a76349c5ad8d2488133c5c2048f1888df11bc5824a9395fa29f42dc81350f76145a548cb090cf6207c24fc49f178215ca547cb05049e0c8409082cc95170b7c58244838976120c2d34a8396021b7a014c02903152a064a48b0894ff0d641b6835f162d11fe58584cf08fd1aee58486bb17661a3a476c09d04be23b418c45ff8bfa17fc1604a6f960a01741634a6d836e06cc58b4a6b8b5e0742534cb190f122a143624a67941e2ea2531cb0b068611b412e8b7907e929865818361047e00c252ece8b1e3e3a747878a5b9d5e290c4f34a579a261bcc57c8d431a8a222469286f08d3f1a7c2de836b16052956426834c8e3309ec38c4a5384c60b5a528cab5099a1ac2527ceab1d5a18a4749870c944b0dd41bf497d903a18da403c367162d1c661b0835688a72c0c40a8806838b3c6c22941bd837a071423e47138e321c4c6c58d8d1b0635dc5af8d74913b2c2453d85728e67095418c47319cb2396c319889d160510e621c87328c2f10e439845e58c2e17921a8c3511a8d20ae05b8d488e6725f4399441192fa3bfa207c40f1056104472049cb881e38f2239c40f1c7510b675f842c88df11bc5858a3b08e62bea237c46f16091f363e68afc8aab272c2aa4a09832628924d4c18d14110a2614482bb0cd226a249bc937161108e611c8afc918f0a1c4634a45923e2912520c193148101ee04f807a8f2b1e5457c4a4d84f60d522b3c56715fd292e1c588c690af214c42b47798ef22c024fac5b10ead02ce02b80b292b30e7c4fa4409884210222d5c391046e16aa2dec959160d16a62d485bd03a10bfe17f8afe8b430e2c12d85a08de71bfc379429d94460a72524c81f14361a22523c39b073a0aea522c5b9103e2a344694a439d7a10b2200cb09088a10041e94663961a228c53e8662947b228c51e4a41830622844198a24947f2a2c3424a3d868e29f44e84a37872a0e5c15d47e581f62ccc07e470b8e161cc2059c0b302d21f92519c56d16150b7616e83eb0a7a2224692497f9d5614964bf8ebb0a491fe63fc8afe946332d40878cb2926b2c247798ef91e221cec38284f31212147438389350e0528be281852b161528b672c873f1cb528962c288170d790b8e72d8e5905c62c12173c2e305ce2c5a39fc2e7160910a639f84289443396c31988651605285e717886f1c59284658086a9052208543eb8afb00ba03da506cb010f9e1edc35444bb89762bf2505c5c91045282622e8826851f0a3c5824a0782420b0a502caff1aea18bc4fdcd7f1b2920de381897d106d27de78f87028bb7176c57d462b89d61d6a1fdc3f3023a0fea2f8cafd0f9218aa2f7c5ef0be127d61198279118118566cd86151aea35fa4f6c7c70d5526a612a877a8a6b3c5c78c84170a6926866c5878d1b1919f623c89a0826b04d433e8af88813102420f8b0b058627144d449eb9d5e3c7c75e8f0f085a279e4be8efc93bf097419049dd81360c724edc24f0641275e233837e8f7b1ef4514868493ab2c2c23083f28827104c4dd8b0a93a703d45a080f693a32ab4538424384be0c82120c24104862c0a4e7cb0706162cdc182451f80ba147a4e6c09b0639200657d880113972c1457d805508ce0b2c029850493931eec2dc861c938329f453849b1955629c24d7c003066e0b0a4d6c14507e526ae53e85169353000c16b49a790661af2471ca7b14e11eae41987aa906b2bec0d48b330355200602e85548f7f1efc40047ab906a0fca0a8c12902a22c5a096cb0905821d44471407b80f604b40a287aa934b08341bf49a1955229c24c7c943131d267601b802f030d266e14886a9042a06b24cacaf9026a061a3dfc7b90f7e061233fc09b01ed13ae07c806901e904d609a867f1611079e0f3827509d5263e55484e914e1261e5558562930b040404880fa839f0dcc1ab41cb9a7234ec0e581cf058524fe04d83188aff19042bf490b820a041c58b48d5824a0b0a371c0990dc5148658684b30a41212678387350e0a13cc4248f0f1e3e1c0c383851d15a6242245acafb027e06c40d4483985e60b5a416c92916e224fa352c91b124e2c6231bcb0711aa1a9222bc63708ae22d231bcb0908ae3c4439d893510590e0e22b890b0c6e39a473c8e6310710d161c18d2715f62be46898889068a34bc6a1484988ae2122397c45710591c2e485872e885318dc48584288887115c22145259216149237fc3830e151abe41586fe8bcb20ac2f2405f8706017c3578daa881f20ac207471d90561c721a8c38306a1260e1c18344816f0e0c05b43df870620ac02f83de86f3017c415838306f10ece02f838310560eca37cc38300be1be22efc38300be177a377c05f10560e0c377443580be0e0c41584351ce500ce02f838300651bb61c1805f0dd9260602f83830d5e36921f5c38300be0faa16ec38300be0b72206c38300be10320d3c38300be069a1ecc6371056115c48583d8884f0e0c02f84271b011c4600587108e0b115c38244b588ae12d2384c4570e11) (ReplayFast.packedGroup 6 0x1f345cc4bd1903e286c5e84bdd841603e25edcbdb16111d7e0e9875e97b72a3440648ef94fa23ba5ecca791361274e04d89d2950b2a1458c4bd78582171e2e389f487670ecc21a870117ab18cc7164bd392a62b4455489c097a319e44c44bcf8bce1c025e6c813134d29fe0aa8a7e97972c0c1b482aa97932c3453e83e095e32bc458643dd9b160f746c6423984720b5a458cb010da520be41788b097872c0456882908b2b207c2ca4bc19b422cda5dbc2090c410c4e57e85b906252ed62dc81cd951a073244ace45160a2c0c717863311292ece2e48a6a901316e44044757923e207c34445af8b5e171c3ab4bb187ba0b0a498cb0115a22b8a490ce45160a38e47268920801324c40044ba985de1d6a0e2cef91e3e3c2c0e28916935f3a947538887135e15aa466c5af119924de584819d034219e449b4b399612207459c4ba7902e15d25cecb9d16962c0a5d1c561030d2e7e53e8afc973b1b542af869796961a5c310404b914e23ba01ac03500952e6e4df89c316312e6609a818897270a6c4144935926a2c025c8c52d1cf900be6598a31005e0b0a3a0cb0b1e0a3c2c3a04b0f8e0e1472255c4ab095e2c5a49ac6df15f6119c582490989b206f4585454f8a9e242222bc54f08ad0b766a78b0f05b90ec6737854f076124ce2a789349093153c424491d8a9e24721c1ce6f0a9e0e0a492c54f1cde2492415cd4f161e24ca397c54f0e5d1c06737870080bf2c3c6a7805e8e4b39bc39245279cde149a1efcb0f1a9e0f7a1bccd4f161e0de21d9cb0f1a9e0eca37ccb0f1a9e1be22efcb0f1a9e177a377ce6f1a9e2c3c41586ee80672c3c01946ed961e353c3764981961e353c4c043eb961e353c1f541a7961e069a1ecc54f1cde0f6229ecd4f0a79109e6a78b0f084d002e6a7800b1ab635ca279c54f09e514762a7851c971f39bc73b4b8d9a9e35625c4cd4f1aad2e1e7378e78965f2e145818b2f05652e1648f85610c39202648f8808970716e43dd8b77041218725bbcb030f7619d45bb86d484cb0c941324481961a12ac25f84a68097012c240436f961a129c5ae836e97031874180834c8c4f17d42bf8626968b0a845a24b2f86e62cba5bfc2a109cd20a63c2882896fb023c07b4b798b721eec58185f50afe189433a8b778abe1a5e1b982aa807704c434b400d807602fc0064aaf86021aa2132c6c50d9e12ec55742498076015a0abcb0b02ae164c1328249121d2dd65a181d304cf19dc1a6415784b2099c2894141879e05041e58157079d1fee58183690ff505565848b0d0956129c0aa83d2886b353c7378b0f1c8a10d248bc54f0e12245a47cc41305de23e25b7cd971ac21bda5b5c2ef0af12da653d8afc93ab13644ea4b658df60f6a5b1cb0d14f60f82073c12501ce0b0a015c02b006e14ca5b0c077009e281a5afc9490e1d2d6e58184490551153e2a78b5b16163d9455a8f668a9f153c57f4b5b9eca136c7b347119a9e356438846159b0a18525aac5b316a32d145a5451f8a3e2c125a7c2150d5106f65868ad112a6169a0ddc1bb037a05325a5c621171618925a4c30106990f763c581fd15fd085e58183dd042e2ee434c4b47851e0c041a644e78ea619d430e820909cd1b96372816d15f52d1628b84e70d891d7e098875e90332c1c40c8af292cb2bfc6bb8d8312c92d0e58684d10945148658684f90a411d2672c87491cb5128e58684a309392d0608a80f695bf3aac56f440d961e2cfc645840c967f0da458e4027847e28dc01382aa967b279c7874b3b961a13442844b39961226dc3454b378dfa1aba599cb09047e2cca2afc55f00922be2599c4b307a52cbe024861c965b052c14d4b29863e2cfc190430d88fa0c32593cd8b03f63632592c27b16392c8e1aa8b7106a52c863ad8b1f8266061a58ec0b506a92c6e2688660962b0e4c33b4b1386e60d5a588c40d161f31d41808c7695ef35ac6bf8abc95eb11cc7284af3960e247c2dc859495e312cc1c7852116ba129a577c36515db02d41a94aeb90a621541604ae985762b9e04c831892772c2450d868a89472dec251440d881a069c49d8c9e935b2c2c3ae825d1359219e43388690c39243e2898bb70d5500be017804f055d201e1ae880689630cdc48784b095cb097426c893e8daf0cac04886d695c72c043dd829095c30f6c6ca8da881bf037c1614adf8a4a3be256ec9390a49294e23e88eb063a024416146398c72294a56dc1310795297656982c280e30c0c038830a8bcb2c1c2dc8ad487b720ac2f243b190561c4c6c283b11b321c746d6872307b6149c23987271ca21c2c73387351cf2297439746af90561aba56cc82b07b51c6e415871a95af20ac1d843df90560f7a1d9c82b076510d6415843487b320ac1ec4ad5960e29f42ba48398cf215fa258c8390585112e464844b16050936126822c88af3c1458584111e1e115c39d8ef90e5e3bd42b68f1e80af02fc02b8480895b12b42588a6c87e72c2c12e860b015a0fca1ffc14907fd2b4e190806d06312b1626684db0b4d2b0e729892c92133a1c74f872d0e161cd438284f31212147438387031e3e3c3c4f38a4315833abc3a786291d25217e6cc86150c5e217a55fc4fb15a2129a423c05d01f1104e209884705851e363c68afc957b365c6af86f695772c2c3588bc10d711d0678d8f1d0ada3bd43a04ab99e2e3c644e38408956f)))) (q (q (ReplayFast.packedGroup 6 0x2c0a04cc09905010a9e0208b5a83f707ec5d8426d82ce1d7a0ffcb0303fe0da457c8b0d001a2bfc2688b0504f62cc415e8a9883ff2c0c5808b0d03fe13ec2068eb7159e2b2c7178d13130602dc3888b8d1abe35b40068c8b1622295c5c48d6915fa16e43dd8aff09a23d4c7498af9160a3914319827b0e320d5c1b586210c3a0124104826d08920abc15e8a9884db39f457e85b91e0a2c2c7938b091de62504546856d0aee15bc15082a70456268416b8da10cf20ec42cb85930b1e09b44b14807841a03d20ffce2f1a26260c05b8711171a357c6b68713001a322c5888a571712259438d871d1aee35a46bf8b0115fe2be436f82470dee2af46d78ad908e61b7c57d8f5316063c145858e931e4e2c14722863308e2116c72887231cce2e1c3928eb703fe36846d441ff87b622545c78e8d183a3a74396874f148610e46d08c6703f32c0c13d81f903fe3184403489788ae2e3c44b852498d3107c1e941fd9b1636344d081fd03f61862633c6fd0d5e3054368852508222fbe787891d0e763be477a856d17dd31866c58d8d03fa07ec22c400d96162bf4580800d15a223ba4b7cef90e16290c4f3891c83df1044787400d95fa2c0463081ef09762a345828eb7161a2bf43dd8b0315f231a45818da1161a2bf43178af909f6319c2fa8c9f15f22c0c224827b1796322c77a8b0d15fa3d4c6af8f270dbe1b9457d800d041a25ba633c4fb0f762b8c35486e515f608546334c69881a2ebc36f86e50d522d3c57d8c678fae00320f7c1ef1609103618085ea83df2bf42dc8b010f761b14131851715f2318475b8e2f1a26260c05b8711171a357c6b687131b422b5c38e8b0d160611247a9862f08de18cc13d840d18922f2c52b84fb19162e246208d690c2a36b456c84730e4207bc18085f5149a327c1b583611cfa15d4150852703460b7437a8d951b520f6c71b8e5312f6327c6898af91e4e1b7c57d8d271112177c37e86af122907be6d08afd0b721eec3178b0b1abe3c9c35486e90fae1dac3b68541193e07bc77a896e98cb14d410584ea801b112413d800d166a29fc5278be7079604c415d4c638556157c30e4c6195fa16e458087bb16062c2454683250a2e318457e8b011ea62c346af84fb1d6e38bc6898983016e1c445c68d6d0e26368456b871d0c5e2c0c7938b051c8a18cc13d8723081a295c5c48d690c2a36b456c84731ca2399c5c38725183a2e3c44a83db1b52365437a86df048d31865828c498b721eec13d87190c1a17ac1ab830106d62dfa620c5f714d61da43544adf8a9e3a1c3a78f171e323a645218421138e279c4d78adf12390f3e1e78b7b079130567178b03160a39143198bce976f2edc30e4b9d9e0a2c2c6008a431e2e3c6422b8421138e31220a0c133028125be7178d13130602dc3888b8d1ada1c4c56b871d034e295c5c48d690c2a36b456c847316062c1431987211c8a39447338b870e4a3c145858e9315f235d45028da907b622545c78e8d18023a7478b8f190e5a1d3c4e389c50e16290c0d189e705ba247437b8ef90dfa3052138c5b90c8a1f145ce42479a262be457d8d27111231020f7cafd151a145c4bb896f048e283c35b81ef04e20b0262fc28f0c1931763ad87ee98b7161461a4c59829a0c8262bc2f30585315633b834c98a736b456c4c518f761aa2258c33b09612f2e58180431795313e0298a06989b1be437e4c4b9a862e22154c2a9055531264d7897e988f398c5c74c4581b203fa1dcc20d07710aa615c82a8988722142318bd898831bc429e4c3f851e1832466c1a7119a327a61ec06b00f20c725c8c75b172229b20c7c18f030930ee7438e98922b3bd44968b871d163a4c74e872d0e163c145858921124a2e3c7528ea7110e300448a8ab898730e541cb8677069a0afc4268c37812e0c6261acbaf141d30ce5f28bae9863050c3304c2f930a3c62616c6770bd51a5634d89b90cf21e1434a4c2b8a7a35aa614c75f05751c3e3878a0f08960f2a403c8071661309e54c825f0d612e665858f27161230745cc8f52984b14f437b4c2388fa16420f8c0ad03e1308672c8e5b0e62226458c4c1f9d4a3a9c44384b0983b3c145858b091de615b46004c1b90c630662218c178cca147260ac6af0a4a179c38086d098273bd460043c580920f12258c9150961304637b8b36981f398c5c78e86981b396416f8e5a981724845c74c09903e24ea603cb05049e0b4c1664c059d26360c42f8dad15b211cc6bf8d950e4239446d48e6707b62e1c71b87251c9a0e0a5b7cd6b16dd300e58086de97e3279c7a98bf096df35d45028d7f16dd30067498e8d17e91646190831d049e16425ffcda907b52ff629e8d6b1afd2fee1908ad311a92fe612a831897ef2c0c02082d9055d2fd674e872d0e9e1c2c5f9ca430e6a279c5f8cf0f17df3c7c5f6c703122d2fae74e85250e5a1d3c521843908ad2fa608c8b1696632cc45814be784aa08b25f2c9410e1d0ac602082d905612f8e44a8b8e96630acc59882b097c3112c5074b91897e2b4a376c6ed0d5d29fe05e809701e9293e1cb8a37050209224c2c41f08420b0a31dc5590c7523e678b88f91e311b467448e99149e2e4475540b396121b441b6835f016a2be4059815514fe29b4485820b040206243f289850f2a2214098809717bf093415d4bd981221f925ccc94115a22f62361c6c50d86) (q (ReplayFast.packedGroup 6 0x2cd419982eb13ea057404e879d0e661d82199c6e506f6213c000825f15ce05743ce876082bb0a342bb884c81db13bc0b7828f15d62c1417585b104c227d422d8b35013a1e7418e87330576074c0a187f903da03b40ae87a9029a0ccc2de84bb151a29f425083971611173657e8af91e2e3c6420b89c7083a107c210890b18861f943e68b2b012210243ad8787132a1b3a27fc1b500e90e0e5808afd15fe1f5c1bcc5f518390d2e4968b871dea2c247828b0b12422e3c48a8c011cfa3c5c78c852b06ca12cc210841f00060c3404382c2856f344c4c180b7171a35b41a28b891ad218546d68ad9139618bc388871315ae103c793828f15d63adc72285b1119a3944123871f125a1bdc5c386fd0e4a1abc4908b8f173202d458e89290cbe0ab673e891484c317144fa4171801a2c2c57e8af9123e16e458087bb04c20e8c4a9894112aa255c5868b091dea25e433a861d0ab2154c2a081d1142e309c04e8223042a09ac316817109a21dcc55f811b0b9a2b8c37285d10bb22bec27f87ed0db60adc32d8115021e0b0c3378b35160905c657e891f0cea1eec50b862d193e16e430e85591616088c2958f531a26260c05b8711171a357c6b6871319162c4452b8b891ad2185438d8da11b5a2b642078f051d262be47938aff1aea281431787690faa36a41328afb1a4e091c1ed84490276111c44486f7139638b437e8e370d5e2b0c7298b870e3e1c944908b8f1d1a3a74396874f0c2e1cd40b88f051e4e240c75b8c0082e31204253872f02e23c7c78789e7085a1b445f4843484c33684580800d15fa29a413085f7055a134454c825f109d0ab62fa8c9f1d6e17dc57e8d13130602dc3888b8d1abe35b43898c8b1622295c5c48d690c2a1c6c6d68ad9081e1eec2dc891f16163a4c57c846f1e4e2bfc6ba8a050c5e25bc6d48f5307b6272c1568acb159e240c3d1840d168e38b46198c351c6e3bd45618e53170e1c7c392834b08de2d1c61a8a1515fe2bf43dd85b9123e0de454b86510ccd0de62378b47186a285457e87bb15fe195c5858c33161225bc53485b9123e309c1bc8ab5094e30e4582437995fe17d41808b0b15061f9404e86130d7e1a8441488e512f10d2e65a861b05ba21dc37b8e5b0dfa1abc2f18e63171e3a3474e872d0e9e1c2c52184570a4a1b443808e450bcd0ab66898983016e2e346b68b1114ae2e246b486151b5a2b645028da907b6272c5858aff12de3d4c3178d750e221c4c38d840f1e0a2be479386df0dce0dec57d8d27048e2bac47288890dee30cc72286fd1dea3944357871f125a24845c38b8f0e4a3004620837884c32c04006826115fa0034580891f0cea1eec2dc861d0ab2344c6af8c8b1622295c5c48d6915f21b7c57d824711120ab457e8a691616240c36f8afb08de247c33a87bb0b7218742ac83c50d521ec4542809b07062bec372834b017e02f451b875f0cee2f9c582438381ea2cd458242ad88de2bf44c180b70e222e346af8d6d0e26185438d8da11b5a2b642078aff1aea281431786f71b521bf41ed86af139638e45618e53170e1c7c3928aff12062bf462887d7193e1f64585896f1ea61b7c69386e71b421eec7828d5f1e4e3adc5d88c33186a287c50a865719660de2130cafd1616247c33a87bb0b7218742ac83c514d2322c588846f070613441308c131839098650b826115fa247c318867484c32a6412f826109a2026c18e85b9123e0a3c32c8869160a0d5c05f8c390e660bc456a879284c330d443d86bd04d61b7c373837b03a2088c2e685d70bb21ab43f686db055a098435b43838ab2344c4c180b70e222e346af8d6d0e26295c5c48d690c2a1c6c6d08dad15b2103c57e87bb0b723c145858e931e4e2bfc6ba8a050c5e25bc6d48f5307b6272c60e87d504d61f6412386f70dfa1abc71c8ac31ca62e1c38f872510ca30cc61a8ef5143e285443b88830cce396c71685e30c9a14ac75b838297d332cc08b8be8909f1b9c1bd8aeb109d310678b8f19138e068a613c4bb09662d12130c6b104c21a8a50bcbaf0d511dae414876b0ece0a6a432ce931e4e285c4328eb71c8a24842f38e5b171e1c0474686d117d530766288bae950b2bf448f867504d61b9c3dd85b90c3a1564323859b0fc20dec57588e5186a2d4450f8a151509304e3ba8771184d2ec657e87bb0b723c9c5758921188216a45c783250a56304a55eca6b05812a0e57d86de94d32c345688bc892df29f43e2cad113611966147834c8ba72c2450d85d28caf2bf42dc86570cb2199e5348afc8ba716e448f8b09103e2a34522868b136615bc5a586230f8a15643338bda8b270bcc55b43b391b22d2a1bcc92d170e39145828ef516123a4c57f8d750c5e0ecc1bc8921122a2e3c73e8e8d0da214b474e87290a4a3abc4b7458f8c5e35da1e2cb0917b608ac52242819e2e3c642958421083e174a0ffc7ef03162a34584418b8fde062c09a8572801b2c2c57c800d15fe07fc4a98b0115a2070414083c5160915de51b875e878b2c0c1b4827b16620af454c428183fe2c0457e8a7d001a2be43dd85b90d8a145c1408afd0b7229f43dd85170d8a2b44585895315fe070458285b90f7629f457f8b0304f60f1457f82bd15310f16598836b06c20d245bf85f501362a6416280f5041a2a0c57d428185022c121d8c5b90f762c0c57c84e70c3a067c1e242819892) (ReplayFast.packedGroup 6 0x83407b4865993e2c2c559862f04ee1a6c0d184271b2a36a41ed8895171e3a1c74f8eaf1486279c48e8ef90a4a3aac39e8c1507721abc6ba8c4c90c73adc37d83db112a2e3c7468729104e1c2c7578bf29063248c51f453796162acc50585370d6d175e0878b7c85b72c0c13d8b790c8619043af85d706c20b6c59848279d3e3a245e08c14903b2c0436f48119b422ffa3f6c8631efa240c1f247dd83da01ac0fa47d386d60d523d4cb0115f61b7a2dfc5bf104d1e8e59782ae8f3b36545b242a185422bda3c9c97512e218da367cb0304f61b3a2ebc4750f8e175c16b476190221a9a3afca8d12f9017e02f83da8dfb2bec36f469989660dba346c69917721a3236dca0b0c3a154c2a046cf86c20d5a1e6ce9f079a3a1a359caeb179a0b0232dc91f143e196a356ca3706dd1a8623a8a448ccf2c34259836e8ccb227c140453d8a7a1bd232fcd5f1301196e3e58a3e8caf279c77c8f0f1e163c7c78d80b38e0602ca2eccb091de61762326c941161117662b6854e8baf20c440e86b2801b00342eb846d1609175e5808afb0dbd17360c48b2b030d16f61a28b888b63295c5c445a99cca2e3a2ccca1b0dce1ba45758c5a8b1f17d43eb8c508aef118c3f2453992ee25ac61a450f923219d2162c40305890a862c78d9482bf0da415a415982be056458b42398542098c11c44a395f6349c4448434891f0d841aa43cd8e3239f21c1cac7143e1f2c286437988b20ad21b6c57f0b32188a199c4f318350b16255808082e320245b98a4481db32d408a8cb2816712d422184f30cca108c28e83e481032c241e98b4d0799003657e8b0b160202cc040800d02e22c0458284d1153202d416283b915f61b7a059cb0d12a629a2006c0811616003458080ed02e22bf457c8b0518be11bc36f8afb09a230cc5848b3507061e7419983a312a602ca1a5c7d3142d0ade25d84b30ae90706426860c81672f9c3c9408188de2c2c0068b0101da05c462f8c331a26260c05b8711171a357c6b6871315fa3c9c57f8d750c5e360c6cc871b01022b447a98eb70382327c05a8aef069a069c2f58e7d14ae38b45c4871d160a0ae472c8e451b4202ca0e0cafd16022bfc3eb837881671c8c2938d751b062bfc3178d991dea2c247828b0b1d2635a45028daf15b211cc7288e67170e3a2c74e872d0e1630146d48f171e320f6c4e384211c6e26bc7268eaf1cc6290c44b408195fa2bfc5808af902e203b42378b0b001a317c6198b0904c223bc0e0808101660e8c2408b05016a11c422d8b35121603e41058b1706be0d4a130c447095e0ada059cd13130602dc3888b8d1abe35b43898d751b062bf457f862f1b321c6c0408c9f034e295c5c48d69140a36bc56c840f03822c0436f82470dee1bec1ed89cb160a11bc00680ed02e2317c5808c3508962be43728b0b15fa23bc7a9862f18663bd45848e931e4e11c422d8b35016602d45bd826105d6025c42787e504be30dc25f82b7121502ce059827b057238b472c8e451c6e1c845618e4d170e398c3928b8f1d1a3a74396874f0c2e368437e86af0bce1c047448e991d6e2e7215bc36d0406143a130c397056d020657f8b0b15fa2c04130808112aa0dea040cafd15fe2c043eb8b0b04c223bc7a98d13130602dc3888b8d1abe35b43898d751b0618bc6cc871b08de0034076817118be30cc77a8b091e4e1b7c61a837b109e0d1450f8a151026097c5c48b051c8a35a45028daf15b2103c1a581c1161600345808afd15fe09842378b05166a213c12f88ef01da05c462f8c3316122be41cb84a302e22c0457e8aff04c211bc006837b00022c2c0768c5f18662c241cb87fd1a26260c05b8711171a357c6b687131aea360c3178d990e361b7c1a28b891ad228146d78ad9081e2c1472287d70fba23bc7a98ef51e0a3c9c55a848f0fe6368475b834d0bd60ae44268e2d1cb202042048c048947128c18c8065056d0d2e1a58ab515422e9455885a3094e0c6419084b3013a148c3c1883f0b4a243429c434b9aea360c57f862f1b3228146d78ad91b4236a41ed89cb1ca2097c3eb8b0b0fba3c1474987f31d6e183413d82b91c5a39646028e370e46399c78c84091c9a2e1c4cc88871cc61c943098b8f0e4e0274746870b063e3a741958eaf1cfa30ec5ce42b7946e21343ce41c196022bec36f40ed961603b44aa8b0115f205c44a98b0d074625040e082b716122c1459a834a8707134415f828d050e2b9c574816702b90d2e372837b0ebe0bac4268be70f3a0aea15bcafb0dbd05065848105020e050423141c195fa357c0b88b0101da2c2c4a98b0d12823d4c4aa8d13130602dc3888b8d1ada1c4c6d08ad71aea360c57f862f1b3236b456c840f12063c9c36f837b068a23345c482470dee2dbc37e8da90d5e0f6c71c89cb1586394c5c3871f0e4a3adc1a585f70b5103b657e8b011616003436f8afb02e22be415b83831206070453486df15f611bc37380ed18662c241998b04870708344e98b3516090ade6898983016e1c445c68d5f1ada1c4c57e8b0114d2368456b8b0b1206003436f8345171235a430a8dad15b2103c57d846f0dce2be437284ef02de05c47828f2715fe35d4502862f12de36a47a983db13960adc6198c3516123bd42258383193e02d40d382470dee1bf43578e391586394c5c3871f0e4a173475b8c0112422e3a199c6e514d2))) (q (q (ReplayFast.packedGroup 6 0x27410680f715fa2c3448f87bb0cea174c12c8117023212ac1b74259872a0e5c51b867700b203d410a8a1682bb2c140048b01161600342378259166a162c5828af902ba2c1457c827715f905760ae8afc84b32c0457d86de82bb30cc584891f0f7616e44e48675170a154c0ae83a312aa150436d82eb1046171c57f809d0f6209b442680f701ea045433b824904b105763dd8c3316121b9c36f86b30dca0bac5d988230b8e2bfc04e815d04e109de48f87bb0b72272433a8b850ab20f1442987bb051e1b7c372837b05d62ecc41185c715fe0274138c7b100ae19bc07b85d7146e045413682c305760926125822c81cb396472d80e50cca3c7a0b4c46301f1002657c800916062c2c4a98b0d0f522c04582824909f609ec0b48b0b00122c0457e895512ae25e40068a0b06f505a657f8b0312a62c3457e8941161211245e5895512ae25e40b4837a84932c1457c8b03161600244a08b090892092402183690551092657c800d16020024585894116122c0c57e8b050f522cd44aa895712f2092457f87bb0b72112413d87a305a62ddc5fb87b104b31b7c372837b0cde16bc2eb82c284932bf4505837a801300245808a6915f907e61428248839b073457e416996062c242248b770f7616e41758249146e0d5c333836f06d612ec5c18b4482af05a40b382ba80e72604357400996060024582804984f62cfa004c7a9160a116c2388b351a26260c05b8b8d103a0d145c48d6f1a4e2c040068af908de322c58882471ad60024039804915fa2c0c582830104f6055c27d834c82af2c2c5e98f531c8a2c0c58286331c5e260c05b87110e26185438d871d0e460c0413d85f5091e39f42938eb70bee3bd45848c3508962fdc4448f050c523c9c1bd8da1106620bc6d68ad908e639447338b8703f22c0c1808b0504f617d42478e7d1d16327c75b8f0516162acc31786b10d36068c2138d951b520f6c44a8b8f069a13bc1aa854f06ba055a0fccaff1aee07e41068d7f09d602346af83d880932c045d78afd160211bc0048af9161601cc77a8b09160a2c0c13d8c3508962fdc72286331c5e344c4c180b70e222e3440e8345171235bc3898c8b1622091c6b586150e361c7439187a908b611c459a8f05001a18a47938bd316ee3d4c12c8af9160609ec3dd85b90dca2c24585846f1566282c1bd8833105e269c358869b00921f4c4618aaf0ece1b1212ccaff1aee07e457b8daf15b211cc7288e67170e1c946af86f710c60a040468643041a175a024cb0315f21eec2dc87a305a618745c1804905ae0bbc590845880e700245808b0b001a290403989790dcd01ce0398afc849305a4124407388de2c040048c351432284c585800d148215b42258b03160a09ec72286331c5e344c4c180b70e222e3440e8345171235bc3898c8b1622091c6b586150e361c7439187a9166a3c143148af91e4e2f4c2dc87bb16ee3d4c039800d16022c2c0048a4114160dea039caff1aee2bdc6d78ad908e639447338b870e4a1e8c1388acf09f615bc367890f1cfa1d7c039856f151a0b6c46c825911ea09da039c20d00e6175c77984590f260bcc47b85e90ca20b5a13bca9f05f509c63dd86e506f6171c3d8866f0bae1162004c00915f909a620d84190585055e632808d985e3c5a039ceb716062c143198e451c5e36bc56c84731ca2399c5c38e8b0e521c2c39a872f1e3e3c3c4f38a431d5e0f345c78811112900be4df8f1880132c1475b800d16022c2c5e98f530b722c0c13d8e450c6638bc6898983016e1c445c6881d068a2e246b7871319162c441238d6b0c2a1c6c38e87230f522cd46938af9111218a42378f27175e1b943738009060217d44bc808d1b4200041378dad15b2123c2398e7d1ca2149c7338b871d161ca43e985750d4e2a344798b091dea1c2c4328aff041a03d404a8a4f1851002658087bb175e278c41886e90dce2be43728b05001a2c2c5e98f53160609ec72286331c5e344c4c180b70e222e3440e8345171235bc3898c8b1622091c6b586150e361c7439187a908b611c459a8f050c5211bc793800915f21b945828eb7001a2c045858bd31ea61eec2dc8b0304f639143198e2f1a26260c05b8711171a20741a28b891ade1c4c6458b11048e35ac30a871b0e3a1c8c3d4845b08e22cd4782862908de3c9c2b68a8d1abe00bc3dd8baf0dd21b9c2dc8b0b14160c9416088330dd61aa2017caff1aee07e457b86f71b5e1bec56c83db08e638dc44a8ac3171e2e1c74687250e5200bc4198157104e3abc52184390e6a1c1427987ed0a3a1c1c3818f1f1e1e279c779844916ee0b6c106866f0bae11643d1402f95fe2a3437486e715f21b945d787bb0b722c0c582827b161621641bd885d10b6171c53585bf064a098c28b87b10a5e17841f1809d076219bc35180f706d6243c3548b31136a09a422c80730f2100265848ef508922ddc5fb8d5f0dea21a45828b0304f611245fb8b770f76322c3198e451a4e22247178f05161618a4559862f141614dc6ca82c11b5e09dc56c869b08e639447338b870e4a00bc5598b770fae09c432380090a8a2de2017cc9f005e3c5c140864b138626fc3298b190fb21aa2017c8630dee177c6ba81a30f620014337802e90d32bfc6bb81f915ee1bdc6d786fb15b20f6c2398e3715862e1c39288631e2e3c64140841f0842195432182c3011e) (ReplayFast.packedGroup 6 0x35a4317800b0e2617a448f8f0513023d4c77a8b091e4e09943c287871546056c33a89c9041228bc6d08e451809057e10a87d714fe21a20adcaff1aea344c4c180b71ade360c42f8afd1abe35a450285af08e63bd45848f270bea327c7228e511cce36844874155960a2c044a789770162225c2388afd04f6163c4c08b0906ae0dac4e4855f02aa0e5c1ca8c2c82ab09ec1ab836706ba2c2457c8155118229b40ad8187026230b20adc167185904162fc871081ab045416140b192de11bc580889715f202c4582846d1616057c5818c3f186503462fa852e8163225c058846d160902c6585894f12ee02d44328b0915f20984580897d15fe225c57e834d01621f5c5828b3508b611c4154828d057e03445bd8a37012e26b425f832306720cd40ad875b079204cc16184630d45034657f8155020a2c5c53682010416001c4d480fe8163253c4bb8aed016a0d344328b0915f20984580897d112e2c1459a845b08e20a3408b8481146e02c453f80d501a206640c749ad92162c5c10580fe93531e2c4ccc09d0fa31f4457f49819152229c1bd497d9152229c1bd4977912e00242368b0492eb2b4451e497186be2c8a132c26515f925be44b8467160925ae36284e70a2d253e5868b01112e2bfc57e8a7d12422c2c2368b0492432c3455581bc921f2bf46af8d69140a2ffc71b8aff1aea344c4c180b71ade360c42f8c531396002c389840f1ca21c7c2f08e930c5e3c1457c80e50da20b7465a8cb314620454327808d0b26301247dc01b11f524365dd8af291f7006400e88848f53399c2f0472f8f0e0cf222bcb370c5e2bf2072cf0501ca2c2a1efc43507be16a43d440e58cce179c2e98e9d0e5a1d3c3858a4308ae279c2928f0f07621cec38080e50e5d002649a800891ef2c341c484cd098123d657e86f911e90c36043830c91eb18bc59b48cd9106283a463c7ef132a2a9a1e2c91516110a6e5858ab514a20a6c1e248c3860214bc57e48c1850e2f9a44bcafb16021b7a0afc27b00860aa40af489595d6151c176867690f725e42974869909a3152432c35f06a5218e55b82ef1545216e1b48a4c90b335a45024857850e230242ac0b5164520c64bc8ae28da335d43688afe8847247c2f243e588460f9207ec09101f9098e1318afc84cb16e43dd8264905f12ec53e836e904f16d43e3438597d232d2060c0c1070920763dd83249013289c4d9868a8ff7272c72845938b262a8a03fc1d500fd098e2dc87bb04c5148e5ca852286b319dc1ac455b996a156c65945b58b6a23dc46947ed9c8a2c1471c86671c9a38b43198c468fbf13444e647cb85821f7c33985728f53174c1d88bea8f272bfc26881d318611d962dc87bb0a2d1ace37a82a0816302c4359475f902e269a3a6cb0305061fea219c8290ec9102e20584328e4b265428b471d89a22b9a38dca0517fd1c4648f855313911c1e57e87bb17691bf60d386f08df7399c2df46eb86c20d5a36dc0950d251b4657e8d5f0c5e3042332c42b0cc91b3e71686668d87053418e46b3812e03f2082c10516111abe2e98bf4858b0b1458446658cca2c12353ce9f1d5d19b633b866c8ccb002458086648d4700f403a469991f6311a333c5e30b5239142f3466588da2bec36f465f9e1e3a7c52d446983aa2bfc10684688ca717dc5d94651882224cc78785031e3e1cec5f64013960e1d345bf400f8026003c4d6440f8e36103a325cad7081d17a638d871c89e72b5c38e442389e6108a205c4f3081517865c387248ba72e1c74645bf970e3a2a1a8c351171902de05b8b8c8b5f36bc56c44df9a8a2e2226dc4db16162ad426f8afe804f009c58144e78e9a139a2c7c30106990cf619e86c28a6f3144580452f983a2c0228ecb1b15fd12ae4ea8b0a8837060c5044419830226a21f1c28f10b10ea61d183a887b71f2c41843d98b1e2c02136c39704d90986277826087af285c58043cf90122c1a1c5c301169d085e104821681430e2c463407b814201ea1e6c8a710ad0f1e09a83c6878b097c1eb43b18da224e2073c07901cd041e01e8103036a014403a4009820e2c042fc800885b7197c3574009801a2c2c5808009020e1b9c2fb82718a821aca0aeca370d3105061e78b08822f242c5ee8b16820f2bf458282db166a2c2c0ae89551602045c00680b504e20dea082c105020e242c0a084ab06f310640404271830209c21a2c90b129d0bce001808c85b72c0457d86de85530ae430642858572396213bc04306d20de2138c9a90b8e02742e4880715fd05760068b010012045c582827116161b7c57d815d166a29ac2d7809d016a201a138cb0b15fe2ecc0ae425986ca0d4a0aec6e70dd21aca08bc0091602003408b8b0b0bee17e42a086b30dcd045e585811712822c241d18b0102ba2b4458680091206247c12c827115fe2bf42dc89c90cea1564613836e84e32c2c08b8b010012247c0068bb30a82154c4e48afc84b32c043dd8afc82332e6c78c411796021b9c08c800908de2c0408b8b0b186600345e6815d15a2240c582827115fa2c24586891f0b72272433a85590aa60b041758a6b0b5e027412c8c2706dd09c65808117161600240068bcd123e2bfc5d982c10aa6272457e411996021eec57e4117801a2c04004815d0dfa2b444818acf1596045c42a885305821b9a08bcb0508b611c459a8b0b05d62ecc53585af15fe)) (q (ReplayFast.packedGroup 6 0x29720cccb091de615b43578c470da2178a09dcaff0c5e35d46898983016e2be444b88890012045427d818f0de6312c6b78d831b32002c38a8da118a6103c27c8f2700be02c475b846f16020a3c13a897d1ea62c14722846d06f6229410d8219043a1b7c1238af717fe272c728871f125a178409d819909f613e47938da115fe18bc6ba8d13130602dc57c8889031e1bcc6258d6f1b06366462986df048e2bdc5ff89cb00161c542078e451ca21c7c49685e1125a3a4c7828b0b1c8a2c1475b8aff0da21fb42e98e9d0e5a1d3c521843904ca15b454687e30d5e1cd4779870508920f947168b0f0bce1c0c78f8f0f082214941d887011cb2396c3a48aa3113e18e43c3820884cb3adc58489151cfa02d44944199923e1eec29b89c913f215643b586d10d8a0c9445d82ad161104ee02f846f160202c413a8009022a13ec44b8b0508da0dec10e821905d62bfc1478af903322be444b816d022a00246d088891a262bfc27d818f0de6312c6ba8b0109f2017c0588275160a11b4585837b0dbe091c57b8bff02de0a3c2778b3f1c5a38dc3178983016e35bc6c18d9918a6272c0058715081e3914728871f125a17844528e9304320634782897d1ea63c9c75b813b0da215b454687e30cce179c2e98e9d0e5a1d3c52184390e6a1c141f28b0f0e063c7c78784110a4a0ec43808e5905c6303455182bd17221cba0ccc91f0f7614dc4e48b8502da27e42ac80570ed60662104c7970fa106661328325146e2c2208acb0115fe017c44b8b0d177a2484585846d160902c60588afc81e732d4659811501e5056e15f8c37109902c62378b01112e2c14233846d16162be40cc8b03050a2bfc3178d751a26260c05b8d5f1ada360c6cc80b1001236846298af9112e222427d818f0de6312c6b48a0517fe272c0cc8e2f1c6e2b0c0058715081e2c1458186330e421784729827b1602119c2368b0b00be26047a98f051e4e2f2c3dd86df048e1b442f18c470ba63adc0ad8e7d041217642dc87bb08ce11bc1348a8d0a72145a142c44b0892193461a426988ce3c9c236891484132284452837a82b72c0c0ad8301091d06662378b01112e2c142368b0b08ce30cc77a8b0915fe18bc6ba8d13130602dc6af8d6d1b06366405880091b42314c57c888909f6063c3798c4b1ad228145ff89cb00161c5420784ef0dce017c4c08f531e0a3c9c22d816f02da06642258449186a38b414b86df0dd238dc1bd824708ba2b0c7298eb7043608743688e930e3e199c2f086af1e2e3c6420e89c5137e271c4e1898b131a0bfc30986c7042a1f3c3ec878710521694204880301220d120ccc46f1602225c582846d1616119c6198ef516122bfc3178d751a26260c05b8d5f1ada360c6cc80b1001236846298af9111213ec0c786f3189635a45028bff1396002c38a840f0dce017c4c08f531e0a3c9c0cc81050f7616e436f8eb708ba091c74986d11c722b0c729871f0bc21fb448a86af1cfa3c5c78c88bb0966271c31f8517081204d4048832b0796122418e4199960a11bc580889708da2c2c2338c3315fe002405884fb031e3684373805f13023d4c793813b95fe18bc6ba8d13130602dc6af8d6d1b0636646298af911121bcc6258d69140a2ffc4e5800b0e2a103c7228e510e3e24b42f08ef516123c1458586df0dd2091c22e86d11d263adc3f686af122a3c5c78c8e7d083e10844e289c7117622f41b284b302760cf40da830d0eb5063e0d383d9193d04ee2598f171e3210843c388290812000c18640f3946209a41c240e58d6e2e9428940b180be2c0444b8aff161a2ef4582846d12422c2a02fc66500132c0444b805f00122284452837a801300242368b0480bf25bc058813b129e2c0457c889711123a4c0068b0508da11c402f828f1616112c6ba8aff15fa357c072862f1a26260c05b8d6d1b06366400587151e4e2be42248447160638b44be8c5f0cb217a47a98c8b1c8a0c0475b891f162202f405f8da10a5e27243798a3718a61f543eb8a21189612042398d27048e327c39083851ca21be457b8e6716ca178444783de81cb2c244a08a8d16722d1c306835706e61eec2dc896a80bf225c582846d161625bc00680b1089604ec793846f16022be44c08c3512822c2422484471d6e38b458183a308da2c2c4a08b0909023bd44ab82971ea611c459a8e9315f222246ba8aff1a262bf46af862f070a017c57f8aed016a242c1af8117135a2c5c53687d7013a03cc100818f000d017e6458b110de6312c6b48a0510f6260c05b8d6d1b0636642d7847300161c542f48e451ca21c7c3ea87d71a4e327c02f86ed125a38dc2f080e4831f1e2c3e8415b960622f445c836118c505560ce8679086502c62378b0115fe2bf405887bb0b72055454686c50a2e25dc4b78897160a11b4585894102b62c2c4a08afd0b721eec54686c50e0e247c619828f03ce2e042ac876b0a5d056e581827b081a17ac0ad819f0ed6230a0adc4e706e60d5a0aac0b102aa2c0c4bb8b0115fa04140ad845d0dcd056e580896f12ee02c444b8b0508da05545818afd1d6e2be44448d1319162c443798c4b1c5a2cd44a789811ea62c2457f818f072e0e540cc858f050a056a0ccc15f0a5d063e580896f12ee02c444b8b0508da05545818afd1d6e38b457c88891a26322c58886f318962bfc6ba8983016e35bc6c1885f1abe) (ReplayFast.packedGroup 6 0x18ee57d8af903721d1a227cb031192113a014c02915f1004e3aa80128bff18ec58143eb8bfe2bea06ac64901a90e6e1f5839a942f0dec5804661833a1982204c40915f521ee43d8b0082ab07240aa4269832609a2418c831160125165468bd087cf065c1f3492783020dea347c68f16111c5e38b8afa912f225c57d43fd928a0ff217ec92705f90ffe23683fe8b4b1694582429784fa0a5a404c809161121164228b088847108c5834a138dbe2c02504c8a1179928164518bd2828f0e840e9814687c32c342d38bbf07c1242e147890a8a472bfc29186ca872708541c9483b851a20ea1c1ca770705215e1cf88568ca7229432945c7914a171a1a0c3411d491df658183610ef927d627c82830dd5150e0c18197161a2aa42a147f1946a1fc24eac4470299274e26b84c514d9273e23e8b28939b25245b149c3976e2d124dfcb09128629ec3ff45a389b6168a4d7cb010da50b3e22c82cc81bf06ac01680de859b2c141668b35059d04ee09d8b0c935b0c0414849ab90622c02405c38f10150f9e57c83e693530d8c1ad8a6c931b08f404043419d4e221c1a0498b94f6169a4c0cb05051626024c3c05508f526062338a6e92fb22b44558b0106f513ae02e84ea92ef2c1c1b28085060525be5c5868280531d6c161802908f518ee16b85790c7503460688b00800f082c085800691ff23fc58545ff8a9206ac02a85fe87eb097c1fa402d835600b41bf496b86ce259e5ab81a48c3f1eec30f86210ab216cc3e3495786020d524a7c32b060d245e1b28b1c922b287450d8af900862c0a41fcb0508da017441f8a9c850b0a142d8490f80e2313c185407f810a01fa347c67b14f61a3a485c25f058d2416585875d11ff094423f48c39d3e1cb438587350e0a0f9458787031e3e3c3c4f38a43117b14b475748bb89a20c6245cc4bb14f60dba36ac6d50c4a187c19f83730605163650d858c916f2c042fa8ae28dc31b84580474591fe241458c42a796060b64153449d89b62ab424e43fd902a269a1efcb0b07fa0b0a150c2a115f90e6e1cd8bfe8167305c059874507be110a457c73504391e8e19f8302806b00d4161460993562bf22eec5dd15f9154630487a280a7014c2a840ab95f60b0c3ad80ab1069227e2ea889d95f61d6c161813f1069226e33d889c912f06c409e81aa8f732b6c58440fd820203f22eec7b90bb915f6038857c912305ac3708afa8f6b2c043da87cf0d5121a657d816b08ce1c5a3a0c391058502ce7828efb1e161d0479080b28a732bec233805d0a712176268893e907f2db4164480785761bb6119880687031bb44488380900f09fc5f3406980ee01a418e42858dfe2bec6938d2f05091fb66b489651b0a217a3f1c01f0032024423e831c8f970c041a647978b72247c469476584ba2b4a255cc091611109e5fd840515022b121cdcb110dfe34bc6258d6b084e0a8457e425b9616096c1cd84aa8ebf3c7c0e5c7030395159e57f87d70acd16d648f85b48ea32be40da803d03151cbe04b87e48447088c3e84661833e1564313463d82022f62039cd7700e5046608c8f168b9b025440342e58b9a2be2110c09d01ed072e3848917161e05bc20541c785ca08820dfcd391a76072c57c866b15f6071c0df4393813a18f407a439195fe04f433040af930e2c32053c0a7015e20d21a7c43107260e4421787fd06ca0d3a390c47d139d1c5e0da80550a9117b657c847d0eee2c7a17ec7c314ea0bf217dc5ed05f51c46202840300a2082c08880f88df30a2c5a446519e0e1944585447988f22c22376c83f11260e021fec40504a20ff2359c91f0aba186a357cb0d14f21d441f046a386e60d5a1a2c4f9068919c617488b684e3117413840cd819a0f2a332c2cb021a0b1a1b3c21506cd19764a18b0a8cb3016c15d465786d21ff4526464d812203da2d2c2d30b4918fe10980468c73094416982d08bff04f416145d98eb606ba17fc20f05fd169612782ce8a73083433844e7928a1d7a252c25f14dd11e65468b0914562a42219c05d0136083433b80fe885b2c3453e813a81ab175c06a43ff89b209741ff4409955a12941068afe837f06fc16143f98cee0d521f9ca390b490f8e3fe835487bf140c78d438596163c1c28188ae85f70bec58c437788ba2f5a1b5c0ad01c220d21b3c14b0e2e0dfa142c285107a312a1afcb0b099a0fca1aec05d041a274a1a2c28b0c190ce642985fe861b132458b42ff8992011a156ca8d0f950aa657f84cf029207b214dcaff099e259a14bc44107ed0a163798c4b1136137a134c479134d05a60548168801f2c2c266800e84cb099458541098212047c1644265827e101c1bb421d9d260ec43a78525085a195a017c02f1e2d082602e84d10772026c399867683cf25244e841999abe35a43598afc82df13ec5688b0c82770fe45e383e0822b0a5c13a8c3481631d9457e400980122bf202fcd950b5d0026058805f04ea00240b78b0115f2225c4448d7515fe344c4c180b7001618bc38a811509f613bc27c8da1031e3adc79386f3189635bc6c18d9918a6103c09d8b031c5e11cc582846d0c662c2c782872102da1b7c37386e913f20dec12381e712a21174175821915ee3d4c7498bff1c6e2b0c2f08199166a11b4581828f08de11245fb8bcb0f761e8c60383e305aa0af40fc8a4f10ba08b45c8865d0576266c0a581370536))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c57d82cb021a1d6a561c46f08f5014602880fe876f0edc5824a4994922c0a537ca6f021a0b2a55fc31f0642027426d86128cd72bec692866b14e914fe50d88150a7d0ff642983fc954f0dcc1a949d782d6275a4d0cb271342000c5534ab591b6037a558c29b154f134461141f395fe024c03581f295430a6c57d4a9f84aa2ca251fca3f15f1012e53c804a952f22ec3bf4a9188921b4c57c471f8e3e391472845b1899a294a0eccd5f0fd906660ec8c9f034e16c40cc824716021b7a542c65304e107760ee81e301e907660ec8b010fae17d457e87bb07ad1f6e5fc82ba83b32c0454881d9160217d457e87bb0fb60f5a0eccaff0b7a091c5828afb1622322c6d08bff1abe35a40ec820d150a017405a8c4516392a460cc85bd0dbd22ee04d825511751bc658886f0950f05241244a8583a6075442641558f7616e4546815481b3036407c49b789f61aa24d2cafb0292269240dcb09103626dc3454a83851e1832408c56f0c3d18ae5718afc8a97152c4084191832218aa540ca3101da315c0d1454b8efe152a53acd2f189527ee6d08c5283b3078c0ec8d771b1627ea345c68b161106660cc8da117fd172604e85c90631117e27c845e94d7213448b40b1932a2bf454680b094bb008401182ce94b7093c5824a578042008c00e8b090966189217fc4f505fd127e24f8b0894a32c3456885628d732c2c35a8bc50d710a76581855d0539003e585846d001d01e66c18d9880d701ac03c831c922b0a2c48a4a4f826e06b2520c719160d207640e8afc937f15fc51e47a58516073a2ddcaab0b75165e4b185968b4f09543d242a989b613442d3429b827a06c40d540df937e190451e402d95fe0524016829b055201ac06f4a3f808206d40c24a3d8f7628f2512cb0504ae2a72124c24915f526e640d80c483cf2b440f3419f8386067c406495d8f76257234dc69b161626e44a086b494432bec02e875795f60514124c46d06fd08be11782488e87154c3ab41b983721d0c57c47578eae2c0a48ac28f04f62882487c471008d1a460a581aa8557112c48a82aa8d171a2c5d0869083db07b40fa806b0eb520e6256890e8b2f2c245468b391072165a044c0891619018e2378a24804f2c1c581823f16f6009c03183028a77247c1c1853b0ce90b3e582827b059d120e26d84828f2b2be42248af90f2a1ddc23e80410fdd12a648f84a8947b16cc5a54a2f80a22d02514c5ad0c39289e58183710086160234bcef513cd0216042869681c3038405681aa90872bec0da89868f3308fc2f94237846e23021dacb0b0f320ed4421423184620922126c231049928866198b02943f090411f868a8ca3290c29284390ca126162ac856105ae2ea40c5423d961212cc4c2823d09ca04cc161423d961208f46344a1d96021b4a478cb07096623c24a7cb07010e253a153cb03047e0a9a28ecaff0286147237acd5f15fa35fc37a8d771433063c12349559e1e1d7e39b875e92772bec3bb81aa88271014209893a900b11f419147c9946e0aec11a8be68aa316e42a842258d96089430946b3900a1f242dc8b970d6520064008b0490b3255450441ab95f606ac59a81ac81cb0394585454b95fa357c42c4089929202221a0c54b00060d02357cafd14fa16e436240df81be04fc16146a189d22742349c4cd11d515a622e86a087c32c3445386ae811329ec1f0408381060224349455f8ad2157a4e1c05101f11f0e51587c292bb2bf42d9895c931b0a2c1a649718dc60aea4b7ccb501aa32ca489cb0504ba2a7244dcf0513263c1a420c6e508de2eb438b42978da60a5c57c47c391362c223d6c5250e7f14b47554685813a053a341cb0d129216ea312cb090712157a2cdc25d0645157e58482c3080a263225cc14b0292184a25bcaf90dca1b7c3f7877715f5115648f8a8714521f0c34243fb8f761ec21ddc9c30ce90ebe454859a835f083402e81ae852b16b45a5429396060a0c53041898b5a0b02062cb0312de1a72060c14b133502ee1808b22810b18945a5807b8abe2c0a01cc3af0da61b7c57d8af90dca10f41a78b0707760d9444581890da62be421e89fd0dca1b7c57d8baf097612cc25b8b6709722c3422683e109b600e426d86d315f210f437286df15f62ebc27b84650c1a2c8c023829308620c0410a820f0ffa081457f807b0f2a221455583fa807311545b3836511162be421e80b9017619a414a836515f206c43bb81b30a0e0314583893d010a12e45b384b706ca222c57c8885007206dc5368c5912e20434060429585ca04c409982950ffa0934161445592e229b417281350266141c161833f010a2a9c01c430d897e0c321ddc36511e10ebe0c48b06869f2be409981b105c906261b286d315f210f44f28a030dca1b7c57d81b511f60b941a7813103121b4c57c86e5087a1b7c57d81b505ca04c401e89fd175e12ec3d688c704320dec00087fd105906261d7818909ee119421b8913164506261008203087a053422a8189018a20b21d7c365127a0c2c04280c5046e0a54026c04d057506261b2896906062c0c12083bb10821cfc34e8b8b0d0500e657c843d031206141d7813100720a545ef48cf961a25445e4482b961a13a42c5475582d6233a16ec82b05ba2be22c1c2910d522bec10a805d06fe160c0b68af88e8f0dac05383c886a30d4469c80b71306344c6888b591a75) (q (ReplayFast.packedGroup 6 0x2c1402e810916121b4c57c808308922c0c22284470dca1e7c51d83b90602029c1e68b070bea03ce02e81f10166027404886130eb6052c41a40b381ea082c10986c3091a0c341ad8352814f11bc582805d04be267c164885d157e184c094809d0c6a23b407a820b0619020e1dc88251612170c05980f31d6e060c114821f12ce27bc12087211d2611bc582805d02123bd45848a3b1a4e0d4400586d30b7a35bc3898af90dca22246898da113b21e7c7228ad11e4e20941dc83010bea1afc64f81f11c5a069c6ba84f3048e360c57b885f17fe314c71b8ac7125a39342f089b1160e39fc29685bf0e4e1c2c0538af909d61f8c1098493097e12340418227069a0d4c4268689135204c45d140a78eb620d40a58613013a054c053836b030e13942b08497044e1a220a9c7e502a6118c6454153956e311c11140f38d7e2c0a059cef512ce08a410f8a3b1a4e0d4400586d30b7a35bc3898af90dca22246898da10f3e11bc7228b0515a23c9c41283b906021d1c0798eb704f62c0c71684f30bea327c0f881a71aea091c6c18af710be2ffc6298ac7125a17844d88b071cfe09a429685bf19162bf46af86d10e5218bc3f98c0b0bce1c2c4318e870e023a7c2e48eaf0a4a290c2088ef91e221cec0598443085103ce2f289670452087c51d8d2706a21b4c2de8d6f15f20c041a684971abe1fb400587131b42314c2078ac715a235a437a882515fa063c12382a117fe24b42f084ef07a613d45848b0500ba11bc165815301e618bc1aa8eb7058e097c4898f050dca1d1c77a88891a261e7c7228f2707720f3414f85f5160e39fc1348e2d193e07c429685bf191635d436887f30e5210d460588630e163a242e486ef1d3e22f4292842914861044787826e8bcb1afc58145c395a2254c25d844d0f8a229c58344438dde09d651880ed0c32068a137c73b016509a6583891704b225dc24b87b9109908a657d86de843f064c0cb8301043e0a3c575827504de0d545818373091e179457e421f83262c144b38ad112a63c9c41283b906021b7c5338c350f361e7c57c844b1b421b9435f8b031c5a16642fa8eb7193e07c44d88ef51a4e0d4400585bd1ade1c4c2798d751b06217c0d3824715ee16bc5638bff125a178473f85bf160e14b4394870b161212cc57c88891a26060c0cb8e45160a2bf46af86d10c5e1fcc60585e71d0e3a7c45e8a4313ce08a472d8aa310c621dc177834f043d08a638084430b9204cc2928ef91e221cec05984290e1a3a4c27482690b86239412082d70346000c11486ee88871fcc3178b09160e12cc2968e7f1aea3bd46938183032e1c042e485251df23c4439d80b308521c34749883309d209a42e188e504820b5c0d183c900061bbc4d282298c5a322a111cb09160e12cc73f8ef51d263a747578a4313ce088c2fe852484473bd45848ef91e2222cc39d8703096a0f9460b8443016610a438687010bce23d4076808d05863c6c4d58f0a843f396c2c98875043e08a4111861a81672c2477a8ef911661c0c25a80b307c926c65688953114e270457e49ab9e0a0e241e846bf960a2b444a98825060209ec2478b07114e2e7c4d8422786e60d4a10fc21f044e1afa231c34f08c526961b58421080e11bc072446588ca011a4b3c4f9060226345824825960a17d41808aff03e22bec36f421d8e6a08721dcc30115562bfc2fa8b0503e22bec36f41f180ba0ee2073cb09003604cc0a080e703e1014657f809b041a0e440f9846300a20b0a3dfc4f902de10b23bdcb010dd11dbe57d846d02920604106805d12cd165654685948e7f090440f874c8e43065c27482688c5b1c8458345fd9d2624e22e4ce7f160e1cf439f45b595fa26543df42179606156410b861a8b5327b4585449b88ba16d2235cb0d09f2129a14dcb05130201741dc82550ced092e2d48e450bcd08766058c1504390866235804683032bec02e846d1349045657e8499022a0864581818116020a3c3068b470e320d5c58383730b5a1eec53e83ba830306040c68951148108665808ad1022a126414785fd06ae2a0c2a380bf06e61f2c1258aff18062bec14d8a6514b208644898afd0f7614dc4f78bb70ed61b1214dc4990bfa2a0c5808ad1051e04542a380bf0f96092c57f8c0315f6124c4898b0b12a62bf429b88230ede27bc5858aab0d62097c2e4882284972c045688a1d15f2064c0c6849b0efe2a5c57e88ad135616b43dd81d115f62d2c1c5809d00ba095c0b6829b01ee2aa43bd824b01a917f65808ad1022a126414785fd12da2bec4128a1d13f227bc57c816d14f22bf428585ad0f760fec5a583d7039e18b432183af03a22c1c52c8a5f15622d4438b8055036a11b459681ac94f32c045688aff07b22bf2412c499051e183208ac82514062c0414789ef13c60dec08a826f09322bf42f2837306ad20964128499051e29e424c889494f31bac5814825960200041bd42579616095c23f477b95a228144a988e3160e1dec5844623961229e44044437850613e421b430980ba14120acc8250c4504ae181830902560562567c47d0586296c190478d83921e32496ce4512591ece1d1849b0f650dfe4b3837e958f3914582871f0e462f54239492d939624b22c6c28f04f61634581445f909a0fe2218cb0d09f2117c1d283a708623152496ce51125925564f38954821b11bc51d83750a92) (ReplayFast.packedGroup 6 0x32606480d8872f0e5c3dc478d961a250c1f346c1932a1b02185cb07047e12cc185476590de23323aac7d907010fc6582825d107d0c0e583823f09660c0a1f4c3e907e20dfa3a9c3930a5d03ee7a9804b1ea1023e04787df00ee03ea3a8c4f906ad058e0b183568db31b644184747843e29c22d2c5a516010d061a08ef88b2b1bec49585948e5f27ac0e547219afe137238fc70b1486255225ec4c7097a2c5a386c23f0569113e1d8844e8deb368457d8af9111216f461586f509b91c0623e83228277012c09d46ff986e07e43ae41bf946206fa14ac7bb05291bde0da805500e91bce1ad836313522c5c22d847a8ddf01e46b087ec8ddb2c1414588008dc3099c33b872f10991b4671b85008d9712cc1b746c992ba2bf235fc4f91319054e5818b09160e12cc1b081528d7b0dcc1b085748d6b38e42f1469b8fb214da31cc46d00ba18e234bc1770dc22bea21bc441086d1a3626687648cff2a8c5818633160919ae55b8b048cbb2c1414589128c972c3445589468b13137c2c446358f822bec364889115f10d2e2fa87b7069518b6254866b1a25153e2f186670b2a3a1c78388c30a9d15862ca84df9c8a39321bec69710910b4e04d837c855f2c0c169823b055d00565828017002a213451241038206270a03dc56100f512a62548c4b09be2a54378461b96021b7a2a7ce7d160e3c1c2a7437f86fe2bea26ecd5f15fa2b8426e862f1aee309230ccaf90892231a2d2c04b052111465828afb09d62002227c525085d0d0629283411d5505860b08a8b0d3910be2088bef12650eae00e824f139d0ea613d848e85bb309441e82dc8557083433f418584aa0b320b0cb0504f61692078c83b06ca0aec42680f1153e1ddc193832b16d20aac5808ad1129225b4154891103562a841f5842f0292308c23786d308b60ea401e803f0ea22d7c1d5818510d611440b0844e866b06d40d88c22865f1d6c197833514d91826266825d186d04ae084812a8bfb12dc4b245e7828a0fc461b82ba8bcb017407a45e18a0e1fac03782c28bbf2ccc06688d48ba735fc02f42fd85fa2c2a0d3c1a71896137c54a86fc8ba32c1c40f8a8d121a0f3a2e7c3290b87091c64f4379801612dc389807906f116fe00584b70e2625941bc45bb930a2be22d7cab115f5165673485be8b1b39a42e945899cd217822bece670ba514fe4e5871e8a53272c729447388e61c7a280c4731ca5139e6cb85ae89bb365c5ff40b7816e35b225bc0b71add002e05b800a85bb0b7437b44a996221bca243cb110dfd069e0d386f2805300a457d402d805a2bea231c6d3096d004e3a98012876f2d4c58283b7028a21320cac0150dd906460ca819084ff09fc3e4426f8af609ba111c4d10445065e51d819688af1654583444385161632214c9d715f50c261848afa85ff11c417f42ab94360aaa207c4a91605018e51d806287cf262c58643e195121ef21e9c7c31611064e0c983e0862b0c5458642df85be2c320f2c16703c90f363698b00878f060c39043b98a7e2c0a1d1c85310b10d460c18926854306341f342859142139a114c19d0f19063e6d08d2706a22bfc6ba8229031e192c14282a086d72c0456882e6862b2b444e642e79a4e0d442de82e71b42192c629836b14320c521c6c8ad14150de6629864a85430a84629436b9ade2592194c1a70dfd0c566b78d6b0c290c3e1cc875485fb0524531407995fe35d4317807885cf002c6b7871285bf2b444a980ae854335bc6c1885e84df2c341d18a470cd22c2c2dd8b0884d32c04123c7d701a108a66ba8aff00161c54389862f1ac235b2112c2a909b21972111c4db1211087e45488a716020dea034c09100d203da0f2c1450719069657e85b90c1101ce2ef8072832f0dd42378afb034a2d5c031417b95f608540a5896a82f309b4426417584f6123a0a9cb0916062c1c11f857c82a3084c487407388ae01ca096c05d0b9904a651c838081e70a3c48b40b38d1a2c0a041c4f9117d012e02585f706f5011e10984c909ea011a025cad1104a0c04041804b160e02ac56888250106012c58386d315f21b94114821f13b227bc3cf8a39147611bc582805d0306064c0cb895307720c04059817502f205ec0db8549106a052c30982250d9618d40538b03102a0bf439080c50702173c17385d10592140412f825d0d7a1a6c35a8a59078e26ec428812c81672b44412808300962c1c3698af90dca08a410f89d913de1e7c51d846f160a01740c183b9060217d40538b03102a1c8406280f314b60b7c16440ab89de0d8c1a940a784f6123a041c6d315f21b94114821f13de1e7c51d846f160a060c0c9819712a620941dc83011612170c0418449088e1114581812901562c243698af9010611245818445088e0ee4114821f13de1e7c4a98301079a282405340ab960e17d40f880b3106613a447280ab160a01743bb830f065211ec164820b04260542055c30506160d6c0a98b09160a01741058213061a2c5c11181f10296079411287e50b360c8c0378531049e14a420e82d709ba000c0554223906a091c127831504461d6a123c2c706460a3404880970eb628dc1bc41538b12018c04e814b090d02ce583846f160a017418081f101e602cc00e80230042296c1938a6f012e2b3c55f884d0922124c0a9422380de1f920a9c14b007504a60c18229043e27bc120872108de))) (q (q (ReplayFast.packedGroup 6 0x214402e8af904f611241b083f90f7a20fa056cb0715f22c0c13d8449014e0d8411f85f303f20acc2c080bd07161e5449d845902fe04dc056827f11de0f22103c6ab15fe027404886c7047a000c3b5420380ba266c01d89a9109a0d62061c9a90a0d013657c8b0515fe2b4458580c3009a25244b98b090dbe02840c9c7bb07b2080a026c0c315fe2c14585825d08da2be45688a1300ba01345688b0b04ba29f43a38ac511be30dc19682f103262c2c0508a63028a117a0c9cb0903260c0410383a9148a2c0a0c9c16d161611b45688a1300ba22d412e8a7d158a0c6404e8ad30f7616743548a17042a1ba445381931086094c161404d9cfe083c061852d1d263684689898315a22bfc50985bd096e01e4629836b15f2222469383d9193e1bf4615871b0a7e149c3938b051d6e2c2c3dd8f270a0602841018301075238b42b08e9d1d5e290c21c804d09b61334341837c841f2c2453d8ac511c230dc3bb816d076e20d2026cb0b01421b5c12e846d186e23ac5318157113a0514426804c8407017423686a90b06085409f814502da29fc421884d0a66294c1fc81b309a6130c37940c395fe080c4b98b0712c2257c0614203960e080c45388a9142d080e1018b090f920c52103c8a70bee0dea101cad1160e29f45828b0b04ba2b1461b805d076e298a065cb0b0712182a061c7bb10f6285c2ce87690d5d008e583836515f2222c01187cd0dce032c2b2813d03621a4c19c899a80472c1c1b2888b15f223ec2b28023069e19bc1e78445088e081c107814d1252030c49e40cb9656080c1008b070e2e11c422d814d127a2ca406582bd0ded1a4e57c813d03620d3c47881a88acb0eac161442795fe024c61e87db03aa1fe213bc27b160e0da457c844911160d3c11f8276879f2be43d387ee86fb3d441be41ff95f206d438b8a3f001a112c12081fe84a72c2c53d8861003a008c1298693084e15941e786ff160508a66c682291b15008601180210cd506760cd819d0cfd07260e181c90cfd243600c801b0cd523c62378be086bf2c2c1c4835f11e1242645388a906f502260448b0c91df2c34555878c8bc738b436785e30b19053e3ff8393029d235e518859283b312dc0ec89fa8f932c1458586090f91070600781c08fbb29ec27481e68dc71d743fb86e28d3b1ff44b845d98ffa022a1b8cb0300860dc411f8a2716da2d6a0e2c525038910de0b584368ae31f742ec42a595f21b4a14fc20b0c3d04a6582827b149a0a7c15280090595037661a81290d39036e2688af9107609b43fe8ae90576093c2b8808b01ba036c62e40df961228ac06f48d58e2e273a466c28b0699220e78b8f19110614aa26ec53d09b9220e4e289c7137d22064408afe90bb134419a85488497092c743407f80fe29aa3ffcaff15661fca2d9c81b16a216cc3ff418395a20dec0c1885c81132b4404447a391061e8a455c1c3137d21c610688709103083442442d59aee0b522e6c16f0d51065613685cd0575039e0738b0680bf139c317805e802f005c1ca819489cf30ac273480b851613e440547a3960e22041b0823f0f461872449c0b904fd07b657f82bb02ae050c0f681ac905719dc09682ba8bbf14a42a7430b814213ac3ab8676819b2c2458384b3089208fc1b0830b00e209ec06684590bbe010415a44618dce20aa21fc70704c615a21cccb07123e090448688d6861f1184586863f036e06cc1cc830f06ae10fc1ad84bd095a129a448c28b07ed21de133861f909a02f443b426b84d6187a442cc470b1914363dd8ac914ee143243bc06501e90ab6584881f055909ae135846290b3246c28d4179825a05e23cdc66f058608c433b476787d22a723a4cb05188e302c3a488588d5b2c3425986ac8d472c14145845089130c0c299422181aa08821efc26507bd0c0e3ad867709d5054e3b3832481cf2c0c1b0823f00e20c2c5308a07166100c6581836116120c2c1818071047e11240a9877d166200c424a8489146e048403080e70585163e2c786a289cf35dc6bf879b09cd18fe263863e8d6f2c2c559851b10661adc41cc6b90296065a038c23f096601c2390c7fb0b29158671b85608d471a8c30e42d598561c8214cc47b03170a6416a883881c711ec0c5846f01c6031c48a835490bb29ec4c7471f86aa1f4c1b4867488c726cc4da856f07c31a941f0416195fe212404d82ab09a219bc42e40d794362c14619846f108602a41618a5b02c20b2203acaf9160e0d9444582c3007a2be43ad82c3110a11ec07180d7018e01d415c8354860f00041bd40d3960e032406b80d3019e118c183464d9c8a38e460585891c9a163474e872d15821c7a190c3e90a661334197832080df007c048806f01ed141e3f585d501521934161406f803201bc28342fd9616136417e487597962dda437c40502261c42435c14908da0dfa42fca310cd521765828255050e0c8c5b082cc90b3068c47a45e193521782428c395046d1f2658287c91615212657f87930cee21c22d8c533036a16c241fcaf9160e04c4185875908f9196e565865a85ef224c50a8a35137a0bda412cad1043e23ba400c4cd0712129a3e4c913001e21323e2c091021e03da2b0c5290ac11f0e586895108591ef60d88a4e8c9b178432640b18eb602c2397c7350e5d1ee6454842c8f6f120c18e479b9abe30923bac7750ee22aea06cc64f1479) (ReplayFast.packedGroup 6 0x1eec582802f06ba05b436986df001a17d43d88aa102762c2c37486e712a60eac02a8075160a003456887bb005e0d740b686d30dbe17d43d88aa102762c2c01f8365036a01540d68143122200f4420895314f6286c48a859901c60d541f182eb0482207c06388c10046125c0784075961204bc4678074808716bc6118565119e120c4a7403f805e2c14006835d0dbe2b443dd816d0bea1ec4550813b1616254c1b28b0306e2010c13d8b09024a29ec11281ab1846050c32b8233007d04ee236825d11a904be41d885104da1dfc34e4043808605b437486df0da61b9c0068b05005e2b4453e8951044605844a987c302760cd413d8719092e12642d3865702861fa40d5812f042a308c10281fe82c30034582802f15a22c2c17e868116121ecc41d86e3062900360178b05030e0584583800d1606247c2dc87bb0cc20d4453e86e712a208e2006c19f160e16e40178b05030e05842fa87bb15a229f44a987470dce1ba44a8800d0a76108c43387f0801b2c1c5688187104a00bc58281610bea0fec0cf86e70dd21f0c13d816d0dbe2a8453e89530e8e2a6c552822303e62c1c5688187104a00bc58281610bea0fec36986e70dd21f0c4a8819304f61eec0b686df154216e453e822315262a4400687590b222c1c161833b034a25ec31b41f39612009433a891906e6248c1ab834b0932258c28d81f30d1611640fa41fb88b21bdc16141f584822cc20cfcb0515a200bc0c3816102da17d41fd86df15422c1c4128a7d04461b9c374819f0f8507b6127824d15d1067e41d885b033e02e40f982cf049e0954161805503d9067e3bf81d304aa109c1674193849e29720b0cb0715a220940f8805d041a0c0449886e70dd205b40b087c2830f00bc5828099161504f612e846d058e1c7432c412586ca0cd40da81b10906253c2b2400d96122c1c53e8b03001a1d640f9859109320cec34f8356823b2b444a98a7d0552209402e809b0e661b9c37488810f85026626c825d127d009658486410c86191c32287c70b2d003657c826d16061d6404c875b0586061c19e813d0cde225c01281fb03ea003411a877e81332c0c11d8141024a048c08e855101320c6a0afc0b506a903fe05a8576818726a4468402f805e1b4a060c09d0b8a0c741bd8777127611ec0a5846f04e502b65a5804d8c9203fa017cb0515fe2b440268825160e14b45558e7f0f76344c4c18af9111235d47938e931b42284c1ec836b1a4e16f464f84b70dfa01e46158c530e3614fc29387271d6e05b40178b091de629ec2b688ef0e16012c3da86a9042a1f640568f050182123438c8aef160638b464583831436067c2b08e371c8a24dc74e8e4d03461d2447a88af179e396472d8731184219fc3aa8899136a28f411582fa81832c1457c8aff15a201344128b0714260f6402e816d005e2c2447787bb00961aa410a80ad14fe1f643da89531556238c3f182530296083c2378901122a1aac12188ed122e0c9c363815b0ed62c0c001871903f20b0c24b8137100d02b602e846d0bb616c2017caff009a2b444128b071d6e14b47498e7f1b42344c4c18a130b7a12dc03c8c5306d62be44448d2707b2327c37e8c2b0e3614fc2938727160a18bc6ba8f27005e0c0402580fb075223bc7168ef50ac238dc3858e9d1d5e290c4f3891d1df2149449c86cf166e357c612402f95fe01345558ad1104a2c1c4a9844d1d6e14b47498e7f1b42344c4c18a130b7a12dc03c8c5306d62be44448d2707b2327c37e8c2b0e3614fc2938727160a01743dd8f270d52064c10a87d91e0a00bc5828aff15a20f6402e87bb0d52085453f87d915f201344128b071426064c3da80c11556254c226885102fe12fc264848d0922124c5818aef02be080c09887bd0296030c237845b0d621aac12f815b015a2be4188847d142204444ea899c815b0c7c04e82070d8e112c3b58a0f0ab209fa017cf5111de0b7c4908ef514ee29cc385802f0fd6141c037846f015a1d6c11e899b1c5a052c2b082731d3a285c757821b14861b1c4f387871e1e2ae43af402f960e14b473f8d7515fe3a4c1b28361191638b42b08e371d3a3abc521842f13ce149478789390e761b3c0e588f51e3e00bc2ad427f851e22542d6858e82b71664231829481872c1c061847a81833adc57f8ad1009a2094583852d1d2639fc6d08d131306284c2de84b700f2314c1b58af91112349c1ec8c9f0dfa30ac38d853f0a4e1c9c582862f1aea3c9c0608ef50e16056c18080fb075238b42b08e371d3a3abc52189e7123a3be429289390d9e2cdc6af8c2482b72bfc568804d104a2c1c2968e931cfe36846898983142616f425b807918a60dac57c88891a4e0f6464f86fd18561c6c29f85270e4e3adc0608ef50e162c143dd8aab12a611343f180ad00ba3c9c354821514fe064c782820f08de08f471685611d3a3abc52189e71e1e1cec129814b0d62090c47686c70f0e1dac55c80031e3e11f40e5813714d63d442ac885102b619dc4ad84e304ef19540ac42538d5208544cd893b13b61d6a11ecb0712a609dc38c89690eca1e8c19f861d10da13b20c9c0a1032503065688aff160a1eec026882514262aac5838953089a1f8c056805d15f223bc02588510f6a1aa40c987d9041e11bc6198599122a03cc14a8a8f08c61d6c06086aa841f08543f1805d108602a4567417f960e)) (q (ReplayFast.packedGroup 6 0x3adc004863307e201243d48f0519160074582800d161a00240248c8b07e23c147228d131306327c0d384b700f236846298af911122bfc6018d270dfa30ac38d87fb06f22b1c31987a903263adc06385b90f7601743178d751ea63c9c749802f151a00f457c812906020e2c5a58b850f8a05b43ad8618807b2f8c2be8e9d0e561d3c5218439085e14941d88c1511ea32d46598a3101da19541618c1f1d563a647438e7d002e0ea433b838b004100be58683f115f23adc64f8d130dfa35d44448f5300ea39f41e28b371abe309200ecb091de615b432688f5196a32cc076864f0caa307c5ed872717c61c2c2be8e9d003900860b387bc80133adc57f80c71c8a344c4c18c9f034e12dc03c8da118a62be44448c031a4e1bf4615871b0ff60de45638b050c5e35d40068f531e4e3a4c581803d1606247c0638c03160a017457c8009016a03f4010802f103e2924307816d0a5e085406b402f801a2c345828aff00122be4063883b1806017405a80fd04c2008c7828d131306327c0d38da106f212dc03c8c53158e39144448d270dfa30ac38d87fb1c5a38dc2c48eb70c5e35d47a98f271d263bd46af8c25166e302c2f1864d005e3c5c78c8417011a2bbc20e810705c213d408b403d96123bcc4a0856d151a12ac061864d166e357c612402180ba0a3c429815f01920854373887a80132c0c75b8aff018e16e460187bb1b422c1402e8af9007a25043738021051e2bac42989130bee0a5443d8a0d170a08543ec816d13de1f140ad80e504be242c16680090782047c05840219d6e368457c88891a26327c0d38aff1806349c37e8c2b0e36322c6ba8e451c5a38dc72680c7007a05543a48e93130612dc03c8c530ff6163474e874f14860de456385891606247c0068b0d160a3d4c79382110ad61c9c21c8021003e28c4346886311ea3c1407540219a26260c64f81a71b420de425b807918a62b1c7228af911122bfc6018d270dfa30ac38d87fb1c5a38dc2c48e931606247c0638eb7007a08440aa856b0e4e322c6ba8e4d0e92163474e874f148610e40068b0d186611bc0238a1b128205b4524807b103e196c06e86e7151a2c1402e8f531e4e034c01a821504163c1429b87d1085e180c04e8525196a0ec475588f5179e3a641718a2d039200842c98e870b761d6c2da8e7d02ca00fa01ecc8b1606247c0068b0d1c8a344c4c18c9f034e12dc03c8c5315f2222469386fd18561c6c3fd85b90f760de45638b0515fe35d47a98f271d263bd401e801914621a3447a8f050c9a0a045db82170bee204c1bd403d801a2c346938af9160a00f4782891301820a34011403d9dea344c4c18c9f034e0de425b807918a62b1c7228af911121bf4615871b0ff638b471b8589001a3d4c7938e93007a14b4393870b01e2327c68986fd15fe18bc6ba8af911122cdc6af8c2481e3302c2f1864d1d3a02343a7890d148603ae5e7844e81a7207c06b40c7801a1f2458640c39e0a226c48a8912804711b4266860911c2005402385e7065e008a057c05d016a034c423403d9c5a38dc64f8d7515fe3a4c73e85611d3a00bc39586cf0e1623d465a803d196500d602e8b0d08da097426689df116a0304057828d05a2048405f803481832c3427784af100102be02e846d099a277c0238321065e08540d4887b0002179a03acb09089209ec1b084b310a208fc1cb83f8803b3bcc58488f90039010e04d866c807f0c34361403d81da1954046801c805f3a4c74e872b0e1639f456f8b068047055c41a401d983e1cba006c00d15f21b4a00dc09306560c72006c16d160a0174006801b15a200bc1068b050dbe2a8423e86e902762c2c37385af0f86308c11184bb09b61e3458487991606159426284d7003a17d44a98a7314ee273c12f80230f7600f4358814b035626a446886a90c622d2a01ec46f146a28e42a480c30765007602e806f0556042c379401b960a006c02a8ad1005e083400e896f036a2434001800d0046322c243800b0f7614b44448e451e4e3a4c37386d30dbe1ba44208d130b7a349c09d81ad0de212dc5858f050296050c615871312a6185475b803d007e17d44418075005e2c14006801b0dbe04ec0118ad1041a06d402a81ad028600fc79387bb191600744b788410da6344c6938487001616f425b871311121bc46158615007a000c0a5871708b611c426880af0bea2c2c4a985990b5a0a5432087c70b52144c52f825f00861b72057cb0910a202bc146828709a2217413682bf15d102be268843313ba315408884ef029901d67a888cf1cfe01d42fa83831616254c0a588410dbe1b4c00187bb15a229ec11283e71866166450d88ef154a2a6c2d682950766219c320864508c6144c4c4825f0cf20c6416b81db05ee18ec3a586870f22207203acb091dea013c71685e90e46149c393870b0e6a072c78f8f0f13ce290c7578e9d0df62bd427387d7155607a405780c117261e02027c27b00820b641b0823f15220ad2021c09d063100fe02a81f1055629fc33b804f109a061201eceb71e0a2c2c486801b003214b44448e451d262c0c71783a900820b641b082cf0bd20c046d086f7054e097c39186a918a603ac5848ef315ea0e6c2b687750f522f8c6bb87270afa0b6c3858e9d0439008e0178b05001a0d7436f8ad10f7605b42fa87b1154204ec585895306ca1b9c374804315a2) (ReplayFast.packedGroup 6 0x2c3426884f9041a119404d8af902d60e3c240843d15e22d0c2358b070fea12ec01384f102c5009e2dc8b8506ae1c940938a6c803f2c0c5868af907b21eec14886a90fb2006e10a800502d62c2c27c8b0513021bb4233805d10161e9412f817b00d22c2413584db0d71005e570803301da008c0fe400d843e05c2004c46700ba08340548505055600dc61140058da61b7c5828009002e003458684d115f200145858681001e09741cf80c8800b2c1400b800500922c0a002c01b1612391450d8941103615b477985bd1b4200345868005160e14b473f80091a26260c5828f531e4e3a4c00f85fd0b7e314c56385270e4e3adc38589a1004e1c8474e8eaf1486279c39b81cb1e3e3c3c5728f04804f35dc2de8ae11afe357c6b4401f960a002400b824706b9006e00b8009160a00345868005160e04bc57c401780122c1400b8ae51615005e36f8da11a26260c64584a9003e091c2fe8c530b7e00345868005160e14b473f800909a22be44448b051ea63c9c7498d270de20b5429f85270e4e005c0028b070a5a3a4c73f8da11a26260c64584a9003e091c2fe8c530b7e2be44448d270de20b5429f85270e4e0024582800d1ea63c9c75b802700122c140068b0d000a2c1c268801b007e2be47a9803d02da2c1c428826d1d6e134400d852d1cfe3c9c7498e450ff6165474e8eaf148610e4018838907fe101c09d40319e0a1cd40e58f1f1e1e00c401a8e371c5a0ea4074843280632b74208402796123bcc2b6870b1c8a1fec2ca8e9d1d5e290c4f387370396011478f4017960638bc2b08e9d1d5e3adc1d4871904f60d845218031087215b40288449002e009c3be877f0a1101467798a4313ce1cdc0e58f1f1e1e2b94782404581323c3a01fc5f5034222aa01ec5f505e6220a00fc005160e2be40068b0d00122c143ef877703e20c0445d820d00ba0824440814302ce14bc3ea81ac800b00345868009160a00145858681001e09741cf871d109a04f200cc83b04da00f2002c00500ea091c0068b0d0012006403a85f5160a2c0c13d800d161a002445d86770866192438f401983a61472002cbaf001a2c34582800909a22be40028093187a1ccc00c883b0efe00fc0a1820d03ed00660028b05001a2c3400484d1003e00642c8833b003639f41ee88871b423adc03a8d1313062be44448f531e4e3a4c64582470b721b7c48f84a91aee01ac69382e708ae06640ec86f11dea357c29f8c250a4e2cdc3938e390e1614a4492403f89a2024c399877f0bb21f6a002caf902da01d42fa8005007e2c2440f8a1b151a25042db80750b72247c40d87bb0c4e011425589b510121b7c5828af90ef21ec40698055036a038a01fcaf9160a001441d80d70012003458680c3007e0c042688a9700a100fe01f8af902d900fe002861b15f200345868261001209b4582883b05fe13443dd80b10f62075401f81df0fb5030e136883b09a2093c0638287019102c658680c3050e036a01fcaa1016206aa01ec89310b5001657c816d00ea17d448f87bb0fce16e44108bdb169619245c286df001a2c34582800909a22be401e8941151a286c40f87c7128a26242bf80050eb626541df83ad09421ec455081ab07d60b0c0ef86f7057a0c6201ec009041a3bd403a85f50f7616e45a58649170a1b7c582800915f22a8401e819303f500f66d08d131306035c64584a90bfa314c03a86df05ce2be44448d270de20b5429f85f5123e1eec3f385b9104214ac5828593001a3adc0048f531e4e38b471b85290b1200fc3858e451d6e3a4c7268c47007a3a743a78a4313ce1cdc0e58f1f1e1e026604c8f0481af091c03a40d3801a2c34582800909a22be455085af058616441278121066e0b3422b83f3122902c60da80b0819320ec57440c789a2093c0f6839515d1030e58684d115f2036c12a8395049a08b4250875b077a0f0c172406b812601ac3fc40b1865e164203ac00d161a00242688af9160a07c402e820d11760c0404c820915322124585826d0286097c2978b09032e1dd2004caff048e002201fce930e561c9c74e852d1cfa158201ec4df0b1900d62c98698805f2c2c236886f019500260048bae804732d432a8cb28013008c1f88b0b005e2c242b68ef31e0a344c4c18c9f034e36841bc84b700f2314c56380091cfe149c7498b070a5a1c9c0068e45160a2be44448f531e4e300c69386fd18561c6c3fd85951d3a3abc30b873503963c7c78789e71d6e290a017c00d161a2c140118009160e005c57c87bb18060ea405e838b02ae05fa011ce2d1606344c4c18c9f034e36841bc84b700f2314c56380091cfe149c7498b070a5a1c9c0068b0d1c8a2c1457c88891ea63c9c6018d270dfa30ac38d8e370ac2393474e8eaf0f92008c0048b070a5a3a4c73f8e2d1a26260c64f81a7096e01e46d08c5315f2222457f8c031a4e1bf4615871b0ac23a747578379158e149c393862f1aea3adc5218439005e302c59b8d5f184900be3738c03001a2c345828f531e4e3a4c49c8525085e05b4782868d0069008e5848ef30ada185c75b8a4313ce24cc39b8525039624e478f801d1e1e322c7828aef10761a342778022803b35d457f8c0b188e1d2447a81a111ad00266898983193e069c6d08379096e01e46298ac71c8a2bfc6ba8af911122c140068f531e4e3a4c6018d270dfa30ac38d87fb018e)))) (q (q (ReplayFast.packedGroup 6 0x227a01bc6cb161900c630286030771009e373845d109d007e51880ed0c4900362ac827680130cfc0564005879a0014004801f004e003457c8b0504b6136412e8681073a0322006c3cd001a2b440188b05000a22fc004403180722c1c0028af9001a00dc4a18a7b004e002427c878d132e00f40138037000a003427c878d132e109401c8b0700622be40b5894314f6007c00486bb026a0b940928b04807b2c0c3a68a1f13c900e60068ad115f2001400480370e7e00c4006894314f6009c3a389970d162792018c005001a00245688031007100de369800d15a22c240188005001200e2018c00515f210f401383870062003400284f90f7e1ee4453837a806322445824027804e2c1c002800906ca2152013cb05000a00240068b0b117e1efc48440258cae05141a1401f800a19740048b0b15fe001400680b5105a2094583401b816a18f457f8f171e32023455c841f0842040c3c380ff042a2662006cb050012001445f8b0d09f20012004c0090cba0012004c01f15a200140068283003e1eec0128b0706c2255c14886a9042a00242a6801b004a2c1c3dd8005001a0a0c1b08957052200242a686a9079a001457f82150f822c2c57c803d1609006e1e68b0715fe2c2453d8225000a1f0457c8045160900263dd8005001a0a0c0128b0706c2255c14887c1161627d400488b1000a00341418025160e1bac00f87bb06c2255c35482150f820a4421d801b052608fc5858af900622bfc04d89530856225c23e87b70bf5002658488ef0f1a2bfc26d80091609009600d800d1616007c3dd85b9004e17d43bc86a9004a007c5858a1d15f200dc002880b160900de3dc842d114e0dea012cb090bba29f458489430e8e2a6c3f0800505062be42208b090bea279401283db10ea19d412089190a361a2a013c01f1616009c584803f003e2c2c00680370f7210b4453837a807f250c3dd804b0bf20c4c4674037800a29f42dc82830f76087c3a889f506e60eea013c01f1616009c01b8b04804f007c585882515fd006e0068b0b003e1eec00280270bea153431a8779116e1aa457f821500362c1c01f83cd001a001400f8b0b004e17d43bc87bb0d52153457f801b116e085431a8af9007a2c1201fcb09128629ec112804f07a600fc06f404f95fe001457c8045160900fe43c88da807b2c1c11f880b009e2a8402285fb09b612ec0de401b800a18d42fa87bb0b7229f448f81050d6601445c283af15f210ec4638347160a06c40da82a900361642013c005001a0a0c585801f0f76009c583836113ea123c4ab838b0f820a4401e8b0911de250c53d8aff05521f8c376403d801a00141418027160e123c37587bb07160d844ab87c1052200fa018c005001a0a0c583848f017a02fc33489f5161623bc5828b0b15f2001421d8b07009e1ebc25d8920804f009c57f80050061006e48f85b90f7627245c28bb710fa17b42588af2801b007c568800d0bea2c2c00f803d1612250c00d8b030f761de445b86a90fc2014402a8a2b0d1e143442c8ab480ab2c1c57f8b0914f608942fa87bb0f62001434b8af9008a2c12028c5f5161229ec4a1891f103e11543a386750c461462006c01f15a2006c00f803d161229ec58589431606003423c8b0707a6205457f820d000a1a5c11286d90fc61bb2006c01f15a2006c57c8aff0136001401e8b090d2e007c53d822500a22bfc5848a7b044a026c581831d0019014658387e302361d6c582820d0f7600140f889ad061101164348aa1184500f601e88b0807f2c1402e8b710d4615541a4806e807b00fc01e85f500362be457f8b0b003e1eec0028ad112a61dec36f87b113e61b9c0228ad1000a1f0c4058b04808b2c1c582816b051621a4550858706ae273c611836304be136c4e986910d6100fe00d8af9003e00f400284fd116e2c0c2fa87bb0b9a2c2c27c84f102e62bfc3bd842b0dce1f0c583816b112e18c404d85d5169611f4468831d160a0d6c4e98308807b006c0028aff006100de00287bb041a01740f88a7f017e2abc5d58539051204745834031960a0a6c29c86de8037007c585801b00622c2456888ee806322c4123800515f2009c5838031160a001427b8027160e2be401b80bb06b60d8c1808eb71616006c00f8ad111de3bd42968e931cfe36847168c8b090e002c68984a9096e1c4c27988890dbe349c3788c2b0c2a314c23985270e4e1c2c5818f511e0a07c438d8e370ac23a747578a4313ce3c3c39d81f11a4e327c57c816b1112344c72286a31c9a082c00e853512720712018c031160900de0138b07000a00dc582800516e210ac00f8ad10a5e08545858aab12a6009c583844d0dbe05ac02e85070692114201bcb05006310f446685ab162a224200dcb031616007c025803500622c244a18a7b00360f4c33d8a2b102a1aec286856f052a1b3200dc24715f22c0c00f8b0b009600d456886df003614ba018c8b1006100d6566869a80632be4002880b1609009e00f88251615007e002865d000a280450e8005161a13e457c801f0bd607e405e857b086e24d200fc005161a13e43dd8b03004e0014586801f06021afc582402795fe1e4c04d820d09a2046c01380310bea0c043e5808f05a61fd43a0403196162bfc5848b03161a13e450189fd086227943fa8c55039e0e9440188b90b65009e58684f91686009c3fa87ca804f) (q (ReplayFast.packedGroup 6 0x140018aff0cc639fc6d085cf00322c341e680d1096e01e46298379155a1f5c6af8d690e3614fc2938ad10ace009c5848b0b160a140c78385c10cfe2c1c1b28f511d6e3bd4722872111863a1c6238e4d1c6e2c947164019800a000c5868ad10032254c2c58543115a0dea00cc02716122c2c28180b5193e00140018aff0cc62c1c1b28e7f161a2b447a88eb71dea21547938b05014e38b43698af91a2622246af8aff0c5e35d4194800b0e2a069c25b87ed0bd235a403a84730a4e368401e871b166e38dc2ef4003804e2c240018b050032006c0248025000a171c1d1837a80332c0c00c8af90da500960138b0900060bf45824003816a001400d804900062c142e3885b16060e8c1bd400795960e02001c049000a006c2e38003160a003c3fe83068007012457f800309f60f62001cb0b099a0094581802716120e240278261000a012457f85cb0fae2c14236825d0686096455380cb07de052c25c852311ce168c3c2878b08ee000c01f804710ca29b42018201000d00960138b0916160e2426685a1004a2c12027caf90da501260278b0300922c12028c7031df212d41c28332809f013c1ae8b04809f006c0028aff009e0e8c329837a809f02d40138b091616013c27784f50da62be4582846d0c7a032c202871105c2041a027c02716121b4c57c8261161602d458280ad0c1a0a1c007863d005e1b8201fcb0b08da0f7a01ecc250dfa284c693403995fe2acc0a7401b804e2c145848b070da62be4097803f00360f6457f401b960a2c1c0138b09016a245c00d817915f21b4a00dc02716122c1c5828da1193e0ca400580491c5a0d14793803f096639fc77a8aff1aea18bc38a84f3009e1b4c57c8d1301a2222425b807918a611cc2938a131a4e1bf4615871b0ac2006c5828b07016a0964509804f0da62be40138b0900da13d4055804909660e24236803d15a2254c00280510dbe1dbc57f8005140a2c1c3dd804b07ae0e3410a816d0dce060c01c40518b16150c456837a807b295c01e875b042a03242978a6b02da183c3088977113a090408382e9016500f658480a1161a295c259846d00ba13ac07a80f906fe00e43ad886f027e055c312806502260444260803d0979006e782801b01f614dc10a80ae80372be44448aff0c5e35d400d8b371abe309200dce7f160e3adc6058e870036230a027c02716122c1c582806d009203cc01f84b316160e24236805114ae284c3ad80c914d60bac4bb804f0482183c30880b30d12112c1e8855f0ce2041a036c0b5160e040404387e500da24f2028caf90da500fe4818b07016a0962013c027160601245824027800a02240638051004e174401f8b0480a30144013800515fe1b9c329807f016a216c582407f9606286c575874315090146028828f122e2c1a028c0b5000a009c0638b0501122c1c12c803f000a020c04484f500fe009c0288b030dce022c063816d186611bc36f8b05160e0d9457f8ab300ba2bfc1ec85370ea6085404c80f902d206cc0db80cf0255022e3078611077225e203fc0b5160a2c1c1b28a4c80a32c1c4818365016a0d4a01fc20d00fe245c0b3814300c62452013c051007e2c1405c808b018e2c1441d80050106022402880df0efe00fc05c8b0b08da024c2e38149151a1664013408b96060da413d8354807f00140448051018e00fc582405181262c2c063800501122bfc04584fb07b22c140288b03103e17441a880f30dce2c0c48f8a8d0422055422e84750f2d022e0458b0306d22bb2045c0b5000a09642e840278dce1ba422e8b0b099e1ba41bd884113d2009c07187ab01161d7201fc0df10762c2c01f882a81d722d41648b6b0ce102e600280930b8e031c04480df16162a3405c87f70ffa055c23f82ed04da051c12f81350dd20dec2c2845d102e106c4f1857281c70dec40b86e90b0a2c2c427841307e900fe05a803e81bb149c394403f874200fa049cb07160a2c2c23680dd012625344a587bb12f2160c1bd814505d629aa06ec0dd1609037e585839f04ad02c6224870c81272c1406e8b0b08da031c41d8eb7000a020c0448b0706ca39fc4448f27016a245c0ba80930da6110c716862f1a26034469382e70ede36842e784b701b635d4373807918561ba4629871b0fba11cc2b08e371ea6149c28080b1166e357c61240dd800a0224583836512060d4c05c81c081a3344c2de81a70faa034464f40db8b861bf206bc1e70dce034e37484e88193059c0a28834818f2be436940c38e8a0bd2041c005160a020c04440bb959a1f8435440b19cfe39146058e871d3e22f439686510b922f3c486819d11f2153c1af8ef2815b131c1098218813306a423d814b042a184a049c05d15fe0834585809315fe05242344093920a2bfc585805b0292133c236816703a615c202dcb0b0eba095c15d402d95fe2a1c016805b0efd023e1cb8b0880eb2bfc6ba862f0ba501be2fb841880d70a1c146882a80d3349c25182db1b1636341148bcf0f1e19fa02ac05b10d50146002805104f62c1c31c85b9151a194c02783010bf21f4c373897908ba2e9a028c3610f7609ec4ac846d12ae01442c1814507f101460b78718809f284c236805d0f7614bc2c1821502da0dec0a2853300020c0a022c4cb02a100fe585846d11fe095c0a4812d0ede06440ab81ae807b11140e3403980ba2c242368a570616) (ReplayFast.packedGroup 6 0x8bc1bd85ad104608845a540258da62be437286e90dce13a436f87bb0bea142c1fd837b15d600042858347161212cc1c18269004a010c0158a57005900ae58583c70cfa1fc41208a730d4a2c6446c83b30daa24bc08988730185003602e8aff09d20e3429780350f6a285c5758347042a1a8427580f914e600ac58588e50fe21a94006402b88da295c015811e80630f6457f40118da62be437486e709d21b7c4a48a7b13a2263c57f876f1615002602f806115fa00240238b03160e00c400886df00ba0834372866f0dce2c241a8826d0f76018c18081f080c72c240f8820d00ba01ac25980bd017e19dc0a38a37045e035425081eb01ed00460f88b09160e02f4008406195f21b4a02fcafb0dbd002657e80311612011c13685f516061eec02e820d029202f404a80090db5011e02380311112357c73f8e2d1916121c08b8afd016e01e42f486df0da616f46b4807508e6149c57f862f1a4e344c378853d1aea30943ce85611c6e327c5838b0909663c9c6d08b370d9e3a1c75b8b07025a3bd40978617161239fc6458a4301323be409d8435146203b404680a701120f9447b80b8808f2bf41ec8afe806300c4031804715fa2c1c73f8e2d1916121c6af8117016e2c0c50d86df1a4e02ec3f685e90da6344c37888891ad214f402f84730a4e391457a820d0dca2a8402e89410dd21b9c0a080610bae19ac37d812d193e368437a80731d0e04bc581820d1436250437381410dbe1b943b78f0500ba1ba42b687bb1e4e3adc0308a430bae10e409e873510a60dec17585ad0d520c943b6813e80c72c0c023803115fa1b942fa86e90f76018431886a880c3083437387bb16960cfc2d6837b0b32000403181430cee1b6c0a3404780622c2c37286df030100c636f8d270da616f468988891abe2bf475b80eb00621b9c57e8aff1606286c02385f70f3e25e42cc8aeb102a28d403040eb9e0a03ac1ec8afe81d7327c00ece2d1ad2322c378853d15fe18bc6ba8c250f3a38dc7228e4d160e39fc2438117016e01e42f4807508e6149c2b0812d1e4e2c0c6d08b37003a3a1c0978a43087214b4075873d086a040c5e740619472268c06285230f121e0c1f0838080632c1c73f8e2d1916121c6af811715fa02dc03c85e90dbe1b4c2de8d6900ea11cc29388891a4e344c378853d15fe18bc6ba8c250f3a15840968e370dce3c9c5858f0707b2327c02389791d6e36840188b37196a1b3c2518e870e7a04bc52184390a5a03aa023cafd07b21eec236804700ba1b7c3728b070b061aa40a282150a66210c00a867709d603e407a889d04a2199408482c9109a04e40908061095a0c120a4cb030bea0d443dd86e50dce051c31883d6828f21345a585ad0582000415d83f900ae0dcc03d815882830c042fb84eb15d604f2006c0f90072036400682d681d725fc0f7873901120f9404187031e3e03ac0808ef2827f02241f280830e063c7c59e80111de504f636f8afb041a30d40cb86e5028601ac086413b8e7a1eb209ac579137217fa097c52d0d4d04b62968728815f1ca44bf870b015d04ae18b830d04161792094cb09047604a2008caff161a2cec3c980108253107c0a04127915a158a067cef5160e39fc2968e87019d00460088a36824b08c4161411f913a1b92049cb05002a0a2c133408b9dea022c3858f0501250476374806c81273a1c04941119606214c20741079e2e3c6420b808d083a044408340739c8a38b471b8e4d1a4e2c0c5828c8b003a19bc039411b919205f45618a0e822f02dc00540b185b202c2064ce2d1c6e393403940939d32024c35380c88227090419f88c50609042e33b834c80e71b3c623885f00e5024e7828b0b1d4a221c314884b0125041e0898b16816301040584103996a32cc518864f0b2503465858f0501a103ae78f856d01d504062818a328197121c31640c994862cf4394897f0e163be439c8f0b1e420322057c0a71df2022405780ca81b72c2c58485031dea3c1c06d8e930c52033e39486a7019d03fe0dd898708f902ee05d84a881fb3c9c38140fb984a06fc16e40f39de621fa06fc08701bd034659e856d01a103c64fe89f30d61034639a80d081d73c1c5858f1f1e423c5c78c888d1e1610541a040999dea026458440cf8e16290c77a8b0916163c1c28180ce818f11b445a40b99e0a031a04cc09911661c0c04180b907c902ee41e8a7481273bd45848e990126290c05d8b3d1df21ce44bf80891d4e102c4838083157227da071c08307c9032604480c881bf020c20540db81163a6438580930e6a290c5f840d181123c7c064c0c90815033e0538bf081973c7c1f280c98e06020a063c837010502ee77a8b09013222cc3818083081602e625a80b58e72029c2818f0481673be404c40af88223c42053c9e70e6d02664f38f1081273a7c758408b9d3a1caa005c00b0e2502267a98704810f3d4c38440839ea62c3a03fc94b0d6d01c60758b04805b11b4016406d975e1182032c6e71601013e06d8b00808702ec5804035806a2c02008c011008501260388b06808f13d431f403d90022c32013c0d1160100961a58b0080371b7c580401984f2169a001c003161a00640028ad10b1622b44a9854306f5006600c802716120bf4582401980062c3456880050032254c2c58543115a0dea00cc00500062bfc00c8b0d155a3c9c4be88ca8033))) (q (q (ReplayFast.packedGroup 6 0x1b3c743812f1486029c259805d11123c9c270816d0096344c0638f07003e2cf421a8f1f02760142046cb0901422bec02e8215011a028c43b401595f611b457e8aff04d22c0c580800500ba2c1c0048a1b00ae005410a852f0bee17e45a485850d92025c180803b044e0a3c48a87ff102a264c061868b05920fb428a409796023c1c5d78afd00362c0457d800515fe015c1348c9f11123adc64584871a4e02ec3698d131abe0072019cafd04d2327c645804f006600b46898cb50c0217c200acafb08da01741bf809f0c3e0054085402595fa006c0028b0716062b44012409395a229ec373898e80eb2c040498afd16022bec0028097000a2c2c03a409395f21b4a03ec067017e19dc51b807d013e065c387408d95f6017410a85ef14ae122203cc8c909c900b664586f1006600b4689407395f6362c0fe81d7036a06aa018c2550e01006e00d8b010a21006e57e8b010f76006c583800909f20a2c37c83d7042a2c4c1a68067017e15ec06b8afb0062017404f842880632c040048afd051613e41a68067017e15ec33b822f0f761be41eb821515f6119c0b5880b00ba0fdc2ea8309085202a422582c305de00c457d846715fa2c043dd8009160601e427c86f907ae01741b38b0905162c4c4fe81e100e613e4049407396162acc25280731036147c55d89f10bfd00c657f808d0061035e57e8b010f760f5c4fe84f9160624c414887d513fe278457f880315e20dbc25d859f00de0a8a03ccb01000a2bec36f401b80362c0436f401b80362c045868afd0119006e5808aff00f22bf4580800515f6006a068c1ef0e720344069c0890e06037c0b780e281a33c7c790810101e500465838e7f0021030e09a8b0281732c2c41c80e480132bf45808009000a2bec00d4097816e1dbc57f4009960a002400d405980b20e4a004c00916022bf405b800916022bfc04b876f161601d205bcb0d016e2c345568ad1024e192c1bd40b792e6257c1c6837a812f2be43694079961a2ab44fe8078811b2bec02e820d08ce00141458a1d15f21dbc0b5837f0812052c25280f080f32c3452886e701a501d61a8806c802f322c00b84dc80e72bec57f8ab30d2a1fcc0dc8215061101be0cd81c316a900265808009175d01ae5818af90aba1eec48f81050aae01ca02fc4cd012e166a008c12d0021015e53d80d6808704143298974801300245824029960e11d416b882f1031004e3738a8480132bf45818009123e2c043dd810500ae2c0457e80130012010c01486df140a1dbc585405795f215742ab80728053001457d87bb15ca169458540139606002457e8b01020a1eec48f807516062bf40218b01001200a402f87bb123e16e400983a300c2018c0c682eb0bee01bc4188675170a1aa404e86e515f608541368a2f00d6017402b8aa10bae28dc092882a80272bf4581800900862c04014805f0f76247c2dc8b0b099e0e2425084bb0966004c0048b01114a22841bd40138aea204c3628517002617dc1bd407595f215742ab807396062be42ae82a114460444160406387460dea030c5c706f5017e0028afb0dbd00a60308b0b1606002457e8b01020a1eec02f802880c3010c58086df0edd017e5818b09103e2a3448f85b914360e8c10b89410d160ab44528826808b2c2440f8a8d123e16e450d89410746206c24f88450ce60db42ac855309362032021cb0300122bf40218b01020a2bfc022865312e90116002801b15f5010e57f8009008a2c043298b0300be2bf457f8009008a2c043298b03020a010c48f85b916122c0c373837b08ba204c15b88f680bf2c2c1d1837a808f2c04369404594262bf457d80051601010e57f8afd006a002201dc6e712f100d6581881f151a247c2dc8b010f7600a40828155042e11d446986e708b900463858e8701a204bc521400995fa0044004828b09f200d2008c01100120a2c27c8afd15f6119c01d8b0100ba1eec37c800502ee1aa40c0840906ce1294078403b801200445838b0115f6083434b830909f20a2c29c84d5006301142c38267095a0e941b7401180122bf40188a13002100d63e58ae280232bec58080051162004457c880b161100c65098aff006a2bf457d8031000a2c0201ac4d5160100c6004828b160e13e45818b1315fa2bec58086f90f760174233816b0a422c2450d834d0d5227f4364838b017e02f450189f302f60c241378803061e12742d4400980122c02016c29d0345002657e802d00122bec36f402d800a2bec36f4029800a2bec36f400995fa00245838b030da61b7c37386e915f213a40088b09005209b4012806b00ba08343b78b0b009600ac0f8402996062bf458380090062017464f8e7f1c5a322c24386df0da616f425b800b15f222246938d130de230ac30a85e900ea11cc2938aff0c5e35d40088b0909663bd437286e90dce3c9c6d0871b1c6e1584096802d155a2c2425986d315f21b9437486e709d21b7c57e8b030f760c0405e80bf07160e3401a87b5142e28dc575834700021a8433b8a7303ca04c401d81371616052c1e3883311ca1fc42988241048a1ac435289c70796107c23789d91006046c16b82ef005100b6006804b1d6e2c2c783870b08da140c45a8735003e23d43678e87025e290c59e8f1f0e0612d41f28c19070a3be409d8d5f086900ae3698af90dbe1b9433787bb017a02fc33b8a370002) (ReplayFast.packedGroup 6 0x8657c86d2803708dc44040179cfe322c2438afb1a4e02ec25b800b1c5a001c0048b011b4213cc0068b0315fa006c02e876f161600446af87ed18a611cc2938b071ad21ba40ea81d3002a327c444801d1aee35fc00b8561025a126478287bb041a3c9c50d89410dca1b4c3738e451542344c0a080c90de23a1c6128eb7028e04bc2eb8a430cd610e4068813b00d22f3c0118073166d007657d8b01000e00245818afd0dd22c1c006805d0ede2c2c00881d503a6005442684950f7608340f181dd01ee0c0433b86e50dce08bc55080d5028d00565818afd0f7617d40b683d70dce18c40a34011800a1ba4036400d9602008457d816d00122c1c00d8b0115fa2bec002800715fe09a405b800d0022005478288891cfe322c2438d27017612dc0058e2d1b4213cc3778c5308e6149c02e84ef09ea126475b862f1aea3c9c0128b0100362bf457d8005000e002457f82691e0a322c2438d27017602dc24c8c9f1d6e05bc3698d131abe0072012cb091dea1b4c68981990de238dc2b0812d0e1600945838009000e2c0c5808afd15f6001405b8495046e09a402e848502de1eec18083490cee1fac04f899b12761d6c46887c51695009627580f9020e1cd40698f1f167a290c0978e870cce2cdc6af8c2480432be4369401595f6017451083e90c3e2a72008c00d15f6001c0048b0115fa001457f826900ba02dc27784f5091612545838b0b08da176c510861f15f601745858533049211b430580ff04ba166c16880910246014a006cafd042a002457d8b01000a2bfc008800700362c0c05b87bb00ca21ec419826902de0e2c02e80390dd226dc2fb85411cfe322c2438d27017612dc0058e2d1b4213cc3778c5308e6149c58386d3033215840968e371a26214c444849509323adc3178d751e4e0054583852d15fa001c0048b0100362bfc13487bb02de0e2c57d800500ba004401c8215016e368464584871a4e02ec25b86ef18a638b473f86d30332158471b8d1300ca21ec444800b09e611cc2938499193e3adc3178d751e4e11b4063825d04ea23d43678e87025e290c0108b0310a6286c40a800c80432c2477a8503015e1cf46af84a2802b3c1401080151dea1c2c0128cb504ea068c30286030266269440780790d11009677a8afb1112327c6938e7f160e38b447a86cf1d0e04bc52180991df204ec6af84a280432bfc5598b091436166440a83fd0d1623a44c88612802b006c5808afd15f60014003800915fe09a405b8499193e3adc0b78c8b090e349c05d8d5f0039004657d8afd000e0024580801b15fe09a402e8b0b018e11b46d08c8b090e349c05d84b70dde314c7168e7f1606001405b816f0da606642b08e371a260854032887b10a6222400584f308e6149c24584950932327c75b8d751e4e0d0c12e814b0a461e1413a88f50d9e033c50d8815001b01c4062400796021b7c58084d500ea2c0c5808afd15f60014583800900ba001c0ea81d3041a213452a8b49017e0d4400a8e7f1916121c57d8d27017612dc0058e2d1b4213cc0048075000e357c3f689fb08e6149c00d8afd16021eec58381d5160600140e9884d16920f5c3b7835116ba2c2c085800114aa02fc5898d6900ba222475b8f27012639143568ef3001a35dc6bf801115fa1eec31886210dce0622008cc9f002e38dc2b08e4d0022311c04d82ab04aa0c8c06c832b0b250056584815d0dce0094274802a801b1eec3b686e703120c92003cb031602006c57e8afb000a017464584871a4e02ec25b800b1c5a36842798889160e01d475b8f271cfe002457f8d750dde18bc13489fb193e11cc293801516163c140038b091dea12cc00683011692089c02583530a8e02ac01c828d050e0d6c016854b1abe38dc2b08c25025a2cdc38586cf1d0e04bc5218b3d0e72034c78f8417025605442538535014a0a7a006c075160e001c58484b31602006c57e8afb002a0d445858e7f1916121c69380bb096e002c7168da109e6002437789fb08e6149c57f8269000a017475b87bb1e4e0f5c10a800d00760a34143861f0a96029404f80a3004238dc2b084a706fe06b423882b9036a391472c8e4d188e022c19884810bc203da01dcb0100ea00545858afd06a2001c00687bb00120f5c10a8b09160e0d5c1a6836300ce02fc51b8237096628dc253858715f601741338157013e0dfc0d6845b03660c32006c01b15fa1eec00483d7042a2c1c58484b315fe09a45818afb000a045456886e712a60e3437284e9001a0b0400089a7048201f2003c0151e0a2c2c57e801b15fe09a464f8b0316022bec00288891d6e322c2438d2701761eec50d805700a20c045a482270076151c48a8453102a0ee451c8d13018a181c6af8325000e0072028c01516162bf457f826916022bec02e87bb00120f5c10a80511596023448a861f013e065a046c7d9042a2bf458586e712822c0c1a8800515661eec5898811017220cc25282c108de16b40a986aa80a32c0400a801b15fa2bec0028aff00ae3c141348c9f11123adc64584871a4e02ec3698d131abe007200acb07002a2c2447e80151612140c77a8eb71cfe322c2438afb1a4e02ec25b800b1c5a3684279800900ea1bbc4fd84730a4e2c1c5818b0100362bf40508aff04d202342978b49051a152c2b0812d0e1638dc3178c9f1aea295c1808547044e00cc6af80fb166e)) (q (ReplayFast.packedGroup 6 0x1c38c8b0480232c0400886e88027003c2b7850f0a350046580801115f21b4a008cb0100260c04017801f006a004477a8b09160e194c0078269193e18bc50286290b7239f46d08eb71916121c00381f911122c1413d805d0fa61b7c37386d3175e0dec69382e7150a11746898027000200dc0278e2f096e065400d8d750072314c5fe81a308e62b8447a85610d6a092c06e86a70e16290c012897f0e7a357c21a4013807a007c1348b05000e09ec3198c8b090e2c0429787d51a4e00a425b87d90f9e0854017803500223bd45848b070ca6003c2a08c9f156618bc50286291cfa368475b844911121b9c3d086d306f61b94542845d1a260b9c00088331c5e013c016801b1aea314c5fe847315c2158406e870b0026246449187d3023219dc09885ef1e0a02e439a81290a8a007454083e511ea020c35a802a807b2be400a4013800e11240078ab3160e16e43dd867513922edc01b807b10520abc360875b05de043c16b86851421004658386530b72003c00386e70066004c22e82c1051e00440008b051232248c02e87d3060202f433b852f02ae08543ea87cf0fb21d5c03f403595f61b7a00fcb010dd201945828aff1602007c2fa8301006a0174438403596022bec36f401f805e2c1c5808aff160a007c01a8009000200ec5808afb0dbd00ee02e800704f62bfc3c98433110219dc32487d30ce900b602e820d000e09ec13681f90cee0aec41587d3012a013433a400982de1174003827b0b721eec4bc83770582002457189af07ae0bac04e802d15f62be454886e5042a28dc02e826d0ec62a8407b882b010a08c406a4035805e2c1c00f8b05000e09ec57f8b01001e281401a800116e900de58388f30ec100d65808979160200bc583845d003e2c143dd82c100120f5c175802d146e2c1c57f882f160e16e45828007006a00ba016c0bf00b1007e0168b0102de2c1475b8037005e2c242e88e2f1b42322c2438d27005216fc2fe8c5308e62bec583800f0ada3bcc003863315fe2c0450286291cfa26bc1528d130ede22243788f0505aa158406e870b0e6a00741f28083003e2cf452186a7181e3914447403796021b7a016cb09160e2c043838b07005e2c0422e803716122c1c5468007160a16e440b86bd005900de4bc82c1005e2c24583845d151a001c58285b9083200d601688dd0d3d00463738011058100ce3738285058100be580800515f61b7a012c0b3016a00741f28083003e00942818f0510fd00b613d835680432214607802d025e0082016c52d01b900ae00f8c0f0cbd00863858a43167a029c010801f01c500a624380bb0195009679080fc80433c7c043401f9e3e03f200ecf270111006e6158614802f1ba458040158da62c02009caf90da500465838a8d174d003e585800707e22bec509400d88ba00264bc8abc800f2c14004800715fa01ac580400996021b7c0038b01001a00240088013002a2c240ea81d316062134007849515fa1eec2dc891f15f6083400b83a300c2018c02e85f7114a074433a89b7013a0e4c37285d7145e1e6a00bcafb1616015402d401395fe2c0400680070ca62c0c00983a306f5004e71680110012003c5808afd15fe300c57d8c8b090e349c05d8b03001a005c14682870a9638dc31781d90a52368414780070f76041432984fb07b213e401a8b090026247c0198d751112357c6128b370bc61b3c0c784730b123adc7938c9f0916121424a84991616099406d80471d0e3a246898e7d003e128a00bcb030012001c5808afd0f7604140068011001e2bfc601865309f60f6401a8b090026255c00b83a306f5005e5808b030012001c57e87bb020a0034008800f15fe300c32984fb07b213e401a8b0900263adc1808f2709de13d40c78e2d1916121c57d8d27017607642398889193e35d46d08485092a126458580471a26066471b85290b12005c584835b05f2020420082c50e22082c27540179cfa158406d8e870cce23d46598a31005d004e57d848b092a26dc10a86e50dce0dec1388001161611b42f788430cee13ac01f400f8022002400781d503a6213400983010699004e008801716020034007800903a60754426800715fa004c5858a05003a006c133401d806e0e54085401b95fa16e4581891f0f762edc1ca882f04c601bc01440138022002400781d5160600340e9884d002e001c57e83890036315442b882f0731003e58086df16062c040068aff000e194c0128b01003a001c00680111606008457e8aff15f60c0400b8269008604140078012804b2c2c1d1837a801f02b414380c1001e2134370805f00ee00ba010c01d06020d3200ecafd15fe09a457d805d001a2c040038653160604143dd800907ae085400e861f05da028c13885ef16150076581800915fa001c5808105001a004400b8aff0f760f5c10a804300422bec02e846d06fe027c00e83e9153900865858012803b0e242668c55076a00f200dca4b021500565818afd020a1eec2dc891f103e085c00a40179606001c584881f15fa2a340068b01020a1eec2dc891f042e098c0e68568802b2a3421f4011800e003458688a315fa2c0c58087bb008628145348aff161625cc5e1876e801b2bf4580800515f61b7a003c00716021b7a003cb010042002457d8b0115fa001c00686e9160e01743b78b0b002212540ea81d3002a007400b801b1611) (ReplayFast.packedGroup 5 0x15fa00045808afb0dbd00060008003160100065828b01001600140048001000a13e40038afb052e0e941d38007000209f4133400b80022802002c005001e2c0408e400580162c040028afc80172c0457d86de8013001c00084f9081a2b8a000cafd16020004007802f02390006003801100020c040ba8b04800300340048b010022001c1b0802f001e002c00086e70dd22a140098b01005e003c004852f00161ba400086e7150a1b943ea8afb042a00440038361003e2c14237837504f61c64054847b059613d40c54013961208fc2598449011e2c1413d80cd072a0fe2006caf90029002e5808011000e05bc38c8b04800338bc0038009160214bc3ea8afb03f21f643e7821500220d8401786e5001608fc2598449160a09ec0ba805d017a28dc00680e70ca6004c1bd808f00020fe2006c13301c20f52005cc8b090e0024580852f0faa349c01484b7001636842798afb11120054689804f0036314c23986e50fb21f3c10a802f001e18bc0088eb7000e2c24779856d004e005c0078b01005e2c2401389410ada3bcc645848700121f546938029096e002c6d084f315f62224027801b18a611cc372800704d2327c55980111d6e1dc4582863304f61dbc7828e4515ea00643b986e90dce003c0068833050a27bc3ba40199cfe0084447839b196a32cc51880230c9e04342d440179aea2ff457086d1160a18cc13d805d002639fc00b827b06c2256451083f8802f3c140108e45111d004e00789410dd22bec329876700660dec4f189ef10660f6c00980e4801300440038009060205d458240099602002457c86d280130064580802502de007457f8011000e0d84017826d160a09ec058820d07f200041ca8231002e2b8c37386e500122a8402482c2803300440038019060205d45824019960200c40078b010f7600940b78b09003a2bfc0088007160a09ec106805d02ea02f437386e90dca00646d08c8b090e2c0436f86d30b7a17f4629802502de0b9c00e88891a4e344c37882d50a7e2bfc582876f1e0a08343728aa10022001c0ba805d04f618cc007802f1612009c2b68ef309ea0d8475b80ef01d200b472287fb00562c24017800f000e011400f846f05320b2a015ce2f111e008473f84d1100a095401d40198032007c0cb810d0286175c0a34019800e0174440802b092a0062018caf90da500b616c804109fd00ae02e827b15fe0d8404d84d10722220401882330561009e04986e8804b2c140088719000d007e007894116021eec0038be510da1d945148598803b0044580800715f600740b78b0502ea0c04315401d8022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004004000000408002000000000000000488400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004004000000408002000000000000000488400000410000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004004000000408002000000000000000488400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 91, 94, 157, 171, 178, 206, 218, 235] 0x80004004000000408002000000000000000488400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
