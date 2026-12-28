import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1528f4)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xd219422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15226444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5602c)) (.fork (leaf 0x10d1a7) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1111b3)) (.fork (leaf 0xc21642b819) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1a232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1161ed)) (.fork (leaf 0x1a22c448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c437869) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe15c0f817)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15687c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xee15c23817) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f62f45d89b)) (.fork (leaf 0xbe15c2781f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11620c05803)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc59837)) (.fork (leaf 0xf616c2984b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10a163) (leaf 0xcf597242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1548f8)) (leaf 0x1822c457891)) (.fork (leaf 0xee15c29817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e634c59873)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822e45a839)) (.fork (leaf 0xc217c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1962ac45883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10d1d3)) (.fork (leaf 0xe21b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x73066)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642a849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61cc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a25449815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18ff1862e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43a839) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce33c63847)) (.fork (leaf 0xee19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f62ec5989b)) (.fork (leaf 0x10218428821) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x15e29c4782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1538f6)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742681d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13623445883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x6604c)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xf21642b819) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x10b133) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc2d83b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619c31843) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a626c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c434851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15787e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462895)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12222408809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc5382f) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1558fa)) (leaf 0x1822c456831)) (.fork (leaf 0x1ae17c2b847) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10e1c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d638c6586b)) (.fork (leaf 0x10e18d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235469855)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf61742d853) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021f43d86d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d452825) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2f45682d) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642b855) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23a472869)) (.fork (leaf 0x18628c41803) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xbe15c27847)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17aeee2a4)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae1642b847) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d432855) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432825) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4d88f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba1542681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1922a444809) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5a034)) (.fork (leaf 0x1161a7) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642b849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a625449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1887092ac)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1a432863) (leaf 0x122894))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x181efc2a8)) (leaf 0x1622bc48831)) (.fork (leaf 0xee17c2b847) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x102159) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce38c63867)) (.fork (leaf 0x104a07) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31843) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda19416825)) (.fork (leaf 0x1da2b45282d) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3a472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10616f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0x123896))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e6f52a6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xae14c23817) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c728e3)) (.fork (leaf 0x102175) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d897) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10215d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15626c45883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xe21b43284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6d05a)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32849) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1121bd)) (.fork (leaf 0xe619c31843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c428831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 29 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c31827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1021842c851) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4780f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x118a2f)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422644b889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x10e1dd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2bc5582f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1857032aa)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11718d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee2e45b897)) (.fork (leaf 0xf617c2d84b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021f42e83d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21e434867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1111a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16228448889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4e01c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19631461883)) (.fork (leaf 0xea1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a6ed2a4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ea1d439855) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19226444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5702e)) (.fork (leaf 0x1101a7) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b21842c857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1181ed)) (.fork (leaf 0x13625449883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1171ab) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 20 1 5 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1568fc)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d639c718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10c163) (leaf 0x122814))) (.fork (.fork (leaf 0x10813f) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1816fb2a8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2b81f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1141d3)) (.fork (leaf 0x1da1c43684d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x79072)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c638a7)) (.fork (leaf 0x102a03) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1e62d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xce18c23827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x109147) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f891) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x109151) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742d84d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c234467891)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0x123816))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1422644a889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba15426845)) (.fork (leaf 0x1de2bc4782f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17def42a6)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1642b817) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63b47586b)) (.fork (leaf 0x19623445883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c434831) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b45282d) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1578fe)) (leaf 0x1762d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c31847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842e851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023c4748d1)) (.fork (leaf 0x13225c4a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x184f022aa)) (leaf 0x1622b448831)) (.fork (leaf 0xee17c2b817) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10f1c5)) (.fork (leaf 0xde1a433863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xbe16c2781f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d638c5586b)) (.fork (leaf 0x11518d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35469895)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc53837)) (.fork (leaf 0xf61742d84b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021f43683d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x16e27c4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c2a819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3646b897)) (.fork (leaf 0x10a16f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x420740c815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a472869)) (.fork (leaf 0x13224444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x87)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0xea1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde19c27847)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153876)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xee1642b817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c634c61883)) (.fork (leaf 0xda19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742a81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x11e23445883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1b21642b849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x101133) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3583b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a625c49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c436831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x188f0a2ac)) (leaf 0x16e2d459833)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1a433847) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10aa13) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3785f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1a432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15587a)) (leaf 0x1622b454831)) (.fork (leaf 0xbe15c23817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33837) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2d857) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235469895)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2e45b837)) (.fork (leaf 0xf617c2e85b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021f43d875) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21c434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2b452825) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31823) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c2a849) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1151c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10716f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x104139) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18624c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x85)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x202304588a1)) (.fork (leaf 0xea1b434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1722844c889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x154878)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae15c29847) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e638c59873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19626c45883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xe21b43282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21642a849) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x1762d459833)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43a859) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842c821) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x19222424809)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1d432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1151dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x185703604)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1181c5)) (.fork (leaf 0xd219c31847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf617c2d81b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1171a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x105163) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xc21642b849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15629451883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431843) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1121ed)) (.fork (leaf 0x1a228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be35c69857)) (.fork (leaf 0x1021c43786d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xa213c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c3a142fd90622cac58a42fb83a61d2c3d4874285f310ec21b81ca8407080c5c142f7918a231c5cf42f592ca314c4b442f196562cbc1f542ef92a62b344b042ed896e17d2172c9d105c90bae5c6847b08ce0ba61eb83d9038d0b964e981cc85c7021442442c78da60b1c5c542e18242048c0e5425984b20b7623d8b7c83472e2c4d681a313610b5e1e183bf038d0b465be84850597020c07942c9971a0d5412842c796fa121404480f2858b0e5c1ce81ca857f40c4820421384263a2a15ec2131d110aee1098e86856b084c74242b184263a0a085c10b1b350a6e0858d988527042c6cb429182163652147c10b1b2507be0f78d8c851b07bc6c5428b83de3622140c1ef1b0d09fe0f78d8483ef07dc6b7427b83ee35b213cc1f71ad509de0fb8d6884eb07dc6b3427384563432138c22b1a1509ae1158d0884d308ac6834267821233aa10ac21519b5098e10a8cd8844f089c666422f844e332a100ccbd045e08046574261845e32aa12fcb7b126509765bb891484b72dec3bf405796f2015a12cc6d50499095e23e8b8c84ab0c644898b8e84a724bc52f425188ee119a127cb830ffe30a43fe424d96fa0104079423b879e071a119c8010e9e1f92118c7330e6a2e7a036c06d038d08b608b8b7e84533a844988ea2842739fc0008e80842335c43ab8d7283ff07fc5c1420d96fe044c014811883f328ac51681c8806f2e241ba803706f907de6b181d31ac907be6c08d8303031dd45c181810ef22e420f5cd9d1b3e04360db8b810f4a2e0a085cd8f03ae3642080cd37020234e2005c00b1a9234dc69c810d0016083c1158d49021633f46868d1f0016352c6938d30821b34445e78d12821734e469b8cf3178633d2005c231021608ac687820f1a0208a4678821519c204340f781f703f208340f5800b207e40f4638400b801631fa0f5c1eb191908361088c9683f3083465241f783f232d20f7c1ef198904361098cd2821708ac1078109042a089c6918d251a22344c6868cfd19fe33cc67a8ced19b63334086820103ee32b46578ca9193a042c64d410d997a32dc65c810d045908c66938d34845f08bc64c81cf193508be0fb8c9c845b1c2c5bf422b9a060754682420f821208a46774109845608b4107820103ee32fc6608cb9195a32bc6548c9d0212326a116c227199d08ae10a8cdc845308a4113821319a108a610a8cde844f331c0018cc8842b33540e88cd6842707bc1078cc283df07e40f78cb283f308340fc8ca2841b08441068c9484230844109903d207631ba109c00b18f908460f58c8a841f07bc1008cb083df07e40f78ca083f308340fc8c92841b0834107903b207231b2107c00b18f508360f58c88840307bc0fb8c9e83df07e40f78c9083f307e41009039206e31aa100c00b18f107e60f58c8683ef07bc64781f703f240d48198c6683f3002c63a41f783d6320a0f7c1ef03ee40dc81a8c6883ef002c63b41ef990a07ae5bc8c8080172dd463940098012308c00541e98012308400541e58012307c00541db8012307400541d980123054005400780122fc40054005800a2ebc00341d7800a2eb400341d5800a2eac0034003800a2ea4003400180022e9c00141d380022e9400141d180022e8c00141cf80022e8400141cd96f62ddc5cd41cb96f22dd45cc41c996ee2dec5cb41c796ea2de45ca41c596de002a0e1cb59001507065ab800a837f2bac00541b99412002a0d8ca07001506b6500800a8357252c00341a99292001a0d3c947000d06964a280068347250c00341a19282001a0cfc93f000d067649e8006833324ec00341979272001a0cac9050005064e4818002832323fc001418f91f6000a0c6c8f70015062e479800a83131e6400341878f2e001a0c2c795000d060e3c9800682ff1e44003417b8f1e001a0b8c78d000d05a63c5800682cf1e2400341658dee001a0b1c6f5000d0586379800682bb1bbc003415b8dd6001a0abc6c90005054e363800282a31b14001414f8d82001a0a6c6bf000d052e35e800682931aec00341478d72001a0a2c6b7000d050e35a8006827b1acc00341118d62001a087c68f0005042e344800282131a1c0014107800e1a140024105800e1a0c0024103800e1a0400240f1800e19f400240eb800e19ec00240e9800619e400040e7800619dc00040e3800619d400040e1800619cc00040dd800619c400040db8cc6002206bc65d0011034632d80088173195c00440b38c620022058c62f001102be2e68008815b172c00440ab8b920022054c4ab0011029e1a38004814b0d1400240a386860012050c3390009027e19b800480fb0c04000407b85fe000203cc2f1001101de176800880eb065c002407383260012038c191000901be0a9800080db0544000406b829e0002034c14b0001019e0a2800080cb050c000406381620012030c0ad0009017e054800480bb028c002405b80fa000202ac07b0001013603a8000808f01cc000403f80e2001201ec06f000900e60368004806f01ac002403380ce0012016c065000900ae0318004805301840024027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfc45c5455b83ae1e6a2acc1d100fd03ee07d8b7c81e703cc5be40f581ea2df207cc0f916f90dd61ba8b88805f073c017437386e62e221a4c0050691155628c8b8e8a1f143c5c745158a2a2e3a289c513171d145e28b8b8e8aa714f45c845458a8a2e422a1c543172115062a08b908337075c0cd453f83b6173a29cc1d30e850bce00382f286f70dec5c4437786ee2e2229bca45171d14d63f18b808a671f745c045318fca2e02296c7df170114ae4248b84822b04545bf411382262dfa294c72516fd149e38f8b7e8a1b1c9c5bf42798e422dfa135c72316fd089e004866c808301045c440bf84f202fc6ab8d591a9e35346938b7d025234dc69e8d2b044e032e6888d1301962e3205fc26b1a6e14345be8d271a56089c68880bf1a2514965a2883707bd148e06980cf038d14866ea88091bad046608c8b7e8a3b277c4f28b9e896712cc65d426b84d635021a2c3452009146e1a290028a1b09ac6a144898912339a23fc47f19ed142e1aa835915ae2a82284cb850da61412283c7f7170514165c288831099140e5588ab7067913fe23d8b8889f33f7c5688fe0873f3bcc1cf8ef489ef38a44438e2a89e32e14440874f10a113b67a289d51e8d13a673282711cc5137e71b8e291c562fba26ec9e1173d11965c68465179611ba26cc17d0a850b7618a83ea849b0b745be80c90499134e18a8b8a80a7014c3568b7e899712ec26584d3171e135e55a845689ab2e2c17c84d197160ed423b83f2840f081c5c144c9876a11aa263cb8f16562cbc5c583150a2113062358c0108c912fe56b83c915410c465c783110a9a14521edcb7d01f62ecc07b43018dce0c0216cc7a90f5e0722138c2d911ce2dfa133c2430482071a116c6e70e3d08ae5c187730741083e3de87bf039107de29f8b9083df16a41ed411d839e1a4a085c7b90f660722084c06f00f6071a080c76b110221d207fcb7f045a2f0408e40df887210d45ce400b897e130408581ef042a35fc0fb827104ce002c084820f0456357c6a68d611a22349c07f8d111a9a338c06f8b7c81ff33ac67f81011a2634446a78d4d19e633d407f870316fd04066868cfb1a16348469881011a89099e1338d1b1a4e34ba138cd2704e234c46a3800b1ac113060f58da8897f36ec6d5427b83d6369a10ac27b097e09ac6a3821504e234ca25fcd5d04d6350469b8d391ab6353c5e98d4c84d708546938d2e844f080468b42158402099c68e420184d612fc2608215044e12cc10044c1891233a225fc47f19f112ce2598b7f196e1ab465c44b3996e014c65c44b19ce2001c73944af9d5e001475844ad97123af475f8359171912ae2558b7f1eea128c7b944ab9ee627f47ba44a9970212a45c78fd515763f5a254cfd507463f5a1a2c34520020f4c7ff4345971e0d1224ed02103d2408a139d029001240aa138c2671a4209cc23f820f19f9099e138849d0912099a24ec47f19f512266718b8519ca0c145be42299d4608a45c8832f1d41121e5c28b2909031d54424447f99e6027467a447d9dda3c047818ef31dea3b9c6038ede88e707340ea81ca88d32ca44128b1a861700041a9830a88cf25dc5cf446392c225ac3508423039a25bc5cf419f92d625940cf84618d420732211c96d0845117e5ae8ab71545116e5638ab1154d0c2e185830288b32e143aa8b85165223244274457955231545514445909e2e1221fc755109d10f67dd85631f79108e4b981cc8843285420fcab5154d106e1eb840e875b0eb45c4441596fe1b6c390816510ed103e4a9835c880f2e14595884a87f33eec2ab8fbc82cf2e0c3fc8167029e07321f7cb8f1486313c52243e5908e2e120b3cb830742059c3fc43e3875e0e940e543e19e8a3d1c1c089e717150f7e5898c57163508ee1e5823a87bb2d0c50f8b128143109c050842c87b70cb429d43d9942e28640e443d7971a11ec5c443d396662e121becb8906fa00dc5c785190a22029403981ca8793253c4a881c880a71abc0298b82878f15342a781ca877f030406281c6876728fc5c743b1956a2ae45c7831506e90e9e7dd8a711f7906c64f189e9039906360c681b1173d0e8e2cd8b8887431fd45c141a397122e2c0d189ad04aa09721cdcb91064a15341ccc54517b614fa1c9c819103a2e7a1a2cfff20020d145968b8a8723401c3129008871f1ff461287fa871b0cc4589438b944628840e443899bb637c21c3c9fb173d00c60188b88870b309c394411b82362dfa1a1c8e30dc220ec1a1433d96760cf2104c5691739080e5c1820917b6080a1c1cfe903b63faa19ac2cd06690e067a2843d1e8d0dfe5bf82db02390de608e8b7e822f2dfc5df8116813b02743748b7e86d73c5c79643679efe07647c04365a0160d920f2c1e520290d960f29012869f0d3c5c543638f3a1dbc17f4205970614d4297820486c31ea4198435d88ce2e321a7c3ef17ee0fc21a5caa718ca2a921a3cfbb0aa23ef21a2cfff0c1240020f2d00f03ca40421a1cb450ee621c2198c98b06610d063b88b90867f2d845b9433d96822e7a19dc83b1072072219ccc0f08cd0cde0ab81c8866b08e415143338f462ab2198c989039108261048b8286531fd461f87f6864f24c45c8431f88d22e3218ec51517ee145a18dc3b508d90c662a08bfd0a850c260ca81c8860f079431a430581121b545c54301968e21c217fc1d31062)) (q (ReplayFast.packedGroup 6 0x19ae3b3888110f119a60c4817110f1199e3d18b8085830acc16082a8862f2cd41e98b8a82c714ac0b18444818f25e44ba8b9e8187030c06381c684ab095418b8b8a8ccb25dc0e64663829614ca330c76b10f1197e45f879f117504ee5c58313086e0fca09cc13b02722e7232ec90d124215da32dc499017a11c232ccb831592201c2c8465792c225940cc81668cab1eac3d381c88ca712ec25c81c686f71edc56b8aa086ef0ddc5fa837a834b14dc0d283b28c9f22fc3d688ba843b1b6c441887b187a21da10bc217043a0be2323cb29162902260448b7c89ab2e2c5c783150a22155403984d486070cac1814645847e08f40e344cf861a0c0a0bbc1770ac5133626784cd038d190626286098bfe17d216ecb8b07a62ca45c78b8b05ae11dc16e439987322e421e9c3d30c122e3a26bc7ad09ad18f65938a15162918ee50d8a1d039118de4128b8484ab09545c446359ea23d4c1c08f391e363c9207dcb7d01f62ef407a463396fa04c4318c08701ed18be7cd8fb08c5b3e6c7d642bb9f1e3dac15d462b9e923d6a314cf211e75172e7908f348b833be4787422984523b8a2dfcecf1dc512b67678ee884d309a425644b1896212b22dece2f1c8516ee7178e488b730a3c70c45b79c0638622dace031c3d09fe13f8df08b6736c46e545b19b6237122d7c5a50b823d2a2d2c5a50b7e3cda2d2c59f0b7a3c8a2cfc2b10b763c42158c28b0b723bea145c2290b6e3b92114c22904d20a2c1588e94845308a47684269895209a42da8e5a895312a42d98e44895311cc2d88e3088e70a3c2d78e1a851f0a3c2d28e04851f09fc2cf8df284ff07ac1478ddc83d707ac13f8dc683d709d40f58db280ff07440608083046e01fa1d2c3af12e225ec1d28472894f2b8c48e449d96da1e0a246cb6b12310b9e5b589ec84930b9c1244141894e050222ac65309190e0e3298454840308042e54261840234f413084a91aa909d61008275093a34fa1a2c383068917161c185c4896712cc2e246279f723f2230fcfb71f9118667dc8fc68c2f3edc7e3460d9f2a3e9a305cf951f49180e7b1847e8c033d0c7ab45fd9e823d5a2fccf431ea917ce7a08f548be33c5c79745ef9dde3c122f6cef11e0917ae7778f068bd33bc478345e5856a3b6a274c4e91db5178e2748edc8427393c10945e19ca2084a2eece271c7517667128e3a8ba3389c71e45cf9bf2383a2e6cdfb1c21098e1318de88017379c0058dd08b9734f413a42018b96080468c45cb9a2a34b2139d01904e5172680b82728537406480e428da02e407205fc0bf1b9d09ee05f8dcc84c702fc0058dd2842b098c6da40bf8b9209ec14d828d017e08546be45c984c636e22e3c2631b6d09ce80d827283cb40340f243459ffa0d122e2cffb0689146e7fc851a8b873fdc28d43839fa60e0a259cfd1070512ae7e784b289133f34244447f9ee211fa15ecf6f05790d9e7b6836709563de21b3c3671f09170679985bf9e3e16f678685bb9dee16e677085b784523b3215ace9d056913a674f82b485273a6c14944af9d320a4a148ce97052112b6749828a84530ac425684af1d2208a475244af895e3aca256c4ad1d81084e73082128503397c14042779cba09da258ce5904d10ac62da82b10962395c2748e66896312c473a45b59c8216ce71685b19c2e16be70085a59bde167e6ec828f9b8609fe0f58dae84eb354c13041eb895207ac147827f1aea354413a41eb83d63682254cd3b093b3454694422f995208ba15fcca7045d09ce15f8273093a409a139c273205d0afe15f84a9093a4092254c27320590e0e1c18fe709523f721c1c3831fe112ce2598fe509523f6a259c3831fdd12262448fe309523f62244c3831fd911fe23f84ab1ef911fe1b38f88857b0af42558f7a857b0d9c7c342bb857612ac7bb42bb86ce3e0a15ac2b5057608a475642bb895e3aea15ac4ad1d910a4e14982b504523aaa15ac4af1d710a4e2568ec685230a4414982291d510a4e2578eb6852312b4762428b85160a441148ea6852312bc75a428b895a3b0a109c213051613a4737428b896239f2140c2bd050213a47364281896239ea13bc2bb04ee13a47354277896239e2134c2b504d213a47344269896239da131c263052602fc6bc828a84c707ac6d2426184c20a4414082771aed09860f58da2845f09a423f848904c608bc13084b28b3b01045be44dd9ed2095c7b344a393fa128c5bf446790fe220c442888108c6249c0e686a112ca108c23343e19e8a3d1c1f084dc8b372e341e88499098114665948b8f165e2cac2698518816f074405b809500fd131e59484c6885f074404c807e867f074404183bb00fd05560e981af02f20552004c009067d08ce1198b80885710b45fe842e80bb0174031842a886310c45e0842a8b330a945f182a88b2f2e144288c2b109d164e474800915be27ec5b94117822e046a18ec31d171d0d8e5148362816b075405a45918ff22e0a29dc53b1721163e4268b848b17212c5c2458790a22e12003c00711f116063fd8b828aff1f9c5c043eb87d62e2a2bbc001121115d65338b908ae7297c5c8457183d2197a07bc0f716f911be2378b8c88db11b45c6446b88d62e322b7c1d50df5159e4d78b8a84b7060412d430380020c0a2b2c1d9141514462888b8e8ac7074c0aa43e987d22e2a1f6c3ed17150fce1f98b8a87e3) (q (ReplayFast.packedGroup 6 0x1b241aa846b09322dfc50a87531102002c29b824d0ece1aac0c3836d0a0d0d7e38b8b8d01920d741ab83530d922d145c78b851652384c3478ff306aa11ac24c8a15094619dc7ac835f168a2e443428b8f170a3e2c71f84070eaa2e02203ce53168a2e441c88b471e623eac5ae8b41170a13dc5c78b291bfa3f2c3498d37142a3e5c76f8f671a2237b46b981a50a6e0ecc487870d06d2010401d8ef3170236ac2038ac7152614b429a88c507c2349c56b803304c2085405f82630b9e176410985e50bde370435a8dc91bee382c7108e371c960a042578ed71dd63c0478a85f10be6180c2d8860b1bc237d47038e1d1c66391c13b82911da63b9c77e8f131e563cf47a88f5f057a3e4c7d08fb30c3e1a0c7e18fc51f763ebc2b0855f1f3a072c0988f9103aa0d9c0e68f5d10363d346ea8f390b3e3c9a203cb8516fe0d2c16c86e10d9e101c441870e86bf0d7c3aa8b8086bf2e2c5c88625170a128c0d2853707660954358835f0b561c645bf88830e251c662c5830507e20fec17c856107311c5e5c18ad706961e8c5c0471390ba1c3e0e6867f033d1c365c28b7f0d66101c441885d039a1a84383c2790e6e03d2365c7bb06951ad66e0827b1bca37246d582148d632e1400181cd11061c1c2c5435f97162e4435885610abe0be41af46b197162e441cc8543064a0fec0b9835f8396021c1f842018d6a2e120b4c6ab03f607d4384896080670afc020822e80171c345c680c90dda11ac24c8b7f02d23cc43608dc1170634dc33b8edf06ba3e2c7ac8f0b1c7e2d145c886850c4a0d7c5c48ecb0d1e0d547f98fcb170a2204126839b1702075c0988b8509ee37f43498b910722394c7098f671a2237b436880330d62084400581cb06d2010413d85cf0df63bcc1178dab1bc6176410082150b6616c46938df70426377c1c4859f1c1617946fa8e091c4217bc70e8e371c66392c723828104ee12bc1488ed71da63b9c23e8efd1e2a3c4c2f88f2b1e4e17cc79e8f390c0618d47a68f5f1eba0af41b38f931f221834365470d8d7a1a3c5c4424d970a1b8c5c78a150ea62c542c5853715260c140c3824d0a6900ce5c286b111021d3c019858b060a03da36eced31dcd1b466ea88171bad1a665c883911e563cf436e435f968a2e4431286c1171a0324376846b09322dfc0b481d7170634dc33b8edf06ba3e2c7ac8b891d961a3c1aa8ff306da0e6c38781d702622e1444084f71bfa3f2c3498b45172218945c1868507221b047298f311b82384c7b38d111bda3c2c71f835f17021ebc358874f04220da4020803b088a162c13d8ef3045e36ac0e587c5060a1b3c1318201042a1bec6eb870d05b207e42e785b31bc60cbc2bb85d91bbe37dc4d5890f042637d47058f1b1f3217947038e210bde387471b836b1c66392c2f98e470502180c13b84af0c160a4476b86811da63e8423e869886bf2e0c5a28b910d0a2d043608dc11c7e2e041a58b85110213dc6fe8fcb0d262e441c88e531c263d9c6888ded08422adc55886b10e9e08443688f9907c20da4020844504f63bcc1178dab0f9a098c10082151bae173c2d98de30bb2377c6fb82131bea382c2f28e071c4217bc70e8e371c66392c723828104ee12bc1488ed71da63b9c23e8efd1e2a3c4c2f88f2b0be63cf41af470f8e02072c01d86b117010db65c28881168a2e443128b8f142a1d4c2c5830501e60db45c08421156a14dc1d9817114fe21ec1cc86e107f60b6448783f08d632e14440874f0d62162a386c0f701e6017401981ca8e173eec53f8fbc8e130cbc29d4707860a1c0e07b803301e51c065c5808708760d3a37dcf45089a3d1a37ccb81171e2ad45c08b85171e285422c8755110606940a381cc826f2e145c082b9026e1d3c0c285308def152c0fb46f595f22bd455146f3851a1722378c6250c361af2377cdff1c0d1afe35f8aa48ddb2e3423d8b888dd72d145c8854b065e18941cc46e985a60a9a372ce29111638aa0d8cf4503623d1a371ca8115062c5236ec60106bf18d4301835e8db32b4c00446d78e761592368cb850e9e231422246cb9f461a0234ac5ab17050d7e3058f5f0d021a547d0435b86be0d6c0e346c9846a08dc0e346c7898e2cac18b806707d61b1602681c68d87259462889668d832e1444081368d032e447d583470c2e3ecc7e186828a97152c3404301856e0acc5ce4169968e1b9c180816910ed1afe5788aa68d7b2c646328b168d77128c24c82f50d422dfa34fc87f0d3d1abe3578b908d73128c24c89650d6f1aac5bf46619102198235ac755170110fe5c082b9087e2e12359c30501e51ac618280f2826f2e1415c84450e9e2e02098cd4f1a9a04c409b81ca8d5f0cac1cc418383061112352c6a516fd1ab6110853e8d5324944e746a585a6044a34fc885173d1a7679e8f508d3702042ac46999e2a3e4c79482bd1e7a1a5e7a88f5e8d2b0af47c946939d1a09547474691836a0a8a0a2c145022209e2347cb8d019211ec1ae835706a6099a346c47906b9051e29681470a611a2e16c8aa28d133e84343cfb31f851a167ef85ab1fc11a0e25984ab03ca170c14683650b911a062a48b9c8cff050c0a682788cfb220c0e6466f8cde2e4233dc2d5173919e61678b7e8cef2e342358c0306b919d63ce87a1039119ce3518ad712c919c644188768cdf15242d085428cdb2e34064847908d5) (ReplayFast.packedGroup 6 0xfac1f9858d009a037c0e382c300d60a9a0cecdd50446375a0b4cb9102e6153c18c41679c522224715400b971a0324376846b09322dfc33b84a306ba059c7098b8d01921bb423584991a6e125c2478e53049a19dc76f835d1ece00cc6888f8b1bda3d647858e3f17121a4c347835706a60d547f986bd1f962e146fe8b47168a13dc7988b910d0a05a4371819d17121a3c0b486e30d7a2d145c88625171a03243768b8508d612645bf86770946002c0fa86ab054e25840f681f30e1106767658b81156a08447cc82610b8e02fc13185cf0bb2084c2f2819d0d260da47798dab0bde16cc6f28df71c16388471b8e4b050212bc76b8eeb1e023c542f886991e263bf47738ed3052209dc7238e331c3a381c0f08df4833b2e040ce82c301e61b14153416797062b5c35c86ab12c206645c4835517021e8c1a581670b2207a63e687c902c507866ef8de1035714846e085b082d32e2434786bd168a2e443128b8d01921bb41ae83551f963fcc1a9835708d6125c2478499049a19dc76f84a31eb205a45c680c90dda0d745c48b8506aa002c0fa8ad70d960a9a0b4c1690b560b1c5a28b910c4a16ac1cd81e1054e06bc0e3804d035603cc01d80f7025a072c1e3830683573c2c76586931ca638fc5c284f71c2637f46f68ad7168a2e4431285ab1702084435a8df71c16388471b8e4b050212bc76b8dc104f6098c2e685d90426179477585e9006634dc68882610b8e37240f08dab0b6237846fa8e071c3a38cc723827705223b4c23e8f150be23b9c15381af038e0134563868507222d1c7988b4116fe3d9c7c581ab06d23bcc77e8f131e561a6479e8f990c0218d450a87550c063d7c0f48713057a0cf41f08f931a4e03dc306873b0d02353c7d1827f1f2216dc1b385bd1eba12c47a685bf1e72170479342c797161c0437083c700760f9c38641699d962d145c886250d0a0e445a38f31170a13dc59d8b411bfa3f2c3498e131a6e2dfc7298edf09463d9c0198d111f1637b47858e3f069606dc15382c302d237045c0821104c21ad413d85c71bee098c6e485cd1c16176471082131c6e17947258281095e3b5c77585e9058e3b2c3498e531c7e2e1427b8e131bfa37b42518b7f168a2e44312834b036e0a9c0b482c31702084435a8df71c16388471b8e4b050212bc76b8dc104f6098c2e685d90426179476f8eeb0bd200cc69b8d1104c2171c6e48685168e3cc459d8fcb1ece3e2c785819d06d23bcc6d58f010b623c546f085f11bea381c70e8e331c8e09dc1488ed31dce3bf478986991f3228543aa81e90e261c5c1b6840716762d042118463067a06643324407949225944888460858f2e2c78e870107020dac20385f31bbe180c6fa8e071c3a38cc723827705223b4c773847d1e2a3ca479e8f511ebe0af47c9860d0d023e847d18f991f2228541b381e91eba3d3479c8f251e263bf47798ef506d225ec4b880c7039a2314163850487cf1654383430782e6150a168c1730335078676586931ca638fc5c284f71c2637f46f68ad7168a2e4431285ab1702084435a8df71c16388471b8e4b050212bc76b8dc104f6098c2e685d90426179477585e9006634dc68882610b8e3724563868507222d1c7988b411ece3e2c78582c303560da41b78ef31b563c042d88f151bc217c46fa8e071c3a38cc723827705223b4c7738efd1e263cac34c8f3d1f32180431a8a150eaa180c7af81e90e260af41f08f930c1a1a047d18f9106ce3d747a68f391e4a3c9c78d85c10e0e16fc2a584b10a8616f40f085b71baa0e220d5c717168a2e443128391168e3cc45c28f671f163c2c3598507110e217435881b1039a06ac38781a7034216342ca856701e62e742a580df07ce0c1a0d5cef51e023c542f885f30c0606ac168858d0b2a18145ce42d197221c1c2a5854300d2071c02a82d083573c6c7948f3d1ea23d7c15e8f930c1a1a047d08f99142a1d544888a490356159a302c0df0a9618141834717970a220c36985068e272e14462887f0b2d06765a28b910c4a2e1425186b30a0e220c443885d0d6207340ce858d0b2a152c5ce86eb073225ac1fd81a703420c1c3028566833b1c3c4b586eb033a065c38385668e1f069c0d089710ace0c541b9470d8a960b0c09982a701fa1b160d786c48e0f181c2b846e18732150c1fd80690d8a0d3a358cb7f0d421c1a335c32f0a960e62331cf250b3f3ce47a64507970a162c619858e82d305a45c842619a4e0982203cb911baa375c0f081e304460f1c2a141e9972207a45ae854b162a1abc13341f5971a0324376846b09322dfc33b84a3001619ac56b86ab03f607d45a2896117220cbc312853a849b2e3406486ed0cee11ac251835d171e28541268407057208045c28b8116522ad422c8163034a14dc0e18189039a051c333810d17060a8c1698b7f10fe1a845c4835506da2a4c58f885d04f205143314407849a2e3c5c680c90dda0d742cc82a51706160c3dd8ad708422e021b6caab033e2d845ae8423037e2e7a1afcb29170909365c78a15171a0324376846b094619dc24c8b890d1e2e1459486bd162a093415c86c104022e0437c8ab51526069429b8b7f088a058c389424d971e093455a8b80849b2e243478b8f171a0324376835d170a2ca435e8a15162a0d547658f0b06be2e243478b8f171a0324376835d170a2ca435e835706a6)))) (q (q (ReplayFast.packedGroup 6 0x2e32274cb470d79135636d8670834f069c0d08566890f2e0c56b86ab0216195a021c031008600ba231cb410db1118624a8ad70d71101e56b8b8287a70e8c5c7432987462e0416c834a858f2b5c355896082ff14ac0bf858e85270ca45c1408d811a1a6a13dc611049d09a64438506849f17dc2fa424d8e5e1cb45cf4223892a11920b2c6a30d422e0c1698b7e815714ec2a1832500ea072a04acb8310021d9c127408b941e2c5a044c61d0be9021604a807e8103022c34d406982b605742834033859a1a42005cb8d01921bb4235835d0cee128c126800b05720adc1598b8100d200cc24c8b7f010212645bf8497091e2e1425180c9059a0a8c0d781b5004e04340428a1f159a117c5508b6117120d4c0e3842f060a020c5c58b2b0b1e119a042cb851722188c0be854b03ee1abc20b81c7067e15641328b8b0daa2fbc0f940819706199c56b86ab0cae16440ad815d0b1e161c3e481650d7d00ce00582b3056e09345c680c90dda19dc23584a30446002c5c282b3056e09345c680c90dda11ac247849701122b345c8854b00d600cc18b8b2b07e62e2c18a8b888067002c15c8e551c7e2e1427b8e131bfa37b45c082111b56085405f8033171a032468886ed08d6126469b82610b6637946fb8e0b1c4238dc725828104c6173c2ec82130cee022456b8dc10b6237846fa8e071c3a38cc72382770526178c1268acd172216ac0b4848f092e0acc15b854b0d0a01a476f835d1ece3e2c7ac8f0b0de20e6c3578543073204c40bc8419082e3cc45c4869306ae0d5414881c71f963b6419f8559010a3bac78d8081090e17a41b58d2703963e640ce822904d23b54773847d1dfe3c5478986991fe617d42fb83010b1a02aa111cb830cce2b5c24c848f092e09ec5bf416586aa2e220aec15d02ca09e20b0cb910c4605820f9cb2b0b1d078640081cc8373200c2c840ab87561ab2044cb8d01921bb4235849700162e1415982b7049a2e24044831716562e2c18a82f107e603b406f858d0a3202ac1b9408980160ae472a8e3f170a13dc7098dfd1bda2e041088dab042a02fc0198b8d01923444376846b093234dc13085b31bca37dc7058e211c6e392c14082630b9e1764109835d0cee09340348b890d2612bc2f183551f960d4c1ab8b7f092e123c76f84a31eb23b2c76b8eeb0bd2022450f8b45163e1b645ae84670b1e111443c8877060a1d5c0c0809d0ab2071c0d7856281131b043498fe117022e141088dab042a00cc6888d3704c216cc5bf84f71c2637f415c8e5505660adc76f84a31ece3e2c6f68f0b1c7e2e442a586f100d60b1c1cc808912d6258420b86ab0d421a9c6e081cd0b62069c0d08de11bea381c70e8e331c8e09dc14881e1067e071c0aa86410eae05647f9844510fe1af42118503037107865c585670d9e0c140fc85590aee071c0e981c880d70ff41fd839880d32e3406486ed06ba01a41838b8880d32e3406486ed08d612645bf8497091e002c5c082b3056e093433b84a307a6002c15c8e551c7e37f46f68b81170a08446d58215017e00cc5c680c91a221bb423584991a6e09842d98de51bee382c7098e2109ee38dc725828104c6173c2ee8213092e0acc15b824d06ba078456b8dc10b6237846fa8e071c3a38cc72382770526178c03481f3171101a65c680c90cee2b345c885ab02d211ac24b848f05660adc2a5868509322dfc5c08b851dbe128c1ae8f671f163d6478586c100d62e24349868f06ae0d4c1aa82911fe61af43718fcb1db2189477585430dc217a40c080690e2e071c0e881b912d21a8435381cd03f20bec11141e1971a0324376846b092e002c5c282b3056e09341ae81e103e62e221e9cb8315ae1e8c13d43919f6a189c341836d9f863f141a38fa91f5d0c1e1ab83530d910b1e3358b9084f71aac4b0865704560e8420a8b91030218940b04223839207d6485857683732d1c7988b85074a3b2c7798ed31e023b9c78a8efd0be23c4c0dc8699039a3e6433f885d08b107ce5958b8b062e0d5c1a983150d8e0fcc2c680de83c33f8400582b91caa38fc6fe8ded17022e141088dab042a02fc0198b8d01923444376846b093234dc13085b31bca37dc7058e131c4213dc71b8e4b0502098c2e785dd04262dfc24b848f05660adc12686771dbe128c1ae8f671f163d6478586c117123b2c349868f06aa13a42578ff30d7a3f2c76b86eb168e2d14775896b12c23cc45c885e90d561a842a586251b820e642d883fb1bc237d47038e1d1c66391c13b82911da63b9c23e8f150be202240e6897103723bcc55a8efd1f323c4c34c40898e2e14145c58089069d06e64b881a903423bcc77e8f130d323e6450a8755149101ae5c8854b0dd60cbc35e85db0731002e1268b8d01921bb433b846b09460d740058599054a0aa45c185830cce2b5c1a583a300d60b3c5bf86ab12ca195c2c88b8108421f343e48b8902c606e45958b8483732e2c1e9831509aa00ec1d7837282c30cbc37b415b82c2056c13c406b97062b5c25184990d722dfc3558657082a1b6c13c81b90e5a140c5c0400b971a0324376835d00162fa415380270d920d4c5c4400b849a2e3406486ed06ba002c0358b8315ae2e241ab835306aa2e145958b8b062a1b1c1d18b810f461afa035c00b171a0324376846b092e09341ae8b8906ae0d4c5c2831716562e2c18a83e70d8e) (q (ReplayFast.packedGroup 6 0x177655a868a8ba317742e88e291c5638845f78e128a032e14594816287d32c546258b1c862f1bf437f81f8814f18ec37c407396562ca418b84c70a322e3c039850107d2018c053447f88fe1832148c47f0c1509de13b82908dc702fc6f2460d8dc61832257c6e31f450ad6257866b056a3b723cac4af1db11e4e2578ed6857b3d8415e469595c21a5231dcb8111922e122bbcb270c7502ae0558b9087b3039c1ec439181d228ac1e483910aed0ca62c4832885bb2cac16e472792fe1c9a129c2531721002656a800886bf1d241af46818ca21a0215cc2b9040214c2399cb8d092a0d34236452d8572080429646bb892a1aea347cbed0d1d163e2c483a317021eb422b44d99722187426c453d81d2163a1fcc97107c625ec1d3430b9f763ef41fc873281b308dc06c83cf085d029625c83cb06560c2a04fcb91013e029429e479190521d2c3d3853886ef0ddc5c4425d84aa09723c7c25516ee245a2d9c5c70b6518c63188b7c811f2dfc04781188f1b007c00c82f88ef72e3c1d1877a8f17128c4fb8b7f171a1e2606a846a8b2b16542c68b9c8f0f2cac58c4785968e2c623c1c82d16291e067af82bc85fb28b417e477f8d560e823bec1b3009f013c017477b8a9215523bcc97f16561dde41284e881fb032407e477596fa032407b46858d0a287a243cb83058e24a4243476f900a16021f3cb8f07ce2e742a5858d0aa91dae11c80888e4f2cac41287268ed3163c0e44765898613140e343e5970a0f942954763970a23243aa83e50c211d0e3a18b8e8b1f038c06e88210b1d1d865bf8119176e046a203c4070c151d5e7658ed287530ea43ab8b9c8dd73d341b3c6eb1eba0d9a3afca791f7908966ea82251bad078640281e08ebb236445d475b830e07323acc021003e04c45be46979e7a1a5c15e47579de60eb477a43d987b2243c2bb43a99dea3bcc1d48b888ea73bcc6038ef48c5718ac15d47518d562592325c64b17191d3643b8c3910e91d2618b8b848e8f2dfc167811884a72b34129474582162a823a1c755156a0eca1f2cc4707c90d661ac8b88825f152c0978135078d028e05181ca8e83384c27b8e1d1c6509d65be8d2704e91a2625586e30d11002647480088e7f2e1444085068dcb00d4372473d806a0dd226fce3909be384c70e42ab85562f2415146e5838e0efc017416782ce1b940e647338aba2e72066c0cd0e5508267dd8fbd087a0822397ce29065e38aa396c75717011cae04b855886bf2cac1af47298dc63e822afc55f14e22e4208ac113178e04520afcb8502be2e0445f852a8e4f2d1c58f425584aa2e221f6cb8b07e62ef41f6435f97161c9c18a835f171d07660ec8b9e8e4f2e2c24283f28e4b23644384723813610b2365c6cb16f9178e2f1800303951c864168b2b163d1c7e001844703950cde595852a832b1c6410680a10395043e0878195066d1c7676f8eff1d9616fa1e2cb8d08f20f1433b471b968a2c4a38ccb7f0242024408c41b9970623540dc470f8136109a178cb2905e21c3618a8b8e84d72dfc1358c2d0a191c260c0877303ed1c1e0928127173905be0b78562814f029c0e5465f91ba197a37bc099067d1bb67d586170966079426e8fb31f8612ac2e1836516d2199213ac26104ea04a469b4683971a0b5c2c146818c9218f2301cb8b07d230241f543a783ae07321c8c25517110afe1d382bf07210e9e5c782bf1f6a189c1d3868289bb0afc340440789ba180a15dc40709ba0aea244c2bf09110d9e26e83668b8f08442e344b18cd612c2148c66b052112be33584ae8bcb19ac2f242158422085205fc211017d0a2e108866b045e0a2a114c22f042219ac11445b9842208bc2dc4473842208bc23945a5845e19ac10885a4856308bc108866b05623c3a254c211045e12a213fc211045e09fa0f5c211045e07aa13ac211045e09d2130c211045e0982147c211045e0a3c70f44b3857e12ca1a2c2bf0689171615f85c489570afc255460d880e1832305c4070c150af626e82bc88ff13747b2847e8dd7101c7c846e3880e3e4a370c1af0366071a36ccb8b062a11dc1da83ea8dab2df423d8702837b0aac5e882ac837706ec0de81c6865f225c44981cc864f0cbc1934449930a261c0e4408b968a2c9c045434f97160ed417c834e874b3bcc1d28ef4888311042248b9c8d970c145c246c78ca22d9c2cc46c586a60d5c0e346bf906e2d1c58944c9971a11e426446b996ce0dea35acb8b08f20d3a260c4c11719032e0658b7c8cc72e2c78e83810cc50b265c6864d059118ee31d81c9121e2922358c1b5059a0aaa1d3cfc31f8a0e9c7d58fae8d5f3eec2f18fbc8d3708bc10881eb071209fc2908dc08d332e0c166817d040d0c6e5c6847906351a4e0f285c306ca1992348c873188e21c2346c82717091a16328864907bd19fe5388561172119c65c683550c8311ec19cc339063d13e648783b284c708446d5864104c5101e7c58a2f1f1908465c0821117090afe27c8b911fc21a14203422f845e167415f466b8d262e2226ec4dd1711199680f82728c83085405f4611857208042954605971a03242c1452782ae054c29341ef83de2e422f1ca7f14fa07322d5c5ab0b462a922edc1b5036e2a8a2e7c7010276072a2e6cb45143e2c7a218c325086e10c2094cd4f025235322c7c1c907161dc417d414b827a052c13c45838d1a) (ReplayFast.packedGroup 6 0x1302226cfbb0a223ef21d3c44d074d21be6ef869290d72a9462e8aa086071b14181439786b20e5a434cefd102521965958833162919061a6864090c7075c3984861968a0cec1ef4397902e2e32111c22317190d661ac8b8c86930e5c1a44427812e109a428c56b1f79213e24c852309811cae291872a909b0e2470443a387462a92421c8431719212e46e877e90930e242db422b893208ac5bf48479e8a3d1c37d83a6908708ac5bf88418932035426045bd8a360d92258c5bd096216fc1fc85c0907f3b5477343a793d20e9a41cc5b70ff520be77e88131e4920ae7d78f251f3a3ce437542779c8e09da2b6c3891c123872254c4a90961033e0678097022515ae2b5856d03951f3e5c188d701290ce619c8b8c8d171f3c5c145c39e4e3ce434585c31e9920a60488760823b1eac0e486a70239209e3a785968b9b2cac2e64823879a11ec06484709043026c08a4721943e2d9c5a18720903b16fc2e0481b8e5a165a40cc8211046072240bcb8908f60dd23e3c11516fd1e0e595878289032e1459884808b4b38a44438e2a89db2d9c3e340cb8196169479884ed0c55201659086bc900724840fa40c79de6031c77a465b924607d229cc3cd08f6196a295c76d0a7114562aa85150e9214aa1f2c3e517091f6638380fe87cb2cc43aa83e484a7094c5c84563925e158a3d8c4230ac913761a2851b09b9111e37d81cb1e8a111c7a3471f9e8a3d1c37d871f0361094e5a882528de707540e646e3904a2d1435e46138c26093a114c2290b8119ae4b38c2712d519964b881cc8bef0b0c15345c387023c6a2d7c88311021a7c4b781cc89bb07941b286f2857f170c1b242bb8bee17ec5ce405780a6015a117c8050cc9084640284af057e13743ec40cb8f62032c40186e3057619ac11782110b5e3d6a376c8050dd91a6e40180cb0d35205640284dc8b831ec42e045f18f6217c21b5c7b106d508a60658803045116e606588030b7111ce065880308e516963d8880301961b8c2d244a98196200c254427f8196200c13f41eb819607aa130c0cb04c10e264018388851f200c065828e84c7200c1318df91c21079640281e486cb20141b248138f623c4a408c8031bed1a4e4018df48a531ec478a4385870a14a233ec9f70d4e25822bac92f0ae911be1ae8bcd08dd15ce440867c8ac72d442b9452b8e5a14aa158c9f7058d05b60b685628517200c3d880cb0516170440382b08b8b20142e28692901f14442a9480d9006032c6d5827e90172e0c3558ad70b2116ee2dd82768a4b287c292464f91b2207c3274029805200e410140a380c600f405148078ea63b7a402c8051722401c5a99008900b401c312900889bf388c26f421996ce287c58d4217842e086406f41838312060a401cdeb0d1a37b23ffcb8d019211ec1ae4687895612bc34346899ea21a223fec7291f651cf6242873c8ff716f4258407f81320eec03f47f9862a143a3fbcb8d08da301423540338c9a00ca39ccd4f1a9a1cec39c8b9e8feb02f423647f1971a19243024275819609d23f7c7931dd51a263c086888fdb02f423544cd971a11bc5e8846c82ab13340aa43a7888e278c1d347eb8de20cea106cb7f059e0832387c6230e1d1fa621d809108551f9e77983e31de911f6780847d1de63bd43ed8ed312e21cbc3f2c2771c66391a1fccef307f23bd21dbc3b7038d1f8e1dc842c8fc31f84589442d85f210c42168091039514160fa81cc82ff14140bf406187d601841f942778dc609da258c6e309610a0637182808bc31b8c2f042138dc6084a145c6e3051508a6371822885631b8c158420d96fe12641da809b0856083417c47e198922c723efcb8b03960be418783f0874f0e9c0e54797971e194c1e3831c81a70b34151402f81a6012c017474781361d1a3a2cad70e891dbe30d86251635038e07480e317061aac3cb46659e4a3cfc30084070c2e12cc0f2866506ca170c2558fc31f661ca43c08f510c6a1bbe2768f308d6338dc26f84f70ddd0d0630d83408cff1bec0d88003078d14462af867f03950e8e1d18a31145e1442351cb830d461dba197c32f170900ce3588bc900651f766ea881b1bad1f6e779897b1de91f667cb8f9c8bc719fc2f1475b828e1d6c29847d5934e26941d9472d8e5a2e123e8cb850d9e20cc29547cf8d4620142c847cb800a07323e3c82d0cbd178e2af85e28f8b200429a47c3836e0cd23e0c18105f51efe41888330391156e3a788811002156a3dec7710a71173641285cc8f77183458947b78e9217fc58d47b587462e3c55a8b808dc7395431d8e52817f1b8c05f87b31b9102fe05f8de28f6737546eb8dc117ce36fa3d8cf0b0c1a3c2234ac695159a2e4239bcb85165214aa398c7310e6e07322e9c7490ba62c6a165cb7d038e030c16547ab8dfa1bfc0e447a786b20d723d2caab18822a823d0cb8516562094283479d96fe1264106479b972207bc2d4832d182e154a01bcb8908ee0c5401b476584ce1d942b147999f863cf47d98f510f021ca2305cb8d076a125430546b7970609c416786b70b21095e12b8b888c172e341a6860a82ff05fc0e647979706042c1d0422b97061aac11546f984e20b3443b468b9e9a3d3c2768f310b950cce56b83328ae72e443b98acf0ae518361e88b8c8c1711dc23743d988920f62115cb8311c608aa110c0c90ce1086610c822105f1))) (q (ReplayFast.packedGroup 6 0x90c060808c813b09c404e438d8a1a2dfa0aac00f02a906ae0d58b8081d303840748b430719241e00e801903392416011801f033909a63658b2b104a09a20f6c18103da1602481c7a3083d1fe63a48b2b098e2e2c60b87f8902b2e3c7cc881481e70104079489996fe0b6c1c4479d9722188c1cd406d8e962262013c07b004e01b21c4cb7f01361e7210dc147030500166938b7d1a6e2dfc1c4869b1baa375c368821b000924065c6864d0c0904ce5c786cb010e0f1c28a412f825e04cc09683c691ff2e045c28755104a18ec22c81470ae523f61648b8891f72e2c23c808307d519f64a8867c91f309541f8402b840e00ac0ff40cd810603322e1c5c3170123de5c7875516520692456c8ad17191f7e5c5848500761f7a47ac755165214da479cc4b10be11123f6c3811ea112062408b8487a72aec1e94627971a03243f644839716120c303831507e5124e5bf812709260462191cb910646072a2e0c5c10c4d23c65be803b024603d2313cf310c6a1e047d58b911f321ca47d98b8f0c4e0d1c1b248c58e1e09da44cc8bf066d20a6365826917090d9e7a78366866f0cdc5c248098756072a383c17d05b60992090c05312c1046e5bf8121023509ae030837c8307058c0c181cc827304e4383826a809f1b8402746b19c0e388c358421b9012086c5c140fb96fa0c0407d40b58876024409080b487eb0c541fa470f84ea171c6e4886f1c120a3c44c8b84870f27cc1c3432b86561c3a2e2cfc3095617123c3c47311891c565bf8121105117162e28b6687cb2e1436783e4833b37546eb8b810a422e0c0ce8786813b027438a81128e3720dc38d48ef85f20fb2473c8e7171923b65c88653073123ae31f86431739162e5c28b290b150c8e1e383230a8917263a785c8914f236445348e986d617ca473c0c306b91206367848091c31b443ee81cc8cf70b0c33d475b971e2e141f2875516621b4c1f781a50eb5237e18082ae8a632e143a78531030a165a46ec82d16562372286c50d186209e23c2c8370f0916160da864d0b091e1e10d81ca8ebf2e3c2aecab5142a0eca2abc55d0aae2e722f0c82d0f0d0b16061846c82d705640b585e08093072c16280490729170e0d58daa82971d7c7dd4145828a052c29a41ab8b6621bc0d5862486cb3cc42e1863506ce0af41b248c19bfa381c4608b8491bb2c646318b14811f2dfc090808e8bd72dfc05e8b7f05b6026c24c819482cf3b7c2f785eb1de63bd43ed8eeb12e21e4c0b388db9c660a02181c303038d235e5178aa0913f3ce444f472596a21c92458c793116122d678d85bd116923565bf82d3019d23465868b091541233678085288b973c6c2e54211933a265478d8f470421232e3fd84f717090e8e1d18aa08b5f25b42d74475971a11d4248846a8e6711ec39948c984ee381c3a04685968a1a12456c2d711591ee6555834b0f7207e22dece130b7909ce36d887a83cb0794139411b8122046a462c5bb09ed230e7a682bc847f1e5477540b7847e02da460c5b51131172640f857310a515d65c88b430ae90a3614685c891731d0413b48b79a9e1cc46a648b59daa0842459c2610b6122c677588af9e021a4a456c47708dd12267cf8faf1f8a12ac1a2828d09121722455c89b1e4920e676982119dd63c0429485f304211cbe1ac83388c5b21a440987db0b7e1cbc3fd42119dce1a4c4348f3d042116f65c28dfd09ee20e2244c5bd09123efc7e083471f2e18b244fcf4d1f660d9c25747659e7e3d422f8c045078d179619383988bc73eec2f18fbc8bc3005c009876482ab0904009815487b3038407483d884432e343268220856b178415a421384260ad214dc5e10bc907960f2829a851b079414645298a5217c2408c5291e551a4e2948f28817f02fc40842819c9a0a02312cde10d250c163128b9116a507ce5c28559067e0c140f98b8a909f213c5c647ed91562e32128c2511719088e1118b8c8e7b1fb45c640cf819e2dfa35bc73d17110e4616686b681cf039c1c842458d1a091226dca2f09b51dc644f8b8c88df11bc5c6431986322e422e1c5c30cc51c963b88724800b353c6a68005026122ae1e084790ced1c963738724915316fc2e08f26847b08f411f86c490a321447dd48a7903e22ea452cb8d079a1fb22b1c5631721228e71985ba84a30f0412848a1871216d226ec4ab091213721b2c7291f3a3ecc7d78fc31f7e12ac1b2469196a21b9c47187730d21167e2cf82bc90273bfc4094223869a088a3b0c2e10ec1208e3248822913f0f343248840902b1ca440a489d945e12dc330489b9da61f6244cc4f71c65225e05c80b11739097e193825e912b2e341da847708d919063208b8c90c70c940e540e39706238c071451b9a9e3534431813086cb0d1424481e50a360a6c1b282728cc32d9c3c1421d843a19840e648938ca2192458a8b2a91232cac3714005800a1cc2410c82116fd1fd624c87f48e471264391411581360b6c08a488d809a03ca3f6c4990fd9222e2578fb29113128c2334823892a0d3441148738d3e27cc233484190822e323a9cef312ea3bd2332cef31dea1f6c332471d90261d4c38e47d99dce21a2225c7d916fd038e3b680e2884f126421344439e8a3d1c221844b173907ee6e081fb1b7d04ce099812e84233d4479287811e7211fc375821090e3392c1404511971a194424c80d50476) (q (ReplayFast.packedGroup 6 0x2e246d588f7130e26145c0827512fe2c2458688cb1b8216c410a80bf1bfa382c0d586b11c0e098c2e88b8503163e645c78b8307920b6476f8b111eb22e34798860d0ee22dfc5be80050442032434787ff118216d47e584570e622344260887b05023b2c5c88695091e125c78d82b50f26186c25b855f0bd23bac13d85fb06d6047424b848f17222df423d80c9170a16743e987d7066e1b2c12c80f9060204bc337854502f2105c2ac86c4823b047471f859904ee11f41598ed30d26152c1d48ee71e7a136443486010b7a101c2df85c091970b6425f8b8904422df2239c473119523de5c48b8d10462df243dc9a118ae2e143a18b09130e26143068b7d0dae2e442c1835910f624545c4487b85b21cc240acedf1dce094a38ccd4f0e76353234bc6c9127e1c622bccf990bf2101c34b88148aeb1a542bc834a8ad72e145c08b8f11ee23fa269c3c70ad615d2252cb8f17122e2c18a83c104d50b7e5c78b890c1a25fc269826a844f0b7c25282268c4f2e2418a86b68bbf1924313431f88da177c18f4185970a2e0445f874f0b2e06142bf47339716121417883eb04aa0c543a1471d8e662e32379c35912422e221bfcb8d093213220c4c04506fd01b60368b8482e305c40c4887a8abf0f340e1430982a20c220a1c14312c10fbe7dd8fbd14fa157c3798b8084a71c744344187830205e4129417b82f6061c1f74117860a186c58b403d805a00f408b45c383921d2c2e1408b904a062c045481390d2204c40385be883f283420f49478d96141a4a2c4a309991cae00a80130e551a8e5c881750a9e07da19dc33b16251a2e3458c390d45250e31d88bf055125065bf8499023124fe16680d902fa026449ec26904c911061ac846c865f041c197412b8122110408f8429025618545ce493988ee2e3249bc34d17110846394821092670f3439e480596762012425cb831b7e148433147c79bfa1ac22c0c18702e2160238cc6e101a5126e4258b8282432dfc24d81210f8d17c65bf854d0a9e0b8424c80ff0e3217c22f6c3b9038e099c06645e98bd217b44038eea8fc7186c3f148ef84ea16c224dc05109361f1a3f6c023003a23bc5c546639b9221ba1b2cb8d0d8a11ec473416f9716037c1f640ab897605ba015c02b0156081a187c023003a0c3a15ecf311e3a3c9479f87ed0522198c15e87290c320d923b5c4b70ed51d1e5bf84990e8d248e5c28825143e18b245ace211c6d156e3b3855a845b2dfc471822c90732df40648b8c8e1b2b5c386480d96ce2032379c7dd0de52036107873486930fe4434430f85f20c3c1a447f396fa03245c64143828625aa2d6cb85105a1112113c5ad044d1dfe02986950fe607fa3a0cdfd0e1d1cd61e487308ba70c142e9470d8efe2e0a36bc5ff038505be0ac816e8ceb1ed42c48aa88bcb17945be462d8e9217fc1ea45e581922e322ddc31509a104ee5c583b50275169634d8dfd0b6e09d40d588c1170a16ec2d245c58e921bc20b6c15902d90bd64b482f50bc9170e33a852a8a030adc157436997161d24594870d0c050bb627b87fa85733b9c111c8690c5a3bd2108cfb30c3217120e1c61b05d906a61e0860883172e24306897f126624dc49c8985130e0b6450a8ab5154e17745838b8d0ca22df413a85c7017e098c0648b091fe61a545b0845f1c7e3f2c7988f590eaa2ca43ff8841044611ec0c58a1f130e18344c282d90ffe0d64491418b89822dfc69b8edf0946116c56b8b831b82170c70685d103160c1c6fe87170e26381c35883e10e8221c413b82b50f2a3bac2f481a9060e0d5c5c88d27156a1d54440869f0cca108c0e187350e7615cc48689111226013452486c50ca6154449d41c383861d5c10841c39a9e15944068999116906a62c5845913461acc78d83691d963bcc41c418b971a03242cc863b0572116430881370a02051c0c586cb133e266c4cb81cd121a29240e181a90dad24ee0bc83188daf1b5c5cf493986b22e3430689390ca22df43ff8b88927326144c3893305b22ad450a8456926f24cc50a8b6709ad09be137859692672e241108b7c818b2e3c50687428023031401a8010906f2e341e6868e8de71b44379819c84f32dfc35589f711c61b9c13c475d906e1d72498c6cb0c0524b63d687a3021a034c5c149258f46287c5678aa8855b1e8c08687ad17060b341564923959a2a9a2b8c2b70ae1247650a891c92432e3424c8894869f2e2c23c834e923f0b3c410412d825a18c248ecb2907a91e163a485ff0f091e463c8874b10b2165a48cc1810cdd245e02280fe8b0b0d542c24915971a0d543ff45d58e92175458d4913971e1d5455a81a4921b2df407b80f9008214b2485cab5057115d65c88acd0ae91f6e48283a48e63287c5668aa08c5b21a431689711de51a2630084070c2e3c6c5c5822f096621a40f287db057e06c4344413f803e006c0eb8b7f0e6204fa484ca1508d123d65c48355006d231622487828d371a6c5c04787971a08ec42742e5971603ac08182e512fe159a33cc105020604a445b8b7e8227014c355867902251d6e05f82151b55122e5be8b89171a11ec4f543bd97160ef44c7425784ae122a387c78717090c0e3ad8b8084ff08ec181404f84fe1c3a008c011009d1c8613f88c48a6314c45c0416b91ea2e3a007c00f02d514364bf872087ab2c6c62c8b14816b021c05a40c187aa) (ReplayFast.packedGroup 6 0xed45c58031171e0f441e68a15164e00e43468b850d7a1bc42d4832d00a2082c03980750aa62e04528805e80e716a41e583cf01221b8402882d304160ed45c583cd00622e3c59380d507a21a0435e82a7170a01cc1a68b8880e701dc11385a9065a01442508395067200fc05780d70dc6027c0e5812b168d017e55a816a80730f2c1e786e101aa0b4c1e883cd054619441f4403181220ed45c583cd07a200e45c28b2b00be05cc018405f8f361b8a01cc03907960f3c04886e101aa0b4c1da8b8b079a0f44182805f0ca21f845c2405f85461a345c28b2b0de100e604885a9145e287c0b480310f36014404882d309420354208811f082618845178a1f0b520f2c1e786e1065a0f441058541015a01e401c83c70256017c31f82a3054e1a3406880d7170a2e2403986f0806316a419683cf00a212840bc803106b60e52048c091076a2e2c1e683d101460f345b383b517160f445178a1f03de0c142f08b84814719845c24091879e05e41ad83cb02f2148c11d877d171200d45be403182f20f2c29183cd04760ed41ad817d05a61df40d980310ca202a419c403182f208ec1e5852306b61df401882d3039e0f341e885a9065a01442508091076a2e2c5958b8481230fa451781f91456287c41d87eb064613a404884290146047a054c3710152194419c82a3054e03bc06b824504ae115412340e584ea21bc31287b311dd0376324804681873c6c5c58fab045d011e0238b80811302245c240b79092370445940898fca13da040c4f70961011e02380dd17221b141a980c306ae0ba41aa823d125a2d9c1408b8f0eba12dc0448b850e9222fc41680b7117615645bf83170a1602045c140b7970a011c41686c5047a0d4c061835705d210bc365850710ad011e0238b8317020d4c0618649047a166431d8b850f860d541ac80b7008e2e0c5c08b85047a03745c8835705d21b14040875c816f2e3c1008b29156a28540a381a5154614dc58581828103187449f404786aa0d6456b8667008e2e04210404786aa1924333835705d2064c06e8b910d8a07441ac8b8f0eba12dc4bf8b850346011c138800a808f08f41a980c306ae0ba436280470d9610ba023c35906aa0d3456b835705d2192406e8b910c3a08f45c783531702030c154863b05561b140e88667170a068c1a587b50ed617ec3ae8b2b032612dc4bf86090c2611ec3c582c1010202dc1ac8355069a2b5c1a587b5172211ec02380e501da06645bf811906f2124424f8053173a152c3618961075a069c193837303ee09540f682e503c102de19b80b70e5a2dfc18882b103320c9c01d86a30395068e4188b0f161612fa0cccad705621aac3a8832703321a8c1f1837304aa13ec17281f703c207b20c9c64901ba2e441a980c306ae0ba43628355069a08f41ac847b0dee10bc4278b8b170a1b2c2358b7f0946064c5c286490c3a2e0434b419397062b5c3338461058e064c06e8b9106ae0ba411e864906a6030c4278b7f0d8a1bdc5c58359034628541ac835515ae240c5c041a3971e12dc0028b0b0016238a0c9c199154221ac55281931656097c586893505ce123412e81a30ace06b40e2848a81bb19241ac823d06aa0d4c06180dd171e2b345c080e1925a107a06ec34d06aa2b341a980c306ae0ba4362823d06b211ec3ae80dd0c9203843e18b81170a10bc4278a1f0d9611ac398845f16c22dfc44487a081c319241ab82e9159a2e0c333884281bb1b141aa81d107160374070880c807b00ec01e837287170d545c086c5159a07441ac838b16ce1e923aecb8b062a17fc47d437780760dda19dcb4506751d6e6d582608e8312541a688948e5736ac2db42c5858a2e322e7cb8b076a173a1d0c051074116be2d785728a2f0b5c04245138a2e2fd4289427b84f62e42387c35907ae11ba02ac05511190986130886f0c4a1ecc45942ff85fe3724312884b1b5a22ca109c2630c02174413b8212857b0af45c546939e061a4a386cf03102114a678185288daf3c0440845e98f2a17a234dc7951dd91a2e3c985e88cab1d6c70640bf817e382a300c0bf1c19098e05f82628b6f1a6c2db45b38d36382213ac2750b65171e13a85c684c309842d945c3906a1e42027c04f0e81170640c85c28b7f1fe45c745bd809e1c3a2dac92705dd01b641e806c8b631a2c5c1436996560da22cec3b90dad0d4648f8b7e80230d4400840cd877603322bac3590ae90e161c28b7e86430f3c395430f86420c3a007c1af001d0cbe078832e8ab311ec499428f96fe34e4094828e8a8b112444944d996ce0c5c3ae44d78ca22e3223ececb0355045624c8114882f183438e429b862e13b2109c871042506ae0d580bf04ea171a0d5c2631bfa382c2e8829b0d6206aa207c70d17050d0601a81b306ae00ba0d5c275035636aa17fc2610b8d0a065b38a1509ad09ee0be879a84ef384c27b88b4823b0cc435f4005971a19245c6800501922df2002c60d000a13045c44005800a2e043d4811d000a2e045868b09130e2614306827716fa08845c4427796fa115c55a8b8f17122e3424b848f08361a3c398874517222e0c30d84b70b322e1413d830112320bfa08ec00503a62e045868b1116122e344c389850c1a19545be80c9170a01b40c582ff0d962e3c0c083411712245423d868f0ffe130420786c50e6223442ac8b910d2a105c25b853a800b))))) (q (q (q (ReplayFast.packedGroup 6 0x17c1a0847b08fa3b7c4168b671f961dbc3c18ecb0c1a26144c384410b36059c3f787450f4a0a746e0869503ea0c940c041f59a722df45bf81291a4e1d6c2d98e1d17220d1c7d58edf1e6206740e585b903ae05a445186531da603340568ee71e361a4c79e868883bf0a045c0418582d2072a0c0c42711d905fe1da84990859025e4518edf1e62059c3f7836b1da61f64061406d9702025c03680b28267106c398411b96ce032446e860d0e3a2e22059cb67143e193c29e86fd007101b65c48b810f5a025c0368b91171a22fc05984d881731cbc3d240b396ce1eb405c8b8f014a20b45be88bf019202cc3708299079e01fc04c8b8b03e62cac42f821081672d9c02987ad01722e3c2c782cd02fa1a9c3558b7d08f620b445f80c903fe1dfc10185a70f4a0d6419c86490c7e02cc5c583b5062a085c03f8627006e0fc43298132816720b45b38b2b0422231417d886c80db349c2e38097171a0e5430086a10d4e2d9c5c087ad01723e645c788bf16fa20b4709827709ee193c26c87050e221bf46a78d371d960c4470e88db1b5602cc595821100da1b0438b85c3039a1eac1e48449100501b604b8b7d1a4e2e345c08b670f5a02e45c78f991c26193c3828d4f0e2234dc76585c7072a180413b84f70622387446d8dab016601b414f8097171a2e445c08b6700a61eb445f84d908ae349c2e386ab072a180413b84f71c26193c3828d4f0e2234dc1888e1d11b62adc46c8c2708c61a9c4168b7d01922cac1088b3b00da0a542a2889304061d2c17d818110b21dfc42987a504b2265c4cd89550afe15941c940b388fa1a2c7ac8b91068e3f2c7988b8b1e3a0e041da836b0b4a17cc03c84071e7a3d443c087290dda3fcc324861b096e1a3c0d4406d917e1eb426c8b67105a2cac1088dab16fa11f4765868b0c9e1c4469b87051a9e02e47ac86a108f603246938fcb0c820ce476f83590fde1e944ae89571dea233403686d705461694769406d917e20b4798806d0d961b4c12c86d5108e15e47f980050b86061428287aa80db2cac45f882d1e620dc40d885791fe60014036817f03ea1eaa04bc0b3012e2e045be87ad0c1a2dfc5b38b8d093202f413a8b8b08f20a94264409796ce014c5c88b8d17021eb405c8b8f16fe12640598b7d017a046c35282d3012e03fc02f8125024e17c45c480bd171e11ec5c887ad093218345b3859b08da1b14265817906321684475829f053a18540d640b9956a285422b40b38166287c5b38b8d076e192438d40b397021eb45c88b7f00a620b45b38b7d076e0a845c684990d4a025c16980ff05022e3c2f8831316fe014c5be82d3105a0a845c884990d4a025c1408b8f0be203fc59586f1113a0e6c1cc82e1081a05cc0b4866f0b4e2e2423d846d0d8a056428980b908960eec05981df03350eee5be805305422dfc16980ff05c22e4414e80aa86272e2c1da847906260b842368b89065f0d645c78b910d8a132c0ac8169063a0f4c2d5431397160c4c21885c50fd9008e715832f1c5100860118021015d03ae07580f10cc9041608281070cc9006e00c801b015d0ede5c68b6716fa2dfc05e83b704ea0dfc5c543b796fa2e345bf80bd00a612641ce8b8f17221a9416985f1076e2e444168b2b113a1bc41cc840d09822e221dbc37f17150eb627984ef11f50e867658078873b2e041408b7d04422e221cacdab01c90e2e3e5819c84e7220c13943799bfa23221bbc8bd119e21fc003437181e2041c2e44047808e239a08ac11516fd0da6450808884bf381c12f435b90263c92191ced31e7a3b9c34443118b6636aa054cb89069a0e7405442a392ae257c15142ff89ee236a00bcd37116637f44244015802e005436288ac85d321a4386418991ea062401b42e796ce0f7450f80e90c1a262c107846f05cb0d540c4425d92aa0972151cef505450b065c584850106091a158cecb056101e6769807880732b3401c42b185620ae4368884885633b2c5c48ee7057221a43ed884883272e3c25e8b890b120d540c9413d909a2282088c13d022214ca13dcb910c4609ea152cb8d09322d9c15086f30fee1cc213ac2750a490a8e76f87d884eb2d9c00285cc80f31a6c03c426f878e01aa12fc8b9113509764ad8ef51dbe22c212bcb8b062a17fc1f9424797160c542ff83ea847b161c2d686cb05e106261ac8acd1541007600e801b16fe0b8405e818884230f7c0028b1e81033d147a386fb13d202020ccc0710331030e7d586d701863cf41c085f91ea2101c3c08210845f2dfc24c8820844f0be41da843284172e4425b839a84030f6c5c441ed80a60e820e2c6390a0106b6055839b0395069e5bf84990ec1068e3cf87ce8333153c13787550a25064e5c48b8f171617fc23b84a482570ff433641199daa12b2077c27111b20a8a076c48506d1035e1dd83b6817702ec37440d19f7629ec7de40af8fce2e22056c8cd00ee14a2054c47b06ed028e18a83570d6d027e3a08b8c812336fc17f4079915e1a4c03bc8071dcd01d631d88bf054901ce2a5893a80bf2dfc091891680a32944407403987921e92018c34d171100be1e6802f17220ed45c583d1170a2cac371402f876a2e2c1e683d1079e0f2c02884a1065a16a404882d301aa1b840188b8f142a2c9c01c868d0c7a1a0402f817d02f20d6c11d8395067202a4017405f81220b4c1e583cf0dc2) (q (ReplayFast.packedGroup 6 0x2df4009800f171a125449b80c90635003e5c58b7d0026003c13d8b8f105a2d9c5c6803f107202ca01fc3cd07a218f2009c01317022df4039402d8fea2e3200ecb8d017a1bca009cb890026013c0078b8105022e3c5be8485171a0ed400e87010172011a00ecb670f5a0a045c788bf003a163c26c401d805a2d9c3d68281171e0c5403f801d172202943708485059a188c0be882d072e00fc18a87ad099602ac329403f807e012c015403f9722029437083150c4616ac1d88373060e1b1401f81ac81571b1435b402d96ce1eb41408b8f062a01fc24288bf005a163c26c402d96ce0a045c7801d105a0e5c025801d1722029437082cd02fa081c1018695172202943708623072e205c1b987a5060e1b140168a2f0359012e32f831706f500765c880a50dc2188c01a803b0ca609fc36481ac80272e240278b8105022e3c5c6847716fe12645c8800f01360ed431187e90f5a2d9c5be801d022a02f42f583c7009611b419780130a2d013e5c08b8b001e013c05c8b8916fe2df45c088bf105a2e2c0278b8d0192003c166809b12820494306849917220cac2158493022a012c1408b8f0c4617ac0be84c1015628bc33781690b4e225c0cc86c90e0d02ae5be8b8b009e2e343068b81117e20b45b380c916fe126407a800f17220cac08a804b0c4617ac04d8281171e2cac10887a50d2a05a432980aa81731eb445f84d916ce20b44c28b2b04221eb445f88a710da0bec3d540ab90be1b240f9404f97022e2c007804f008e2e22027cd270b8e34e45be875b0c022dfc094800f01362e041408b8f17162e4444e879d068e3e6478d8fab1dbe2d9c7e58f3117123b2c23e8dab0b66137c5c680a5019204540d384990096075c482816903fa07c46e0828f05fe1a2c1b58f59009e11ec18f864501560372027cff3009e0e84191404796ce2df41408b8f105a011c3d688bf09b1011e5c6847b172202942f2889d0c4605f43c18893079a1dac05c86950a8613f40aa804681eb0f5c220402f86b20f5c18f400f801e03d4017800f1072027c5c440f596ce09d45c5883916fa2e3401884950635030e5c884bb127500be5c0800f17162cac4168b6716fa030c5be8b8b16562e443d688bf105a2d9c017864f09b22e3437f80310ede025c24a84650f361f042a2402f96fa2dfc41c8b8d005e1c745c440c3971e28540c58b89162a208c5c640b38e3a2e22007c00f17022df4039cb8d159a2d9c50f87a504ea2e2c06480b30de62dfa036c7fb03e9003e5c88edf09ee384c5b38fcb1e622df42e3800f00da2e2c78e8381170222fc3d6828109b2115c5c68f59171e3e641da8479068e2e24765870108fa37f405f82771b5603947038e1d11b6059c3f7836b0be6101c0398ab1156e22fc46c882d020a03ac3a983f90ae6135411e8b3b1682140c3e4824d06ed01ce4578f3d1ea21e0439486ed1fe61924347859c80db003c5be8b9100da20b45b38b2b171a2e0445f87ad0c9e0a0406484d908ae1bfc5c78211012e2adc5588b8908f602940618073050e0a6437080f5011a00ec2e1818080e72df40078b8d17022d9c45f87ad09b22e2423d8b2b012e0a045c780c9172206140cd82b3056e0a2414180b909821ffc0468695092e123c1ab86c50ca601ca0cdcb7d171a2d9c3d6882d117e136432786ff1656084404b85c316ce2e2423d8281171e20b40648b910a8a231405c84c10ffe1a3c25b80c103861a5424b848f055e1b142fd82c300e506165be800f171a2e045b388bf0f5a13645c4847b08ae0f4c5958097105a08445c8876f05022e3c32786ff019201b40c282b3056e0a2414185c30172106c26088c503021a542518497091e12dc0e1854b05ea0aec1d786ac830b2df40078b8d17022d9c3d6882d117e032426c864f0dfe2cac10880971712030c23d845715622adc03680f50076170c0c0cb67165620b45c8876f05022e3c2a288c5017212dc1058695030903d65be847b16ce20b459588bf0f5a1364108864f0dfe032407a86b303021d2c17d885910a506064168b2b04222d0404b85450982128c283885d0d3e1cec1c640c3917e20b442085c30a89025e1e683d107d1003e5c48b7f16fa2e445c6834103be2e3c052800f053e06bc3c3400f96fa2dfc5c680bd05a62e4424c81df171e02941a38f9900be0d0423e8d270b8e34e43ad860104ee04a427b8e131f963cc40078b7f171a2df405e84990e2a077c5c88b8f068e3e6423e8d270b8e34e43ad860104ee04a476f84f71c262d9c7e58f311eb21dc47f98dab0b66387446d80c316fe2e345be80bd09321c540ef8b8106822e3c5c880a516ce20b416985f1117e2cac6d58181145e384c69c81291a4e171c3ad85b31c3a1dc47f98f591f3211f4300827709ee3f2c0b981691d96066c46d8b91068e0ed478d8dfd0e2e16dc1fc80968337130414e80ab038e235419081e704d20b8c396819a818702bc2f78ecb0fde233406188691dce3b4c4518dfd0b6d003e5c58f1d070237f47038e1d11b636ac2db88a30bd20e841b58f3d0be63d441488253001e1f8a129cff30dda1ca47ac878082b32e3c5c58315076a029423d85cf11f6194c0e381590a2507d676a8ee704a5003e00785ec8303349c2e38b7d1a721d6c300827709ee384c5bf81290b66387446d87711fe63d645958b8d017a0b4c5c884990e2a077c5c785f11f32) (ReplayFast.packedGroup 6 0x1a9c3b44007916e07342db81430d761fec4978977029e053440e8f3100ee01cc0038f27080e1e041f08f3902be1bac7ce818906da13747df8faf0c5e3ea4315811f0b95079e01f812b001e2e3c3aa8b31156a2e2412c8b8f156a28345c688370c9203242cc863b060606a61f282d8800f234c003412b9716079c5c5812b0bae0ee45178b890e66020c01f81a9098a130c12b41a9971e2ad40b58a690351095e5c6864906c904ae5c5803f143e04ac5c78ab502d629a40f381a997162e2401f8acd104a287c1dc8219171a1fc4110883701920d643d286c716c22d74439845882572e2c1dc8b89090a095c1dc8b8d106e192409581a884eb220c366850684cf12ac127c3a10f3108c60a8850683b7110c0ed83e084471b14372420f85ee083a10dc2310399082e10a8daa83bb36ac07240a78c76086a01fc26704ea2cac002800f171a192406485990432209436080a717122e3432483cd0192130424b848f0ffe0d642cc82b3056e2e4430d84b70416157c12785950a96002c15d827101de1684337822302d2077401f828103950a0e2ab86cb00d60fc2053c825165618ec5c780a70eaa2ad41f2825905b10a061d5853e84cf2e343248275079a2e2c336800f0c9203242cc82b7091e2e4424b82b3079a2e2c2ce8b8f16522ad450a87550a6e155c1d9825508f2099c3b1806b0d96175c1f5427b9f9612aa13acb8d079a1a3c5c442699e8e06c44cb873e84cf2e2c23c83cd001e032432485990b3a2e3c5948a150ec61d0c36588f884c7234c4728b9e84b32e3c50b84f8828b05142b942538e9a37020eccdc115ae240a010c8690042076206ec2cd171a192406480dd066a088c0d982ea84a33c94693806c848f384c0fa806d0ff61d6433c80811091037632482cd0446037211ec47b0d8a11c2111c1af04820aaa0cccb810eaa2cc4240819884332e243b88b7e809f1bac1b38381009e172a107c881104d06665c082d9156a06620c2c757015905260a48184840f113c2288b9c84071bac34341fd956a0f4c135406d84c2381c70988b909ee16dc03641f38eca068a0e4c1c903c907c679c80eb105d066e30f819a83271ff40c941ef81060b720efcf250359074e08d828d03930d1430f815f068e3ea20e2cecb0d1506b60ac8f39080e055430b8781034f04743fe81e503273f0c0c941a3880e1e0430b87fd033704747e1828d032712ac08d4189895e3ed20afc7290c31056679e85fc82ab3cf47a9413384c61762090c2630ba104767f984b282373fcc15f40e9835a2e42028c30500a1011616d80448097012c5c640c38b762e2a023c0471719018659485be8023068c5c1400d801a004202fc6510f4d005607285b2801f005402f8a1f16ce003c41680e907ba262c5a182190a1a2e2c10787bb0fe62e24164835f0e62100407a405f971a017c00a8b8117220e7400780c280bf017c5bf8060822b0ebc5c440858786021205ec2b70a96165428c405f801e00543bc805f171a0ed45c5405f971a017c5bf80bd113200545c8839d171e2e3402f800f0ef22e2c5bf8b8906820214329831508f202f4380862306fe09fc14f829d0359017e00a8b67105a003c5a3805f11b21b9c43b81150432287c1ee80e90e4a21144c5820f034d04565c8805f001e00545c6839d1702030e3bc8b8b171e2e2418a8479168e2d9c41688bf0f5a193c26c86ff0f761afc316858f023a23ec0e986c505be189c329405f96fe01845c48b91171a2dfc05e800f002a1de45c5847916ce0e745c783b50e021cf424c802d014a1bcc1ab82d3053e0a742f8805f019a056432981c70f0a030c0d689c5137e1a54212812080c30054007882d171a1de45c58479073a287c5b380e907ba262c1078b470f762e3c5c58923171a2e2417383150b1e01840c484d30aaa143c2bd872d0f7a1cd2073c5a302350056007801501ce2e043d688bf16ce136439340e7971a19245bf8b89171a11ec4524015873a2e3c00781df17122e0400a8b8b0bfe2e341e084790c92193c0648251033611ac37f86fd03a607244c480e6802b2dfc5c680bd073a2e2c1e08b810f5a064c0ef8133073a2e3c5c884b7103e2e245bf8b8d017a2e2c23c83c1048e1b2c0c983150eba17fc5c087ad0c9219b43f882d30d1e0d0423a85f5002a066c387849f0c1e1b840aa815f038a04543bd86f48267192409941e78bbe2e32073c92901ce10041f941df971a19441ce8b8f17160f0423c800f019211ac5c4840104ad07664348223020a146c39541c38d2a081a0d3c7ab114d066e5c583c106a60b041b24199828e058c29881cc81a3052c06881d9061506160a7853280bb0174318400f801e2e3432685e516fa19c45c4418197160c3426783fb07e5049642f87a0823f099c2ce411b8b12161208ac67b11bd03b628f805c808b026c0918045017a126408f40cb94a6050a060c0ed07d102e60bc81ee81672e3405e837e8157370406540818da21f741c540739e6218d40398f3c80ef3cc42fe85f31e7a0e0478d807880e71b5c03b870c809f3b2c5c48edf0101012e23d802c808f12643c4403f8c920f343ff80c10d8900c67dd8fbd0296178c53d88830da61b6c28e824d0add004e17d8308801f004c0078b8d092a0ed40188b8912721332017c7411711003e5c58013001e2e345be8b81092a2b3450f8b670f4a046c064802e801f))) (q (ReplayFast.packedGroup 6 0x384c0038a151f32287c7d5800f171a032438e8edf1eb211f46d582151c7e21045bf8d371bfa098405f86b11c0e349c43888b90d161fbc769818503463b9c0104015971206bc0d98007000206dc0da8b81002a00b40d781b3000e06dc0da80ad171a08ec064871d159a11ec59584d716c22d74288805f09922dfc25188250dc6119c4d18506815b1cc44a7895110c100b678d827f0e62253c4a88860802b2e2400781af03662e3411d80c90e3a3b7c23d8f59000e0004595847d1d9606d47e58be3036e36ac10a8b811c7e2e447d58347014a1b840e880c11e36026470988250ef23cc410c821108ae0fa43b78b3b16822ad455b8ab1130a0e6c7cc81cb06b2254420d802d0b820a5c5bf8d371b82349c046873904c200540ce860109be22e470e85b910e23b4c1d0816705721fbc05681de8397001c0078b8117c606cc0008b8d17222e2405286e10132209459581b5036e06bc7658fab068e030478d82190ede0e6c3d2869502d2003c0da8001000e2cac1f48b89035e06cc5c6823b01921c745c081b708ae2ad47cc8ab1156e20941088b411dbe11ec7ac847d1d963f2c71f8193052e0a1404681cb000600ec13486b303b909fe5c48b8d0476003c064871d159a11ec7ac847d1d963f2c6d58215170238fc26b8b6116ba144402f833909822dfc69b84210d8a128c1308f990c0237f435888710d160dac0f380d90d96099a0d1ced300ee01cc0d1426788ce1e820f3c00f1c7e36ac13082150c0237f435888711c0e2b3476f800716562e0470988b9104a1b8c3bc84671da60e8403b8f310a0e3b9c20389971a4e3d1c01081e6832738fc6d582151bfa02fc13b8871170221045bf8d370326095e1308e0684332e3411d80c908f63f2c6d58215170238fc26b8b6116ba144402f8b7f1a6e116c6fe8261017e1ac470388710325026604c80d90c4605f4364893c832711f4345836b171a032438e8edf0fde3d645958e3f117220943bc8ed3074201dc38b8f311dce064c0c58f99080e066c3fe87810d3a01cc37d834883273d64402800b11a60f84063869d10d20862060cb81001e06d40db8b89035e06cc5c6823b01921c74003800117220294370808300fe3b2c7d583470182062c4ce89a31332064c7cc83811dbe3d6423e8fcb1c7e07764128b2b0ef23cc46d58215170237f438b873f017e199413b85ef10e207743f78e07119a22e42f98ed3044b101c773861710d2053e08e8073029d064e412821f171a08ec064847b1656135c5b08b5d0a22017c264833916fe116c251848f092e1c5c3d0873f0d3e108c2b2873b01f21dd41b7863b056e0acc2a58514818301fc3bc8f31104a13dc7098381171a08ec064871d1dbe11ec7ac847d1f9636ac10a8b811c7e0304402889316c22d74288805f00162dfc69b845b11a637f439c8261018e02fc3588e070bde21c445c8d270fde3b4c03685b7119a01cc3fd85f30f02207423f8f27113e066a000c001171903f650a8f991b5608546fe80bf1d9609dc438868b06d617cc203861701ca03d608e8e0703ca22e4133811a81af22bc45c88ab0359030604180c08003064c00780c9000e2e045c48b8b043e06cc0d780d7036a3f2c71f8001143e2e441a3827f11f6020c30386b5044a3c7423e8ecb1b5608546fe80bf171601fc13b88710d160dac264824f052e3cc4205833e80032e245c58485036606bc0648b81043e06dc0da825701ea2b340e9807f0dc21b1400083390ca21e944a887bf0baa2d1207acb8b043e095c30380c9090a06cc0d780d70e0206d45c8827f01061ad4412822501ea13243288297050a190c2e987a5067e1a54201816907321f7c07e41d3801e03245c58b89013e2b3476f8f591b5608546fe80bf090a035c1c08f1d000e11f47658fcb170238fc7098277104a2d1443887b70d16135c288805f06d60ce45bf8d37083e1b141308f990106381c35a88b903a618b420084d70991074e03b8ed307423cc42038ee70d3a1e0413e8f2503a509f67658d27004103f609780fc844b06cc0d78b8b01ae020c35a8b91090a1c04064822483272e3c5948b81156a28543aa853701922e245c5821f090a06cc0d780d7036e06d422b84d700be0ce421083530d8a15d4566808303260fc417c856b00760b2a127cb8b070217cc6d582151bfa02fc13b8871142a3e6450f8fab18ca3c747ac84070c2e04740f280e50236381c25588b9049d095e0648b8b090a06cc0d780d711f61b8436281810635089624b83ff00d60cfc2a7812f04fa1f7c07e421f84aa0c545c787551652157210ccf2504171e0479c820788fe1bac445819a83cf1a74792878103a73ce43758f9d03120db425581d283272e440b985610631053e0f287810325053608d81e4828736ac477412b9baa375c112819d043e081a08fc88b08fe066a003c007170102de27b8e130c523ce440e8f310ff61a4405b40dd82e6153c2a3403f89461322010cedf001e38fc01040079712003c06e8b89001e082c095803f03ce2e346fe80bf04ee13dc70981331c7e21c415a8b2b104a1c5c1e680c9168a287c1088b5d16c2192c7ac80050432088441b8771104611ec3ff84c11f96166469b8edf038a017c1a983570946123c24b863b056e0acc3608acd08ce08246d586651d961e8422c8d2704c21fbc3678f991c0e233445c8ed31dce21a400385b50cb6) (q (ReplayFast.packedGroup 6 0x23ec21c84350256085c0588dc10cc6381c45c83a10bf203d47988405080210241cc831b0882152436287a50cf6061c0e140c1800e11f40078e3f1b5608546fe80bf04ee21c40e28b8b076a08847e58f59009e03240008b8100aa02cc264841b091e125c3d2820115ae3cc46e081ca817b0f543b78f31073617cc0ce80af0f4a00745bf8d3704c2381c45c83a11da61a74773878108fe185c08e81e5023612ac7e1888b0dd63ce47928d270041004e42f886d0026141a015c69515ae00aa05bcb910c4605f4337800f019211ec069863f0c860b345c583b503be02943a4835f02de0acc0de8235060e1b24162804304dd02be05f827710e21fbc5c883471f561a5456b81691b8202bc33188af1c0e1a7445c87811da611fc773861710d2047479281e51e72080c08d40b18f46115c28581fc809f3b2c23d800708fa003c06480011b5608545c08e3f09ae2d845ae83390ce23d6406983591f9637f405f827710e207140278acd01622cac04586e31f320f442cd84c116fe34dc251826713463c6c1b581e681632b34003847d001e38fc00080c908f6135c0698dab042a0ce46fe80bf04ee21c40e28e130ce23f2c1ac8f5900aa18dc5ae8b611d963b7c5c08b8b1e3a077c1c0821f076a02cc264836b16fe34dc251848f092e09842338e0711720e8476985f91dce02dc00780c9000e135c5c584c9092e123c1da847b03be0ce41ac80550c6e02f457985070d961b6435a8607016210dc1fd83fd0a96037c10b85950b4214fc06e8808817b1b8c005835f04e210e405e82a6816f3ea40608af30a0e1b2c13e86d90d6a3c9430380b10eca082409583a90f0202dc10340c181922e2c2648497091e02cc5bf83b508f60ce41ac86e300161d241af80ef11f610e4362859500ce131a027cedf1d96003c71f8001019211ec00384d701a636ac10a83391bfa02fc13b88710fde11f40e286711f960d647ac863716ba2d845c08b911f560d1c0ec8b2b0ef21c5c02783d10b36062c4c389851a6e3e6416c826108b6381c0c988b91e363b4c0c281a313463b9c39f8222809f001c0078001019211ec26b80d303b21de47988b2b17220d1c7d58edf1d9638fc6d582151bfa02fc13b88710fde11f40e284f71c2619c47e58f5900aa18dc5ae8b61022e2c5c40281310d2a16842d38bdb009e38fc6d582151bfa02fc13b88710fde032423d833906b20ed4059800b16fe09c446982a7018e233410c404f9e360dac06082d303f6078c69b88b31baa0984426884911721fec769807703ea3c940398f390f02013c08f40c197022cac38b87791e622e441a38fab1c7e36ac10a8dfd017e09dc43887ef019219c47e5847b06720d647ac82a7018218ec15b86c10a9e110c33281f70be622bc193869d0f0211fc0cd87fd1f320f640d48420826305a4798800716562e441a38fab001e032423d80d30ce23f2c19c835706b23d6431b8edf08fa36ac10a8e3f022e2c5c1cd8131018209c4169800b1a6e0ed411d82611e3605e4300853b1bfa09dc1fb8e0710e23d1445c81c507420dac2fc869d0f0211fc0cd888b0dd6094479c42238cca21a2060cf31165603243388fcb1eb211f46d582151c7e0a9c6fe86c1017e0e9438f82770bde21c43f788cd0be6086478d88af0d3a1e0423f819b11161bac0608f38843338fc6d582151bfa02fc13b88710fde13dc06486711f9611ec19c83591eb22e041da80b300162dfc69b88e310aa09846e084591c0e22cc6938f991172091c0d141d997220d1c7d58007001e032426b86711f9611ec19c83590002034c7ac805508fa36ac10a8b811c7e2e2c78e8381076a02cc2648dfd1a6e123c24b80bf04c209dc7038871117207141d0836b0bf20804798869d0f0211fc0cd87fd1f3207640e5420197221064200841d0732120c2a541df97160ed438040d386720c1c06940f5817e09dc4388b8b07023c743a48b2902763e640ce84070cc6185c07a41cb97220d1c7d58dab042a34dc130860104ee21c445984f71dbe2e045c58f1d07020dac6fe85f31c0e22e41d0869d0f0211fc0cd888b0dd63ce47928d27048d05ee063888f0cc9002659f8008829f088c0e340cd9b560392056c8250ef22d1c1ea87bb1716020c178408d96861f844bf8b8b1312262c16c860d019214f447e873480ab0acc2fb403584ae22e200ac1c7006a0ec422b40019702001c00781b5036e06bc0d98b8900022cac00a8b8f0eaa285455a818b0ebe2e34064823b08f6115c26b8b610a22017c19c84c116fe116c36284a3104a15ac18188050d7a002c38b86c700aa0bdc42a804d0082162c10085350faa26a439d817b0f6100b60d98be3014a026437040158002001c5c4847d1d96003c0da8fcb03662f8c0d78b811c7e2e347ac80c904761c7400a8a1f17220d1c05286e101321de40168297011a053c5c48b8d000e005450f8b91014a1b840d781b3047603245f181b51f963b2c1a38b81000202643bc802d052e023450a8f991f56319438e8f59019a2dfc69b8d271dbe003c71f8dab042a0984300827710e21fbc003847d0d1620947098b2b170237f438b8e0707f222e446680ac829f3c6c3bc8f31104a28547cc8a1f1f56319476f8b2b1d962e246d58215170237f438b80bf07f209dc2f7887106d61fbc45781ad01833c94072825e815b3b4c03b8ee7080e008430b814e805b) (ReplayFast.packedGroup 6 0x3c1668b9102fa188c015863f0c86032459580e7014a28b45158c6508f6209400f80351632261c22483c9039e2a9404c86c9038e2adc0de80e902ee18ec1598003007622643968337088a1b2c07c8135005205842c985af0cd5019e5c883d104761bc405c4045943e2e440be8623059a2cac5168c65104a00d458c8449039e026436481c7037a09940bb863b110e206a01ac2cd1656217c3d086cb0d9e036406381f8803f209459587af05b2112436781250d79006600380170ef23cc441284f71c263b7c595800f0026287c5c880e71f960d1c50a8f991f56319423e8dab042a2e0471f8f59008a006400f81d50df61d646fe80bf04ee21c476581c50fde00d407e8f1b13461e8439f8887074a02d44668d371a4e01b42db86d70ff622a40d640359dbe36ac10a8dfd017e09dc43887ef0ef23cc44128b2b1702201437886bd1682012446685f3080e185c08e81e5023612ac7e187fd0f021a7445786d71e3621a40bf8ee71a6e00d476940459eb2001c00b8779104a3b7c595800f0026287c5c880e71f960d1c50a8f991f56319423e8dab042a2e0471f8ecb1bfa1c5c05f83f904ee17bc4388067008901267798ef512f202c2022cedf0fde20945958dfd0e2e381c1fc88b9119a3b4c03b8224802f004c50f847b1716077c0228495069a005a022c001000e004c50f800f00920b3423d81df1722188c0be802b0f3a067476f8dab042a37f405f8b8b07023c740738fcb068e28547cc8fab145a319423e8e3f1eb201145bf8d3704c21ac47038871038a0dac0468ecb0fde01ac79885f3080e185c08e81e5023612ac7e187fd0f021a741d088af06d2041428d8d2703d5023678e800708fa003c71f8dfd1b56085405f80010026287c02480451a6e09843588871038a0dac7038b7f08f62e045c5821f016e3d645c881df0f3a067476f838101ce3f2c1a38a151f323eac6328ecb0fde02340038776811b3cc42f984070c2e04740f2811b09563f0c3fe87810d3a0e844578369020a146c69381ea80d70cc44e2867c808b2e2c03f8b910c4611ec0ef80c91242011418380e90d89019e6d580e4809f3b2c6d582151bfa02fc13b88711c263b7c5c086631c0e22e41d08ed30d3a0a4430b811d03ca046c2558fc30ffa230c79c8f2511de0ac2024cf1d000e11f40078e3f1b5608546fe80bf04ee21c40e2836b17160e040098a1f1722039c7e583471f5631947ac8049009e3b2c57f8dab042a02fc13b8871104a384c76f8a151f32287c7d58c651702271c0668e0711720e8476985f91dce101c30b811d03ca046c2558fc30ffa1e043b28f2510d20ac40758105028615cc129404f9e6203f2024cf1d000e11f40078e3f1b5608546fe80bf04ee21c40e2836b104a004c50f8b9101ce3f2c1a3808d1d962e2c1da8b81043e11ec0ef8013143e2e4450a80c90e920d7c21c843500d611ec0ef8749027606745c583b5000e0d7c21a84391702087c47d8f591e3a11f40078e3f1b5608546fe80bf04ee21c40e2836b1dbe0e040098a1f1722039c7e583471f56319450a80c900020d643628179009210d421c8b9108f6032424b845d07fa0154337830107cd012626486430c7e012421a8439143e2e442028409073219bc1e3812f009d012679885f3015e03d46e087a3154a0e8c3bd8067009101ae18d833906fa125c035863f0b1a0f1c097803b01f502362748f31049d013e01d80fa809319ec18081bc8027004c064804916561c743208651012d0126064809f1715005e5c8832d0b5205a4024854d061d004e027847b01922e041108013159a1e941ac894f12a20ce43df8685019211ec5c0804f0442004c56687a506b20ce431f8643129e25440008b8b0636005c5c5807f059a123c25183b5000e087c3df87a506b211ec0648b450a7a0cec4848b1b0f6e043c1af818103fa09ac21c8217155216342ca8301055a08d4125814f05e6014c09c40179e3a001c23e800f1c7e37f46d58215017e2e04027822100262b343d28b8b003a34dc13086b110e207141b58e0716fe0ed41c0847b03be03241ac83390c7e190c4a789510f7e3f2c7ac8ecb1dbe384c04688b9168a1da479883a11da601dc4848b1b06861a747cc835f1b821e04148812b002e0ae406bcf251e721bac7ce818906da12ac08d81c88027003c027800700022e045c880a50026035c003801316562e441a38fab001e08847e58f59009e3b2c76f847d1b5608545c08e3f104a0fa43bc8b1b0316261c4c28f3116822cec7cc82d908ae2ac406e8b81009e003c1108013000e2cac1f489a30702062c7cc8b91068e3eac7e58f591d963b7c23e8e3f03b9037678d80bd0c0209dc43881c50fde0dac06040d7859a2cac41283e91636217c43687a105f61b2c22480d9018f073c36481c7037a05dc31d872d11e503064128b2b1bfa1c5c70380b101ad02f66d580e481631d4c107866480272e44110804f08f6001c0008b811716077c10f80b1059a188c0be80b700561e944a789510f7e2c5458d8012816336ac10a8dfd017e2e2c1c0847b03be3c745c883471f56003c1108fcb1eb2013c7658edf000e11f45c08e3f1c2609dc4128871038a0dac05e800f018218fc3218f1d000e11f471f8dab042a37f405f827710e207141b58b8b076a2e0410f838108f6077c5c883471f5608847e58f59009e0324000874906be)))) (q (q (ReplayFast.packedGroup 6 0x2e0455a8b290eaa003c5c680c909ae2e440008a2f00622e2423d8041171a01545c4847b001e032426b80d3170200b45c44041922600a405381b30d8e1b24183807d06b900c60068007165200045178b1703820c145c08ab50eaa3b7c0078b8d01923d645ae8b6109ae3eac5c88dab042a38fc70987771e6201045c4847d08f6088419c8fcb1bfa1c5c389835900f60d5c05f80491a4e2a9c22d82770bde039456b83e110e2381c6e088b911de08fc0c285f3009e3e5c4898303005223847658943035e1b844248ed300b6013428882b9121a2dfc0d18fbb01da00c2020c00d17022ad45948755001e2e3406484d7172200045178b8b08f20ed42c1866d00f615d40208b91097613bc27980448083244c3a18029014e0954370808301ee1c0c1f8806305f20fec020405597022ad45948755001e2e3406484d7000228bc5c58055000e2e345c58479165200045178b17170213bc279885f1262141a02ac9130052029c0d781b30d8e1a0c11b810880a32e2c0d986e105ae23ea027c215017e09dc43880e51c0e22e411f8b8d019211ec19c835704423f2c27b8e131eb23eac5c884bb09de0d1c329851104762dfc69b873900da1b5c34e878108fe066c44586eb1e723c947938f1b0452020c1fa878d010101060b98050801b2e0455a8b8d09ae3eac5c88001145e05ac25a84bb09720104166800d0c1a062c1d68365171100360008b81156a28bc0b584f309de2ca43aa8a491f7a2e3406484d7171211ec00683390f5e1ea436281d10aee0112006c007001e2e3406484d7000228bc6d58b811c7e11ec19c86c506ae0032020c00117022ad4517816b09e62e4425c84ef1652003c5c680c909ae0104306818b11f62e2c3708479006901065c8800117022ad4517816b09d613cc25c84ef09762ca43aa8a49001e2e3406484d70082001c5948001145e2c5c5c08ab502d613cc5c884b909de12ec25a875514923ef40078b8d0192135c7d58dab1c7e06dc0d986e1001a1b244a188f280830a9c31d845902c6010454e8a93009e19740cb81a105b22e244b381d100a6053a027ca93153a2e3406484d717022ad43aa8573022205244b289670946063c26481991715010630886cb0c7604dc29681470082073448884ff17162e241ba83eb07861b12022cb8d17160ed447d8365171100d615383eb0d96184200cc0a31711003610a8dfd017e04845948b171f962ad43aa8edf171a03247ac8b5d16c2135c709827709ee1ddc59d88711e620ad40e2823b083623ec553845b17121c5c389804912222b5c4208ecb11c20f8419e8d271b822dfc69b87ef0e320a2c25488cd00da16f476a85f300e63c9c1054001970200040068b8f142a2ad459487550a6e06943af8019000e2ca43aa800f104a1b8c5a2808b0c1a06444848b8d1716135c5b08b5d019211e433683c50056017c2518271059a0b4c5668b7f08ce0874065887880332e3401a80c90c1a006438e8b8880330064003800d171e28542348825001e03245948b810eaa1d7c01a8191156a069429b8001008a0b3442f802b0a0e19340a88054808b00345c78007170200d40c58b8b00322ca450a882507aa0e047988ab50eaa14dc7ac8479001e032478e875f032218347d581a51f2e36ac10a8e3f008a09c41698b7f1a6e0984300821304ee21c40e2836b0be62e243c782c912363f2c22b849d0f461ea416c8dc102a6055c0a88171070a184412d863304e623842f1804e80ab0b6422b40459c263b7c00c8007001a2e3c5948a15104a0f545c08ab50eaa14dc23481c1168213dc01a818b171611e400780c91e3a1d7c0c88fab172206947cb80011b56085471f802b0c9a190c31f8fcb08ae1e8c16c8dc102a218446fe858b04ea1cdc39f80bf10fe238446382770cc623bc0bd88710426381c4248ecb038a22e43fd836b00ee3b4c1d08815103a0af4068812d0bc500d600c800d171e001c50a8b2907d100667d58b91001a001c5c78b2917021d5455a8a15034a14dc7cb80011b5608540078e3f09ae2d845ae8b8d1eb2032431b80191712062c12c847d08f62c5c76581c1006a001c3bc40359e620ce432080d304420d6476f8e131f9637f438b8713033213dc05f88e10092349c31d82770bde039415380bb10e2381c1388b7f1a6e1fbc45c800b119a01dc76983b5080e3b9c78d802100e63c940d187811e721c2c0a586af0ffa22dc19e83e10c3e27cc21186eb091219cc0554019801e135c0008b8d019218dc0068b8f16522e043aa875f156a28540d28537171611e401a860d15f6064423584a3008a00345c78b2917021d543af819115f6003c26b8001171a032431b8ab5142a069429b898b05b200645bf80290dce007a022c0b316fe00ac13882cd09aa19a40e681650a4e0ef44c8848d0f1d00d600784d7000218dc0068b8f16522e043aa875f04aa285455a8537171a2e2c23c80c900aa2e4426483b5091e125c02f800b04e20a9c15b82830c2100ae55a82a7005218440a882d88053029c153401f84e2051437c4019814e02ea006cb8d001a2e2200bcfcb0335004e5c5847903be241c48280810b9e0d3c4418749128d0036064847b0026287c00b8b2b00321254006834d104a019c2364019800e004c50f8b910032003c0008017014a2e0400f80930089007e0078001019211ec00c80d30026005c5c08007143e) (q (ReplayFast.packedGroup 6 0x15ec01283811e62003c31f864301923f2c10f8f1d08fa20947d58a2f1b56085471f83471bfa004c05f827710e207141b585f300523e640164031971e3e5c3aa8b29156a191c0d2875f08ae064416c81510c2228bc412864702a22ca43b783b507023cc476f8dfd04ea1cfc47086650bde0dac2f9802d1f76178c28f805c805b085405f827710e20e047ac84070c2e04740f2811b09563f0c3fe87810d3a0e8445c8e0704c2198c69b8dc112421e8c2854029982e12e425d8b8b076a03244128b2909de13d41d6805109a21b6432986c5042e20a402182d105f100962428825145e24741ea80ad168e2e3c00f86530fc2115c0e7836080432e345c5800f000e00045c8800d00420e047988b811e3a20947d58a2f1b56085471f80c9076a106c012800f01922e2c00380011722003401083b508363cc45c0847d145e36ac71f84b51f961e940248ad704ee370443881c517163d6405981ca804b2e3c7cb875516522ad43238537034a1d7c2ed83330322370401582d31a6e0984459860104ee21c4003847d038a0dac2f9800f1c7e3d6411084071f9637f40184021890a2094517891d015a2d1c5c78b8d0ca61eec06483570b0500365c680c909ae00343208b88801b2e24012800d171e003c5c680c909ae2e445c0847b004200b40694021800e11f40078e3f171a135c6fe8dab172200040068b8f009212ec064847b06720d5c2888d3704c21ac443881c51c0e2dfc01284b51f960d1c7cc8edf1eb23eac70988b90ef208fc0c28ecb03463b4c7738d27004100966d584d7172200040068b8f0972012425a8fcb068e12ec7cc8fab17160094306802900fe0d945c440299b562e2c003800f09ae02cc69b826107022e3423c80c90c1a11ac20d8b071e3a3d6410a8e3f04ee084c43881c506d600a45c580b316fe128c4e282c71b820112014cf310051012610a8dfd017d00964128b8d17162e44000800d171e12d47e58347097212ec7cc84d71f5636ac0128049076a01fc1b28b8880933c745c580071eb2003c26b82151c7e1ddc79880b3070234dc1308601042609dc43881c506d600a62f9840703361ff43c0869d06f20e82012c007171a2e2c5c88001001a2e3c25a8fcb068e3e6400780c909ae3eac5178dab170238fc3a4801f004a0b3401487a31b820112012cb8d171611e400780c909ae0124012810d01a62e22012cb8d170200045c8800d171e2e2c00f80248093001c5c08001172200345c784b51f960d1c7cc800f09ae3eac71f80490f46370402240499b56001c5c0800117222e340068b8f1716007c3a484b5068e3e6400780c909ae3eac5178e3f005100960be8b8d08f212e425a80c909ae28bc1da833900fe106c2ba86e10ca62a9c0128ad703fd011678e8dab042a37f405f82771c2613dc0998871056a07141b58b8b1eb22e345c080b30702004c69b86631166381c42488b90ff60e8476a88150bf23c940f9404192f2098a01acb8d11f60d92014cb8d171611e478e8fcb1eb208540ef83b5099202cc1c0813b033a106c69b8aa704c22b5c30082131b8209dc4598871109a071445c836b074217e4203819b0ffa1e0434e8f310802030c5c4401f89760f4c5c480a303de194a006c82517022ad45948755171a135c0008a2f00520b4c5bf800d0c1a062c57d8b8b006a11e4336898b0dce26243c582d9003e244c27784f308020fb2006c00f1c7e36ac10a8029059a0b4c69b82610426180413b8871038a2dfc7098be305860b540068b81156a001c59487551dbe2e340648f5916c2135c7d58b91000228bc58b8777060a07047988035171211ec11083391bfa1c5c3898fcb06ae381c6938049117208fc0c2804117122e3406484d708f60ce41ab83591dbe2d745b08b91097613bc275823b0ae213040ed84a30be601143d18a931b82013c0df8a77033d01165c680c909ae2e2423d833906b2088455a8edf16ba2d845178aa708b62b5c6e0804e80833e5c48982591d960664769863b00ea3b9c0378109009a008411d83db0e06068c22680ed1f7500d6798800f1c7e36ac10a8029059a0b4c69b82610426180413b8871038a0b0c0068007171a03247ac84d71f5600045c08b8b1e3a0ed42c1838106d615f42f98fcb006a2e345c583b5172212ec1d686c5171100d67cb8407006a1e8c6e088b31bfa00c201ac001145e001c5948b810e8609544898b8d17160ed426b866d091e03242c1857d00f611e455a8755014e1b1c03784db09c2138c0a08249048a01341f8890d0e0604fc17c403189ee384c70388b907421a743c087fd0c3e066c08e83ef051a212408d87fb09563b5440a882b1f8900a60068b2917021d540078b8d0192135c5c88001145e00c4306818b1716160c03d8029171611e406484bb09de13cc02880348053244c3a18191005204340154029800228bc5948b810e86064412a8913001e135c3068b8d0192062c5c585830cda11e455a87550052029c01386c703a201341f8878f094e10044c983bc806300345c08ab516521d540078b8d0192135c0008a2f0062043454e8a9305560a9c037863b0c2201045c487d108f60b6432e81830222052419c896506ae128c11d846a80832a4c54e800d17022ad45948755171a032426b8001145e2e2c0208b8d171611e4365800109de13cc30140419226060c088814912ca128c2644031801a) (ReplayFast.packedGroup 6 0x142036c0911b7e2e0c5c08dab0a4222cc2b640499dbe08fc024406b8eb61952033c13d01110136798838100920e7c02640499dbe012476586dc80873b7c41f8042806b00d42b14063880e1e0402a405b871e2e0a028c11906b5011e02386ef00a101563fe815f00aa016c0a640038006111a021cecb008501861c0804680bf15cc0e6876710f90176015878080b73f0c13d40559f960472028c52902b1013e1b58158809b23342f940498a5217ca023c5290bf1011642684de8087204c386404181e62df2004c9f9001100de4318226801b2cac412800c806b2d1c3f0803515ae20945a387e107aa26244c5810b097e19d4295872d00c100d630682c88067261c25f4031930e2192017ca150316191a016cb8d0c162f4404f402b9e620e0434e40298dbe220c3a6402787021d92012c30510e9006e79c801b105d00865c18ad70f4616c200fcb830136044c43688670525005650a8014803b2dfc16780d50711005655a87a31551004e5c683b5008d003e5c1877315b61aac4718292801b2d1c4bf8b18800f2e2c043843b07e10006007800700262cac0068001145e1b8c00e860d09ae1ffc5c4400f9712003c00680010afa2e045c680c906b228bc56687a509ae007c00a8f1b002611ec1ab830701a6038449681af04fe2e3a00fc013001a0004517801d171a135c064801f0c822e2200fc00f1b5600040038a2f001a004c00e84d716562e340248277042a384c27b81331c7e21c415a8b810dc603245ae8b610c1a3d640458f99171e15f47e58359002a3c6c0e2836b17123b2c42084c116fe34dc25181e6802b004c0068001145e0054012801d965620945a28210802b00042be8359000e004c595800d145e2e044128b450dc60f7c5c680210c1a261c4c289a309ae2d845ae84790e7a0b64566845b16fe21cc3d04013971600840038b8b00260d64012800d000228bc4a789510f7e00ac0038001145e003c5c5801306b200945c4894f12a21efc5c683b5019222540188f311b56085400e8d3704c218045bf8b8108fa00547e58ecb1eb23b7c1c08f1d001a38fc6fe86b110e207143f7836b0be6009c0148f99080e007a015cb8f16522c6c5a2401f80022e2c0098359171a0f5c0ef802b001e01fc71f8dab003a34dc13082150c022e246fe86b110e2001c5178025129e25443df83b5019222540188f31067218fc06d8945002a3f2c7658f5907023c740068b81168a0cec3b48b1b16462c941af8217003e2dfc457825d1de63bd43a980410a4d007e34e878102be04740f2811b09563f0c3fe8fa90a5e12e400f86e1124a1a62015cfbb10a2139401b4029945e2ca458d8b44804f098410a86010d6221c47038ecb1dbe384c45c8b450ed224241d08ed306863e6434e8dc1080e1e0445982b101ad009626b8605076a2e32010cb8d019200ba009c013171600340008a2f17022b343d2857d002b2e341da890080272e2c26b8b8d019211e400983b50ced004e5c58b8d08f2003c06484d70002004c03f8339004e034c5c44013801a2b345c58007171a11e400780c91eb22d745b084d71e3a00046d58215170238fc29e8381076a0ce405984c90afa2dfc69b84a3092e123c0248fcb04c2119c13b821310e207141b58b89043e0d5c6fe8e0711720e842fc8013159a01ac200835f0dc5004e798869d0f0211fc00980010afa001c4128b8d019200345c087551652108421f858b0dc61b1c0a8810905b20eb40c880c480272e3c7cc8015171a032426b8b8b08f20ce45c483571702087c2648497094600042be807b076a003451784bb0ca600d40e880830c0e074c16c83f1042e1e8c086892b0026081200acfa90ffa066c7dd8fbd087a139c2b4830111f60424363401380a60bba006c015000e2e3c594800d000228bc1f48b89002618345c680c90e3900560038015165600045c884bb09720efc009800d145e0fa4306871d171100565c580011722004c25d84b9077e027c5c44013971a001c0098b2b004200340008a2f1702005401080071702004c000800d004900565c787430316243c31e82fd10ca0f2400a4025972220945958a2f162a2c6c517886d10be0bec3d084490d96073c06c86528027004c5c44015801e1a3441980330bb9004e5c68013004200340648007171e2ca45c087550ebe2ad40008a2f034a14dc00782cd104a0fa4234819110be005422b81b50af600aa00ac23105b1004e5c68825001e00045c88021171600b469b8dab170228bc24284bb0972003425a807f0d8a00543d18dc111660e0478e800708fa38fc13082150c0237f43588871038a0dac703821f1f5600940098f3106d217cc1d0869d001e12e45c5807f0dc212ec1df84b51f960d1c24280071eb2034c3c086430c7e11fc01486171f32069a018c3d508020d7a016c0850682194a010cb89000e209476f800d1f562e440008a2f1b5608545c0800f1c7e11f40108b2b042202f43bc83e91eb22d0459d86011e62062c4c3898504ee08845c78f9905b221c47e5834708ae07145588ecb0fde00b45c0800f000e000451780210442003459583e91d962e440c58b8f068e3f2c7cc8f5908fa3b7c7d58e3f13460e040ee402d9e360dac0604021971a0004010857b1f962e2c242800717023c7423e8825001a3eac5c88a2f1b56003c71f80c9004a00c45c58007170200045c8800d0042))) (q (ReplayFast.packedGroup 6 0x3cc46df8dab042a148433186550f46001c23e8ecb001e2e04003800a801f384c13b84f701c601cc01081b11eb2003c3d1807b053600ca007ce3f10e21a2c00687e511de15b2006cedf0fde20947cc8b8f16561b74024840700aa1e0434e82e90e2e1992001cedf0fde3c6c79886dd0742011c20380550f021a74001801a801700045c186ab000a2e34326864915ae1e8c595882511c6038c03782930b221af442d898707920d2c3e687c9088900260038b8d000a192426b800c800f001c5c5802d1711001e0008b8315ae36fc0048d3900d602445bf8f1d17162e340028649171211f47658b910c9a135c0648b811b5614843d1821f002a22cc5c78f99008a002c5c880011706001426b8b8d0c9a192456b8b81002a2e3c1a38dbf001234e403580910a4236ac45980451f322e2c5c4821f0f463b7c5bf8f1d08fa11ec7658fab019213dc4128b47006a28bc1da86f3000e0d2c6fe87b5027a3d6449088db02ce1fbc0078b8f00322e240528b7f09320214311801d01361b2401e86c502da00da007ce13005221241fc88a3004d002e79883810de60d2c46b8dfd0f6a04f417f868b11d213dc0058e131092228c1d0802b052201547ac878080172e3c00c8b89014a2dfc24c80c9041a0214364803d001500265c680050c9a135c0008b8317021e8c0048e3f053613b437e8ad7093612fc3b6400980123b2c5c680050c9211f40008dbf170236ac10a884b0caa003c6fe86b110e21a2c5c185210c9a135c56b80151f323d64477805c801300045c1805f17122e340048b8b0192027a004cb8d000a19240008b83001e2e045c58b891722135c0648009104a238c01a8a2f0de600045c187a31016001426b8b8d0c9a2b5c4fb86ab1712087c23d8aa50ea2195c3da87cd0f9200ec0ea83c70a32058a004c00117022e0c3d186ab13ee2e3400286490012003c5c58b8909ae03240098b2516462d1c47186e7006a09e4405865915ee01340c686a8802727dc0008b830d562b5c5c087a3171a0014324864d09ae1ddc41288e301c608b44c5880b021e121c0f487b8801f2e340028b8100022e0c3d1864d09ae2e3c50a8ab508ad00165c48b8d019219040078825171a2e0400280011706156c3d180c915ae01cc04a858116fe014c0098b45020208ac04e4013971200045c1800517021e8c56b807316fe003c4128b8d172200fc00985e70482090c387806080272e445c480131f322e3c76f8ecb000a008c0008b81002238fc0078e1317061e8c0398d3900da1f9436e8dbf1b560854425865504ee21c43f781ab02ce156c56b858100a602541388b7f104a2e3423d80f10a42032400b8b91000a00045c0800f17061e8c039855b15ae16040298095104a1d9c44081d7171a0324012800500022e040078b830f4601cc2ad8ad70b02014c04a8b7f104a2e3444080c9168e1d3424c809c802f2e2c78d877916560e846938f3100361b040238075093202940678291054e23c402881bb002e211c2cf403f970200140008b830ab62e240098b8f0aa21e8c04a827100222094440874f171a03244a182a904661b043da84f10b2e14643658b8b0976006416e402584e22dfc24c80ff076a027409180250859004e002800117022e0c4128b8d08f620043d180c9156a2ca4485806300821cfa007cb81000a00045c1855b10021e8c5c68ad700e60e442c08053045d00160028b8d019219045c4400b82da071a002c001170200140078b7f00161dc45c4400b8002003c5bf8b8315ae2e343d1822b019213245c48b8b0b362242002c00117062b5c5c087a3171a032400983cd0836001434682390482090c0308b88800b2e245c88b81002600045c18b8d079a032423d800515ae1e8c48a807c800b2e3c25b859d1716001401f835500161dc45bf4061879a03245c186c5047a14e42518b7f11c61aac32b841500d22bba01fcb8d079a1ffc5c4401380022e0c56b8edf1b7e2e046d58215109619543d18521171a032427b85b100ca2e24765847b08fa01845c0806517122e3423d8013171a00045c18ad70f4603241da841b069620945bf88e30d5600fc405865702ba1f343e4815b0b0d01865c58f1b0ef206c4798807d1f3201fc69c87c700ee236c0b388e91eb2101c00b878100c2349c033407f96562e340008b83171211ec4128ad70f46032447186ab0372202c32c833906b20d2c55b87cd0f9214242cb8657110a0e1a032cb8d019219c45c440179f562e445c78f99068e005a005cb8d0192106c41280011706238c032800a802f1ff400b407d8e5e108201dcb89007604541b9406585361ae201ecb8f00322e2423d80c916fe0b3c042808f038e019401e879680f720b45b3865f062e198202fcb47104a1b9c02f40779b7e36ac459821517062e0429086631bfa04f2033cb7f025234e46fe85bc809b093410d40438252349c390804d080e01543c0802b008637f4239405d9e622e2c78e83811bfa23a403384070742017402acb911f560d1c02a40418d960102037cb8311c621b4149405b97061e8c7a28f4700de27a44f18ad70e12078402d401b9e623c6c5c5869d02aa006c423407596fe34e409485b880c72e043a787c480c33c6c03c86dd1e362e2c34e815503e206c2013c8af0dba0184417802700c5017e083810301e2238c02f40739706238c04a406f8aa2156c33f405185da) (q (ReplayFast.packedGroup 4 0x3d6404f871d1e36183404b807b145e38fc02d88710d1623a420380550f021a7403c87e511de15b2006cb89000e000c5c6882500162e0424a800117061e8c4368867001a2e240038003104a002c433886d170200045c187a3081d00365bf835115ae07b2005cb8d000a192459580c9082e1af2001cb8100022e4400380090016003c01080031c7e00440d88dbf1b5608545c185210cc6195469c88b3008a13dc709806d11b63b2c5c680050c9211f40b384d70c9a2b5c00a8f311a4e01d47ac88a30019000e0008dbf1b5608545c18b810a42198c32a800b1a7222cc0228b91000e002400784f71c2601b446d8ecb171a0014324847d02ce008426b864d15ae00547cc8b8f1e621f947ac80031eb23b2c76f8b91000e2e04004800b001e13dc0008d391c2601b46df8dab042a2e0c29086630caa22cc02288db0fde2e340028649171211f40b38b7f09ae193456b80151f32010c5c740038006075c0d8800c801f2e345bf849900022e0c00284d70c9a192456b8015171e2cac5c4847b0c8618fc06486230e8e0074167809b011e0d440978127104a008400f83df0d7a28bc5158a2d0c1a261c22484410e46065402580a1039e0ca41d38175060e015c132805900e209b41c1831d08a5002e0008b83000a135c5c6864d0c922e0456b80150012) (ReplayFast.packedGroup 3 0x5c28b7d000e2e340028b8908f6000c50f800117062b3c26b80c917021e8c172846d0455001e5c680050c92135c0018a1f076a2e2c018864d00022e0c5c083630071000e5c680050c92001c5c4847d1d96193426b80c9000236fc5c18b811b56148410a86630caa0024798800309ee20940178b8f1f3202a40068e1304ee002c69c806d11b61a2c7ac809f1e36003c03c804f080e01543c0869d0042211a007c4f7000236fc4518d2700e9002e0008dbf1b5608545c18b810a42198c32a800d04ee384c5c480070012000c5c680050c922094005830509ae00bc5c78f9909ee2e441968f31165611f4765864d0192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004009000008000001000000000000000008000000810100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004009000008000001000000000000000008000000810100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004009000008000001000000000000000008000000810100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 59, 87, 156, 183, 204, 207, 218, 235, 243] 0x8080004009000008000001000000000000000008000000810100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
