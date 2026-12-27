import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21c434865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x120890)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x12222408809)) (.fork (leaf 0x1a228448889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1308b0)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e43b859) (leaf 0x1458da))) (.fork (.fork (leaf 0x105145) (leaf 0xe5dc4250)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba354668c5)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11762726c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10716d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd8daa248)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda19426845)) (.fork (leaf 0x1722644a889) (leaf 0x15587a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63cc758db)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf3de0258)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb956b236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x126645274)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd159b244)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x102a03) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12a8a4)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb155b2b4)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11ee36270)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145683504))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13a2544681d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x19a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e88c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13d84a)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcd593242)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16626c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x103e00260)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa212423809) (leaf 0x129822)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11ae2e26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1de1bc3584f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdc5b1360)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x1762744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x134838)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf7de825a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11d80a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a64d276)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xd55a3246)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x109e0c416)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12b8a6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb5563234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x122e3e272)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x148689288))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe25bd24e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de39c578a7)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x114621440)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfedf625e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11f88e)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13e8cc)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d21a432849) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcb58f240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16625449883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x102dfe260)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e42c839) (leaf 0x14c691520))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe6dc638a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63ac6d8cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x118e2a26c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1bc35867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdb5af24a)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba16c2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10de14266)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15226444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf5de4258)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbc5712e0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128649276)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f63ac658ab)) (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x123816)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2644b893) (leaf 0x152874))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x108e0a264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f43685d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee5d5254)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb355f2bc)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1398c2)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1d432855) (leaf 0x146685508))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe05b9370)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x72064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfcdf225c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc3d802fe)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13065927a)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x140850))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcf597242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2744a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x107151) (leaf 0x105603262)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea5cd252)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac738e3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x10815d) (leaf 0x138840)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12681c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x110619430)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x87)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12e82c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x12c651278)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x124818)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422644b889) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ae0e41a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf1ddc256)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x11b806)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xce19431823) (leaf 0x124e42274)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe3dc037e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3ac578ab)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x115623444)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11620c05803)) (.fork (leaf 0x1a224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xffdf825e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc758730c)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21a432829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15222414809)) (.fork (leaf 0x340580a012223846010) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1025fd260)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e43a869) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe65c5388)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c6b8c7)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x117e2826c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd9dac248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xde19c27847)) (.fork (leaf 0x1722844c889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10d613266)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15224444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xf4de2258)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba56d236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13b846)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b435865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xd259d338)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x10760740c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021f43d875) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xed5d3254)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb255d2b8)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11fe38270)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de39c5786f)) (.fork (leaf 0xf21d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdfdb836e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ba2744a81d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6a054)) (.fork (leaf 0x15a2744888d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf03de)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc357f23c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12f65727a)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d61bc35863) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xce595242)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x150870))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x131832)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe95cb252)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11be3026e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394668ad)) (.fork (leaf 0xde19c2782f) (leaf 0x143856))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdcdb2362)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10fe18268)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x85)) (.fork (leaf 0x19623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf8dea25a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbf57723a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13c8c8)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd5da4346)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x720dc1a833)) (.fork (leaf 0x10d197) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10a60d418)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xb6565234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a844)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21dc33837) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe2dbe37a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622bc568ab)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x114e22442)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224447889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xff5f725e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc6d8623e)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 1 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x121812)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda1341680d)) (.fork (leaf 0x16625c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1035ff260)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x107147) (leaf 0xe7dc8250)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1378be)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdbdb035e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762744d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615266)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12d8aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xbd5732e4)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12964b276)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63ac5586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd45a1246)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10960b414)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3d877) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xeedd63aa)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb4561234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x121e3c272)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe0dba372)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da394568a5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x113e2043e)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744680d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12f82e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc4d82302)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13165b27a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x122894)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2744c895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105e04406)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xeb5cf252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc758e3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11de34270)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021c437869) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2744d81d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x19a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfadee25c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc157b2f4)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12d653278)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd7da8248)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1338b6)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12c828)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd619431823) (leaf 0x125643484)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x106a0b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x128820)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1368bc)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x14620c11803)) (.fork (leaf 0x1a224446889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1005f93f0)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc8589310)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21a432849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc9d8c240)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1322240c809)) (.fork (leaf 0x1a22c448889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc214427811) (leaf 0x101dfc260)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43b839) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe65c5250)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8c5)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762744c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1da3ac728cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd95ab248)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10ce12422)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf45e1258)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb9d6c236)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x126e46274)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xe21b435865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xd1d9c244)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xda19416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x101153) (leaf 0x107607262)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x104a07) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xecdd2254)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f637270)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3bc758af)) (.fork (leaf 0xf21d432855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2744a81d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0x19a2b44688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfbdf025c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13d8ca)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61b43582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xcdd94242)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde13c1780f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x103e003fe)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14685c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b62f26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xdcdb224a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x102159) (leaf 0x1348b8)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x5)) (.fork (leaf 0x13623c45883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf85e925a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d88a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13c848)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b43282d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd5da4246)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622bc1882f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10a60d264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf05d9256)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb5d64234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12363f272)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x148689510))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe2dbe24e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x640a813024043084)) (.fork (leaf 0x12223c46889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf63ea)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc658523e)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcbd9031e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1340e80d)) (.fork (leaf 0x13625c49883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe3fa)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe75c738c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a8d3)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13783e)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdbdb024a)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10de14426)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10ea1b)) (.fork (leaf 0x19226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12d82a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbcd722e2)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128e4a276)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x123896)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ae2644b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10960b264)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148860))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee5d53a8)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11a804)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023c4748b1)) (.fork (leaf 0xfa1d432835) (leaf 0x144858))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe0dba24c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x63e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x113e2026a)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x79072)) (.fork (leaf 0x15a2744680d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x130e5a27a)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x122814)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x105e04262)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xeadce252)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1388c0)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x108a0f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa611421803) (leaf 0x12689c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f44087d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x110e1a268)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4e01c)) (.fork (leaf 0x13a2444688b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12e8ac)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1b42682d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x124898)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644b889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x133836)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf25dd256)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb7d68236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x125643274)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x101177) (leaf 0x14968b514))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe45c124e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13683c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12620c09803)) (.fork (leaf 0x14224446889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xffdf83ee)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc7d8830e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x133e604be)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21e434865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xcad8e240)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19222424809)) (.fork (leaf 0x12e25449883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1025fd3f8)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e43a859) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe6dc6250)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3ac668cb)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11862926c)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12581a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10d613424)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b8c6)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd2d9e33a)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1941a825)) (.fork (leaf 0x10e195) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1328b4)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021f43d83d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeddd4254)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb2d5e2ba)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x139842)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d42a835) (leaf 0x146685286))) (.fork (.fork (leaf 0xca12422843) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6b056)) (.fork (leaf 0x19a2b44888d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfc5f13e0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc357f2fc)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12fe5827a)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63b47586b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xced96242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xba1540e815)) (.fork (leaf 0x13a2644a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x104151) (leaf 0x1318b2)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe9dcc252)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc728e3)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x10615d) (leaf 0x11c63126e)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdd5b324a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x110619268)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x7)) (.fork (leaf 0x19626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf95eb25a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbfd782ee)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12be50278)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xda1942682d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd65a5348)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13225c4a889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x10ae0e264)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf15db256)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb6d66234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a8c4)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe35bf24e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac568ab)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11562326a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xff5f73ec)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758723e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61b435863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x121892)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1035ff3fc)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe7dc838e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6b8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a62d26e)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac5686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdc5b124a)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x1b62744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10e615428)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf75e725a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xbdd742e6)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x129e4c276)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x141852))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd4da2246)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x109e0c264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12b826)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb4d62234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12263d272)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xea1942a835) (leaf 0x147e88288))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12789e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x17e2dc578a7)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfe5f525e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13e84c)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd0d9a244)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x151872))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12a824)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e635270)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021c428831) (leaf 0x145683286))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdf5b724c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2844e81d) (leaf 0x2b5))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5b036)) (.fork (leaf 0x15a2744688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xfb5ef25c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e80c)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12de54278)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x142854))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd85a9248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba15426845)) (.fork (leaf 0x1422644a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10c611266)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12c8a8)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8d6a236)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x125e44274)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e43b869) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x102145) (leaf 0x1288a0)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x116e2626c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x108121) (leaf 0x18620c21803)) (.fork (leaf 0x16228448889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214427849) (leaf 0x130830)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x120810)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 3 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec27a7cf0d175d3d367868bac9e973c345d54ef59dea2b227a4cef5158d3d1e77a8ac49e8b3bd45614f439dea2b02774cee915753d067748ab89e7f3ba455b4f3d9dd22ad279dcee915653bb67768a9c9e733bb454d4f379dda2a6279aceed152d3cce7768a949e633bec5464eeb9dd6290a797ceeb14813cb67758a3e9e573bac51e4ef79dee288a778cef114253ca67788a109de73bcc5024ee79de6280a771c9f51dc63b9c4f34f279dc6278a792c8d90a653c8e46a85249e43235c1454f1f91ae026a78ec8d300853c6e13c86dd11d13c6639888e69e2f0dec1b44f158b32182a789c60f0b1e17aa6e2cdc51d713c465e28bc71e1f1b944734f0d974e3b1c5d44f0b91c601341768d9d01b93c2646f824b0b4619726c7c0d91b1e037a783c7e90fd63aea782c8c1105d3c0e0b885ec9e0323841698d9905b53bfe46e85eb12be17a276eca1b143a3b7e291809111c93bb65488ec515253ba655785a515613b9654f892515413b865658acd1ddf05342df88dc9deb2af47668abe9dfb29fc53e8a59123e296a77dcefb14de29ea77dcefb1dfa3bac5228ef9146e3bd45138ef114323bbc7708ee51dd23bb476f8edd1ad2359c4d44edd9dba26da76fcedf13893bb677689ce9dd33ba44ee4ee59dca27b2770cee113f93bbe7778a0a9dfb291c52b4efb9dd63be477b8a6b14da296452d8a4714a6290c51a8a231436246450e4ee39dc6274476089d29dc73b8c4ea4eeb94723b2c51d4ef99dee3bd45124ef79dee3be47758ee71dc627dc4fc89f113ca279c4f089d51c6e274a77ccef3140d3bde7788a149deb3bd47798eef14113bd67788a169de727fc7648a009de328347618a0e9ddf3b8477589fa9dc33b9477089ea9dcb3ba477289da9dd33bb477489cc9ddb3bb47778d671aca269a777cedd13693bb676f89c29dd73b8477389e89dc33b9477089d89dcb3ba477289ca9dd33ba47758d651ac62692775cedd13653ba676f89c09dcf3b8477189d69dc33b9477089c89dcb3b947738d631ac2268a773cedd13613b9676f89be9dc73b844e38ee31dca357c6ae899e9dcb3b744d64ee39dbe26ea770cee11dc635846af89a09dc73b744d74ee1937a3b7e46b89b89dbb234c4d54edb801225740054ed98012256c0054ed7801225640054ed58012255c0054ed38012253c0054ed1801224f40054ecf800a241c0034ecd800a24140034ecb800a240c0034ec9800a24040034ec7800223fc0014ec5800223f40014ec3800223ec0014ec1800223e40014ebf91b223544794ebd91ae234c4784ebb91aa23644774eb991a6235c4764eb7919a002a75ac8b300153ace458800a9d6321ac0054eaf90d2002a756c86700153aae3e5800a9d531be40034ea78dee001a752c6f5000d3a8e37980069d431bc40034e9f8dde001a74ec6ed000d3a6e37580069d331ba40034e978dce001a74ac6c500053a4e36180029d231b040014e8f8d7e000a746c6bd00053a2e35d80029d131ae40014e878b66001a742c5b1000d3a0e2d780069d0316b40034e7f8b56001a73ec5a9000d39ee2d380069cf3161c0014e778b0a000a73ac583000539ce2a480069ce3151c0034e6f8a8a001a736c543000d39ae2a080069cd314fc0034e678a7a001a732c53b000d398e29c80069cc314dc0034e5f8a26000a72ec5110005396e28780029cb314340014e578a16000a72ac5090005394e28380029ca3140c0034e4f8a02001a726c4ff000d392e27e80069c9313ec0034e4789f2001a722c4f7000d390e27a80069c8313cc0034e3f89ae000a71ec4d5000538ee26980029c7313440014e37899e000a71ac007099a0012719c00709960012718c00709920012717c007098e0012716c007098a0012715c00709860012714c00309820002713c003097e0002712c003097a0002711c00309760002710c0030972000270fc003096e000270ec4b30011386e25880089c3312bc0044e17895a002270ac4a90011384e25380089c2312940044e0f89120022706c4870011382e24280089c13120c0044e0789020022702c47f0011380e22f80089c0311740044dff876200226fec3af001137ee1d680089bf30eac0044df7853e00126fac29d000937ce14d80049be30a640024def852e00126f6c295000937ae14980049bd30a440024de7851e00126f2c2630001378e13080009bc3097c0004ddf84ba00026eec25b0001376e12c80009bb309540044dd784a600226eac1390009374e09b80049ba304d40024dcf826600126e6c1310009372e09780049b9304b40024dc7825600126e2c1050001370e08180009b8304040004dbf816200126dec0af000936ee05680049b7302ac0024db7815200126dac0a7000936ce05280049b63028c0024daf814200126d6c09f000936ae03d80009b5301e40004da780ee00026d2c0750001368e03980009b4301c40004d9f80da00126cec06b0009366e03480049b33019c0024d9780ca00126cac0630009364e03080049b23017c0024d8f80ba00126c6c05b0009362e01580009b1300a40004d87804e00026c2c0250001360e0028023000d36060028021000d35fe002801f000d35f6002801d000d35ee002801b000d35e60028019000d35de0008017000535d60008015000535ce0008013000535c60008011000535be000800f000535b6000800d0005) (ReplayFast.packedGroup 6 0x2372772cc190616306a85fd0bf1dca3bd47748f39155a3bb47758a471e5e293c7988efd14c53bae7988efd1dd6299c53c8efb151d3b967708ad6a17f2bac57490bf15b23b9456d50bf9e722aa47a08f491de73b8456a4f399e723bcc7788a79217e3bac5344ef395163bc45378a769de342fc5328a4721833cb452550bf9e5a3cbc5284f2d9e5a42fc8608ef11de642f477150c19dba288285fd0af145d42f64f7902f13e142ee5cc8ed1173542e65e98ecf17a942de4718be105722f8a838cc9f074a328277bcef720e223a468188571a013bde4708ef720e223a468088591a053bde46e8d01087a340a838cd01206e340a7e6cfcd1a5641c46944fcd91d23f3447550b59a963b646a64ef99aa63b6c6aa4eeb9e5e295477590af1df228ca797cf2f216a3b7477b50b5a15e28c276eca1b1dba236c0478a1ca167074446f50b196a207dc5a950af94523e5451550ad94fa29fc855c57d0aee3afa7d4c8df0b461ac47d450a9810a01f2853c8eb10fe22043a48fbea14b3b2c75e50a391c21ec447084e90dfa1c5a850c8eb112218d443f509f91d61cdc835509d89ca17b284dc5990c1142663dd87b511ed406646d838506f640647b8509799ca10046735095908a20d2849c843106942467288ebea11f2394846898d0ec942363ae88e4a117068447a5089833e05ca843c8eb10ee263443f508583b2237a841cdad1b620702840c83112f220e283fd07111d141f64718f551d7a41ee0268fa4a0f323ac45287dd10ed41de3ea87d71d7541d62f388dca0e70e0c4705071912623aa837c3a106d541b60d281a71d7141a647082db1e0223a41e883c91bea41a2835c88f0f9e2202834cdcf1d79419e44788e8a0cb15bc46d506392360712830c1dd021e071a82fc1a700f94176474842907760f2282dc8e9076e0f2c82cc3f307ea3af282bc8e305d6244417750558e4a1cac75f505391ca1b5c3d58737111e4132828c8e50ec6260c3b2504f9eaa0b52826c75f11c9412e3fa88e8a09307740eb4dc783a207546e3904783be3af2822c84b108a213c474827505a5410e34e869f11b60e2c04680c4a08333944058ce6a07f1e443ca8ebea07b1f8c417503b8c3e23da81cc1c1122a071281bc439109a238281ac1111f5d40ce47483f502220f32818c8e907ea04441e7502f80b2238a816cebf1d9e3d8a815c57f0b0223da814c5190ad13e9e3a58fa6a04f1bf475d4fcd9a5234ac7e6889711c9409633b867311ed408e3c487851d7d408637f87e91061407e237833ca017236c8058fb91cc2398c2b350119f7621da6cccd951b0a366480880e0a03b1dc4473501b8fc21f7c75d50198a3a239280bc2e911c540565828b1aa0272d440f18b52a0230e844714e758ece239272ace551cea3aea807c77712ce1dd2746c8e70d923a3475f852d0ed9403628b8faaa017236c7378e6b0acd402623281c4a00f101c47a500591ba17f430085e6a007345476a8d169f6b1a743558fb5200324e410b4fff848a038a7eccce519ce20444098ebe9b3336646c28d951fb23fe27fecebf0da21d9a7fdc6b701b93fe648e80dc9fef21ec4bf88809e430dac4a683669b1316f441a4d999f2a3f646cc8d7d1af236246c28d711ada3c827facc3d18a13c7e6558ed319593fa669a8fe89e433c8478f4ff3848e03727f8cf6b0ee13fbe33288de9e433c8404e845b05193fb6471844f05d13fae39f874706cd3f2e7e58d3e9fd33f2c69e4fd79fae23927c1c5b70b3e3e0a7f3c8e11d463a9c38a4fe5843224dc10a4fe391c23a5c74c87149fbf237434e8fde9fbb09ec7ee4fe1914e166c3fd4fdf8b8e39fa7eec6db11d139fe46e85e71cfe1792750ce6d1d413f6e2e388c3106d3a867508ebe9f873f0c46f4ea191c23a8475287149fb30e844714fc1915a3f027ebc33f12860d02750ce6d1d413f56308860a9fa720d44ce88329fa3184430a88f69f9f33941fb8ce69f9b34a42388d2a9f9734e476b8d3a9f93168c3fd4fc78c8e191475d4fc59eea21da7e1c8a71f83168c32d4fbb8e8a3eea7dfc6430c823aea7dec5bd10753eee3a18eba9f73237c332897d0cb93ede30189750c093c867cf8fa51e1e3c827dac6ab1efd3ece46e85e512ea178a7d8c89d114623da7d7c3cd12860f3a750cea11d7d3eb6473877513221dba7c6c8db0d3a3e327b6cf6d11c93eae3a586430a9e14527d4c8df0c7e229c32d4fa78e923aea7d2c8e31f3e25141744fa38932217c7d0c49f11d61f7441b4f9f85da238a7cec63f11d53e6e76b848a9f330e844714f97823216544744f958132237c29888e69f27091c10f4f9191ba1a742e38f8a9f1f1b2c38b4f8d91b61ec42aa85689f172374274884b0bc93e2615382a11d713e1e47483c907a2373c1f98ebc9f0b237c454865a9f073b1431c858b0b113e06314862d1ed53dfe0d1821e9efb239c371876c9ef71dd44c287729ecf16dc7b34f7991d621fc4c9887a9eef236c046822701913dd63f287e71d753dce45288ea9ee315b446d4f6f8f8e1f2447b4f6b8ef63daa7b6cf5b0ec63dae3bf8ebe9ed315c446d4f678b3e1f9c2c44f658c1a25c43034f6381ca039c75e4f618e5e1ccc75d4f5f91be076449481d49ebb025c46f88a911cd3d6e472875f1d421d8a7acc31d06363ae27abc2ab1e2d3d5617982f91d793d4e6ad8d6a9e1b3c345d94f519e1a)) (q (ReplayFast.packedGroup 6 0x3cde6a08f529e83350c6a34f499a82351a8ffd1ff15f53bce8ff8af8a17f47fc85f8afc9e8b3d1457151ffa3fe3bcc7a48f411e6e3ce455551ff9e8a2b9a8fecf4515c93d4e6a28f529f9734dc7e54fcd9a4e3f328fdcd251f994436691910ca3f33484886500399fe400a8fbccfd200542f667d90bca0e333e485e4f2799ee3c9a773cc9d1dcd3ca664d8f289e3f326478f907119493c7e78f8cb0a3eb31bc8f9cc5923e3310c8f7cc3323db3074875cc071e2342dc5f94f3597863cd279ecbc11e793cfe5df8f3ea1732eec7a350b79e9642dc85c8bb91e222f2285cd0b917ad42de85b8be49e1b2e247864f51970e3d427a7cb851e9d42ee5c08f4c9e9747ac7a590bb16fe43ac5c750bba1762e728f5cb6923d32d548f3cb3f23cb2ca48f1cb1923c32c0c799caef1e773b8456e4f43950642ba770cef71dc23d0c79d8aa315023cca770cee1159d3bde53890b594922972795c9e11e553be64ef8f2a9ea73d4c77c90b51aa13be677c8d589ea73d4c77b90b51a9d3bde77c8d56a007400c6898ef71a11400e8018d1ca17b42f46888ef71a0d42f68018d1a9e4f3c9c6878ef71a093c9e8018d189dcf3b9c8388ca89dcf3c7c65a4f299e5241c46534f299e3e32ca76ecedd20e2328a76ecf1f195d3cd679a8edd1e222f4276ed0b917bd3cd685b8bec9e7b3cf479a8f11179d3cd685c8bdc9e7b42dc5f54f3f9e7e3cf47888bcc9e7b42e45ed4f3fa16e2fa27a3cf471e7e3c445e54f3fa1722f627a3d0b717cd3c367868f4721d62e5a7a3d0bb17493d467a88f4721d62e527a3d0bb17453d3e7a78f4721d62e4a7a3d0bb17413d367a68f4721d62e427a3d0bb173d3d167a28f471e6e2a9c79f4f459dc22b4a857d0af1e8a3cf479a8aa4a15f3b845684f2b9e5642bc76e8f291dce3c9c85e51df89d63bc446d51dd992a0e1464951db8752238a746cd9511c2039c6ce80f711b60b541c2856ca0771df43bc903b1ed53a267448e8ca19f11cc23790ce9f331c043838f9906cd371e6e388dea0bf3b0c04b905ea3b33b140a98123020d475e1128115038947560a58ee2a137183c84d50619d8a0ee40858106a0330e0c80c509d91ba184c84e506383ba043c8319060a06b23a41fa9034a0d741ac475504991be047482451d39d8e09ac1db8264a3a33b140a88125020d40a646d854d20513eae7618faa9f4312647d04f139e262372784c2451e11473e1138f7e9ecf3b147b351cd91b615ac4b28f68a397085c496821aa39323a46f68df507993fe67fc80e09f5f3ebc4744f838fce3e0a8e3cecb0165471633188dea387197c46f51c18cc2237a8dfc65d11bd46f62f688dca3770cf447251b99d8e1b1a8dbc7f711d13b5e76b88b4a36b3b3c37d4ed99db212aa8d9c0c911b546c62b488daa35f159c46d51ad8ad6236a8d5cecb0a9546a63b288e4a34f1dbc47351a58eee239a8d1c76111c93c967ca8f24a3433b1c132519f8ec623928cecec90a09466e38f88e0a3331c744705197879223a28cacec5020d464e19d88e4a3230cfc472518f868623928c6ced30765462e1a088e4a3133b342da51879d8601f28c2c0cd11b5460e06288daa303031c46d517f8196236a8bec2d311c145ee760802ca2f30b44470517787a223a28bac3c711d145ce1e688e8a2e30f2c474516f879e23a28b6cecd02753b5676a8460a2d705f446e516982ee23728b3cec900dd45960b988dca2c705e446e516182f623728afcec50b1145760e988dea2b7075446f51599da2095a8abc1d711bd455617388e2a2a70b6c470515185b223828a7c2d511c145362f488dca29717ac46e51498e2a23828a3c5e511b9451638b88e0a2873b6446751418e36238289fc2ef11c544f617288e2a2771dcc47351398eda239a89bc87b11d544d643f88eaa2673b6c468513190ee23aa897c7f311d144b644088eaa25721f4475512990f223aa7bdcf7b11cd449e7618514a24b3b6c25a512387f20fec47a50c191ba16f442585e89de300fc01e88e109de237279bcf371de22a1c77e8a8914de29cc52f8a4721813bc65378ef0a243068c88fc2450441408e635902318d944760ba88dca2370acc15d8eb8a23323ac453863f210d445e57f8617160144561de8eb89e2b183c78a51138f1a1e4c47b511190be443e41b8987105d42f685e89f29de33bc453b4fcd9f9a34ba886cfcd1a593b7676e8a1ea15f42bc516510b91c200e46cf82d4a2130a8c47151078e322382882c1ab2151440e0e18927038d4406229844511e943fe36b8766a1fb342c4308d0ca1f7044c6ea81c4a1f3306417d8c1aa1533b0c18e90a8a1ef2d443388b52a1eb31ac3c08c6ca1e72d4433a8b52a1e323841698ded05a943be7ac837f06dd43b6312819f1d7e3b3c75e50eb971a092c5c550e996be2d845a88b53168a24ec59e50e78cb6237a872c2d711c1438e22888e2a1c3238416d90df92160b5a86ec88d110e23da86dc36d12920d9a86cc8e305460e8483e50d791d209d423783c8a1ab1df43bc88f6a1a723a413883f30799434646d80cd12160322867c87d219b1cc447250cb86ea0e6c1b850c98296089410e50c7889e050c21050c58e0a138c38b50c38b86172475d4ee38456085a77dc5a30c053cc67cb90389e5f0d2c3c088e49dd70bac4714eed8ba6175475d4ee99d82136277ac5cf0b963aea7cbc1171f2e) (ReplayFast.packedGroup 6 0x4d5646087d311054d4e475873f269d4d46017917aa69f23ac45492d0a69b239478d852120994d2e4b28e74a6933664024917aa60f210c9834e1591d245c48cb8e1525594d1e4258fbca68b20b44139130a687055c9a0c2471fc94cfe42b933aa67b23844269106a67740dc47450c391ba13a442590c31cfd4cd613693349d3f441c74f9144a67313b4274917b0292237299bc8dd0b7a4caa99ac28723414cce99987c5071a2382999c7c111c9392e019917a9c9f393c72591ae9d3b3a743fd53319ba63af2997c7cf226d4cb61808ebca46b025c91a532b91ba183c2c78f1312c646f2994c60f1d7d4c9e66f922d255e4c966768cef1f9e335466c52ffa5fe4a9c47150af88d63b62979c08d25e53bf65a8867916a53ce679c8efd215d4c8e77884e923054c8615682a925b94c7e77c8ef11e554c76611931b97f2303298ccaff0c562c0293fc8dd027e49fa98bcaff032a2c0293fc8dd1d7a497c01a927ea62b4af483a52d591ce4b5446f53139d823ae2972c59910023a1430552ffa5fe4b94113824504354c466648cd8a5ff23ac46f88e325fe089c97291cb04364a2c96788df11ce22a41d0836726220ad41bf88e520fe223c474838311c20e1c1bc87dd10be20d49739306a6231f7442f8fc30b461fec97b852d26154c3e33d8ebea61b021c82c530b8dc23afa984c8e51e36234c13e530791d2212c81b92ed11b94c1604381eb22054ade95b914ca6073d2479b4e459df6168c722530195fe189458052ff91d64b4446f88a911cd4bf65a292fb964e2cba97cc8df0b2e182c7418feea5ef237c2cb91c51d06182a97ace651d7d4bce08a81bea5d31fa497452f196a219ec5a9503f98d640fc63652ef9ce639ac8cf52ed822a45ba73dd1c11cf6439a975c84b106139b673a8e6d20994ba636591b8a5cf090412492aca5cb238c0d481ab25c20e841b352e3845e08ac46e884b1e254b8615b82b11d714b7e0d781b11d714b760d481ab1d714b6e57f861d16014b665da8fdd176d494e649925319294b5e5da8f1b176d4b56296913b1ce64702956c3f125594b4e36b87f8a5a344ac4ce9136a59f168c42f8efb1c8b391430552c78cd24b1a966c6d123363a9473a52cba2be3aea964c24701b14b1e33788f6a58b318c63c4e519ca2391c30652c3976a4a145db526580aa4992960ce0111e94afe1bf8368a57b20fc42488f6a57714bc87352b9a1824ade4b59074a56b217c77d52b3999a337467652b187420d9a797cf2f1d794abe8fb90711f9647e47a48fe91e6d4ab61f788f4a55719b475f52a9909616f442f8832a54f0db44a58368a54b16dc2dd8ebaa5472cbc5a252a1a20e26048a0529f86fe0db294ec2151256086a94dc4e7220e394483a529989ba3ba294bc8df0b2e19ac8e24e879d0e39f48e25295a28a392c8cd4ffd91ca3db47b5851f1ff94a4e7b58ebf0da246a2863c429218d4a4647286d711324132947c8e109d221548a2528d88861082945c5bd0ba23b8c46e52898d3a4a0283fc47320fd4a1e12280d8a50b3c6c13b88e4a5072384216803b22f94a062dc8692a4ff23748b4892322d549f6323927324e23f1a93dc4e11dd149e60a38eb8a4ef13948e6527584860882939c5c50b823aea938c4e31dd149be1dc83b71d7149b6084813d232949ae8a7894122a149a640388091d7d3b7e76f88daa22b0eec88a526791d2045421b827521ae25448ba5265805e05048bd526391c200cc92d526184da468292fc19103263af292ec08d2375496e4708275086e45f292cc243045604fc110525791d6223c3e99128a4ab00c40ad917aa4a70e443df88e4a4a30af415f8eb8a49f1f643ed8ebaa49b49343d7838d11c949363d988e0a4973a4474a87fa9e373c6c36c88e0a49307d40de52478e4a0bec470524591b6461448b9180a487331c66d5241998e335a76eccbb192e3b7291fcc71190547b68f68c60a47b3114630523b988a316a91ccc1f186942de85b8c089dc32fd460450b997ea303a85dd0bb2171478e5ab8b6aa3d72d5c5b851e1a3c22d027a5cb2b16813d1e5958b469e673ccc58d4f439e862bda7a6cadf15ed43ae7a18af0a3df2b7c57851f5a3e647d464251f3a3e247cc63951f1a3da47c462e51eda3da47bc62351ed9e2247b461b4f119e2243ac6104f11a16e3c4460550b7a16e3d347a38f4b177942de85b8bf69e9b47a47a691eb170547a68f391e916d9479e8f291e716b147968f091e5168547868f091e31659478679991e116393cce79d8f33160d3cee7a18f3b15e53d0e7a18ee115c148de6b78d6d1d82014c7c4802ca46b3b0c04181b100f943b630e819b21d940367618529201948ce4658526a463116c220522f88b60c627e6c47d050142d625183169def12841a94f2d894209fa79ccf391e5942be79c8a73215e3bdc5424f439e723d0c85a8a74a007400c7e651fba00647ea8fbd1f723f548b66718cf2a4573384679522999c633c2913cce119e148966608cd2a44733046685221991e3b9a90fcc6918fd48766338c7ea43731a463e521998ce31f290bcc3d18a5485660a8c2aa427305c6155211982e30b2907cf3518013c365bb8f0ca41b2de4786520b969e2d8a904cb4d16c5481e5a78b64a40b2c8c59b5203964a2ce285fd0bf1625480685f8b109e5b29cc7a14f399e723cb45264f39949229827a9cd431ea5))) (q (q (ReplayFast.packedGroup 6 0x51b62219016a8d731d4a34d3d1190e3c7a7f9c0571fe5519e6dc8dbf038551966ef8eb89b6b36d46dd81c2a8c736046bc88df048a371aa30c8db1ee2257c83253298c264ca2a2fc8e10e1a454c9c388e2a8bb31ac1a78c6ca8b729fc0788a7ca8a336d4a2854579832515c60d54599836306418288e2a8af0c24471523fa47e3be2813c703204d51568208cd928a7331466454519b760702a27c7ad0f4d513646e916b121a4582a25c37b11c9512646f852d0cf6470e8e0896f2385511e12280dea88b05140a48eb8a2ff45fc46d544390be3bd441754418572238aa1fc8dd09d21aac8a34df39be63af26dbc1bf1b6e0712a1ec8df167643dc5a28b5aa71f2374274938ea56741c49e792b2a87733b48385439832605fa823c1dd208d50de4748591209550d630785970c1550ce42e886321a93f067e088de9f0b237c29786431f0950c639e87411d7550be0af8d6d055e00c4a13542d806245f2891c0e901d6448c7b150e996c243a459d8b449ca3441c74f8e511d7d50ae3e79269100150a6452906aa84f45ec75c54258b76137c77454239dfa4bc475f542191b61ec427491aca00f33946739097200d3e6e47090e5127e453aa03d4071f35413e4708427209d50062048ebd10225002885d0f122163af2a0fd3cf1999414e0469052a83b030c05f81bea837147475f54198ab2155c75d512f9f2e44baa0bc63f282b22a44415413a1c6112c4528802a1bf23844748427054a3d5486f90689e3714643678ebaa50b4a1478d88e0a823015c7f6540f900625c43fe540d809a3fe276fc08f1dbd502e80b8f9f21c63c3c3fd54098c6e225444154078f02239a827c8e1054a413aa02c0372701500e08681bea8033b2475f4fa99f2a3ea29ffc8e111d209d483453fd8dc646e29fdc8df22ae24748ae53f982124fde11981bea7eb0e2c9f053f3860e23d29f8c701268d4fbe01b8ebca49b49343d591baa7db092c8e2515981d245629f5c6e120393e3646d84e91f194fa604591909b5f03746d780d89d4b037c7fc8095009a416294ac37f063e4a9a8cdd19b252a3a9475f53e7914e44c28c0d1831b6a46029f2c42325194f8e57f8b010336067c75e53e191c209d4213917c9b9744746e59168a14f23ac45390a6a7bf06fc6e681c2a7bb23841379152a7b703a407588f4a7b323742c98845228d4f5e474842721ad3b7613891749e6736ec6da81bca1d7237408a92af80664c9e0a4911c9f8b23ac4538fc4a1fb3d6495f534d91ca22549a6534b91ca4d2c8d15391a72243f4993539191d243f466f922d27224aba98fcf2b15da236c98f8a5b21d640549b08f32a44343f495751dda3ba488277ccef923ba3b72793d0fd1e4d3c7e8ee8f1ea3fb3cac8fe50bba5ae42ea79fd2d71e7d3cf696b8f3ca41f4b5c9074ef39e563bca7a2cf2b1e893d0e9618f2b1e8547fe79591fea16f4b0c79592d7216d478679592c323c1479679592c323c947c696192d71e5647c2788d2c31e564b5c7888c34a7ab4b0c79590eaa3d33cac96191e8a3cf4b0c79591e716d54f4e79592c31e653cee79592c31e753ce679592c31e7148169009204a407480490151ed9e564b5c96191eca3ef43f48fb5003a1fa400a8fdd0fd23f542f687e90bca0e343f483852259df24892911cef924453ca68ee8f289dcf47746488ee6a7a33be465e53cf9df232fa9e6c54d0aa23aea8a1c7c322853f7646d837923653c6e78d8fdd11c94f2e23b84490746093c2499124a79315342a88f06a78f049c8ca51cf848a473a9e2c413206e3f4a9e1c8e91d7a41641399170a78344746cb9160a77f05440aa8eb8a77b104c99f8fd2a77705740af8eb8a773404c5af53ad91ba4274272861327594ede0298eb8a31b4e1c8c688f4a2ff45fc48491b2a76b468c4c0919ea7671ce439d8ebaa763229c997c88f265d4ebe46e91bd275b25b483a53ab91c200c493553a996a207d45a953a791b6089c86853a5851246929d1c49f1186472a9d0c2a9055a3ae29cfc8e5011a11bc8c9539d91d618fc4549130a73714b480e5399844e472a9cbc1451dc54e5646f88a70b4647127ebc8e506fe3f5a9c9c4991ead494e92792531d754e468208ceca71f1a948a3538d848a086a9c5d2c31e563cec88b9014a7131f4c460912ca70f0bd417b88f4a70b3d54142913ea7070234047904ca703236c8c0891522fd4dfe04381df038d4df608a937ca5e711bc979537d807610dc0bf537b8c6a18dc46f81b30486087a9bccc0511c6309c6149377a1f230349bacbef17f14dce6118c2521f22fbc7705371a1fa337c992922d23f641c49b6cfcb23f23fa49b650bf893e421a758cfe5093e421a756cead1d6220029b5c8431071494e474888f0d9e412a900cf2b2402494c57692d926d642fa929cef3217d4b6698b8ad89df332dc3f18cb89e572a7c7cb8aa0a5874b0c79591df1df14b0e46e92c31e564c7c46d84ed1df14b0e4708ef900823caa96bd2d711ca4b0c96c88e0a3bb3254649936f23ba494c470536fa666236a9b6cd491ea54dae7a291fea5274a4c472536982924d429b3c14b26cb112c2105363a0aa3e929b0d11715b54d7e46e802f0852045488e535d809636648bd535b914e1f74441535994fe03b453e4e9d9d3a2002966c8e5259a238295dc8df259e168c95d8ef4a6af237430992b98b7a4ae29a8c05326a1) (ReplayFast.packedGroup 6 0x2541228fff1b76456aa31c09528c555360f081db11e9552e72a91b0aa9317442de8217044a23729fdc8df03ba04849fd554791c644fc4888eeaaa8b20f442e883aaa8718e431d8ebaaa83306482a8c1aaa7f163c335860f231154f6471845500ae44f2a9dc5531e0d54e646d80e521a154de2d0915ea6b718d49ad553590be103441b553391d653948985531a06e10f4474884511b9534e47587d31182534aa97c6d10f1646a2a96c5730af23f628ffcb7d29862dea912d22523fe54ac57a51ffa3fe2c32a95caff160224cc576540199ca500467355298aa249ea965d24f2595549e40488e524d214747b65525844a052c89055239c9a3afaa90d07f111e4642a8fc4991e4154761399174aa37023411981bf2a3324d40de5517a1c6112c40055158fa623a2a89c8db044e4602a88c37911e9543e47587cf1e7d5436470842704d645f2a85c8e300ae0e8489e55098a32449aa83cebd208e022c8e3cdb51b5b519c6d691c6aa0b20e44bb882eaa0712640ab8220aa0323841bd82751e0153fe56d8f4d11ba2c24585931715da47baa7ec22b2003400410c54fba33e4ed4a7cc38511c153de1d092e11e41536615194d8a9eb089496e8216a9e73bd43015275834649d27bec8e70e863df2a78d46929df31d463b90f518ae48eaa76c227042d53ae42f8fb6a9d3237430785912295539e2d1885f0ff553963a388e6a9c71b549a554e191ce3dac75f86e12349537e1bd88e09ce339c48d754dd870223d2a6dc227042d53661bd8370a9af044c8ba54939cd2524aa6ac1c51236071aa69c737240d53465a881f116a5533e472918b1236463aa66c7090e163efa7dec85f1f79481e4478f3ea417482c9038b5116a62d2459e893b1675532e3d587370f4d532638588309cd346b473491b09e7f23ac894897d2259474608691d0a79f306460d90f90e522382a2fc70128bd365e474917322c244746cb9058a3bb47749e74ee79dce4f3a911cee724453d3e7a78f3e9de73bcc5865225a3fe2c3a9e7d3cf24493cd69e78ccea3eb3c7c6388c889df33be496b92c31e5647d279ecf3d25ae3cd460154c79e7a2ffa9e8cf3d17f93c7e78f93d09e5332347944f03a3be3c0aa62c45711c5530e11b88dd04761aac46d540b9f4a502aa60c8e310021ff44328f0f05c952fe7118e1f0e16510a9a3c85f0fba4d1aa5ec8eb035a4f9aa5dc22725ba086aa5ac499044e055c93a533585620c6c99a525d91ca11bc92e5389a71223aa9bec23326f94cbe99788eaa7634ec447552e98dfe4ba2945c5cd251552e6475888f0f9e21e292ac2af24a9431686288e0a803102ca0053b5a76a2392950d2a111c149ae93588e0a96706b4777868904293c8e76f8f229e9b47f47a64fab8a3214bc7d55483812a037a6d9cdbd1b66520c8ed94b32972081406f54b9a966520c47383331b7236fc6d98dbd23b652e4a5a88eb0e62225445288c5225952e60e181f901bd52d63ee88eaa967520c4738331066636e46df8db31b7a0c94a5994b49eef18ec31c947b8e161c2475d547d914a44b2a5ad4b5230e238c3cc947f28fa4b8415188df293651ec7bb54b790963a7aa5ad2a711c552be36b8843228951ee47087bd038251ec08694af11b952cea4188e706620c940d691db06da1cb447588c120f152c6a4d88dea95f51e447454ad912a44aaa55c8a9225552a644788eaa94f045446e54a58aaa419e358863f2511403e80788e6a9471b5c4704e5791d61cc4452932ea90736f4a418db31cad49866458f28a94301548bd549d88763b62a47c229044623d2a41d48311ce0d3ca47872d0e161c2447588a929323efc2979496a91f0c946de8db31b7e36e41a783330662520ca4788e7293a238aa47c8e7035a23ac39888a9293214bca4b9441291e0da2a4bc8eb13121c2c7839130a9070cc4199834f1b7236fc6d98dbd064a520ca4b94a1291e4984a5081ad292e239c1998db91b7e528c475949b0e6206f4833934ea4c3498446e5067822a419aa51c9372941526ea4d88eaa4c306b4473893711d646cc398934f0eaa1d641b493211b83238442584e92289523e0d688e7093e07ec102948f11d6526c0de88e90e6222a4a4c8dc12262469429791050fc63c1c78780df1d820d7c9308eb8a943238ca4b83251b7a36cc6df8db9069e0ccc1989483293a239aa4fc7d3111e44b2a4ecdb31b7a0e8495380df03f223aca33949b8e62225431a934ea933239c39888a92275525e6de8db31cad525627491df22f9524e74f8ebea9230e7c24b8370a91f127c92b948d8e6223aaa45d0bf29131f7447550779d3a3afaa43d38722a5395e46f947d11c54b4696888eaa907520c72b88df28fa238a72bc8eb11ce1cb4454913b1cae521c0d68635230e07047bb85531f7e3b1c47183a120ee04349298eb8a90f23ac45488c1210e3c1c2a98f76a4a7014c07053a78dc24b3c75f507791d241dc39688c111524e9c44781c128f64d547cb88dd0c82211492953a7912a4e9aa42c22703854e9e31a9414a907520c3d587ad274e2382a41c8e70e5a1e9c46088eaa903136c774547f87420dcaa3ec2450742037aa3dc225038551e636b928ea8ef037c48780e0a8eb47749115473a08e4feaa38d45928ae23d29e9cf3b27a6405498b8aeca8bb517447390f511c951be06f891101c536b66d68db10385434646d808721a1)) (q (ReplayFast.packedGroup 6 0x56cc61d56038b4a182aaffd5ff11cd5806461885f0fa6210c2e6883a9beb454c7808df5208d57fe47588c3022a105420695cf8fba2294896906b20fe465aafed5fd11c2573c8a955fd8f7a13b48d852918f7a4a42afdc04722f5573e99995ceabf30e841b35487a9ba521a955c66b255548de0199236abef4ccc8be55f5915a539aabfc0332afd4b0646485550d2545ce8b992c11c17465c7059172a50723841c192829e2348ccad98a47180a3c429b6ce7923f64db292cd2df24b157ce8098b3aa25f3e5c8db8995225d57c65ae8b271e9557beab795ed911e023447255eb83da23d2af4c7dd2221579e8f58f4ea2bb237401d915cabcb1f7488c4ef78c8a1faca994e07928e45e28aec8dd0216578e21b911ca31f0434ab84fad90861f4c41855b78fba217c41d4dbd9b7a36746f94f5791c210dc8bc5491822a55c273cc8e71a6222bc69955b3985e56cc61788e70e6a30c2ad9c8e5063e30c2901d2331642480a874cb4b21d15046a0888e29ed33dc44b08f68a88f0e847904f2383ea07c475e5233962a06b458b53b991be2cf45a493b89e4b0e0c1b452479832491c60d55a9a2ee249c8b94e9ba08e440aad5ca472b5557461c195be9cbf021c88155e1abc2239472f95d11d3656a40d68e971c66239c37087311e4a469480e91a3269614d48ed8f9511b648cc79186372bbe511c9c680b911c60daca2082b5054656cc47055e19cbe239caf0885f1d3a39e4475949111c256c47ab88750e86510a7abce5f2bc2217c74e8e7929222384ad88d8911ba23acad495c922595246ae888e70dc223ac74d837b292253948d295df23b60dac15188e2a92357441bd8e5f11ce38cc71786e1281e49a440895e110be3a744758e791d3656a40d68ecf2922127c7ab549191d209d41bd85a529ce217c47388e3225a0a8ca4887310e863eec1b78ef52b6e476c1cd88371f5a54c47ca950122a6463c2318469270e08fcaf19084a31f463c6dc91751d7a37348ae8e0708f20d4477b847aabc707940f38ebc9eaf4a9c47155e191d6574447386e12bc23a6c7ab94e5234a44b48ed849b1e413d5e24c95d11d2e3a6472f95e106ce476c1b48f5711c24afc46d93332bc6388427095b12331578e4738e9b0dc246947dd8e7910be3a72af0c2b511c53e6e01c82f91f35397e74d8e5eabbf127c89652b398f24acaaeed41f19b9576eae9917ca85b0e2ca1655d1aba223aa6c4c84b1b1157662e69110a4f3053c93c4ea7a0c63a9aae8c8c12ba1397e47386e11cbd575e77095d5a3c642ea827c8e11d7a00dc82755d1aba244b2792d01d0cae3c92ae9d1df00822372ae8c73f11cd573e02091b0ab9b09d48a94ea7a08e3af404581c69d333a64753940eab97291c88b88dd27c6516c9e955c9835a25fc24f95c7848a4a72ae1c1152b853a6e74d8ea9281d571624c9524ab8708cc9bf55c187420daaadfc3a106dd56f65238a6f26b23cea8d3c8e7203a263c8d354319d7650c48dc4f259e4a4072addc8e3089e0a9489e55b9a03a3e5406c544ba9ca1cfc398944b06dd476608691d8ab6f1c14a2155b5a08e4212751ca472b55559e5988b452acd3a5e74b8ea3281d56ce42f82452966444441a868d10964a7446e4e59a7a23042846c8e50f7a148484652b3a4c24aca976c8e908524bb272fce5f1cb24072ad8c6ff0e0a3aeaad7cf5503d64e1aad6c113038156ae5378f38ab53237c2d1885f1d39569e76f808d2345569641b898910693c6e472934b1e364142ad1c85f0f9a20d2ad0d4c30d02085a8b1c0391b22458aacfc7ff130a2002acecf97022a412aacdc39b06f20daaacccd951b3a4392acbcd931b1a4392acac8e904e2434c4939176a9bb0ddca6e532791ba00bc993559391d23af41398f86a48b236c0739244a4f7154c93d55919e9e2d6c5b74f7f844a3dfaac3d5872261563e2d18804a3e70914961c1a3043d4b5e46e822511d204548eb93c122c236dc6e890591dba3af26dcd1bb1b72463a795c12720c13c7e8ff8f1f1e564b5c96191f319113d3e8ff8f4e9df347fc77c50bba3fe42ea7a8d1ff1ea148368ff920c9e1b47fc78650b7a3fe42da788d1ff1e215636474846f022a45d44a89196ab1752f410f5589914e539aac3c97b22593ebe4748eb902163ebaac2d07f225954c699f953111c13ebe474926f20b23ebaac1c38b11c9560666a8f3519ba4e449168cc9244233148208cecaaff01448bd524591b600d492254158e7e505293ac22524e955f646d87bd09d246c2abdc8eb112a1cc489b557998264de2964c057259155de08a822525ba02140df557591d6231c39f9130aae723a408983f522dd4bee5af90e921ee4bea9f6c21920024fb2ab8c46f037d55be83f8891037d55b681b87ed0fc6465aab5c73711c94be646f92f912ce4bdaab4caff0c622c02ab3d01316b55596217933f11c1558e6748ceb20823314920540199ca339c4099400aac3306460d8ee52659438e306860b205e438c89e555fa71a086c46f824b0b46182aaaece2f1c664a4aa0dd41b11c9556e30886151edd556626f8ebaaaaf3b3c75f55559b6a4342aa9c087019d53864738f6b29c214b47bd555183ba0712aa7cedf23614c2e6e79176a837506c7b654e391ca1deca71542ba85649a42cc930b1005456e93486e110054536307914ca597388471285b70b1a16749654fff91be) (ReplayFast.packedGroup 6 0x4bd476886450c8e57fc46188db11ba10542068419250656c4b0088e9022a573c47354b9a97223aa768c8dd2bfe236c20a840d0836105c76881ad2aaa53f446f4ed191ba57fc46d841b082e3b8aaaac8eb114e4ec4a8492d0a97344a4a5c9509ac3223a297ac8e711d61f74aff8415081a229497a88c320d6502483c95cf11d206b43238645124e542297ac8eb114a1f74aff88db0836105c97a81a32bfe236c20d8417044e085a97ad4db035a4d14758824b25ea238aa84c8db082a103420c9509044e555297ac8df0fba217c2278fc3286a14b49d39588aaab236c47083832aaa41a2b1dc96f0c0d57fe47595ff0896238aaffd5ff089e238aaffc85f082e106c20684152bfe58ec78c88dd0fba16f497a88e71da250ac7f288c30d1641e2a15c8e7114a1f74125824511be562495a8e4529c21b8c71d876b1f7e3f0a97ad4c312d23ed410c821711be092c0d685a31c8a229c78a8fc3272a3a7497a563b91c658ec3d684192666105c83755e1812a3af2aacc89b22594c5646e8fd126293d9e0d194bd11bd58e61228214ab6f22149685509ab624d1a6fac1e103b62384a6e8df4ac7723acaff88dd082a103420d841710be239c398963b035a542434e81a311be22a49a793452b963e5cadb844b11c556de3ee90790b46205c74e8eff26523f9429695b6aa1323acb1d81ad2bfe23744738731082a10340d188df2a124d3cae58f972c721f747b390792b12205c37195591f6556de1258fc2ac73112c471563babfe237420d84172c76530c34e8216ac7757fc46e85bd081a105447588e72c7658e4adb95e12b963e5c7c5885f082e106c20c942b11d256a43ee88a511c64a34ab3844d1c021f7446e85bd081a106420d84171186205c10b914704463f94aed8245080e545aab3d5332ace30fc4a695c0aacf239cb1c95b7082e106c20c840d082a57fc475963b11ba16f43ee885f285623a4af095cb1f2e3e2c4708113114a238c84e8ed120fe4a346408cc518aa43d487c8c0515b23d1491292032c12445c5768af51612581c59a920b112a2c9c59790e9241a2fc490792151fea4864a3a8d1f14de3ce48f7901519aa21ccab385a32b12446432086431d3a1b8ca6d8ebf1ffe3aeaab3c8e317e2239c66288e921ea315446f8b3d2026559c7a58b7523d63d447a793d1263a2fe4b0595791892581462f8c4d18ea318ca348c791992498466c941f19ba48b4992936d217a33a47ec8ecb0a3a437cafb91b0aa2f237c2d195169fff137c7344ed1ac6653a4ad455b78896238a8afc6410b3a457a8a5c8dd09d2212c73f54e991ba16f442294e8ac73113c471563bac7658e2a6fd495236158eeaff88dd0836105ca61869d042d58e647396392c76105c20c928d11c60e841b355e190be23ac3ee840d082a105c20d84192bfe50acad49633114a23742de873125a2578489688c3102e536c74b941b1d7e1474734957d29be5252ad4d5a911d14a3642f84170836106420695ff11d650ac47488a50fba23742de8731082a23049f895cf225a23844718f97124e044c442888b251a113484e9177229658ccadb87a7107e556c7b78f03237a3b4487295db05c63d5470284071ffe47c4a09542b914a1f7446e85bd0e6250ac835851d11863dc47378e631e123f92b1dc44b11c558e622788e2a85722949d6942aac6f4ca430555f791c252548ef835507064394afb8f5505c603c47fc539b91ce1dfc9cd56358c7a5422b19c5992c63204cacf562f91921ac434955c58d5e1ad495e4f71ac2e089c10b4e9791ba184c2729074a297238446e840d0832209440c91472296477c30790e51ed60bec7aa8ecb1d7e3a5c37091b5902246d2b11caed2c4557fe47595ff0e62239a724ce491ee157feaff88e911d6571420b841b2c5a223c9a788e6ac5b06b431f8225042d58ae1ce837706d55716ae288dea63b301447188e117e243e498e56298f5a46c2a84c52f2a11588e9ea9622a0a33dac28e9050ac4f4ccc3d6836aac4b42f49b652918a424a42981d003221a4c0ab11d01526c24f4a9b9cc0511c62fec6069372ac431b5c826561fa9c6506a7b4c61d0c4a3afab0bd6171ed22382b08cb511e462d4aa40ceed29023aeaaedc8e129ba576a8cac109232957feaff840d082a23acb0c8f192c2158767658ebeac3704848b65611835a068cb0888deac330454ae555ffabfe106c20b8225042d585e8e695d32bef3da4afb8f70ac2b1cc447356138c6a229c9685611a69e239aafdc7310dc64ba26cccd992bf5583e72191aeac1b203440788f6a3e30b841718f551d9636bc12593a69e3f090447a558194fa516cacc8ebca6073f2c7f49302aac7335466c9562a3f347e47f455cba0fe223c8cb55ff91d657fc39888e6a46748ccae54e799cf256029e9d233148e4f4aad9d5b32466291c78f4ef9ab66291c9198ef8a72339e49c853719cf24dc298fca4724664c7a9c5d233148e4e2a910ce79244148e6ad99238a42f56cc90b4ff5ab663fd27a1ca471e8542de5239233216d4786523923323c14796523923323c947fead99233148e47fc8f853d5948e4f528f4ca47246647a28f3ca472466479a79dca471e753ce65238f38a02b48cc80a5205a4664812900d23324022c8c59c51edab6648cc52391ff23d93f2e73c8fca9fd339e47f4560bab6630e2b04d2331641581e9198b1eac0b)))) (q (q (q (ReplayFast.packedGroup 6 0x5af42d1959f04564a74aaf824b1d5a3a1481d8e9129725804b4e852d10e623a48df92f32c9d5b160438db10379593e73593b4aceb127cb605647a40623ac47388a511ba238401d83832c8e23843ee88e7114a237442f88e307420a8cb3a9531086e23a444795df06d62304b278838ac8f237c122964703464a72a7fc8e1221254546f9520391d61f7447388a518aa2bb45b38cd521ea2b6c7a292252c12480c46e885f19ea236c52c8ea329fe47bcb038b3524163c3468f96c52bf657245938225165e43a45b98f511e7a3dfc53788df167659fc2d196c12d7e50f4acf8e9d11c6301424f8c8116de5b1c7a794c7182248449bc9605242e4864a7981ad035606a472b94f711d2331461f9475189a318c63c92611cf2507ca348cdd18ea48b462f9221189233b4b058ce526e658cc2048e6ea9e7237c2d187dd114a53cc94e852d04964b92b62cadb1e8a4894b048ea329fe581c59a88eb18aa2d9c47388dd10be2fc4b628b27165e43a45b98f5127a24d6c47087dd114a217c70c849f2bbe41ac7b3907f11d2475c21b811522ea38048848df511be168cacf94bd11c54d6eb648b6715b63d1491292032c123a8ca7f9607166a482c7868bf1241e238468f8aed23de43d467a88df14de238c602967f074243e41518c11287a4d6c7909213184e2dbc6408c3f2c0a3d3c7fa8c4d263a4864631960b2cc94b9697294b8ab931f7445288952c2655ec89695c911bd5b260d195c6accb31e4624926118be3b9cb3256c7844a17448f9821911be092c2d196b51f0a3bd2b62c8eb11ce22943ee88dd112a584cabd912d2b92237ab61d5b12aaa3aea737d0bb2be242b48f353a78efe46a280ad0151e8d5ae6151906e9eff09147bf81a32b8d3dfe3ee849f222217447bf54f391be22943ee87fb11b61ef4afd929d042e092c78485d11f863e14a7992e52d724e9c2708e3b0a3a39bc83256c1a222173cb3b56bfabf61f7446087011f56510ab5ec8b7111644b2b20d5432af5591e47088dd093e41ac4748437221237caa5ec8e10546089424f95df20d652f483f88e9086e0454b239640ad7733a4981d0711e4e4c0ab5cd6b51f7d504e3f79412ad6f54c421b95350f9a23a2b5ac8ad0dc61f7ca7356b3a88251ec1b756b1a9fe581ab57cc252c153836a22911ea2bb2374115814522b958be2e6962e9c23384470688f4ad5b0dec1b756ab916e211c3539142ad5340bc7744e4ba742392a7f4ca7f01ee29f29b5c70111821f4c9b5510da0063c9c7e5910d1e823fa47a9517791d245dc4919170ad4f29f4b21c0f92c855a9624f9129112a23aab51ce4d1c861812b50cecd2ac1478e8f190baad3f33946738fd9214b102c20490a4ad3b210cad1569ba15a42dab4cd445042d5a5e12680d89b47368c8c152339e6a33728f1d44d23c559fe52c8adb2cfe40547679232ad2b2fc447088e3180a43e4a154e499c9246c2b49cc0d2cf15a461228f7ead1f23a408a843508d6465ab46c8c310be1f4c2e6910eabc7237401d95e2ad170adc9b456899d9a3af27b8c7e31ee259f2891c8db07ea448c98652af91ba10dc957568796e63d426f9c8e100763b426cfcd9f1be55a165849606aceb59d48be5683906626544175515aa6210dca8a8836ad0359f4b0c567f94b2236c56d88dd202a4f4c96d90aca7bb0bcc9ee5195a5ba4652b3ec7e307aa3cfc83f9174a40f23ac3e99206acf743b458056799846582ab3bc8eb114e3efc843567585be45e2b36cb5b2cd959ce186954cace347bc80a566f9892317ab36cc0d16de3d3c5fc566babee339ab32cc752cc959a60e089210385599e80a8b30aadb443cab68832accb51a473c56638346475aa26d0151e954f3e60c8c1b279e1c9c47b55e5abca23aa85fd10d1fd1562e46e813f044a217c24f88eb0fba229cac590bf20d60604320864311d20454a26916111c254c4ad88838abaf575c91c566197f63032b2fcf4b2ba95976611960b1891596e46e8437059e4472b2ccc190602306ab2ad3732c15588644796209d63087c0d68eb09d23237c47587dd2b123a4445385a32caa421c8e290e710523994b2bce4520ed59567df86431c7a53caa26c8dd044a04fca265653ac223b3ca1155f195fe2c049f18ecb1ed150f6598943ca1d7237411290eaa55f4abc46e543d967650f45a295f0aca3317ca35564f914e53344478882ac9b2dbc7a7564ba02a2cc45a2564980fe461ab23c8e100720be4872564591d61f7446088a7299a421ab21c0fb11e9398e73188e0ac8345d46db95f6a2c711ac47a503d834611940f091d6a15f2384a4394dd215d4d6e47588c10fba237411294d31e7e52f4453935b0b465624474907f210e475c4008f0f022a10dc8ba9197299a37542048db7207a3d5475e85d122c63e7ab1fc7cd26d5521e47082a3290d58f698e960a9cc7454c48691509ee354c441c51e9a3d242ea83bd2e520ed504e3f88e74a3e32004afbc40908163af2986d38111b600d4986917ea1bf1b5c4478e6ca6db3aa473a525580a249529adc89526b547ae018917a9fff089c89055178f561c043d355db8e0a3f1a85bd0b71e2248e4ab3d0f917dd4a361c38ed8a8131f7446188a5281150ae7709238aaab1b2c9fe55cfaab6182ab00c8df1f8214b4a5cc8ad274e539a768c8e1070645f297ac415081a23ac3ee92f511ba3b4446194b911d6) (ReplayFast.packedGroup 6 0x238421b90eb2cfa56a4b408f0107ae0f649a99059234206b4b248d96aadb237446f94d311d2239c08a94c511d655b44608e0b11ba237cb0c94d311d2239c08a88eb118253143808f7111be586447396bf11d53dc67b894c511d655b438088c1115223a4b478e012a623f4c74385d10c863f948678e1b2d9e45da700d68f11d2045411288eb118256a4b409353035a086c70d96ce9c17238421b967d2b52382cb408e0126a606b44708437044a086c1208e1b215e238a6cbd4451b2d386646e94d311d2045447588c1298a1c0470c870106c60d841b288dd29a623a408a94c511d6089446088a91f563a1c81b967d2b525a041eb83d926a6577c8d081ad1e0e2054760927b205e365c1048f0b1b5e416270ccf710e025314475849106b6386446088a911d24184a988e870c86433c8919176a0c312441ad8e1911d2448cad44d9791ba23a408a8d9720c2592475c56cf91b64b9c1bc9122ad9b1b449a5561991ce237c46e895511d612640a5962d2c32534c46f561991d210a4b0c9352ad035a04474556d918e18fc454939d22561f8c83f888f11d2586408a8429086e23842e687012ad93a1e41c8fd30b9e3c1aa84c88f2a115aee99296ba9d3b200474e8e871d7d5b2e729952ea9db4b74a765665844a4b7410b567f94de59fa98ec429022a11bc1e954bda49e3cfa91cd2391dc257547a9d4231d925842946c46b25193f2e7e58f529beb1c044648832a5831a6c96056a7ad4e29fa9adce6d233639d2737cc751e514dce12192c29dfb3bf4856560ba98e3042910cc771e515a86b5095409fdf259c7f753a78a3a4e9ab3fcb3b11be2c9c5768adb14b23a8c8f7967f11b53cf628e877f0ed159feb3f8f4b1e7948b682a9148a42730144718bfb242630345f790f92cf139e66e58ebca9e71b3c9fe528391c20aac9414f378b463a727a4cf491e6d413628c904c9e9f186430d88f6ab9340bc304564f854651fa79ed5d51dfa4ea479e8a7f14fa42b407b8ecf2c213a4679c91eead87309cb0450fb98aa48ea90bc37b06d1562e04b9186a72300ec1c19182a3bb2fbc90954f1a47a53c2acfcc6518f155e657f819d1601484e85c96af180a3b82886cce9221957ce59391e52baa57cc8f35673aa9a0c44b3955afab5e07a49c34dc7812a371ab5bce311c56506ab1ac54d2c6957ae5a88b53216257aa79ecadb11ba57548f392f12cf759ec57f535591524d5284fcaff1ed22c02a0ac8c1299a5052997d20311ce23741f083db11d622943ee932f035a23ac46e920307c2239c45288e1213e33d479e96b7287a571c46e543d91ba0f841ed88eb114a238479e96b71a3e0a8c6408adb1e8a11545768af521ea43e45f88b67244a480446f8b3b29362c9c599920b16923d0494e8a6f2d7258ac1208f3907060dec1c08c55220247bc61f90b12c0e59fc5af943d1e965a1cb2695d527a22fe485c92132af259e47fa96091892567c90c8c5f18f231d4930946923ba3cd49c88cc9198610dc232811507a55ade47587dd093e577cb5b906b2a113cf61ed83e111ba3cf424f882111d62294ac581ad265d562e2e888dd044a085a79ec3db07c2237447588a50fba3cf2997d32f2b1644da79ed06b2b1644b28d5cebf1ed646aaabbcd751ada55daa97c8e50f6a54ba965ce290c824b2a8e8c3b903524742a17cd711ade50ba906d20d1e793c367868f3ca41f48349074f419e1a483a7e5cfcb1e813d267e58f48ac0b581490b5481ac0a313ab04d60518993bce7799608a44b4894b044f5196ea3d42b03cb0b2c0d585eb0b88daac83590447556bdad7a23aab10d62111c9584eb0988eaa1bf437c4724f9b9f362382a23c555288d3bde77b88eaa85b50b4470552589325492a5ac1a329694a4694888e4ab4306b4ad0512fa25e23a293dc70324f554d6a9895349e073e5c7815335876e4cd2974c73925d1427e46e88e724060f841ed88eb114a1f74460912d213e562a91bc149246d480e473885f2406520487d52b398c64aca80dd01b2d85520647587dd29015036073940ca15702040df529989e24a62972c8ad25c9520647588c32bf6520483c555d91b646bcaae90aaac1b583467350a9a15253da81dc04d01ee0372acccc7918aa318aa40c6471dda443a721d3cd1c86520285dc09701b155fe156957ea0bf021482f56498126592293ac13f24e9479e8f390baaaff0504abf55fd880a100c75e566bacd63392a7fc6b10c661a4a87dd20311ba217c2e690fb11d6230ca7f50fba406173447088e711ba217c47588a511861f74a04951520d6421c896882f11d241fca20811522ea238c3458115035a236c4708681044a43ec0df8db71eaa3b7cafe90e4abcf2d6caf35597ab2e56647fc50a9812e42a2b39d673208d3ab662a8c5ead8b167ca3d5601a05e0362aafc8e910861b5c82556c7a332261c8a4558ba0fe45da901c8dd240604fcac5824325870894961558b91be480c46e813f2b164d02b60cc4b18aa317aacfcc5518c53dfe6f58f9eac8f238c7aa8ebd05063e7a901c8e711ba217c47592032c8e3dfcacf567586fe3d64953559fabf608ac3ee88a511be168cac4959f1e1e238cb4583a12cea526cb6088c12d8e557c0d681ab03524b7472b913725c223a483f8367022a37948b8963308161024b008f630496037c78596c51d79557e3ee88df2bf65b0445d949b114a)) (q (ReplayFast.packedGroup 6 0xe849278e95048e015cb6d844f2afa13a43de851d239a2294b728e4d2b72431ab71c8e1249e239c46d869d089e5b9447588a52db6109c39883a1048e015cb7194112dce0be486395b92c2e36bc06e80d91d7a15f47ca8ecd1fe156e647588e70e621f8c89687512b713936ab28427085239fc83a8e4d1d7e1b4479656eba49e0e8402b88e7089e5b6c47587310fba5bac88c88deadaf1c9cb6b52b1a15e471a946c425091a08e49464e9591d65b6c92796e3089e3a543f183bb12a6446446f8057074209344738daf01b242ec3989429114a025c896911520fe4d74b738ebd24e7044c6e99174a7ef04549fb4e95889e431c02b8e95089e239cb7288eb0e620e8412680d91f2a229480e8ff92db6493cab2842708522384939844f249e23ac02b8e9511ce1cc41d096eb2db549ce46d869d0a9a154493984e90f7a4ac489686870ea21d4c73f955cadd723ac452824d20f21f740d6912d2dd641fc8574e7789d241d274ac8eb249e237c3ee9118a4e723843de84e924e61b2c74a52738a9a1a7493993cd1cee451a74ace9522895bb6af582fd27e54ac64758f7525615bae06e96e71ec537260869038a65b0c2c996501b9ec2406a9edc3fd08064f6a985d30b232d5b9eb7394109ba7374c6e4818eaa6f3dd4a9b56e9a02e5b9e6f4913ca8ef3c3c89e4dad810e36b2924c08724915b6eb6d88e8adbf23ac452912cadb7239c92794289bcf539439b95bea86f3fd490c55af85e60be4ad74ee5850a0bcc1785659a08e0c0caa653f396a22d4c858961103da0c0c9f956d9a4e65b62ad7d6dd2b5d415e7879056a5374a6c4705213acf2484cb2c8ee52c225752a79c7d129e5493e46188ea9ffb22547fe54a391c21b5c44794a32336138c9279436a843236c470957d09d2508428e8e7f20ea3a7ca91547991c21ef4a3c561fa9d2587aa3cd47911c15b96787950a9e5b48b47f656e3856a5b8a700c8eb0c6e225470051c7a08e471c75e522d91c239fc91652b1914a421a8ecc1a523b152f6475888f29795b8e2e396e2a95723ac31f94aaadc75b8c9588f2d2dca093402b826b074242ec06c8097222a45ec1619410adcb4ac47968941089e431e0ab849908413cb679688e7285223a2796c8c311d543160ee81df209d52b64758637295950a6475873128514ac647092b111b61ef44739285218957ee42d885111ed431647088eb0e62230c42590c520f257ec7e3549fa93e23aa958d4b52dc53f366e781bcadc75b8c47588e711be22a431f87dd2ae95b8eb7188e72936237ab71c8df09325b8a984c8e111b61ef419a8dfb26123f341ca56e391ce23ac454863f0e625b8c95888e91e5a1f8c461939cadc7239c47587312dc61f8c461939cadc723ac473873111525b8c47083a10c7e4a14863884b2dca379c46d869d09d21ef4b6d8e7f2292504478796de9e5b2504227815708414ac6475888f25a1379e22783a100ae379c47588e70e624ac4ae08ddd06564c247968323064202046d48dab28ee3d8c05c93deadcb41fc96856e391d618fc474888f25a15b8641f883aadbf4e6c82a56dd83e607bc75e4e099c0a38248b656db8742015c227913cadb316348a356d78e5223dab6ac11f031d3c7627291cd1c9a4eba8efd1df1e395b4e04391849f9b3f341cb52b1856a4ac2b68c8c928f61e9a947c8e1204e4a3a8e3c087238d448e7a691172d0937b67ba93fc9bcf379c6f682f0a15f077485750619bce37b4aa350bb82b6054c85d8eb8a15f044c81c54178fa6505ab67c73111cd386e46188ea9c0344ac4cd91289e472d6c7a855578cf2555c79155fd94fe29f407b945b2bfa5a9ab5fc80312e61ffab18c59b2c613dc6a338ebcaa074b74a8155bd91b6296cade4e0ba8823f4a846c98b2119365e6139604a343575487b95f2a3c357cc8f090f72ba93c0612394b2ad03237421488dd044a5a02a51d4a322894cbe36b8720a87b1f74743568d91be168c7228e9da1ce3a748e25619ac3223ac39888e69d0f237c45385a31f864e547228e9d9cca3a72b40c11522c1531697893a92cf53866ab08ecb2a8159f61bc92aca4073a8c8f752f584964a72a45c8a729155866b0c92f524055866475961907c2237c473967d2a623864a62968111b63a1c46e88e711be3864b4688a925a241fc1ed9176ac33237c47388dd2cfa238421b88e9240e230c447934f035a386467a9619287a238a743c1ad0c861904ad88fd31d0e127c945568191ce237c454967d2a623864a6296810c7e17344619635226220cc3828f06ad03239c46f8e192cfa54c4a629681093e4cbc46f88a929155a0646e967d11ce237c70c82252a625314b4081ad0c861904ad88fd30ba2085ab40c8dd11ce237c70c968d11524b4483f83db22ed4cbe32186412b623a1ab46c8df044a53143e99207111e5a3424f934f035a190c32090930ba2085ab3ec3e12cf95b36b66941aacfb23acb3e88df11ce2374a84934f0c7e386499788df11524d3c31f87d32bbe237411286410c8606b4a6290930ba2085a997d32f11c559f61ed95a8ad27238c60290f92d2546ae28e91aaa12756c48494e1991ba2554aff84170836103447588db2a124d3c0d6863f29b5485e7ac9216aadb3dac31190d4a5831ac42e692c0a2671f2445586b52265586646f961929a623a447388dd11d6230411281152ada0d941ad83631c32) (ReplayFast.packedGroup 6 0x3f9c848579da5ba536abcdcec125b95e6630984f10c1141ce7178e2b11ba4ca474b907511b6139c83957978e624a5447255558fbe5552bcac7012c395e4ea20870120de238abc8c24b048e4b3aa50c031294158762e388c92e094c6698c961d27c55e3e39f9776af1b16f4bc5c7dd10be20dabc4c5bd1f453b661168ed8af0f0524a7e577f8fa65dfa95bc8dd0b7a4ca495b5023a0463b24797578584961ac410c52f991be3f0429688ad0b464be47228ebf24d21b84402578391be22b4b465781812e363abbfc891226945fe1bf917ea06b40d4ba5577d85563c9293ac8eb0fba126493a868b0d2223ac46f88a72a665df4b9b88e2aefb1a2c2ab88eb0ab23dd4aba88e6a697468c9a58edf23054e169c28ebc9e2b217c78a577ba88a3b8abbcc1ad22615dde452947d12f644c2bbac22725ba087a87dd46921f631dabb9c1ad0c6e4bca76bce4d125e473a850c8eb0fa64282ba5c8e91d7a4164ba557038b7a5c0a812d0251dad4f4ea96960caa4747347349522a2ff236c7b1917f1d794f8647082ab27c1574eae988e0a5e708cc9795349a6923ae2b11cea32c454dfe0d1822726fd5cd62379734a7174e2c9e988dcaee323a4ab989412dd558be31f962e9ccf22bc4734e739ce6399c8df54fba9f64a148be4dcb91ba00cc6e5576f91ca38ac7188f6b0e62468abb6d01325e2237a8d5ce331c5638c48d550cfa19e23aaba3d7212e8d3bce7798aff244a3d1456d8ad912622c02b58c8e529f20e52894c8e1267e10fa8efd1df11b95bbe1c196eea947528c4745421a8422372a8ed51d11d15b3647287bd2d993c7678e88dca94335c4a5055379c4254da94dd29b11b9484e90988e29bdb389c6f653558e7e4d52a94ce1f2a513eb615a8facae331f44b8c56ebadd623a29c8d39111b54e9e9d388e4a58318cc96056b79c665adaa8ac42d2a2955563979554a8131cc4a04513591d644d44c89128a387470c46f4ff79fee23aa9b8d44126e1474e15091d29fdf237c7f791c4a3b30ef48ec5477a3b651da932c2b724c9555e33d9556ad572234b5556358e6658d2797cf2f18d5448e89196b0a4c723841bd9262a8fb51f447550119c4638a447588a520215dae6be8d7927c55da66c18d7f27c55d9e2de9094aecb54c4b8250dd8f4e1ea486e5763a0fe2244af693f8a66345bc99891609b8b212c2de8fd29b171f4cb8f4de39bc6362c6e24dc7a27e364c89e576191d20454bb0575d91c200e4bae4f2d8a2e3cb29fdd3fb2db6237c6e390d8aec310dc86b4fc591d63efc7e2573fae7e2392bafc7cf28f9585eb0b88ea9e53044c0e254efa9de3ca2baec2f924d55d6e7669022aeb3164477f5623ac4659c2babcf552eab238c7cf8913227d5d4ea61869d04355d46474846f11d209b482e56f987425be2b12cce91a3e5892ba7c2b52b7d5d36472808d24ba46ec47487d32e453f7e46e884b09d23f7aba5c27322ed5d260ee819122d95476afb951d1d79546608a846f2a325242b99c1df2e654c761da8ebd20b209cc98e4f2f98da5174797515b9c6638bc42f915aae8f08947cd9506ae8b050c46e5331a7824cc2ba1c8e504ea4972ba0ce1928555cfe13491baae7b238c15a844f2a155cde24c9736ae770e8402b8daeae73123476c5367876a126415a9366ae6f0ad4afc570f88de5c3ab9ac08b03815cce04581bca7d32394233834d27d150460c99410aa531c147769528aa07089ca81573184da45c2b97d02f22795c16b828832ab7f0dfcadf5727ae4e23aab96c8451086237401d88e0ae57237434e85b9275956d6ada88deae5323ac463873f2e4f52ac4cb939ca6e33c3c89e55cd91c2109cae654539a3e3cd4a14945326e1474e14391d2ae4b3d54ad79669811659a2975c5c725d55c8e83f9134ae43068c1129062a677216499d571f90864202b8ed685222e5ac2b38caed11ba2b6488b96709d033a147408efea0af415c80e571b8f061e1c47b57038f9a5c0ab8cc6cd27f93bf68f08efd2ba95c5e42f87dd27e15c56471844b050e44f27c3c8e91d7a09c47c3571398ee51a2b88ce6926515c3e1369196ace707740ef9673061e0c4c75e570d91c64fec75e8f55050a551ab85c2fd2a9945fe044917eae1308c40e2505d91d2045482e5707830a060c89e5705933220c2b81c85f2b495c0675c8f8929434efca5056ff965e4ee45a592faadfb51043808f20adf709d41a254f98f7e53e2b7cceb900a636bab0dd0591d7a411cb0d56f79b520d9a81bd037109645827d6d44105463eb4470532b91ba16e499556f589d221542f756f386fe51fab78c84510614b261d092c89e7b1ef479e56ef8f7e0dfc9ad51e7967a479ab06d60d19c95a5e04b9696a28f02049fb502991b61ef4814555d91d20ed482c92ecadc7236c28e96e2a233230c9a34f2d8a56449a9b7c38926dd4f8e9f1911711b93fc646e8115046a45929f3c8eb0c7e4f9a9f0c8e106f64f82b0bc63f22615b9e47588c10e7e41e2abac8eb114a55d2a08c19920e94d7e46e823326bd4fd69fa88e0a18f124424b88f4ab73091496f929c9c9b089c0d1938caafb296c46d8a6f26b257ca9b3c42926cd5b6e6bc8d7b1afa4362700d3bb1ffd3a5615a8e94a49f4cb414291549d2b23ac74a924f2d9e3802b71c8db0f7a13a48d756eb82260fd48b84e958b8e3a54b7596e32dd6236c34e88eb11ce))) (q (q (ReplayFast.packedGroup 6 0x5c9c1c1863315b61a6498f98071bce386cb5293c925015c9e47295d129ca386c473972730164e72904cb3d11be48048099208ae3b480459a920aace34e7446f5845a94256ac8fe922515b623ac46198452ce26114a5088eb11862b6cad591fd244a4804b8e88eb15b204fc115937b308a5b9c473571d964e404c599920b241e5bfc5af971d16922cf4a528a5b307d59c646f8b3b2ce2483c97d971d294a296cc1f584595b26114ad594a111d6230c09f88e323fa4894900968b2026068cb4b83a12ba2610c473970729ca2cf46ef92091d72483c9368b5f0fc62d245999777164d6116a5088eb11be610e47195d129ca610646187dd27cd4bee59a8b4925f560fe53793591e855286ad591fd244a480456c8adb16ce3d04b38920b166a5ffc09f9372a6fb3d8c067578f91d623043ee978f11cd5c1e56d8ad92e0e4df442f88e90f9a5f1ab45d68b054e3a8ca5056719676237c9009209241643dc5938b32a94347f491292011ada2b648918b352416483c87494a12ce22cc2c1ed07f1fed583e3ee94bea34351ec41d57459d2a5d129c8c22b272147968f291a0a0bf0c7482f569787425a5a720ce412c1d60ee7aa82c5261560e62149279084160de765966ab06b0e0c155836aaf7709441d397baa3cf4bac47051a1a342479ab4bc0572d2d4936a2095bf11c55b1eb6388e0a7f302349fc4e6b9baa40e2730ce611cd647028a0c8e12282441c942924cb0674ca48715831b05e4cc2b98d73111d160be6f89196b05b36046bc8227208e021c0d191029bdb38a47dd8dec9cf32374137842d1cf14c663198695263160ae0d681a3269e237ac14c08d2ae1364e6c98d9d1ff13b86a7288ea9e2f35cc6b68f591e2d5abeb578c051dc15cfe1c1947ea93b0e4c11e949cae8723941c59742a87b217ca1e5583ab065cfac13c26b232d42563e69094a03f2394042901eae7311b411a837d2e713cae7ba88eaa5bf4b7c7958eb8b04b1264a6d4e11915237f67df9130a3173d2424e8fcaa37746ec8c58dfd1c21608ea20879d06dd608633c81e311bd607e15a906eae2f2304b8b558ba5be562ac0ec8dd108a3bfac0dc8e10f7a52da859c3eb216560461f09810b03330144719211242a559c9e85817a8820a8cb8f88e0b02b07740ef975d302709c475e581187d244f2c07c2ff2e155dd60c59774b01b04fc9a0580b8fc65d82a57d4af11c156e6bc395b8aa07091ca815809a0fe4f7ac03c38305465702c02c8e5211e467c94295089f2704fc7c955b7913e56dac01c49926855f0e47183a12f8537a63ee8f66aaa70394aa9573d91c65cf415a83a100ae37a47f6580182964002bffcaed222e5fb2bfed6ff2d0d5c6637f97189d0b3a1473e8608ae235c4483a5699844a5a62977cf5b25de4ca2bfdc88f2bc623a26e6c8dd021e37340e255079af23604a835623ac463d2abfcc7e31cce3fdabfbc5cd2feb217c41d57f3865e0cb40df4f2fa88254c42089080a8631b8ca18575baeb63cba98fca6f11b64d6498f571bae3631aabf8c4370b8e2372908d211180a30428f7cea323dd513e396944ead13516c7f4968921595fbe46497a4afdb2bd4b4257eb8742238abf4cce520820efc47457e78ca219543015585811a56140e157e5a9ca1cfcb9b534b88de42ba940c6b1250139d64728e7529f24d2abf1d2e12b7d5f860e681c9031d414e76f9052afbf0ad415188e12fbb230cbedc7dd2bb15f660a5962d2a4a237ab14d62911b5543647083832a1959f61c3967cafaf068430b88dcafab068c113821aafa7565482357d191d6230cb0b54b791c213a4a5b529b91c21c0446e88e110964a6a9b2c2a526c95f3e5a48b5e9cef212c73b56539fd2594aa49c7012e3d5ee642197b8aa7f165ca9f565fac46597a94dc8db11c21ec4274914b2536524abe6d61922795f2e57f8b010c42189c47b53198d5a1a4aab4d56926315f26593901323d1450e35088b9228557b683f95ed2375563e42f958eaf8f21147ed57ad881e54c4bc55683a8820a94b414f2790be113c7ed5161a22e2372bdcd72d2a625ee44704dcd9b9a37448b050bfaeee23aa9bccc05298e304490893791fea5824631921f28ea489c63c9261283e3374676907120063d2485f8f2719d23364664946918ea5eb462f57c5aa6a405aa31d46311bd5f0e47182872a795f0646188eaa82f230ca0b52ab9d7e4aac2968666af73381cbdc57bf86f64f74ba3526d824649b2bdecfc72ae95eee22c9124a2a30bcc8a857b9aa625cb48be57b7ab62362abdac8e3180a558490a57b391d61914aba57b191d6191cb7357ad97f25eb2bd7c26f1cc55dfebbf88eaaf5b5a4c624571bae3631b2bd5c2f305f2541a9e0c115278155460899550aeaf238c1519756af533e5cab855e391ba0454af157a7910e227496857a58b9a5e8e42f882e9f1f1ef47c7538f90aa164c9c75765a5363afabcac84b2f294d962139364ab9b238413a91532b9a5d92bd0d531084e20dabcfc8e1071600ec92d519391ca118c1a69192abff109caff8420a23356c488c554faa9e06faa1cc039287145a647587dd28f93ba63858ee8a78f04349e3515184de45426e5c8dd11c200cc6e5910b22d139966c08d8311c60a947aa82850896551a8e2d1c51cca439a848c3ed19a93ece7cb81151f6543367198e2b1c6241fc237941b219a23aa7f3ce852292) (ReplayFast.packedGroup 6 0x3dbcb6853d3a7a615d4a96589d884a11a41c78ed8adc31f74b70589b91b615542e3929aaad355a4aea5899ad3e33a2c4bcbf930915a8642f8f36b0936124a40517f9b0235fc6bc917f11b5478653f857d14f9491e59d88df2caa59e492391e11c625a82768c2a91da15d967aa97651d793b4601d843704d63b429a4d2e1269153fe2e694fead275134aea8bfb2d256256716942ab1272d4cc108b50aa83360c6c095609c5b38ac7169540b12338cc71a9540b11f35e46bd9560b11323947b59888b11b2fbc8ee90b929015a86a2d96a0b11746047aa579f91c200ec1c582752f3e251c7ab58898a361ccc9da5887a4d2563ac42c8eb114a55eac41d1c51d7d620680a98689efb5abc62452c7a58e3fba97dc8e105460be497d5697ad2e3ae26d3c3a11b4e4b8290bcd771aea4e8490b5875acf252026d3cda701b13ff647287311ff9491e47196792caa491cc3a4eab91ce1b8c7558f7cb0ff2384c359500adc3171cb70535591224d52c3ed60b26ed61ee5fc984aaccf599c80a5879a79e50aac3bcecd2ac161d685691e0b0e70d9c8f3c2b523cd61c69e492eab0df581c475584bae3a612ac36c5e11fb561ae15188e2ac131f8c2e8841d105d36466c88d9b1ff136366c68d951ff149e646e8eb924f24d7abf8c42726765fc4418533fa67e10a4840560d817a03048814fd991d24164bbb52fd91be2cec31a92fca3c7237c59e901323c554b6a968fd90af658329bbd6c326ee5822c34d0132b21619e2739356b0cb09d416e5863ad264772b69c8db01ca5b4aabac7e32ae9487e5fd8c052caa3034624948118ca487c9118c7918f6618687a8c5718bd3ea67fc8fa901c1564eab995929ffb3ff447254afab6252babb2c193009e459a87bd0f7164e5bfac0dc8dd30365d926f6cbf91bd9617e46e884b1d2d49d68179274a4bb4974472532ba6562372981d32526054cae34c932ab0bb14b48e1585ba98646bac2cd36f06d53aae755901c9f9b2fec85c4fc9914e3f228a8d15111c137566ea8fcca7234e4446d58579e965134a2d967aac9306acb245855843e24bc10d4ee588aa015c1d08ee4abc3237caf095b4ac431ef4b105541aa82238487c88e2aac355844715605b0925812c29c8e11d7a3d5497d58519d465ffc56d52fb87064bea86bc8e91d7249bc08690d6b09f445c748944cab5b0774ad6566983be59a2c26d10127094a465769290aad355a4a26584bac1261266028c0cb08f3bac4a59154a8d3498463a946928a550361d0940ca783237411293c0a1c3238417990e0a09b239439d904ca1cb2384179827121c940ae442902aa8e70a141f383e328e55f0e4718d771aea4b84be157d383be4164be9516388ca458abbbc8e9076a56a2b83d4c3046646c28f3d4410546479ab03c8c32bc9574e27695d29d473a8cb4296072a5647ba818d0311f0d610e30b811b22d94bee01b926ab07f5394a3e88e6a6f71264b384dfd914e37f2c05d175080a523a940d0152b225934b52d013308949761bf925c9bcf3eec85f531fa8821c041b757278f521e9ab38c84b093e5e32a5ac13f26e5546e237951aa5a72154969527580ae180aab6c77d1e9e55b2b85d70b060e411ab2cd68730315c2eb859658a087444c994525991ce3dac8d3568ba3de5132c22cb3b2899439e46f86b121cd4ee61d088e2a583238427487b1220d402647a954d201143a68b7894122e15ff646f8b3d20262d147914f399e725a14b03952b1d214a469048af52c0e5ffc56d8e90a11b239436b8899211a4a42902d2052ff93d0e9048f42ac1330a4b04548198525202b02cc292c0948466139480a98f531c908571da98e304a9e8d3d1242137b69e88c129ea32d747a8564d96ba5932779cef3166548067799200a44b48945994f47a44a48029c5d38b1e8d3d2e9c58f4a9e9b4e2c5984ea39d463d328fecea323f93ce679c8f4c9e1b38c47865385a70a238ac1dc2c13075384670888eaa5bf511496f558b9ada562a78ecf1d11b5529646394a4a49b1c049265817856a605aadbd5b711d55cfe151973eafb31264bec550d857a5432bafd75f11d5541e6bf95069f1f3e3c47055ed911e57b29e3c1a5278d4f769ee88e0af8f1f4cbe357978e7e5e5aa9bc6412a6d6106c2088ea9c47388c6f65587ab0e23aa936c1a524d95de63f19778aaab1bfcaaa55299c4654a2a79c72f29e5403e473877b0dbe403a786d3290b1e17babfed20b2ff960061159800affb5ff478653598b7a528642588c10e0220c2869c7e30fa6434a904cf3923f9448e4728f592e8556aead58f45244a480489188e324120a8ca5088eb0c6e230cae888e729ca41e2891cb271666482c90796ff1d46448abc7c8df167a404cbe75209ab563d1491292092b563d1491292012f1e52849ac95ab1e8a48945378f3922465c7459a920f21d22cc49c592c114b55e3e5938b332416483cb7f8ea32245482646f8b3d2412404c9078b5f16922cccbc78b26a1ef237c59d90f72f9d438613890e0a94356ac7a2922516ce3d04b8e8ea3224556ae47182a315b6238cad591fd244a4804a5093b911d62b6456d88e32942611474a88e52d16230c92c8ad900762b6c4718e9511ca410c56c92752c5e52d446f5259a726126447394e506361f7492c9670a7735ffc59a920b241e4ee4b7f90e9164e2cc44759727118e529498f572795b2)) (q (ReplayFast.packedGroup 6 0x4d84c2b5653964e2964c288b2f16762d14576965311b547865938a5930a22cbc5a291fd244a5bfc46d8f231ea24784b114e0d844a383297bd2f731055a9679196a51ea140de70d98a8ad17237456c91172d15497e2aa88c7251149fe62498a8a09733144748cd52d3e412a6d9c49902be3f927a6d23d1e1a498447390f5243651ac7a64f3599923cd27a6d47528a5594eb2994c4ad773f3c91e8f0d24c2239c62a90f5243a48eca3596baae2748eca3a97131e995aee91f8cc928ea5aea8c5c8c11bd1594e9ea959123c34784b29581391d2109ca2d8fe930263f62981ccd5198a23a44738c5521ea48749815563aac642f480191f923155b367b596ccace7238423782752cc659cc73152659f7e4d3aba6cb67164e4a04a62974d15fe2c0481e81a12d4d38be66288e911ce315487a9219258a317ca3a926128d63d32bb0cce528020f040ef9734a1d723a446e90eb2ec13bf677e8e2f24c957fe1bd82ab093223a42378427076a09d4aff93ff02be05746d9808b1eb20d12751cf071c21629e1259752b0af296446d985728994c766769624a5e33c8c9d48f231ea24bc4b3d944cb0af4b6c7a598571c6642b26e6c14b044a11bc2148dcd0296089408a93c11b6e4c72badcfe923c25d6a79ad38b1e6a629a78bc37b1e2e0da418d9698ae9b5314ba6988126c23a8a86dc8450b7a20da725ce4b26420aa494e9699220a0c7406a90da9c970dec1b58f1706d20c6cb4c92dd288a06a472580d71fc9561eb35969f2e6a541c30994c31e055c2e6408c4118aa487462f94751e1a4984a0f91f71f9647e48388ced2e163324a359713312b6254bad5303a47651d4a35923f24563324ab19302ad773cd4921938b2d755d36c3494c4a1d72374213846f21d655dc88a501f91ca0c7480f579f918641e2932cb272baa594c8f2568d91be229c3ee978522623f0cb468e5b1de94dce62a921d18be3c34c5254c596762d1446f9591298a4a02c28d1fd30a155ee47588a92af5412e66c9624ade33bd4af44eed9dda5bc4825813f26e55bc647188eb11be18d447396f111c63ddc46f88eb11ce526c47288a70fba499431a953306fe5e7c139974caf3f412c09f822b11d6238c46f88e729362394bcf88a70fba4994ac3979726f6126431a953324fe497c0889037249a217c41c56f191d22244bbf9613093e5e5a932c8e32096239c745926511be526c47288eb0456127c9d181a92ce93dde123973aae975b546c1974aac4b507cb1250b387ca42ca9f7c8dd0d4a39dabeac499093e5412ae8cf2f22f1513e2a9944ea09723ac3ee904ab15b47ecc56504b91ce237482588eb114a561c39888e506fe539474588e3254e4dec47082a32ba1412e24f904b2fa962b67a48ce9217a47e2ba7d22b2e9e47dc6728ce71e92102cc5691f8afab3bb49a0504b91d61f74776904b11ce23ac39888a5112a577c496949b2faa237a825c8e702b2055c46e88eb209623049f788e90fa65dfc7bb96f09d1723ac39f88c10fba42fa9f7d3ef02aa054489188e0a097239447388eb02ae05540a8815911ba238cb3a849f20964fbc470815102aa448a825c8e90b2622443e988452efe412cb78863b0c723a2c75d8e390c924f629f7c8dd109605649f7870102ae23ac4609704aa6f47dca9b58c1a3f23f2a9f7c8dd11d64dec9f788e71dda24b4a4d97d511bd4fbe46e88eb02aa05444728f5906fe238c9bd92a6a21b57746769071243651aca3a8cc91e6a336488651eda3da51aab81c8452e0543462de969ca7034e0486893eeb17f50ac91e58bd99ea41c2c5dc15702b25c12c4ad89524754ade42592b6adf736ccb7d58b9a3fe47d2818c8e9086e40c2776c8e71dda23ac31b96e6b15b408cc5656d5a4be5b5475e58b78fc64e72905cc55241562a690d959f244662a2c53d1f7314d54dea9b8fcab16b486cacf98a49e87487491d92232442608aa1dd4012875439e2fb90e6a5b33ce496c8f42ae9f48acba74f4d99923cd4b85932523ee3d32c59cc4924154ace95991f8b16347e47a458afa456507c7e78cd4b15b51ac8388cc9264962ae664970aa417487462f9475241662a6913926123ee5774c53cfcb19da54dab49cc8118aa4874a3a922723ee3f2c8fc907119da577493092c5241631ac636945d18be0d2c62493e32d256296a3a92613047489caee974fa3ee33b47a6cf492a6f41c48fc55b3a3fe31dcad9522998ea56ca8facc7523e949069208cea9e6b3cd4914538b9e6a337aa0fd41f24515c2ea0f8cde9e1b319463d521d98c64872905cc6318f53d1e7a3920aa403480490551f79a3e47da8fdcd1f23f547e668f91f8a24f3b7c8935431a8623aeabe9d7d311d151cea3988dea32b35bc8ca4e4b9ada392aab6c7792ad937f66fe88ea9bcf379c475583fb07e23aa71ace351e1936ae6d588dea6ab18d49aa5621ac422392c07d80f2e153b961518ee4a6cb0ed49b2589d891e6272874d0e911d13a8e751938aae7310acb9c53c787724f1a712ce252a6d61f6c3e88e29d473a8c7a64eed91d6230c31b88e7281222943ee907920222394a99874506fe3bb447183a12e9e608c42f882e9cef39dc46e5235863a48d2c51c61720e95a1613993e29e873d0cb4258a190be173441b57278f8e5c9ac32c43730c936ae04b8dab1ebd5ab615196acaf5f23841bd97aeb13f0ac415b9696aa5b) (q (ReplayFast.packedGroup 6 0x33d4474959f316a498467295dd2c665d3c62a8c5eae2723946208c4926e61f7442f8d8928825c4c5f7837b20dd5c4e46f81a30b7a23a447197132856610caa0988f022a0894753571399ea331464088e91f9e48f4786926118aa4874b895373990233144748cd50fba217c9b98ce519ce58cc2059023243651d4c418c5518bd610e46f81a311b650acaa0988f208e0914c6690a92ea6558482c810d308641d2c32c03930c95b06c6897df11be238c47096c111ca5694c1197df31a223845f88bf911c62c9cc288b2f23fa4894b7f97fd1e8e4834a63971d26ea5b044728c4130f6569446088e90b7a33543ee885f2f163c14bd0963d18925104474846f11c2237c0d18b670b7a445c67a8cc511c62c9c576962906f654048f1904527ba3154b4a904718be3c34ac38f429e6b486ca3594751e69608e47488c111c2239413a81a30b7a0a8c1bd9335203e1f7442f978b2f42411486b8d872c71569647182a306f641bac41cf0d24c233144748cd531064dcab60c8e3164e614459791fd244a5bfcbfe8f47241a531c5f88bf92e3a4dd4c6897df2d82569446088e311c243e45f88b67222e237c5938aed2c52478c85c967930925a546259823187e23841bd88e908de0a8c46f81a30b7a5b6cb2798cd065e1f7442f95ad2f424f7486c5823998a239c87a921b2b3e488c46088e919ea48f4737945323ea315491d55a591c62c9cc288b2f23fa4894b7f97fd17e22fe4b8e88e121f263445b397df222e237c576962923c642e4b3c984911c623845f88bf931a25f7c88b8b2715da5b04c288b2f23fa4894b7f97fd1e8e4834a63971d26ea33d4ad25629a3de5b2456c55a5854632044748fcf17f243e446f8b672d920e8456c8f2123de30fc8f190b92cf2312471756c18fba239c398885f21ea238c5939851165e47f491296ff2ffa3d1c90694c717e22fe4b8e937511c243e446f98d103462d9cbef85bd222e404c59e8cf5198a23a457688db05465b0446087ad1e0a56948b497a1180a58f43d1962930922b6490d91ef23c65a54625959f2446608c1229752b047445c47494df187e29bcc1156c191ce43d44718b2730a22cbc8fe92252dfe5ff47a3920d298e2fc45fc971d26ea6344bef911719ea2bb4b1e9849190223841518cd516ce237c66296c907422b6479091ef187e478c62496952b3e5b0493095dd2605537e46d827506f61d6ca6f582399aa43d466288e915da296446d923d1cde608ca298ce519ce47d4b198811215a47fac41cce52bba58ccba758d1afbe16f447188db11861a74c68988311ca51a442584e91cee40841d096fd1b8a4bac80285fb279249f4944546991ce631cc4188e511c2238c151837b20dd620ebef88c30b7a57a447398c711c623841519883187e0e847905883964e614459791fd244a5bfcbfe8bf117f25c7447198831e8e4834a6393752c7a612464088e91f9e33d46248e2eb107230cbef85bd11ce238c3ee95e9318e5e9447094413106238c47397df15da2964c688ad919aa16f446195e917e22fe45939851165e47f491296ff2ffa5c747a3920d298e4dd43ee97a52882631c88b8cf521ea58f4c24946919022cf446f8cc511d229bc1d097c91e42516c7f48c3f24fd620e472837b20dd51a664088c319ea331447490f5243651d4b4a8c4b2d82567ca3458d191be23a447198d13106239cc6398d12fbe230c2de8b2730a22cbc8fe92252dfe5ff47a3920d298e57a49bc588391ca4cd482f9882b0ef2c9c52c88db2cf2484cc489623215a516cc3b537991c22fc49338c3f1fea61ec4709267187e32044748fcf19ea58f49bc58d191d2230cbef85bd11be238c3ee885f2bd25e2ca829531288263444718b2730a22cbc8fe92252dfe5ff47a3920d298e5f7c2de88c32bd22fc45fc971d26ea217c3ee950528825e2ca9888e7318e3204c3688a519aa23a408a88db0d3a237c67a8cc521ea1cc4843983d035a1a2cb1e9849044a5efc0df8db7187e3b7c62491b1206e4cccbae966ab1a35efc47258cfa8b63c42c66c8df048a068c6bf8d8128c624a4af058c791821f74bd897a52f6651eabefc8dd2fbe5b2446f527facd649fabefd7df1182583c47387dd2f4a1c247e396e6afbf237446f97df2d91632e11281a331915f7e5939851165e47f491296ff2ffa3d1c90694c70b9a230cbef98cb11ba23a47e78c8124ce239461f8ff5318d632eaf488e0b1930454a8c97f3066e4a9ac63c8c30b9a33d4af48bf130f658f49bccc491c5d5f7e46185cd11d223748fe8b27244a6144b7f8f47165e5ff490688df11ce238c66a97df2bd25e2ca988c552f7e239446e822503462fc447088a50fba3204474811519ea331487a87312d8a60f461f8db726f259ac01c83a11b224592bdfc1a311c211bcbdf58c5a3c65a52c13c8e903564b749379826ad8b068c23782252a325d1c19b93dcac531e8c42f85bd11b6176c2f085df253a58a412585192d8a182ac61c8c12c1e57a4c6185cb1f4d630e46e82251182462caf485d1042d4f6642f88dd11d210dc853964520fe20bc2e892d6a4cf23a423792669beb173441e885d1be953165939851165e2bb446e8adb23de53129bacd972c0a43e49ba58838346383277ecb2714b247bca268efd11b54f9e46187dd2fbe4f9ca7295f8b0af11bcabb95f929ee0ac40d49698a0a3414475f5361a89a) (ReplayFast.packedGroup 6 0x92c93a4e4b964e47f491298512dfe23745978e7f16762d14bef8aed15b647bc9788f47241a238c9f38b67298a531c64088e92cc63f3c67a88e117e243e47258bf911ca30fcb8e960530f638bc62496792cfe42e2b31d7df11ce1f74afa8f0f180a168c42f96b519aa2c9cc288b2f1cfe2cec5a28cf5198a23a447191fd244a5bfc5768e0d19024f9c1d08b67240a5a1cc0c9663222e16f4ba78dc528821c14b7e8f9914de3fac7df926511ca30fcbc1907f21ea3fd41258f0b316a3f944748115253a05240b592dd1bba37948cb58b595b25a2c77e964d2caa61f462498b52cd65a7c6d786132b915d3e8fe8b27244a614447197df11ce38349f38b67240a1f74b7f968730323204602885f19aa2cbc73f8b3b168a33d466288e911c22fc487c96b91cb20dec6cb88e5187e43d4b61921b28ea5d3c47188e121f247f4593922530a25f7c4738e0d27ce2d9c90287dd2dfe5a1cc0c8c0517e239646cb885f1cfe33d49ec8a6f2ca55d3eb45964d2c7a3124c5a959f19ca4984b1995dd2e9e315462f5663a3fa2c9c912985111c65f7c4738e0d27ce2d9c90287dd2dfe5a1cc0c95f51e1e301442f8e7f167633d446e94c52c164dd49ec966317de2fe46068a6f2cfe61dcc46937311ce5f7c73f88e319ea1f7442f8e0d27ce23745b394c5180a47f4593922530a25bfcb43960b240a60649ba93d92bea3c3cb318bef044a23a408a8c811152168c40090f5317e30fc237957729ee615c0d497f2b17f331447191fd164e4894c2892052dfe5a1cc0c8c05298a582c9ba987d243651d45fc8c0d10be335459d88e719ea23a4537967f30ee3124c5a959f19ca4984b19840b2bba3864c5f974ea6e731049b9566391ba0e84b5c8e4b05460b2c16388e52c3244fa9eccc8119aa331447488e117e258f47258bf93092239461f90f51892486cacf98b528ea498467295dd2c665d3c62a8c5ea1a73e1cb1ad535270939fe47397df1cfe383446d88e32c6a2374869870110be3712869c8db11c6239cbef8e7f1c1a58d446e94a50e7e068c45490d311b6238c47397df1cfe3834b1a87dd27b1434e47287dd11c223a413a88c1226253348409531054658e41bd905f266a45f46c3cd8721ad4f66bef88e711ba23044549087299a217ca825635848a1cfc46081a311d20454112963511d2045439f88c1115210dc9ec90d32db65b24823863f219e598ab1ac8e1074258d4472846f2e42541ca6a81cf2d9262dc6c793c2a7b35f44b64560f91ba499c47288c10fba583c9ec4e0d8e7e2304b5a87dd2c1e3842b18c2cb059a465a73fce7f11ca58c4bef8e0d11c539fe47188e72fbe58c446d88e9074258d446e88db048a068cba984e90b7a212c83a86111d2e39fc7b588e91f6622a439898d10f7a1f7442f8e0d2bd25af46c496cd11765b04bc9907f110a4c5436886e10e465b1c8da82cb059a45d2b1ac731034622a4b6488c30c7e5f44b1a90cf1e0e475ca9481cf205e4a1a9b9cc4926e5383642f83a127ce5b24b7e8dc511b95b06398885f0fba068c46d82452d9258e410d88dd0ba2530c6c495e91cee5b0445d9329110a5b8cc64c5751fa158c647188e1054658c480991fd164e4894c2896ff11c633d447397df3192383488b8b2f15da23a447094ab15b247bc80a8f2317e20a8c1d08f21187e1cc4c208b672b2261ec7a3920f27a23fd47e78c812c7a3124717563191ca0dec83758d19186419c9e497d09c1b23a447088dd24ce2394a55c731086e089408a82a3034622a4afc96c9118618fca5598b7219e54240df826b1b4a3832c64c8e311c20a8cc6488db2fbe239c3ee885f31a21cc4c2096c915b2331464088e314b247f4593922530a25bfc7a38bf1241e238487c8c05242a2cbc5769629222e2d9c94096871cb24dd487a8bf92c7a612490d947511523cdc66a82a319ea23a41d08f21187e3124c5a959f19ca4984b1895dd215a5d3c91e969514de4792c64c8e506f641bac68c8e311c2239cbef82a311d2237421b97bf11ca1cc4c2096c8afbf2c9c59e88df202661445978b452fbe579cb4595910346238c5b388e711d2634446f8b2730a22cbc59e8b4520265f7cac88b6711ce631c5939851165e2cf45a288df20265f7cac88b6711861734af488e70e62237c5939851165e2cf45a290132fbe56440d188e316ce579c4748aed11c20a8cc649117289a47bc56c906f044a4dbc08a88db0d3a230c3ee88a510be41e4c36983d0d16553ac64c8e311c20a8c39888df03462cf45938aed11ba2b6c08a8225086e47bcc64944d15fe5dac98092db1ed641bc890936f02c643949f18e9b1b6e518c76f907f2ff26012c68c8e508de55dc7068d77318e42a2b45caed2d154d8657688dd15b647bc9b056c1a88213a442585bd2d9209141d097931e425d4c8398e7f2d995f7ebef96c12e2e238c5939851165e47f491296ff2ffa3d1c90694c72fbe5b04602960b26ea236c274884b31a22d9c88b88df11ce33d4576962923c62fecb2a98492e26445c59391e3180a236c274884b0b7a237c47488e3310662946248c4b187e632cc218bef05460dec83758a591d23f3c6408cf51c5d620e47390f52436301467a88e319aa1f7442f8d892882620c6248c4b187e62945f7837b20dd62964748c81198a50acc478e2d2d3e629462a92c4b107217c66a8cc51902239c87a921b28ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a742aa83a12f665ec434196d128f65b84aad8f65205e3ea42bf9461239a1d5c26f9430b1031f74c4093e72fbe238cc0f936f0742239c89091b511b542de7df84df201546d645285a3236a0a9447485bd10be562479b88011e1e42dc2de88e9084e106c20e913d2a8e40bc16086092b52429499450b79fca092c97292751d964334a05913d082a60eaab1c14b044a5494bec97852f05620666a8cc51902238cbef93e711be068c62a88e511ce43d461f8a5923fa2c9c91298512dfe2d9cb439205165e448488b8aed2c526204a638ff5243251d48f18bfb30964b1493095dd24560914b1c85d121922b6446d975320262cf453788e9180a59546248c5f28d6332466c93252ac647ec91f8f49247647e4b4a90b7217a617cc4c53e78fba236c890869d0b725f7c471981f11ce229447287311fee2214445885f27ce168c35896172cae182c45e8691319240629f3d3e711c623a4bef88e522423154c0f837707020e84b9b8c81084e0a9447390f5187e33145939851165e47f491296ff1e8e237c59e97fd2026068ca92911f168a5a2c90682232bce531c7fa921928ea239445287311fee222c4748c5511b61a7487a8cd5187e33144618ef720f2191c345911917e261ec96292612bba58f46248c5f28d6332466c93252c4a401c76d844d27a61084bf49596a7cf238c9f391212fbe238c62a981f26de5cdc64088e7198a239487a8c3f164e47f491298512dfe445c576814b15b247bc59790152d4a3d1c90688df20262cf4b4595e7298e3fd490c9475114a1cc47fb88e3074223a421382a519aa230c20d841d1dee41e43239119213a2fc4c3d963d258a31249308c5f2bba412a9e9c8db27a649dcb4f56e1918e217ca3d96e12a5946d615291b4a09751ac66493252096013417c9016a13b236c34e85b90e62139474b909d10323e5cae5928527fa4f3472191aca36b013417c940ab0ef30146069876ac03168c3098e450c12092cb004e998dc23a648da5121afbe23a446e88e326ce44829d4c73111cd42debb58fe9216d448647388a511ca1cc446e97df2242581c0a582252192085c0d693452f0a50f2890c8dd2fbe237c0a58225224143260d18245219155664429558afbf5f7c47552f1964e61445978b452c9a445c8fe92252dfe5a1c576984b25e22feab17c1c12206530c7d958c384524e1a9a9d0ad2cbd598ead88dc4a5e329bc77e57dfafbe239c978960f2cc5633e593942b2a82623cab09611319d583e46087dd10be5b9ca669504a04b3a048124e7f91821f7442f9645105d598e47392f12cc639fc46d97df11c62374b0793532fbe4bc447388db2c1e630c39f88c10c7e1554b178df52b6e4ea4a8b535391ca23a4237957724ce230438083a10f62089408a873f11524cd4a22962d2f0a4d4c89887e323823ad48ca94f51d820adc02993391e0e36642a7900d0a5e449c73d81bd26c607d499e9034a32b1c043d8873f11821554b178df527521e9a8e0c7e3288a22a47f791c10b4a14bc8ca93131e0d4ea634b86a11edd583ebef92f12cc6238447388e911ba045439f843711c648dcc13960ea5e3238c1d092f127524bc447183a12fe6419c61f96fd10be3712833c8db25e2419cbf990b1164e39fc59d968b30a22cbc5a297df11ce22a439898d116ce59348fe92252dfe3d44602960b11c633d4b318f47241a531c9ba8e2f17de2fe4606921330922b642de9117190233144748aed18925aec3ee885f2bd25554b5e8dc511761c145378fbf1dfa56dcc3c53a991ca3c84a2082a311c2217c6e250b18b7a1a8c3088e769c5f30141d08c812d720a8cb1596db06f60e0461f987d1c5e3124b2a95d516a22d4c85893a929a26132717c8e91f9e38bac26c1ed30995fce47188e121f2236cbef96b906f630fc5938e7f1676419cb459851165e2d1447388a925e21cc4c688b672c9a47f491296ff1ea22fc45fc971d2d863d1c90694c72c0a2b6488b8c8111d2598c7e78cf515da29bc77e9863189238ba833d2f111c60e8446d97df2cc623a48338a6f25e2238c47397df11b62c9cc288e7f1676598c454873131a223a4bf98c3f23fa48945b392052dfe5a1c6028e4b17de60647fa8c811f9e33d4b29987d17f23034c3b8c491c5d419e47292671e4262d4470944130e3230cc389066a6ef5b0c9bb9541311e5844ac84e4b91c623a446d97df2cc65fcc61f91fd164e4894c2888e711524bc439898d116ce4814b7f9687165e39fc59d8b451c96089408a85bd07425ae415182cd058e48dc7d29827205e086c12592b49c972d9c398822511d204546408fcf11c22fc4b5c82a32c5610dc91b93d107023fd4c13821b042e0904124816702d2392c97390e52b2242c4af593f32989392e5f88cf530f638bcb1e8c48a98b440476a5827b05641fcc1357f3844a04541d0846f1e4255dc99a82b725c24b748c797f3066e4a9a978d7df11ba238c1d0966311d24f9cc5a88e52fbe168c47193e711ba30fc59391fd244a6144b7f8b2f1cfe2cec5a28aed15b647bc9788b67298a239cb318e4b2cb62fbcc3d8f47241a531c7fa8bf9190223a47e78cf52cfe47746248e2eb16b11bc7909577266a0adc96e9698acb71cc442f88dd044a23a408a96b9054658ac16582cd058e48dcb2d83812c321744c5a83a1076e0fa496e82f12e9e086ac5ad5092b5260ac973821aae9f) (ReplayFast.packedGroup 6 0x409475f501591ca238cbef88db2fa63c645378c3f14b247f4593922530a25bfc7a39121222e2bb4474988126ce2b648f78b2f202a5a9490693cb17de4f447fa88e11f9e33146409737303e239c62a90f511524864c68947516ce4a045fc987b258a4984a0f8c05181a491c47282b51e3216f41d0844b11d20ed4470884b11b613a40d182452c725d4cc2a841330be452c7d982292d9a41fcae5916f1bba41849848ea4a48f2cec9238efd1892633c62f923b28d648fc6649243271633bcc5653cb8fba239447197df056a236cbe9988111d23c641d091210b7a4d9c1da93cb21625ddc46087012db64fc479f954520fe2214445977121a6239c76588a928663dbc843944f29324e947df86530c9e403cc195777b102238c47493cb2fbe0ad4213844b303e0b1c165977707be551a9e5c8e511c65f7c46d97d3310223a478c8a6f21f229648fe8b27244a6144b7f8f472242445c576936715b247bc59790152d4a48341da8fcf187e33145f893d11fea4f2c59d97d1294a23045b38f3f25023bf483f987b17f2618cbb8971d1892604c4738c5521ea4b1462f8c052db6399490f8e6f2c2256cc77c57d1964e238c47497df2fa662049b39121222e61445978aed15b247bc80a91fd244a5bfcb528bf1187e3d1c90693d11fea4f2c59d968b11ca3c645378fcf198a32044738c5521ea22a490c97d128ea2d9c9408efd25e22fe4c3192c51892498462f941f28d633249c58ced23f63d248fc90bd19d2490c91f969524753be677c8cc91b214f2e47488e51e320e8421383b511ce068c12288a92fa2615411182292796230479f90872db641fc32a86512ee23e1c6d7902f29d54f2e47288e926ca239c9e583a1084e0ad4225962b303e4ab4bbb826b05824eecb7b9287205e16f442f9601256a426c32c8f6b20ad5f4e3ee97d2a7f7237c9fd96db1cce24a4c1e97712bc15f4e89097d32e2e30fc5938a5930a22cbc8fe92252dfe5ff47a3920d11be404c59e8b4511d2238cc4097df11ca44849d497d326ce5a2caf394c71fea239c87a8ad914de0ed47e79117198a2bb44708bf121f261ec5fc96d11182315490d92c516ce51f491195d520fe5dc4c31981318923c4462f923b1cde47d4664938b19da58949218c051df15f4e46f97df3102238c47293a911d2448446d8c8126ce068c122981f11ce5d4cbe984e910963eccc258b672052573abe9cc3f164e2964c288b2f23fa4894b7f97fd1e8e483446f9013167a2d1447488e331025f7c9b3968b2bce531c7fa88e711ca43d456c9737190229bc7e79121222e331457688e117e24d94c3d8bf918aa486c962947524c2507cbe991e930c6312462f946b19924e2c67691fb1e9247e485e8ce9248648fcb4a923ab097315447498811f9e331461f8b2714b2614459791fd244a5bfcbfe8f47241a237c8098b3d168a5a2caf394c71fea239487a95d517f6612c90d9475258a4984a0f8ad9275229bcbef83b52242445c57688db0b7a452cc2f8e772d9a185c83f963117de47746248c5f28d633249c58ced23f63d248fc90bd19d2490c91f923b1e22516c7f490ad1d9e586abe9c8e9084e237c12283b528b63fa4be98fd91b5643226c8d24327164c72a41c0f1290536364708ce519ce425c203840b291e50047aa95f70a3a01346c68d911d1a459aa47c245290603bca478db4b1031f74c4088e122425c5c74c58cf964e296446d942b319e624476694d12d353a664738e990b46301452c91fd164e4894c2896ff1e8e62045f7920f11c229bc45288e50e6243d466a9121222e30fcbef8cc511d2238c5978aed11b632047348b672d0e4f4472c8ff52c52486ca3a85bd10be212cab18f371002315456c8e81258a47bc856926125024794aee96552456312462f946b1992336499291fb1e9247e485e8ce92482339491f840b2e8248eab29d64d2ca65a2ac3bcbf930ed58a65b3987d26ee4a045a29629167539a62d188db09d21ef42dc869d2c2e1ac43488e6910be595a74cd88111be09140d1912111b6238427488e50f7a239c45287312fbe23a4a9297531d322394473912111b613a439890292b9d3a66b1c85d1083a212c209914b30be3eccb668f6b2b9641fc942916f274e3a6475f55cf918644643229078b1031f74c4050c984d64eeac40c8e511ce236cc4090c91f564484bef95cf1f534a9440f8ee98dc63f22ae7d5cf11b64484c4090c9294a168c47287ad11ce2294774824b1f52391447288e72192236c89098812fbe238c15283a12e5d391642f82171f925e0c722907729861b8c85b4fa9849606b442f97829dd3238cbef88e721920e8446d91213102529447282a51fca5cbe46096b52b12106cb3b8f0f0aa6137cb978ee8ab9f236c472912111ce620486485a3114a1cc446096e72d6a16f442f96452d7a59dcaac86512b9e513a864c7dd21915b867f490ad1d9e5782864d1fd164e4894c2896ff1e8e2cbcbfe920d167a2d1446f901331025f7c47190f911ce239487a8cd52242445c61f8cc515da2304b8b8bf127a23fd4b688b672192564456c968b17f261ecaea921b217259e4624959f24463014b4a923d1cde5b8466491f518aa48eab70ccc52bba48ac59e8a6f11d2296446d8cd9264a47ecb128f4919ca339c8fc8811102642f4856924118aa3be2b68c8a50e62230489695592d7a16f4b7388db0f5a)) (q (ReplayFast.packedGroup 6 0x560499287b7187e548c13a85d9294e62cab62ccc511c243e45f891fd164e3c4491298512dfe483cb4393d1180a39646cb90f520262cbc5a295912c7a484490d947510be33d457688e92a0a445c2de94412f425b1456c968b2baa5a54625959f315249848f69836a64b331490d947514b261445978b452b2258f466a88db189262a49928ce519ce5a54b19881126a53c469128f46abfb238421382a504e20bcc8a95097998a47f491298512dfe3d1c907968727a22cbc5a2959117f25c74b0296c3243651d453788e915da2b64b4595d5217259e462498a9264a339484b95fd1e2147fe8fe922530a25bfc7a38bf1241e5a1c9e88b2f168a56445fc971d2c0a43d4b61921b2c7a3124acf9223180a33545768ad92d165754b4a923d1cde5774a29922b23ea47dc8ff8fcb28b650ea866c8e91d9643349d3928520d147b6a298fe923d956068fe922530a25bfcb438c4117e22cbc5a2959130f63d1c90793d11fea238447488e504ea3354662963d1892482c6728ce72046102c20496952b02597a7e2d02f0c193ba67ba8ee91f8951ce24c97de9b270e841dc926f25c2014c6c994732279364e6c9907a9c47317c9628e22b0cb0be4c32502398823314474920b19ce204c2059023243651d4992ccc511d2567c91e926128d65774664922b264a54da9f0c46f266a4f82a6ad4d511d54f86abb9444a9ab5354473566f97f24b1460692612cf259bc79a54d58fba535446e97df27c209148f9849f267d56362e885cd2d214cfeaf495d90ba24b0a9f0d7df23e6127c46f93e10e6257a483c95550b9e3efa9f0d7df23e6127c9f087450e865bc29f0c8df3082535446e93e111be5f7c8f9849f11d257a483c87dd0b9e172c32195b1267e5632c4bcc49247a3a8eacf8e239cde3cd2ac6d7df093e237447488e508de55dcac6928504da5114b4888df1c463a8ac68c8a931a1594e46f8a6f167647846028e592ca6625a9aed0810e0a3842959d1f71f96315495954d591d65f7c8f985bd093e57a2c2fc8df1152212c2de84e930e21a74c68863f0d620804109821128821c14c2f8fb31f7655c4a6a8ec50b3a021475c8fef26ba555a6e6c8e911ca11bcbb896db04ea36e49c251f389325f7a77eca6f1df94f8647597df27c2127caf485bd11ba08943ee95d90ba247cc46f912111cd4f8624c97dea24357a42e585cf1f765ad483c86432de146bea4191aeb16723a48ba95f7210651446db81f901bd50eea1d91f8a8bb335466288e918d631b4a2e90f50f12500462098b2b12f61dcc4b57df91c65f7c89093e111b6373447488e104ea57fc6c3837b203d373647197df224259249f08dcd11d2236c274914510964cd49b3905f1f6a40ec9dd93653135592615a9506a28b238cbef912127c2373447591212fbe4f8447483b511c611bc46d84e9228a05740af82b5266a0e847ac884b27765924a3f808506f61c0420991412ae6564c996907a9b9b23a41da844b08de23746e695772ea260e40d4911aa28b236c46f84e90f625f7c47493e111c644849b2884b0e024b048a28e9f266a4d9c47388db294a3f9412588e3056a23041d085bd0e7e22a474494c32b42085c89892dd10363a3c3f58ec100a650d475d900d26c53a26454873f1182212c2de88db09d21ec48a5985f2e22154c2a7879b1d123a8ab29cb2730a22cbc59d8b452ca6237ab9cc5b91dde3f929f0c8eb11b6238cbef912127c223a4b9c83bb1d26237c87594a50fc6168c45388e70e7e3f24bef841d2e713f2642f8fe51f923cdc12586e327fe3e1410b8fa929863a1cb2b8fbf0a5a39cc26f8f7b0f2e402a875c8e92fbe5ce44a987e327c2237c2d188a711c60ad4890846f11ba43ac08a957702960894b16911510be4f04b40911d2f0a3f0c8e28e9d1b0a3cdc4008f691f2a5a8c3028e470742502c06c92531c0637646ff8f3301fa547407f8d83245e0c52749c2b52a0d5ce6b9c93e111be238cbef91211d265c5c9eb53ff91be168c7c288a7035a4b748e28ec126523dd43058fc90dc64a929ebc2b511d211bc470842706f64f5c2de93ff28fe04344738ecb06360c74b7c87dd04963c54a5c4e9391be229c46e814b044a217c3ee962d1182539c8988e932d195ce647197df056a4484a83c3a11e414f86bef93e12a0e5c5c47197df22425ce49f088e907760ef447088e7114a09d44a982b506f6454c3f1846f20be091481d91152df255d47608f551f8e044c37191750816503ab17d5ad1ea9541ea9288dca7c323a4bef9739077a068c47190a922415ce647197df22425ce446e93e12e2e541a81dc1a320be4eecb1c5483a90640ec75e4fb5834611bc7da97532776021488281c92c5d541e47197df22420ad41d08f20a7c35ce446e81a3056a23a423788e127c209d4213837b27ae56a42de93ff1d96541ca6188e71e06229499486e110221f74a07573983460ad4474846f022a55dc214814b044a475cba897392f7e60e48cb93e52a325ccc0ed844d04e60ca499890092e2e432a6c3c8e9266a23849f09365084e361abb0c3a11e4160dec1b9760a24344844754efd9dfa633a890c8e30742448446d88e92fbe5f4cc40936727960ad422588e1109613a447287bd0b7a42c478c901511821c0474f8f8f220e239c4548fab1d46154c93d9299289e508481787c90f8e1aa4a3b8fa52dae4e6c39488850efa) (ReplayFast.packedGroup 6 0x5f7c24f88e307420a8ca25970b11d20d8c8e992df2fbe0d8c1ad88e329aa238487c8bf114b247f45938f11244a6144b7f920f16ce5a1c9e88c051cb2365c70696db28e6127c1d082a328965c2c87a8491092e33d45378b2f15da331447491170b7a5bec61f96c3243647d447194d511c243e452c91fd164e4894c2896ff16ce5a1c5f88c051cb251cc70697df093e0e84151944b2e160d6c1b185bd2df630fcb6191171e22483c9e88d972db643d4248849719ea29bc5978aed198a23a421b84312a625e84a9a8ad92102532442e88631d221c2470894152502237c59e98cd2d2a595490f901303465c34625923d08ea567c7378c552d4e48a4a2951f5a3ea238ca6a88e116ce51cc70697df093e0e84151944b2e1616f473f51f591be2cf4c669013168a315482c9591258a58f49118c4918be39bca2991f524765a548f195d527aa5a2c53f8a7d207a5a4407c80fb2c8644040b38ed4a5bf237408a8437246e609c96f88e111d2237421b88a91e7e421c83f94cd25ae174442f882ea5bf237cc66824525be025c82c958b1ebe06dc84b4ed5a70e3b52b7dc8e1054623a413a846f2df623a423782752db60e8415195312a6a4204a6487091c22237cc6681a320be4e146c996eaadf74f74a6b808b2df5535eb6d88e920b2535c86c570b94b247f4593922530a25bfcb438c4129aa2fc459788e111ca499c46e911714de2bb456c8e91250261ec788920f27a23fd447497df11c63f3c67a8cc511b63014b6d963d18925c2c47096db11ca0dec474846f04ea0e8415183631b72416483e88e524ce23742de88e904ea0dec80f83a1054654c4a9a9081299237343848e1111be068c6c9507da2ea4f74089907cae173204b858c552be6317cbad8ea2a76f4edc7d25097a12e45d2a0ace91164e296446d91e32be6505453f8a7d111640aab39c8e121f247f4593922530a25bfcb438bf1180a396446f9013165e2cf45a295912c7a4844788920f27a2365c4748fcf198a499cb4595d52d2a312cacf92611e6a315462f4e87886e54c4bc488dc9c1b51cc67a8a6f11c6535447090f917e247f45938f11244a6144b7f920f165e5f7c66288e911b63354452885f0fba383470d85cd2f4a6284bd0944107423a1cb3990130e6243d4c1e9087318e57947fb81ad0d16320459e97fd168a4f446028e591b2e61fca6a88e11c36217c47485cd2f42335446d869d29be30fc47194d511c243e45938a5930a22cbc8fe92252dfe5f7c70d95e52ffa2fc46028e592d86173446d869d048a3c4490793d11b2e2cf45a281ad21ea404c1d0885f14de33144748201092e1a0c6c695511e2a62a4624963d2bce5a2cb1185db2c065b82c3fc8dd26c20454af3963d242261fc61f8c49206e125c3408d8cb0ff238413a87550eb60decc3f93dd22fa3a9cae99706a9bf1d54a6f567390be1f7470685cd1d0e238ca6a97df11d223942378e1b0422125c24896729d0f237c31f88df0d623a1a706d4730fba217c4528cf511c6535447090f917e247f4593922530a25bfc59797df11d22d9c24f96870546125c24883a1289644b47b3907f1c1a237c59e9013048a2d14ac88bf92e3a59cc87a980b2c12238ca6a947310be1f74bef849f092e12441d088e10546512c7b388a5225a41fc70688df2ce609148098b3d16ce43e44748b270b7a5e24bd0960528e6217ca6a88e12fbe127c3ee88e90b7a5e84a82980b11c6125c24883a10546512c7b388a5225a41fc70688df2ce6091459e8b6719aa29bc52c88db04ea1d543ad837b292a4f74b628c810f46537c83294c32aa2520ab02cc3f2c0a08948eb81152586177c2f081bf2aa256bc0b48edf229e4394a7c91aeac0b445c87a8bf114b247f4788922530a25bfc907968727a22cbc5a2959117f25c74b028cf514de2bb466288e911b62b64b4595d5217259e4908921b1892567c9118c052d2a47fc91e8e311c6639bc85698b8ac1323748eb84372f7e40f496181db187e5824b61932519020d6cc0a945ea64b2fc48fe8f11244a6144b7f920f2d0e4f445978b452b222fe4b8e960514de4c9284bc271208d62e6c5c9452b017238ca6a885f0fba5f7c24f849709220e8447082a328963d9c452912d20fe383446f9673048a23a4c0588e329aa217c3ee97df093e125c24883a111c20a8ca258f67114a44b483f8e0d11be59cc12288e90b7a5e8484b950923ae4b0c13582712f02511284bc8e30742535447082a328962294a3987dd2fbe127c8968f671c1a237c122885f092e124483f967311d216f4bd0909720fe238c1d094d511c20a8c47488db04ea1d543ad837b2616454ca4a93dd2f56520cc2d5097987e445c87a9013167a2d9c66a8cf514de43e45f88cc5164e296446d909719021eb41ad90cd23fd602e46e91d7022a10dc91b92c322de572c0a28df104d63ae4bc0d781208d59ce1d088e1054623a4472827506f659cc46e85bd2f42454c17b82f5301623940459193291d602e7aa811330165542706c8e30742535447082a328962294a3987dd2fbe127c896907f1ece44c45f88a5923fa2c9c788922530a25bfc9078b672d0e4f4442f8cf514de43e447488db0c86168c7068f3729ce5ad477a8ee9288620046408c051e1e20dcbd08e3f1c7238f47598e851cb23abc75b8efb2fce18246cb824b0c961abc35a8b3b2ca63c2c5a9971b11ee))) (q (q (ReplayFast.packedGroup 6 0x29bc79c8b2f168a5644b05937517e22fe4b1e9849243a236c6248c5f1e1a488c91391f71f9647e48388ced2bba39bc910975b24763cecc6254b38fba4decc1d94b329413dfe11288e9086e04540d188e304ea11bcb908ea722ea5eac7bf51d9a9aa237ca92970b29aa237c47491d911c6113cb038427054a093402b88dd0742600cb9e8fed1d2a0be4472827508de0dec82f96f91d7a044cba29272adf32394b7c831b1b7149ce93988e8ac0f581cb4b88c329aa238446f95252fb53f6e3ee884b10be3f6aba2c3a1049a015c474841d08265d1485d970f11c95a5e46d960711ba1a74470970b1186626cbed88e326f63a54b2488e4ac0f535446f970b296a535446f81a311c25c2c471805711b62374b038eef02ae05440aa87dd109652841d092c926f6627cb4b91cb21520d9c7fc946520de08a4111943f1bca377422c84471bf65ac47cb839922e648c4894560791ba2384b85937b2681514624f9340a9ab238c1d094d528a2238c46188e72c0e239431f87dd114e54ccb7396ac9e170e84b56545191c2535446197db3082238cbf288e6a107420ca2880daa2435104b7454d5a9aa229c471970b048e089409f91210fba3c2c474970b11c6535489087dd022a10dc09f8225287248dc12388a700ae23047c9956b074206ac0d492dd1b5e3e241359647298245d2785c3a1301a087c758849f035a3c2a890d70b29aa2384c069803093e448447354d5914e238ca6a95bb0c7e3ca4add863f2dce239a794c3a10fba230cb038f0baa665ab447255bb91ce5c2c45394d50fba23a456c98732b76238c7bb92c930763c2c10681fd0922125c46e937b1f2a600c67a83a105462d9c5378b27289644c4aef907f1e523c3c80e8c5510be238c87c8c0514b247f49128f39240a4854b7f968717e239646cb8c81114e335466288e911b61fec7f096bf0caa19347548b3b25fa2d4c85695911e9658f4aea921128ba5a549598c4b19ca50043bf90229e53238c15197552eae56bc7944f0b90be239cb8594d511c656ec15183a11eee4b2445387dd15b261ccc1d944b2bbe41fc1238de9043e088c5b388dd26f6600c7858f0f2b113c2e47190f9180a29648fe8b27244a29bc79c9205242a5bfcb438bf11cb2365c248849719ea5c2c7bb83a10546091c5978cd5198a23a446d97551e165d5c9c3966b1d9a5da408984051d0e43d4959963d25023cdc79d4e8791d2239413a8e8722e960ee47183a10546091c7f296b906ce5bdca7293bf225a377c6f2907f30765d52addc8e307425c2ca6a95bb11ba583c4734f379e6e42b2addc7dd11c6015cadd8f0f2b1161ce471849f11820a8c964934102aa05440c49464a9ab237445388e311b62384a6a863f0d3a1f74461989b2a664dec1d09872a9ab5354473556ba0fe11bcab58f3ea9ab5c2c12388e111ba1f7442594d526f6600c7f295f51dde5c12a6ac8dd11c25c2c42587dd048e127c9a18fe51dde57d442f8834a8cb238c1d095f92dee5194a8555f5ae16238c1d082471fca015cafa54c18816168ca6055f5abea06249b8570bae1623aa706c73128f94ace64090f92422486ca3a922725655d1e9ee81a32e8d5c2e473970b1c1a5354470947311ba499c472873129aa2384bef8e1b25ae41fc8b452d791d2237421b821104264b5aa39ce0d29aa238cbef94732e164edc87a87311c3623a467a88db04160804108821331a2237c9e393fb28e6631cb8553fb8fba320447090f917e247f45938f11244a6144b7f920f180a485459797fd1cb2365c59e8b4511be404cb6d98cd07420a8c2e688e91f9e33149fd83b723a658bc62a8c3f2d864b149308f3518be3124b1e95e72d1648dc75c809721654fee47496db20b24fec6c196352b29474ea9a83c32aa24e129dbd70b1c1a535447097df11c623a446d88e504ea11bc15183a12db60dec99a901f04020844109944b31a2237cc669551278e3d549db570b8fba5c2ab17c8df03460e8447082a304ea11bc1bd96ad2a02454c19798cd2c5d5c2ea398e0d16ce5f7c24f88e30742535447082a328965c2c87a8491092e2fc452c91fd164e3c4491298512dfe483cb4393d111d23f3c67a8a6f21f22cbc5768cc5180a39646cb91d319025d348e98c8111c6535447090f917e247f45938f11244a6144b7f920f16ce5a1c9e88c051cb2365ca398e0d2fbe127c1d082a328965c2c87a88e91f9e33d45978cc52ce64b7c8e98c811c1a535447096db28e62d9cbef849f11c60e84151944b2e16124424b88e91f9e33d44548f3f210e41fc0d690d7187e478456c8115044a48dc8eb81bf1b6e56bc82c903122ea49bc1388da521b25b741b78dd103d20ddca6294dca3c316f488b88e329aa238487c8bf114b247f45938f11244a6144b7f920f2d0e4f446028e591b2e43d45378b2f15da331447488db1d224a04b1e921123c2312459d8f4d0ca2195cb4a8f15259e57cc8568f6b27d547866028a6f23c261ec8fe8b27244a6144b7f8f47241a531c7fa88e315da61dc77e9896ace7237c59e9013168a3154b399591187e58f4b618e22ae9b237456d92671d2230fcba696c32c7a3124acf92611e6a315462f4e239892388a86bc491092e0e8447082a311d209d41bd93352d5a4f748a9832f063a535cad790d7038635bc0fc96f8a5bf535447097df1d0e23a28e9ce0d29aa2384b6d947316ce) (ReplayFast.packedGroup 6 0x238c22a953b009e484c17c8eeb11ca23a413a837b203e4efc8e893489dd7238c14382a11dd5484e475970b11c654ec47488e52c0e484cc23960711d25c2ca9d941111b5484e46e933508de4744909541191c22394471933508aa4744473941127c2083c0ff93bf1f220214bd4541189d21a7442585c72822013c2379349035655dc04291051f2241d47ca8f9703825f8446f863f1152439a909d3e12aee4d227a5c2b509323c82c23cc412a76623c6028a5923fa2c9c7888bef16ce3d0490a8ff511d2581cb8591d111c6238402784551f9e331491288db14de0e84c018fe9048e4b647f98cf5165e5bfc6ce8d9b2d0e405cc238e592882369cc4f92e12d863e4c59d8ec311ba2b645a28f4b09d2212c9098c4931765c2c7c988dd048e236c24f94512ea6056483a85ff1fa562ee8e58c813176091c0c790912415472e123980306ca4d040ac91caa2d7089409f916aacdf61f4b37553b91ca23a4a9d82752e16238c02b846f2c0e47441238ee52f860a8c1bd83a11f4a407cb7c97010592535aa9dd70b048e54ec472970b2c0e23ac98388c311c60e84be188e100ae23a446d8f7711ce4d6446e989b1f22171c4258f9720424f0c10781ff2e764efa9e1c8e911c6015c1d0935911ba13a434e91d12f8623ac23793c30422080424b8491038a55c404292e11f4a603cc2f53c391ba541ca7b91e71d861f8c95293c2ae770214ab85359a3a211bc471845527c24d62983c8db11c60ad447483b5074212649838f20aa7723acb8588e300ae23a4472846f2c0e115446d8247300654ecbe183a12e7662d4a5081fd041a4efc04293df1d7a09ccb748359203d5286b8588e3048e23a4b0391d12e760e8402b88e508de11549ac88db11d25c2cb0388e511d62384c01953b316a59c446e5359aaee5b5497096e8b16b474447183a1048e238402b9507316a4d04b7e8da711ba056442584e92ea63f4c2ff9074aa77236cb85960711ca23ac4709803048e23a4471805708aa0e84a9d973b06ca4c1cb7487e326b205649f094a0a6b3091c02b84552daa4d6446e54a1a9422372983c8e300ae091c6d788e908de115498388dd027e5d2a983c8e111d236bc82c93070f621c046e092c1250a5bac927553bb006091cbe1934102b205549df92dd1d86472e47088db253a472c46e94c3294254ec94d52a5848e015c22a811f031e4a94c51524f91c636bc9278ebcb137236c46e869d3135525ea669496b0371904ad8570983b65c22aebce192bad3e3e47086ff1f1d484e602964d2636484a8a5c8e111ba212c8a5981aadc715dcb715607ac0e23aa7c9c2251f25581e47388e30742581c15191d930e6230c3ee970b29aa237c126805711d2229497588e50e6260f479397fd022a10dc8418deb1d9235ec6be819305f200e4bab90172eca3c3c42f8459088e03cc07a88030ff6169473e8f6b203a3e5484281e12a9a53747f88fdb24d55ff647183a12e16535446f824d00ae36bc471960725d65354b8580570742239439888a50fba237c12697fd1d9235ecbab8f0f10be200c3fd8e7d1ed640747ca80d8affb4bac61f91fd164e4894a6a978f1e2229bc56c8f39165e5ff490698191fea239487a88e32c0e43e4602970b00ae4764c3983a111ba5e545f88e592d86486c4618cf519aa3314474966b18aa4b1491192272f7a320493095dd19da41c480191f91f9537ae4748437022a238c1d082a311be093402b8deb0322077408e90492aa245b4704970910be08d4afb88031e1e5b947cf8459270d37ae4748ebd1bd63b72793c1ad20f15e5647182a30fba5e54425937b1e4e405c163836aa5d7238cb0382a329aa237c47492eb2f8a10dcbdf57c5a9aa237c0d188e307425c2ca6a88df049a015c6d797c530e64764bde57c591d25c2c47180572c0e1f74c3988c307424bac46e85c72f8a0a8c1bd953508de535446f8ebd2aa20804a8357c591c60a8c17c97c52a0154d647196e92a6a4f72975d4d511be581c1bd88e9114a238c1d082a323b261ccb85805725d661947bf52eb8546230c3ee88db11ba3e44bca869d0b8e13a442592eb26f6536481087110e0a511caa595329bd7238c7aa8ebd1bd65d52bdec7dd11865e9438587092f7961ce8ec87dd19ea238cb0390f92e16535446f824d202647f459392252f1e2cf45378cd5180a33144748f1116ce5a1c9069819054652d41d092c911ba2b647ca80951e7261cc4738c55165e2294a258b452b22582c9ba940111c647f4593922529aa5e3c7888b672d0e4834c0c8c0511be404c59e8a6f2e1652d456c8f39165e2d14ac8960b26ea581c15183a12592239ca2588a518aa23a46628cd523b261cc02b8ff9012a3e5446e81a30fba33d4126846f06f641e4a3e95051af65da4ad6966b296658f4c248c4121ea1d4c197913b28fe4acc3cc885f2fa9541647182a30742239ca2587dd06f651f45378f39165e2d14ac888a525923e5467a90f919aa296446d8f552eae3c3c42f9139203a541440187fb0ea63aa43cc8e7d188242b4b5c96c31e764decb49926b1b2a59aaa00c8e5187e5b0ca0088e305460e84a2588a5296641e2a00d63d1892317ca008d7b2ed259acc24540191ce43d462a92c51cde33d466a97571e1e217c89c901d2a0a1dfc3cc940119024432c24c8e314b247f459392252f1e3c44b43920d3032301446f9013167a)) (q (ReplayFast.packedGroup 6 0x3fae7f588e69bfb23ac6fe96f09fd75c2cb3881ad034623ac46f88a91fd61cfcbed557b91d655ec8984feb91c659c447581a311be22a4b8581ad11c21f4c7f5849f093244c43a187452de13fae1d081a903564b8447595071fd6606c47257db91d623043e99130b037223cc155671ace223acc0d88c32fb62382b38c8e7303659c447591432e1618dcb735143ace2606c8a1972911cd450e8a1952511bd450e46d88e111d6606c8a196710aaa1ec446e972b09d21a747c688552dea16e48518ea1275e5c443698fe32db245243238e530e46497c3598fd111ce22748d3567191c6606cb38970b1d4e23ac4738731114a230ca564ea7856a0e8447284991e41450e444885322855fde42197f6a95f52bc4705749823a5d22b0dd61b02de3a9ab38c4992ce13fde47588a50f9e223c3988ff6ace3238c473981b11d61f74b2488e5111e1cc44528ff6b0372384c0d967111ba5c5c47550a391c2215436690a2aaf7265c8955671ace2126447196492af6606c473970b11d651e446d567191d6606c47088dd2ce2238cabd981b2e16238446e88db11d6239ca3c90d12882541aa3cc7d311c2237442a84e911ca51e43de8731111e1b5c79e858d0b864b4c7f38efea1ff239444790fe9f773eec75d4f539ea659b2c0dc2253036052c24c8216b03755ecb8588e11086606cae3958d1f45606e47088eb2af65c2c473963911be606c24f96f10e8a4d72c0dc8df1f26168c42f88430f9e552497a95a325f23e14c0d5471aa8251c26fec8eb11be3efc6fe8e5b1f854d7642188eb0fa6362c37f935caaf755ec74588e6aaf755ec3ee88eaaaf755ec24c849f11c2239c6f3c8eb2bd2172c2e78de6a5870914961905f288955ee47188e111b655ec46e84e90d4a239c475884b266e4d5c95b964911b6238447388eb2af623743529337109613a49ab92b710be3714a209506aaf7571cabd4f8390be3e0cb31557b91ce23ac46f86352af623949f792f511ce23ac94b88eb11be18d4473957b11ca423497a8fc11f2a4cd4b32910528895996a8382b7266a599294bc8df115218d494b96b52d423f042d192ab1f2a4b2495d53efac92237446d88e10b7a4fbc30a96ab11be18d4454922107425bf4a5b8dc50f72218c2fd85f5258d58e63a19718a11b23ac47487d311d6423447088e92142126446d88e111d258e49aa50a19182524a9aac8eb211a239c474935511bd423647588e911c2423424f84991b161c1437f95432efe239a846d08d11d22384b1c88daa11b23a447588df11ce22a4846849f2141423647588e90fa6238c47588e711be18d445488e9112244dc3a2874311b6238484696492a0e51044218ef52b4558e6ae396391dde4e3a987c247277e0852910c8df0a5a19b48e152b791ca1ef47fe54b791c2237427494b7256d4e3e9c788dcb12b1f34c5052398baa1c1441850fba47a43ea756cead1e19386670c9238ae93043cba44e6f9cde62549105821b0424c3ab7ac60f0b2216e4b7a511f844a447ab6cc8dd0d3a23843d8885509d25b649474f2d964e600cb454fbb9f7e3eec796547991c22394a3c86d70f7a223c82695b0ad9b5b344724f819f0243528dcc74d2371484e7ac837b06e551c6c4796dd28e1581e1bd8f5906dd5bde96483a12ded37c64748433232e45bc6f883ff1d795c2e475970b2c0e484c8e8953b11d2045409f8437044a50e44718247246e239c39898272daa087a8e8c8e711d2581cb85953b23a25dc44a887e324261cc447182a308aa4b247bb80572db60e84a9e8f95270a3e9478783e707c6044c17b82f52f76125c24895af2dbe45b483f8197218e501c452901caf77484c47182a32c0e5b6c1d0970b08aa23a4a9d91d12ee20edc7bb93851d9a54f41f18f0f00ae3e949648f95048e1f8c46d88dd0e62589cbdd95b5316e22a479f983b2ef2407489c92590f365d4c3a88e48aee3238c1d09770ab6b0be417988df0486068c09490472b6a455c23a98c3220608846d093beaee35c2cb0392132a764744bb84ff39eb25ab2bb8c8e308aa1cc41518f772db64e14bb8907f22d1474690996072e16238c460849f0546015c1d0953d2d723e9416282c107d20f7cad458c38446630a909c8eb2e16238c909804f11d2581c8e888e111b6091c1d08ff31b3a366c6ca8fa528820ad4c4f8da711be3fa408a916b30e23e4a7f4d213311e35ec6bc8bef14b247f45938f11244a5c2c5378fe925b25bfc90797b5180a2cbc474960723a2238c02783a11fe636747d2989f16762d1446f8ec92a76239c22a91551e1e1cc49648f9525c23d7480e877b28463c8c72c8d971ed63b0c15a8cf511c24ba41238da7288243d462a976b11b61ef47e78cc511ba2b647ef90c31b823cec5b391cb29861d3c9408c81274630fcb37521391d654ecb8588e311c2484c09f88dd125a05540ab81592c0e4b2402b97c3074203749df92dd1b5259c446e88db11c21ef47cc97532dc6452a909c8e72e1623a4909953b2c0e5b5446d88e111ba13a4425869d1f1e40a495256d5844a045447188c323a211549648f7700ae0e8412396d52dd2627c9708da711be3d746d0863f219e06fa952c8dd11c611547bb80570742091c952924f1d7a44849505213ae1623a4b0391d1048e484c47183a100ae36bc22a8f932daa369cb74521391ba2384b859341300659c2a9dd6072e16) (q (ReplayFast.packedGroup 6 0x4b74084935d20fe53fc8a1956eaa4f541c47156c991ba3e4c45396152e161f34b3888db0e62223ca0b82252bbe60acc0696c9042e3c5c94e88e30ba2092cbc8885f0b460e8483792752c4e5adca9392e51e1e563ac47d541311e58427c9cf93318e5854b81970ab18f239c7c998c728622374a5a88de9f275854b858f932ce255fc47182a3108a5e24a83557face250c446f96152e161f3446e94b52afe210c47182a311d6230c91c83a111ce58e47e3944b2f3d55fe46f81a311c60e84a1880572ce20a8cb0a88df11ba52d447588c32afe09347c9837b2e161f34785836b2c0e60fc09e812324da042483f97092cd23e6cbd7906303ba4124ba48e130382381470b8dd30b9a5eb41948447290d5ebe15197af2bc13e6ea1896710546585446f94b511863e4cb858f9b2a6262527c9c8e52c2a5c2c7c988eb118250a44734f93ac2a2394b858f93093e50a44734f9391ca5854b858f931fee239a7c9c8df28625854b8588e511d6223ca5a81a311ba239c3988f9311c550c6a1897672fba23aabb3d4312ece631c4735767a862239c47588c32c2a5c2c3e688a51fee310447197672ce2173442f9683314254c41bd93dd19025f1c46e8f9b15b6237c8098a5923fa2c9c912978f167a61449518f231e2248345f893d121f22bb446d8a6f26c2579c6f697cd18aa365c8ad961528621734b8587cd10be23acbe3967111c65d9c4619683314254c41bd93dd11ba3e6c46f8d792e423af28add15b2d1257c460297c9263650acb2e923d21f63ab47378ee72c2a411cb38837b2466507c66a9735266a498c8365735822a381cb9a961aaecf5854b85943111ca3fdc473543190be585447188df2e161f34b3894312ece237447394e92d3a23ac9b5925aad3b5854b85969d0b9e172c46d88e51ec2406c28c962111d553a647388eb114a53a4b0a88df10be5c2c3e694312ece237447196711d7e1cfc4609389210241fca9897469d7f237cb0a885f2e161f34a18976711ba53a4b38925b11c55d1e151837b2e8d53a6473885f2c2a5c2c3e694312ece237446f88e52852127cb645431ac2a50c4b859703108a5e24a2088e32a0e23acb0a88df28625c2cb8188452f12238c47385bd2882068c46d88e50e62223ca7194e92c2a5c2c42297890346571aa74c24520de4dbcba996b7275a53a475f543191be585446e94312e4250244c488e70346238cb8587cd2ce21e74b648497092223aca3e969120fe5c92a18d61528122394473970b131250a2a04c8dd11be502424f96c8a813237446f967111c6496c47396152e1650a4472525ba46e4b0c1d08d771fe558564738e8b2c29381e13a84371c0e496ab0ac8e72c2a59c44759409118618dc3ee88a511ca54cc78588e2af5f3d54bd754bf8f9a22b4a5f9443210250c437187f12b1d3f3eb38837b2d72238a913d475244d62be91998ab19aa62bc7e798c0a48733549218fcf2639436e42f87cd21b55856b0a8e8b11cd507e4748cc32082507cc5598c0ac2b5854b3888e711d61f7447182a32a0e3c2c24f831f217d555647588a50fba5554b205233a46648ac8fb8fcb23f25204a2a98bc9f9b3f347be572b91d2330c820972aac2b239c74588e511ce5854b3888eb29361f7444a8731114a237cc428feb2d7a577c12281ad04364a748cf94f92d72238a8cfc8e50e62225446d86a50b7a14848cf934d2d6e3d6cc668e970ef21df48219531257a390475f8e710b3219fc8c481bb0372204c8ba4e4191b613947208e4f233939c646d86a50b1e17747388ebeac2b23ac46e88e5112a1f74b0a849f1c1a239ab0ac8950fba5854b0988df2b8e06b4c4288e6b18347dca4098c09c5b4b149308c3f11ca38b4aee965d315e317c8fb946b1e924c44c5e91f89c5b623c716969eb03762acc5791f71e92606c8fc569fa07e5a7c913d2c5244e49848fb95dd31615caea0f98ab23ee62c6a4098b09fd723ac3ee88bb114244b2c0dd481317a3f3c66a9310a3472374422975991ba4ca4bac8ebe9e5f33a485e51fb99de47eac5eccef317942f667790bca90333b4c5e51df808a477a90ecccb19b1490e6649242a3ef33d48fb4d979b2e48727facff52439486e6cb921aad5f5abca4050c5ad5e312a7e2c24b03163f1288fc1a3223d57f6afe90c4a9f74ed4a7d57f78f9a5fda932d26511d5413eafe904ea5eb1ac497a4e0d9c1a23aaaacd55911d5631ec6388eaaa931734aa45133917e44ca768ced111c1485e6b89216a267218c8995179a2f23cbc73154ffab5e5c9408781c4a84b13c4a125051a0a22392c0ec5bd0b2250d430792f530394f2634d93c929fd46762bc919cb19b2374472884511323a5a845caff160255e484557a7af4e23aa74bc8e50a423c4c74b8f6c9af335e4c6657cd980a61f2787cfa51e1e0b04be6561faea64eb27c9c5bd108a59c415188db2d720e84a8382471f26589cba990732c3d5a46b488145246e0e84151837b25863fcc13490a11cc553eea7d91a2a4c70ab493151438652398a9c9d4e50e7e4e4a821c6110c2a410abcfd79f11d559c647196710346237c8a1981b1fd538d627486a5109616f471a581ba936239a8a1d14330363fac470849f11ce379e47587dd1bcd5ca69709506a2872394b3888e72286541c15b82b125b9450e7458feab0371264c0d82b52a0e2392c0dc8e71d163faa850c7d32141) (ReplayFast.packedGroup 6 0x14b481680de9e0f3bc42b09184a1433bc42b096d2a6a3510446e935111c55d7e2b096c6b0eb38acc3a561791d64fccb0b4eed844e3bb2bb1c8eb2ec65d7ab98c6132aad5ca6bcb8227011a4fccb9497312e522304bcb822727e642843e988e11e0e06b40d481ab2e465f6cac18f891d824da49658fa69e0f5ca43e988c12f2e089c04693f327be41fc896873f11cd5cc6474811308de60a40de8dd5035a068c0f891c32e623c1c29788e6ae632304898873f11cd3c1e474846f0fc63c1cb98979aae535e5c113808d27e60e84b9487d32b7e0e841bf92a71e42601c18d9441056e238496e88432516217c7e9572991d2463c089846f305206f40d681a3035607c4b9492e12fc6470c24f90ef2a66239c7608f0cab7f5e5c113808d093e605cadf94e52a66577c0d69808ab0702349ef92dd2a66421cac153f39152239a90ac8a911cd56ae4708bf121f256ac90a5403a5ba500c75c56edadda0bfc9f9563b9e722bb488b963a9f975e5c472925d25e609b496e56af91ca09b492e53f9af2e06a49fc518f8352463aab3c78b0f1a427a735c24b0d626152965d2cb11b9373e6e78e6aae173f3cb85587591ca239c39688db0f5a3f3cb8590519c6238cc82855078932541ab30d66130ea559cb57584f95da613ac43c7cd310d3d267a4849f1f955e5ebcb88e31bce239abcbd79711d61f74a72849f217e239a6f3d7970932127c6f388e11d1623ac3ee90bf0e623c2c4725159848245627e6d6611f9a559cb2e4fef8e62239a776d53110964c9abcbc8eb11c6239cbcb8eed0c6e5e7a776c8e311ce3bb41d08fef0e0a5bf4aaa88e49fdf23ac4718fef11c20e0c01d98070e16230438495432efe23a47038ed111ca56e4a584eed91ce3bb470688df11d618d4a9f88e31fde08acbcb949b269e5e9c472889106fe23a4bbd85cd11864e7435893c9287a1fa43f59367266a37d4953831d29ee35bc8bf92451f5e54c442f8fd2aef73fbc70688df29362394471837f1d164a9c18d831d2ef606a4a7b4df5918617344468df52266506498c8f6f21b953de1bf92a7063a53da706c8e711d6238cbcb8e4d0c6e5e7aa9fc8e311c2601c74588e69cf32384941803b1cf13c4e62a9227a86e489a7f7c8e711d63fbc789863511c62374a9f8e0d0c1e4ae477885bd25c638d499585970cd622a4a4d93ed11ca370c1bf8da31d1653da7f7cf131c1a23742de953f25c64cac10d824b11ce18d42cb866b271a3fbaa9fce0d1d9a3bb446e85bd11c2238c151953f229a54c4870985310be3c5484d824b205e0e846d7553f91ba3834474953f1e2723ac46f88dd1c1a183c2de885f11ce3c4c99592e325725c5c80084e32aaa23941bf92352f263712789c8e111ce3a2cc0388e2a29b2384151838311ba163c3078ecd0b7a45347898eff1de2530cc45926ab0cf217c93a4e0d91c623744738e0d30ce3ff4a4d88e49ffb212c42f85bd06fe3ff474588e69ffb23ac3ee981f2f2620d2c33c8e311c2601c74588e6a573237442592b89c1b23ac47388e311ba3a2c706884b30ce3ff4706837f2f26239c74588e306fe4a9c18d831d11ba3834bcb87dd217e230c42f88df1b8a4eec11390009ffb23947fe889526de6224c0f8f829c1b239c4718e8b300e23827bcc8eb226e3de4a7292bea46b05740af849921fa48d492852179eb25bca8c0d18122153c362978f06b0c34a14736584f91ba2b64c2751bf8a5a46fa954c7012551453646e858f229958ee7489666b06323a4214811530624bb28eac49f035a1a348ea57998c265e64278963aac973dbca705867b0ce23727eac6af1fa94a469488aed11ba2b6488b8e912c95567eacf98611e193f3e4738e8b1f2612647e7921711ce526c4725217a42e383288fcf930296447a90bce8b11cd383646f88e71f2659c424c8e0d11d6485c81d93930c6e5e7a706c8eb11ca239c7c988a5112a1cc43ee8e0d226e490c416864911c623947c984992ce20aac47388db20de3c649b78e96aa7f2024a9f524391ce3e4c40b91689e33239c47588a51f265f6478c51a191d623048d056a18fba5a828d0c8eb2596229c3e788450b7a217c7de91a1299a1d2cbed58abb156490c90e588f91d64ecc9d85891aa826244c479568a17b623caea521da43a48ac8fd90bd1f95410691590409e3323ac78c87dd226d410690e91fb1e9242f68fc90bd19d241049205549aa924b3a820d0411989480677992009f273e4cb3882a311c53e4e7c996152e1623acbc488c111ce5b9ca6686430c8252fabc4c8e72f1223acb0a970b11c6541ca93849f21b62372bc4c8eb2f123b347c996152e1659c446d88e530de223c47394291cae1cc4a7196c9093e22dc45d81ad0c82238c1d096b92c4e506cc0e84e5048e603478097531e3a4ebc3178f811e3638fc42f9094af13239cbc48f932c2a5c2c47596e71182190c32094cd297d599eb339868af135e244755869b0d26114b265789af12239c7c996152e165ab445387cd2ce2236c398888f282e577cc1588e30742541cb5c95f92c4e6074b7b8f77261e377cbab578991ca5854b8596ad108a238cbc49506b03b236cb5b96152e16538cc1588451f26217c2de85a326526074305941b04964bd4ba99072ad5b239cb6488e511ba549eb0a95270922125c24f9671044a0dec7c9970b0f9a238c1d096ad246e3fcca25831b307e))))) (q (q (q (ReplayFast.packedGroup 6 0x5f2c8768ed32a9a5122a7dce7529f64a1476f8df32d9a4e426f4c1652a11378e47587311c1e230c88f8227093e085cc1591172ff54db60a491609b17383c46088eaa62f2304475511fa23e445c46e54e391ca223ca71511f9f26383c4118e0f093e447c98b52f9918223aa98bce0f093e4c5c7c9885f02960894b8588e711be23ac416962d2f0a4be2707ce0f1b164db44734d8b91ce50a4b85536da22e23749b688e9022a23acbcb8e0f044a1cc46c594f91bc6362c4758e0f0e624c0496d8f6b222e23749b688e9022a5e5c11289811bd2362c70787bd29f2445c46e82251f62021c6dd91b29f63362c70787bb16022bfc313862111d61ed47d88731236e445c46e930127c643b476790e9225a1f74475512da25a221484c88632b1a443a6f4d1972b4e41fc6f491d69bc7238401d95e31bc6465c7ab8dbb019d3d5e88b88dd11d2238421b976915fe4f8c88582711eae251c4714de391d2238421b803b022a5da457f808701024f8c88582711bc647247ab5197a20606f48dfd07f305556362f885f32b1a46fa6c5c8eb1c1e1cc48b4911726da23a483f92af222e237447591b71c1e08946c597fb0ba257a26c5d07f222e23749b688e9022a23ac8db97971c1e0894bb58b011b16465c88b88dd26da23a408a82251b164c9c4758e0f1116221483f92570e624c0496d8f6b2f2e5dac942908f1dbe4fdc0de81ad03465a1496e88df0fc61fac43782671bba555c9f195f123863ccc6d8852f2b6242848cc88e30e4651bcbe5824b040a081c89992fea32f465c8ba87e312a25a146db885f2bd22294afb85f110014abe46e8115044a2384957915d1da24b726c5d11711ba2bfc0b288eb1c1e1cc48db82251b161c1437f90790fba5f744528fbf1d62091446f4d8baa621f74840525791d6383c398911711ba4db447497971bd24bca9b6d36d24ae23ac7078b0115fe1884313949f1b161eec3da8fb111cd362e8db8e0f24ae53e46c5944111d6445c46e976915fe238401d978b1c1e481c46f91172b1a2372bc5d78b222e2374470803b1c1e481c46f925729f2362ca2088eb0fa65a144479797044a5da4bb58aff1b02021ca89937f2b8657c48e380cf0aca05b436a8db51be63aa419c94faaf17442c21e978aa4af495c471536d91d6383c39888e6a4af23ac70796cf1b16383c47587d32d0a223cbcb911711ba4b6c9808b0115fe481c92b88df26da1bfc36b88430e0a56749bf90ed1cda4bcc473955f1ed639543b4536d9c1e481c46f8d8b288223ac3e99685111e5e5c88b88dd11c200ec1c1936d11c2445c46e8b0115fe360417995d121da6184731536da7c6570c707920711be362ca2088eb0fa65a144479797222e237411297692ed62bfc9f195f1238e4dfc7cb816d26da0ce46f94d8b9c1e46dc47587d32d0a223cbcb911711ba0894bb4976b15fe362c84088e1087a5cb41c188e32f72605c7f790f111d646dc6c588e107061f4c84088412e5a445c46e843d1c1e08945808aff0c42189cbb498171fde4604a4f87b71f62239a878d28521e2442c90393832be2237c74d80cf238e36d419c8ea9282546fe8df88de9b6b36ec6da81c720fe44ba8dbce0f236e5a143ee88eaac97592c47354918fba23aa8dbd11711ba46dc0a58499304a52447ff88dea92323ac3ee9616a36f383cb6788eaa6db23a436a936d236d383e4758e0f222e2374a4897d91f255246b8588e7114a238c7c997e52af5383e4738e0f11d606ac0d4949111ca445cba891230e7e5f8c4715751835a23ac47288e92ea25d0c47087dd1bd2493480887452885383e475949111ca0234bcb911711ba089497988e911ce383c89a907f06fe54846f79466a26b23ac3e797d92269383e47588e7114a445c46e979711ca4bcc47487cf29220234112930116020dfc42f8e0f299e360476595f124d21b84c43880511be17c40ef95e92b0a44244704defaa4237bcaf65491a9222392891d12311d55d46046979711ba0894474975108de463cabb9278a9230c7c0469797222e237411288e72922239c42f831f222e237458087cd1cf23d9cb1f9719221e576438285f306364b0c6fe4f6795fe445c46e8225011a0c7c47387cd1ece0dfcbcb88e100760c7418d983f019e23acbb1944520fe57bc7ac93a11b6a372aa48c8e9292206b483c4dcb82da372a73cd11711ba0894046831f11ce1f347b3837f2f2e5dac0a58e790f9a3d9cb8c982511d65e7caed97f69cf32374470803b029639e494183271b6a033aae8c8e122a209bc17995d0a8cf519c9f154cf91ca445c46e957916022bfcbeb87d306fe533c6c5949328824c7c95f88e30736431aa67d3e311ca445c46e976915fe238401d826f299e367c8bc5123835a068c891957a9c1f239423381c31c1e4642884c8e50e7e0dfc18f808d222e2374112957916022bfcbeb803b2212033c792944b092e12446fc91bb211609bc9f493e2a59737a4475568591d606b40d1908722474fcc46f5583844e2394ac191229faf1cc4a7288e5011a11bc7eb925d28ce5a12760c73f11d53e2690a8fbf2255560e046918e9f9b3bbc2dc8216b1232c9cc4854ed9ada35d4a765891acba62447e65723af2e451ca2250e983c6608446f57f58b72232442297f49db30e1c76c515d91c25e5c11388dd22ba578c8a381491da23ae26e7c8e91b9e044c874502d9f2a) (ReplayFast.packedGroup 6 0x5ae687092b120fe45a2bcfd86f11bd446671991192f3e239a88cc8e31f3244641c184992d714466322864722322382892c8e91fee239ab0cc2b511c53e664738ff72e155e4eb85979711d206ac8a353bd91d20454b3d88df27e64b4442f81490ba25c2c460849f046651149378ddb02d610d49de94412f263e641bc8ddf1bba0d548bb961907ba4b9c8928dc71c2a41640f591589bb754246ed8ddd2bf2238a81cc8e9022a5c2cbcb90390466416424f88c122c25c8c1db905b1bba086c8b78df104ce376c1b38dd7086a5b741b48e1d2a21594662a90f52ca13dc69ef8f70a7030e0c9c057a38fba5e8ab79cf930ba216f4af15831ae1623741199830a9df5e5c7e74fbd91823ef2898d1310d1644c40d6982502be0574a778f590932238c15a96f2a9df2394a7788df11d644c472e879f0f461e943cd8f7511ca53bc46f88eb27e644c40d6822730aa092c24c9399304a3bbc3cf879b25da237471d94e11ec93dd67df88e711d64fcc7ba90a70dc646e2a77d1310d163b5a7e3cfc711d544c689888eb114a239a6e4c1a51b9150160739404a47b48f4a7751a5a6366242a70c6130c1e53828dcd1b9234944c6475879f0f4a1f7489857f58f9a5fd2976c8e711d65f64b73582f91d210a408a982f25d959ee39888e6a4072bb49014e338e62239a88bd11711ba38ccb3d88eb223e089c707849f1186378c1bf8f1706360c74a22979d005e554a78bce0f093e447c78b8de306fe4a9c4714de39bc6447cbcb88eb1c1e22ec45b911711ba38ccb3d8087213e23841138aff11ca1b44a7e816302c239d447088e50da222ec45b8b0115fe1884313907f10e2221479997cb21324614391975f2a5d39d673a9567264139d673a873111cd53f6719909f1bc6238447286d1223e5e5c4758e0f1186267445d88b7222e2374b3d808716022bfc3108627044e127c8b094fd035a237c90a91db11d2045478388eb0e62239a783d2d12b6e41fcbe590991e661c8ca978f072d8d476e475888f23b644da719c8eb223e445c46e8de311c2383c24f8e3320fe600447488c32a4a239436b976f16022bfc31088eb1c1e22dc45d86272a4a23948898de311c2600447486d71c6641fc88f911711ba089c0b191db1ce95dbe8b094fd035a5dbaa92d80111d2378c4709525108638cc83f911711ba44140a28e0aaa4b445c46e952511be383c88b88dd0296447c24f94e51dc61a148ea88eb242a168c8e254e59e2e23ac88f8e0f093e068c0d481ab24a253940d18e0f223e445c46e91d5029660044748e3320fe378c47088e50dae5dbaa72d2bf29ca547ac00d80111ce2bfc88b88dd11d6383c461911f093e3b8c0b1822704362c0431088b71c6611bc47286271176444c235846520fe55e4beb92db2602378c47097971fae5b349da8edf23060de412488f4b00323ac719846f11ca41fc0d681a311be4854c0092d09c673b2c71988eb222e2374980911f044e5e5c8f588e9022a5dac474911711ba447c113979702964d7cc1883bb222a4b748a3576baed60234979951b037a06b446f90e911ce4854c2e576ba6024b6c472903f187e5dac76591eb11d259ac88b88dd022a3314bb68f1711d6447c6f18bef2a565e5c5938ef32402383c24f976911862d9c7a097b52c5a2c0457f862111d6383c45b88e50c4e22ec88988c3222e23748f588e9022a3b2c9f1911f1bc623841139797093e4a141338e6d2b3a21cc436888526da5e1c84c8fe52352092c73057b5af6a2c044758e0f133a230c88b88dd022a447c6f188e1093e35b46b8936d2f0e3bb4b4c8fe511be06b41259215238a17c42fa935110695ed6ace905b2f6a068cae357b599aa55846408b3b2f9e3014bda96871cb25b0c789559da23e445c46e8e0f093e53d496e9722ac5b23ac472873111cd6006475873111cd47ae4758b0115fe18843138e0f23d6600447288b71176444c4758e0f1bc6238447286d7223e445c46e8227093e2bfcb1688eb1c1e267488b88dd1bc6238436b88432b3a447c1139797034606fcb6795a6ac5b237c90a91db25a239d40b1962c9cdb23947368e752b4e42640b181bf29fa06b4adb88dea3b71cc4473576f91d6447c1138e0f093e237c90a97851cc25dbc4735801a3d6447c88b88dd27f24414707911f222e23748ea814b11d6127c41188c33001547e88b88dd0296447c1138f171c1e127c46f978511d648548ea951f23b64b52c00d8011b16237c92892151ef1441678b911f1bc62384707849f1086382c9b6967511c5382e4758e0f133a230c88f911711ba127c580916129fa3f940d688df049648548e28f790be217d470551eb9e2e23ac88f911711ba383c24f888f11ca4fe4a7b88e2a6431e3cbe54f1791d623047074de39bc6239a6c5d11f1c1e127ca765161893e230ca6d4de3a23e383c24f88eb1186378c0d4939722c1378e6f18e0f1b1623ac461911f0706127c78b932121fa0dac9b68fe501ae47aa78bce0f1b1623ac461911f044e127ca6d821b222e237478b814927423d6488280d5253d378e6f182a311c5378e4728de31b1623ac3988e0f118622ec45b911f0706089cbcb849f16022bfc792836b2ada4db43988aff30564b746f28ddd1bd2445c46e556d8436387488b930125b61884ab688dd007605840b294fb222e23745808aff2fae127c83f887310da2214a4e8db7038a)) (q (ReplayFast.packedGroup 6 0x393459d92a3044e33144748e1d1bba37946ba8ee121020fcc1fa8f63270223845f78e5926ee4b149118fcf11ce5c2c11388e907ea0fcc7b1938111c20fbc1d08ddd1bbe37846b88ee11dc64a34225971511ba44fc6e3902f0b7a416476580872da63f748ef92e7216a086c18a81ad20aa54cc84d4fcf9f9e5a3ca84930d078a0de4973821b1fca06b40b292cb277a23aa840cf19063630fc47388e516ce5e5c5938aed1de66144b7f9687240a6064602970b1c9a089c1d08ddd1bc237947638ee12b5240cc4708bef21023b8cb8a841311ba40bcbc285bd2569420662a88e721ea50dc6629797164e2cecc2892a316ce2bb477996ff2d0e39649bb92c5244656a4a98970b044e23a48408c810b46217cb4591771dea41fc7e9870524c93f3e59d8cc511d22374b45884b21023202b45cb672f2e2c9c5768ef330a25bfcb4392a311ba2b64b4591ef2c9a3f3a840d2f90e0252248405033aa625c2c4749807086e109c97c978d11b95426b8588e92a1240ccad4982b07e64a747b18241049259f49865533903a206ca9954cda2b25c8ca6695b1300e2382a63cf192e1639341139797074223a418d88e511ce37746f08de51d8e3b842d194c71da2045442f96dd1dc63bd48de911125f2570405f80bb232e4004b6e85a32e16089c1d088e91c3a092c97a97851ff651bc0da804d1b6245dcbc991f0a00349d496780e1200202ecbcb80dd01c2080c7ca941d1f7241fc74196cca0033e5480054c791ba16f45b39797164e2bb477988dd15b23d14bff96ff2d0e3c64b858e4d16764a8c902831b11ca331447488e721ea30fc62a94c711ba3c64b8585a3063623946f083a12c4e23a46ee8ddf1bca3b1c770913722de375c778907521c6158c2af855d0b463934113979711ce239470e94e10c1e184c2eb955b1ed63894c0395c1211e238405f86d1252614b47dd91ab1c3e608488181ad238a17e4ad89270a1c7438ca8685a321c65c2c113978521823e5c20995caaa1b543405b885f2b923fea83acf1911ba3bc418d88e5226e375c8b7907f11d25c2c2d18de10742589c72682272f2e239c70e8ddd1bbe3794770907529c2183c309955b1ed6601cae088e1017e3e2cab28fb322e206fc0de8dd5035a512499486e10da24074916902d1f3e092cc334f8bab963e5c7c554c790be5224537963b1d22531ca1b8c0530fa4b149118f852c8a3c127c2ce4d16763204c038bef1f9d3bd677a85d12f0a3e128dec85f0b46089c304860b205e092c7fd821b0176462cae04ef1ae1623a477884e92a1941d646e9075237a4cec7cb95caa26f3c64b8588dd0b460c6c4728de10742589c7268e1d11ce377c7638ee1226e239c770831b11ca37841d096272d6e3c64474970b11ba168c70e8ddf09be505ca70860f2652184c7b686e10ef65b342ad901d11c254347ca9807016e03843cc96a8a26f3efc89b8f2b0a5e14648e192ef282f5c2c11390e3305639aa78cc31b11ca239c6ef8de11d8e3b84a548f1906362394a5488e71dc2505ca574f1991b63e4ca718f991cae600c0d68fbf1e32238c46e85a3074216ec26f96272d6e4ca49d798a721c5505e70e941725a206b49cc54f98e06601c47154af8636239470e8ee1293e4be4a57980711c552be4738ee106362394a549417044e387496881ad0436092c7639265293e4be46f094af29f2570447154af91c21c1442188e50dae173ca548e1d25a24564b91949f2d7238cca5790ff26b638dc3bc877d0b2e3d3c3064ee39dc646fc82e548591d25e5c4708dcf05e656bcc29808729093f3ebcb8b6711ce43d462a8e5926ee4b14930931b1f9e606a800c22729b640040d68fc09f9f6244b285825a7766092771c14b1dc55e5ebcb8fce9b6f5e5c7e75119a23223aaa06d40d11d549be88c88eaaf2723ac24f970b046623a408a97972f26052c09f94450fba230c2e8885f1da249bcb8588c3093e3932937c8df24de168c0d686430c8236dc81c92f52b6200d43058d89278a4222937c8e92e165e4ca2288c11da20524937967b093e237c9de93f302ca376c96857a3af4623aaa88d67b11d5538ea7188ea9f133e244755497a92e23aa8b0d16111d538769f988ea9fdf3fbc47557ddafba23aa87fd0ff11d53eee7dd88eaade35bc4475518ba31623aa755ceab11d54dee9bd88eaaee75dcc47556dd8fba23aaa1ed43d11d5414e82988eaafb35f6447557e5afca23aab8bd71711d55feebfd88eaa82f505c47557b7af6e23aabc6d78d11d5457e8af88eaabd357a44754e259c4a23aa7d6cfad11d55b3eb6788eaaa1354244755515aa2a23aaae5d5cb11d5437e86f88ea9e0b3c144755589ab1223aaa66d4cd11d5532ea6588ea9f0b3e1447553b3a76623aa9cad39511d53f4e7e988eaa11f423c4755021a04223aa7e1cfc311d53ee67dc88ea9f7f3efc4754dd7910a23aa6f8c73b11d545be44588eaa0b721cc47557238c8223aa8acc64311d538563e988eaad7322dc4754e33917623aa892c7e711d55946b2888e6a81b61bc46f88c30fba3e6445287311e4e60f48575119a2325f747cc986f11be238c46187dd2d0a171cbcb822723ce50347f7912511d25864958907f22d2239ab0cc8e111c6438442f97a0a24b3fdc4735119a2324494b8b88e0a24b4494bcf88e311ce3e6421397970346586471988c3044e5034b5c97172231) (ReplayFast.packedGroup 6 0x168c42f910f093e5ae471993992516086c125860b259e4bccb918e251f2e5444adb92d1276241fc47497931e6206fcc1488dd03963b7c7e8952f25ed4bceb81986f2d0a443c9cc8f93093e4a2c113821b04964b3c42f85a30c1638ccb5c93b91c3a522497995b11c3e37c4c4795b725a241fcbc988dd1b123f44b7e8e4d1f865b2c97b55b1a5e65a14b81986f1f26089c887849f0436092c945939922c23874a44885f2b62424c6c488e911ba5444968907f23ad5e4e474824b2e0661bc9cc8f9322c2475e8eb9793039650f2979d70330de5a1488793991f26127c9458aed25f232048fe9797164e445c5b3948910be4564ad890931b1223a466288dd15b64bcc7a28c3f2fda5bfcb4388e718aa43d490188e3180a4814b339437300e571cc3e947517de2cec962931b289a4984c0d965d2ca1443eb818e1d2912217c843910f2e4645642e7901b11cd3fbe7f79702ad0b238c7c9970329125a1497c849f035206ac97083a106d60e0c47083a129125c0cc37968525f23e4c0d581a925c2127c1b5838317de0d9c6ef92dd1e4230fc0d696cf27623314adb8c8103462cec71996b92f2e2c9c113911716ce29bc9b480532412237456c92251e72301487b92a3240a5a1c72c9377217a3e5462a8fc31fea1abcbc28ffb28ea4f3c9df80bb15da58ecade957d26366244a15959f247a53c4c0d50bd835206ac07080d9016a080ca13565dacba42f47be570391c636dcb8188e91f262394b57972911be068c9a556af91ca3e4cb5788e107165c0c4748275273e02341519582ad5f5abcb3a97f525522372b57d7f511ba3e4cb8188e92d5e5d0c47088e506fe4dec95356afad5e5c0c47488e508de3e4c04696752fea237418e8227231e500c97093ab10965e329d5cf93044e5e5cb8188e911ca11bc046837f11c24bec9d5827505e64e7c7b89583034651eaac1c8e111ca3e4c1bf970311d2560c9d580311b7a3b1a8c7c227231d5abeb8188e91f26239418d96aeaceb3e4c113970311d2239424f808d231e4be44719675056e5d829cccf93093e4e62b81c8e52e06238c7d697f511ba16f4bd9884510be3e84ae04fad91c65fd446e85bd12963eb447297f511ba2114b8185bd1e425104ad14f21893e3c82b81d7f52e062372bfad7f5093e45447c988e525f24afc94f894b11c55fd6bfa97db11d23e4c47291511c2a4934b8f57dbafb63e4c8a88fcaafb73e4c11988e5011a454401797db11d20dfc92e827326fa5c8447157db9c2a3e4c47291512fea4934b8f5151afea23948a897db035a4e5c77088df22b25c8cbdb4ee191ca4544bed81ad272e5fd470a88431dc248e47e3868920413b864728f93239e05140a48f58a72f3e4c24f97c122c24e5c0a48f58afb723948a888e706360c74bed8ee111be3e4c0d1944522c241e2bedcf931dc23874abd92d12fb6127c83f93f929ee238a8a8c8e91f262394bcb92f30352454424f92f929ee238a8a8cf9311ca5e5c47492f31dc24b2abfac8e32fea3e4c11988e511c200ec04688e107160a8c8a8937cafeb23944719721ae4251eeb9488dea24b239cbd8d4892f624494a3d97f525da5fbabfad7b1224a51ec46e97f52e2e57f446d911911ca0dfc46488e32912479c2e38ec12c2e237c8b4907f2f624494a3d94ef11c25874ae6974304ea5fc4179836306ba50b48238dc924255fd6bfa88e8abfb522447188c92bfa23a4b8588e71d8253bcb7397b1224a3dccb0b81ad28f660f446f90af2ee6239cbd8912528f6522488c88dd25da5fbabb9c8e52ee60dfc46e85c723ce4fd4b8b88dca7eb23849fa95cd208a0304bd555fda912239cbd8912528f657f497697eeabfb5ec4892947b2fea23729fac8e1054a23a4b8593f5071657f4b06505183be06f2b0ed2fb11c54116822961cabc723740a595e2b0b31eacc2c4fbda9123ef44755403af2e500aa45d48b11d5373e6e7970a9c5738ac82854979c3a525aac1d7972b05606ec0d972a9d8f089c06757b386fe3e4ab94cf932e5223aa76cc4911db1463ebcb918ea24b4494bd951878356461a8ebd79723ad5986b3088e2b05b5e5cc165721af2e5c828fed797164e47f49124ddf91c6377c24f831b11ca3874770949f2e1623a44738ec709324b2c8b496f120fe37748ae56f1a0f24564b785205adfe4814b2c4ddd8b7a377c248849706362394473849f1c3a3b84a4f970b11d20d5c6ee8de11bca238442f9489259645a4bd0907f290a454a6efcddf1bc23c649a08ee130814d069a081892a153c664718f191dc2610278ccf192e1623a470e8ddd1bca089ca638d750b46217ca44880130a20e0ca9c9405206657dcad458519c3a35d442f85a329122004c2896a111d5614666a8c55063630fc47388e521ea2d9cbcb8b2715da3bccc2896ff2d0e4814c0c9437180a3c64b858e4d16764a8c66288e91bba3b1c77088e117de39649bb92c524463bd47718f2d11ba2b64b26971723de4c6c640989124c25944aee9311208248ac8fd923f1e9248ec8fc8f2f19ca204c204840b1c313bd662a8c3f11ce239487a9437198a5e5c5938b3b30a24a8c5b38aed1de65bfcb438bef1cb24ddc962922311c2168cb85822711d23bd4af492f91902489c672881308123d4c7164d7598aa0c6c61f88e711ca43d45b39797164e2bb477994c730a25bfcb439205303250dc6028f192e16))) (q (q (ReplayFast.packedGroup 6 0x4a34acd97371bbe4eec04091031e5a2d4cb76864d009a5cc47e24f2d96ce5e5c59d8f2d2ba9480661f88e32f2e2c9c9008ef321ee483cb4393d118aa2cec9518c051cb23fd466293772b32488c47390f511d2445c91d8d771902498491f98ab2ca23a44b3356ed91c65bb4a3695eaa85730fc4719797164e480477990f7241e5a1c9e88c5516764a8c6028e591fea33149bb95992446239c87a88e9222e50ac91d8d771902498491f98ab2ca2599c748ca6f1d2151667c99797044e5164a2b95412ac251c48b18f631b5938c660288e317de2384718976d2bad5246bbc88df1c3a524484355f9aef235c4abd849925da052cafc926f29e957e646f84991bbe0af4afc88e2aaf73e4c24c92952f2e089c46f8e1d11ba052cbec97852af62374bec929511be38749b394a925a14d9e47488dd11ce238c7c988df0932089c0a597852fb24bb49b382b52dba57e442f8ddf2f061a3ca7a557baaf644ac84388e920fe1f8c08a983124924e527cacf950b4649d40704d719f2635c47b1942f11c2057c47182bb00a64da48bd88dd016a1264b8b95c0a85f3e4c0af942f01a60344a889125093260d2a88cf93044e54447f298551d82127c24788e927b6109c1389122a97b52a494a88df297a389c7c44d719f26057c6b88d6d044e237c4718499304a0e84bc29252a53f3e4cb8188e5093243f411388df035a3e74c1298551ada4a7ab85cf93044e06a40ae82169aef212c3808fbcaef35de48929703093235cc6bb8d712e16238a6bbcf931aee3d8c47297032ef244946b984991e3e237c7ac8d6d304a3e4c24c88df044e057cbc288e30742494a7accf9306fe023475c8f592976461c06a8372a4a73f0c7ca9252b04b3e4c0d68f9d30495de6b8188e51e3e541c4714f1f9e3e5c0a928cf93093e5f0420f94ed24a13c7e15a88e29aef35dc78f5123a52a237c70e91232ef256a278fcf9311ca5c0c94a88df1c3a0dfc24c8f1f035206ac891977911d26274139939f24ba0d1c1a48df71bbe3d64ad493bb084636cc892964911c53c7e7c997030932089c78f970309322394892964911c53c7e6b9821702be5c2c4714db39b66544478f529fae06126447290fd1f2602347ac8eb9253e03548c3570b9f265c0c47282b5242d35de24f88e52e064be4b2488e29ae73e4c6b98d770352609292acf9324aa540a760cf93252a089c10f8fe5093e448aa88c49504923f9294ad2952a22239294ac8e3252a3b0447352959f264a5424c95112e0543f67c98d711aee0af487e583191ba052cc184f939f265c2c47388db11c63d2cbf288dd2ce24dbca7196711f32238c7a588dd2e1640ec8d088dea9c72394a7198752852395ca7987a10f4a50944229758a6df238c7a585bd11b953ceb8588e728521e84a7956719f26238c473967105565c2ca8388e5285220b47c996710556238ca838f4b11ce236cbf2970b29c61264c0f936f1c564eb47c9967105563e64c0188e32a0e23947a588e711b65f94b8594e31cae06b424c981f26de38ac46e97530496091446f954923454eb69d691a29f333e6447288e72f623e4cb3882ab2a0e238a81dd67106f63e4c155849911c640ec18d947ea84b06b446e8f9309325c2c46d94251f7e237c12297392c3d3d2e1d0970b1f26239cbec92ed1cae3d2c47254a3a94623aa9a3d34711d53fd69bb8ff4ab33566447354ad9fee23a4b4288dd085252347b994ad022a3e641199051305e052c9985667964e599c8d25599a1ea5662828c08720a15a16b4288df2fba068cc1657dd844e3e4ac16d82d2fba23847c983832a2a5c0cc168ff711cd54564749703305a4464bee88e11f26237401d97c10b9a217ca8a8db7022a4594a4497a528825a1446f95c322165034473582dad0a237cc16849f271960b6c1697032852239ac16d68511be3e4c474982d2f2e5224b8188e7291a4e3424f947d20fe5544af491cf2f465104471961930a557a6b4288df239e57a424f938ca39f5a1446f8f930ba2473ab42d7031f26089cb42910f11c23884a4585bd0ba2173cb7991612ff64ecca8788e8a917522c8ac8f93221e23841c18bf12e0661bcb4291fd27725e5c593822716ce52242d1885f1c5261ac7f797a3106e481c79f949711c63014a9888e9198a41fc1b590e125f64abc76c84972562584459d97cf2d0e396471e970330de3e4c88788e107064ee4a448e2930d638847f7948b22b25e8ca4b836b092e217c41b95311e7e41fc76c96b31bbe238c90396852f2e089c70e85a3249660447db8055030e5dd27dbcf932e065e5c11396852772443c47094891c5261aca45915907063fbc9038f3f20fe217c41b95311db25e8ca4b836b092e168c70e924b302240bc47492af2ab23edc3278eab2b8938f67df8e3d1f4a6044ac493710312063410f4e3d9c7a238447190f91f263014ad58c8117e25c0cbcc8609213629bc2ed903f2522613cac895d526365a54b3090c52436567ca3a92612ca262ba7d2c18b030e087ac08c8e911c660447d28dcf1eaa56bc72f4e299f26443c47083832772127c97c836b0546238aa45cf93221e23841c1970327723874a44908729164be41b582a311c538867c9910f11c20e0cb8193b92d0a5e5c1138e1d291238847148ec52e46172c8af967729163e5c97c951106d64b449d0907f2155443e7c9970330de5a1411397971c3a) (ReplayFast.packedGroup 5 0x3a74ab9907f25a135b67c99685056a0e8411388df1ada057c02998252f0a509c05a9252a9a7237c94a98409ae74a5446f98411ae65a12a54cf931afe2374471919b1d9a4a5446f8e1d2952534ca4f8845093e601c47086d72dde607cb424d7fad0a3e4c92a919b1afe35ec94a822711be387424c814b2fb25e14968934520fe52a4aae943ca4ab4954c019684a4ab237c94a9840a3375a148cd92551f265e5c6b8919b2ef25df489295e325da089c46f849907060aac94688e3209e0e84b9f808701ca377c96e94bb1cd63f349829103049256bc0f98dbf231a110c80b902f25695de67c988e923365de446f88e30932534cc0352eda3364bb438787132fd6578c7de977cafd723a4bbc919b1f26126494a88df1c3a5fac835931730694bb68cd977925da466caf197172ef94bb64748f9309324bb4c0388e2a5db3e4c1c18499044e1eac976905311ba4c8c42a932f29f21e84a5e577d9f261264c0388e2abc73e4c11395e2a4ab3e4c46f849924aa600c6ef91252ef9466e7c98d7111be12648cd95032686377c892973711c5466e4718d712ef2466c82d8f932af62384474885509320e8415a9859252a237c7ce91591ae6485c86f90ff299a528a82dd779233623a4a54929511be3874968519baef2237c8cd8f9d20b65f04a48519b9f26126447083a12ef20ad4c2c8d712af64a5411388df1c3a35cc90b919b1f2612646b89115083a53b28cdd19b0dae215486f90ff20b606b47358fcd286a527a8cdcf932ef235c4a488227233606b4c2a92f922c1466e7c99779093235c415a957b11d252441d0928d044e237c8cd8ddf25ba5e74a5d8e6b1f9a4be4acd8fc31f2623a446f881d287a104c20d92e72b5241847b18f94a337524497c9736a86b2074a1a882b2335416ea54929511be387496851619f265e5c24c82b52af623a48b09217044e06b47e688df1cd6416c4708ec311ce0e84c2c92952e6e41bc6ef8eb90102440cb91852d0ca6205ca66881d259a58dab91cf93044e12640d68fcd11be39ac82d972311c20e8415a9859252a387440b94cd103a4b34a1a96ef0d963aecbcc98211e113b0e8b088df1d863ae46ef8d772e6d45867c981a902ba4582a48cf9311ce23a4bcb928d292206b411388df1f3a6154120824928b235cc5b384992ef235c4abd8fcd1cd64564b9195f915b23d14bff8aed17de238494a8b27222e2cec47183a1056a485cc2c942b2402536c89890272e4e532c3e48a6f2afa613c27495d51c622d445a9989321e6193433e95fb1ca1536e7c988e117de2bb456c8f452ffe237c7ce8b67035a089cc2a942b11c65e5c24c82b507420924a6d8fcd11d2)) (q (ReplayFast.packedGroup 3 0x5f06be08ed79f2652a476b9684a24b5a14a548f93224a3b5aa54cf932f2e52a4472808d2e06466c94a8227308241fc9ef81a92596462c928950711c5610646f929530825224a5497031c3a4b4479f849f25f25c2c94f54a9ad0a3e4ca5488e311be387424c882b104a533484354a99f2652a447092551afe23742de88e30742466c7669295044e237c70e96850b465e7ca44885f093260d4b5e8fd525f23ef48c59559107e6154bc8964aa9533e4ca548d7f11ba49548cd88df0b7a238c1d09295044e38744258d7329a65a142d19717268e522442f8fa32e6e607cc1a8ddf1ada4b74bce94bb1cd6104c20e91612f22) (q (ReplayFast.packedGroup 1 0x3b5c892926f11b952a676b94a9224a5e5c7c997c1291a3dcc88c94891e4e60f4a56914707760ef493c5125a24a52a47c9970311ca126487e905f1c01) (ReplayFast.packedGroup 0 0x239c76b91251fee239cb4288e92952)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000004000000080004000000000040000084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000004000000080004000000000040000084000000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000004000000080004000000000040000084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 114, 158, 175, 206, 231, 235] 0x88000004000000080004000000000040000084000000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
