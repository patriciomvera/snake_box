import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d4598a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x122814)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc0d7a2f2)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee35c5b897)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xdd5b324a)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x124818)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15626c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x112a23)) (.fork (leaf 0x1762b45588b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xe2dbe37a)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x123816)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc4581300)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe05b924c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422843) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xcbd9031e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1288a0)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2a4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c244)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x15224444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d4568a5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xdf5b724c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b837) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1be36c678cb)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61cc3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5d64234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xd55a3246)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19623445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c456831) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1161ed)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc658523e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12781e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043c861) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x10415f) (leaf 0x11d88a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10d1a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdc5b124a)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xcdd94242)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1f63cc6d8d3)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2b45582d) (leaf 0x14785e))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xe6dc6250)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 15 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43a869) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63dc798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xd0d9a244)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e80c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2ec4e89b)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x12681c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5b036)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1d239434865)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de39c678c7)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xe35bf37c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x5)) (.fork (leaf 0x1de2c45788f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1422744d895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4d62234)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba16c2684b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd45a1246)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11f80e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc568ab)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe0dba24c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3783f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227448821) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x121892)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1be36c6b8d3)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe65c5250)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d81b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd259d338)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15226444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdfdb824c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x73066)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d638c5586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc59897) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd9dac248)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2344580d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1422741081d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844e899) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xe45c1380)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61cc2d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x4f01e)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x132834))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2e45b837) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10e1a5) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xd5da4346)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1b1) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x14622c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x10915f) (leaf 0xbfd782ee)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc4f897)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xdcdb224a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629c51883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d88b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac728e3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622b45282d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x106a0b) (leaf 0xe75c7250)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 15 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b839) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1f63cc758e3)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1662ac51883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x122894)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0x18624c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1be27c4d88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc157b2f4)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22a453889) (leaf 0x143856))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xdd5b3364)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc53837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141852))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x124898)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19626c45883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be35c678c7)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe35bf24e)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x123896)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc4d82302)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe05b9370)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbd5732e4)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x121812)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c69897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1ea2d452895) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c336)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19224444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc357f23c)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdf5b736c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43d875) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762d459893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844e899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xca58d240)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x102159) (leaf 0x1de3ac678cb)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xe45c124e)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c63897)) (.fork (leaf 0xf61cc3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x87)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb6565234)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x13623c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13a2540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc6d8623e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12789e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10615f) (leaf 0xbf57723a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3545a895)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1111a7) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10a16f) (leaf 0xdc5b1360)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c237c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x14e29451883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xce595242)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x101177) (leaf 0xe6dc638a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 0 (by decide)),(prev h 15 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xd159b244)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x105147) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10218428821) (leaf 0x11e88c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17e2ec4f89b)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xdedb624c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x102a03) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x6604c)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4b837) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13a2444688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16e2d459833) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1822844f891) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe3dc024e)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x85)) (.fork (leaf 0x1622bc4782f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c2784b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2246)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623445883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd219431845) (leaf 0x11f88e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xe0dba372)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11d80a)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdbdb035e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xcd593242)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1121ab) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe65c5388)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb355f2bc)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd2d9e33a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19226444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc3d802fe)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xdfdb836e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xcb58f240)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x128820)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5602c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a2544681d) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11b806)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd65a5348)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe24e)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc05792f0)) (leaf 0x37c3f8600bf1742d85703e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da39471865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c4f897)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xdcdb2362)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e27c4788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16629c51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1de3ac738e3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1622b44682d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xe75c738c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 4 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 15 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0651289d30d750bfe0bb866f0b16161217cc9b1132d0bde0bb858b0bbe161217ac77b10390bb64128ae710450b964e787c910390b7e0c08a2085bb22d445b814e859f1e844b187aa859b0aec4e7881c858b20b416242c985820b0c0a642c785361ffc162c83102c50afe510863115a218aa15ec76111f2234a15cc7c70f96053a14dca290ff6046c3ff429987d61a3a14bc2b9056a053213ac2bf057a0532138c2a7055a0562137cea51d6907f60fe8d2a84db07f4694426b83fa349a133c1fd1a4909760fe8d22836306c461e4259836230ea128c1b11871093e0d88c36849b06c461a41c3838630ba125c1c3185909260e18c2a848f070c61442458386309a0e5c1cb182109060e58c0e847f072c60642398396302a11bc1cb181108b60058c00845707b45d5422783da2ea2112c1ed174d088e0f68ba48443075c5c441e383c62de210ec1e316ed07960f28b6a83e707945b441cf96b607cc0e78b4c843707cc5a44219942e1d9203eca1500f9085e11f87631455083e51689cf04131df447342078b4a18ba100c6350b1e183a0ffc5670ad228e20fecd1f000234820fdcc130b2e30520f7c17d1441079e45c88bb029d008e513827900460a020efca1f0c1e2abc30641db97022e0c0e8c4c11445072e6028177180d070e6118c25023304642d88a2c8233288408c8a250b6628b20dccc1314e6305209fcc3f188204fc0a58a1f0bb628820d8cc31030630ca06ccbf117de29b45e2409997b203645ed400b80162fac5ec8bdb01ba002c0f481ed17d602645cd8bab177a002c0f681d717d602645f68bd117a62f145dc8ba903f62e6206eca69176102665ed8bd91722297c5c9400b83fa02640f68bad03d22e7c0f38b8f03c62dfc06e81b90386072c0e881b100163acc7588b0e8017002c58e41b183622caa0e8c1db1669072e0e88b428387072c5a941b983722d8a06ec1df16e102660f681e903ae078c0f28bc117862ec45d58b9b173a2e445c98b8b16f22dac06e81cf03862d2c5a68b471676026459c40dd96b62d545ab80dd03dd07f60f681e903ae2f545eb8bc503f22ef45d58b9d03f72e245c08a5b170507e65e28a63176107ce0f98b3702d62ce20f9c1c3167507be29e8a1c83db2e840bd8ba283d3075c0f38b8c83af07a40f681d7039e070c5ae8b5f16ae2d2c5a68b471676025c59c41ed83ca2db20f4c1e316f5079e0f381e503be2dba0f3c1e316f907965b2800316cd078e5b9817116e9077e0dc81d716c106e60e581b916a1072e0e881cb168107460ed81d11665076e0ed81df1d623abc58641df80162c6a0edc1b11651075e0dc81cf169d06e60e581b9167d072e0e881cb166107460e881d71d5e3ab458541d780162c620e8c1b1164d073e0dc81c3167906e60e581b9165d072e0e581cf1d5a3aac58441cf80162c5a0e5c1b11649070e0dc8b2d0386072c7548ea71609072e0058b12838706c459041b98372070c7558ea9160d070e0058b1483732c8c0d8ca19163d002e50a8b1080130024556800a835f0024555800a83570024554800a83370024553800a832f0024550800a800f0024545800a800b0014524800683070014523800682f70014522800680070014521800680030004520800282ef000451f800282e3000451e800282d7000451d800282c7286c50b8a3482b3286450a8a32829f285c50d8a30829b285450c8a2e828b284400541319416002a095c9e9001504a64f2800a824f278c005412592ea002a091c793000d04863c88006823f1e3c003411d8f1a001a08dc78b000d04263c48006820b1e1c00341038f0a001a080c783000d03fe3c0800681fb1d5400140fb8ea6000a07cc751000503de3a4800a81eb173c00340f38b9a001a078c5cb000d03be2e4800681db171c00340eb8b8a001a074c5c3000d039e2e0800681cb16fc00340e38b7a001a070c57f0005037e2be800281b715ec00140d589d6001a069c4e9000d03462718006819f137c00340cd89ba001a065c4db000d03262568002818f12a400140b98942001a05bc49f000d02d624e80068167126c00340b18932001a056c497000d02ae24a80068153124c00340a78922001a051c48f000d028622f8002813f1174001409d88b2000a04dc4570005026622a8002812f114c0014095800e11440024093800e113c0024091800e1134002408f800e112c002408d800e11240024089800e111c00240878006111400040858006110c0004083800611040004081800610fc000407b800610f40004079800610ec0004077801210e4005407588660022039c405001101c6201800880df1004004406d87820022035c3bf001101a61a1800880cf0d04004406584a20012031c24f00090186126800480bf0924002405d8446000202dc21b0011016610c800880af04ac002405582520012029c1270009014609280048097048c002404982420012023c11d0009011608d800480870414000404181fe000201ec0fb000100de07a8000806b026c002403181320012017c097000900b604a800480570244002402980d60002013c0610001009602e800480470164002402180ae001200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080150005003600080110005) (ReplayFast.packedGroup 6 0x9ec513454b91ae28aa2a4c607143d151e3078a1e8a83182450f453791b228aa298c1af141d14860048a128a3f1a3c511451d919e28aa28cc555143912be0b884ae89d7156450e44378a9e287211fc557143908962a88a1c83cb154c50e40dd801210da052c23f014a2fe406c8bef17e22fec2b28a1d17b62f7c5e481e5017a2ec2052c4eb044a2f6c5ec80dd044a2f6427580a503ca2f2c5d982230952076c10e81f309aa086c5a28a4f168d03765e28bc901ba0792052c0a5176114566e9840d1ba9144e51184bf1362165c347416d82da287a288c707097e14a2172c77d05c9142651081150316061a280cc750c7a31da27ec34d0299081e5108635040d0afe51082bf01ca18e40b144d589aa2d62112c22517c50d861b08e7a89f30d8473c44eb844a2f920edc1db170912a62548b9489d3097c131896d126d139e72b89671cb113966c782af1b21138e66486d1199513866e988331ba9137e002815889bb34141088d0289b7335c66c8cc9199632f45438cb489b31aec512427d84fa289a26bc9731459121e5138281149a09f2232c23b1451013e0278487143906160c28a20885b26ac4d28a38868728ac4d889b5145208ec1af433192da111449b432f905e20ac51c430f945608ec1f4835e86030c3c194830a845b28942698300844f0ecc0998388842b177c2f2814e8423084410a8a250e722872110c32f066228740fcc4d30a9d07b651085af085907a617088331451075e2f885f3029d072e5158349071e0d7a0e1c16b08c906e62f685e9029d06c65118697159a1a4a06bca23135e1634347409986862892005c1b909ae06c40e181e31842072c11382210016075c0f481ed18022fbc60181f901322ec45f88515170502665c48b9d01322ec45f88bef17222e4c06b8531143902665d58b9917522efc5e8809917cd08861108bb9045a03645e64227845a03641138bd117d2002c60144d7827e312a0dccc5f18ba135c62681b9189d135e0f18c1d04960964120c13f1891078e12084d7044a2fa40f1822717a5135e5ff822517c62f645ed8bfd17e229bc5f7422583c62f3c5e681f903cb073c5da41e3839e08845dd41cf844a135c26c81e303ca13540e744d983b62e1a26bc4a9172d135626a8a1d16aa121c5ab44d596aa013c5ab44cb9a22001c68944c59a9600146a644c3944e35641318d5a866b130c50e8df9066a37ea261cdf9111e37ea260ca27098613045158e4d12aa393a261ca1f1c9a0e9c72744c19c9a0e8c727436186c239dc2288e7486c30d8451544b59d2a06bc74b422b9d3a002474f422784422efc11584a903d22e6a110c227096a076c11044b589522e62258cd3d0efe34fa256c869145106ce0d98a248957288c4d785950d1d12a65c8808b1725129e5f78bf10aea15bc0b141819b12366c6ce8d8f1b22360c54d8d7a82fb28840be8047030112960b1817b02b112864d786651339127e2d2862c8927000412d8492893b1f0451c449b8f561ed423d849702c61eec51c449984660b4a24bc7b9091512564f6894d1271124e1188228892324fc5758938891f12e434c448d8d2a288a204c31d06261024294436b9c660dac71a448b8f7e058a244c94b127911f6278846b08c911de08c808b0d7206ca23aca1d087e118e27784f1029d118651189b10d21117e51180e701c61a4222eca2b11aa2b8446b445b8ff228a222cc68d14450396510842d01ca18aa22bc2b3056205620ddc1bb1449115645388a9029d114e3058a1e88a32704511443f943a154c21f844d8abe058a031ca270502008c515836706be018c226444f935a227c4cf444d80a6056202fc05f02b1112e1c58393146d11263be8826888f0c6c18e852a888b1e643cf814e809f12240278a2088870d541a9814c872b0e341ca8a36888328a43ff8ae1100110fe50e85530196153a21ec27104f510ee3fd8a28887323445154307904e0c1c40e44358ae215cc51c443391f623dc47a88f902c615ac2b68a38885f38cc47e8e3487470e8c513442d8c4e28820e4ccc90392332a215c6550ca228e2181c7e9060510864e78a2c882b241c4808a38882716ac0a743619cea39dc1b089b314511036420883b02c5102e45988b1029d102625d8a28880f31ec64844058ac2158c1df440395661562200c9cf0fc21dec1ffc827157e20821fec80314510db61b68a3687d723ac57288ee81b7037c06d43dd8b56239a1ebce610336398a183c0cf060d0de63be89cf06f10f562ec893c8117022c26a8a1c87a736b46df41979c06065c70243c79d020f1a1e4c6c514490d1e1a38e8a878f0d1c74443c391ee23d451c43c18ba616ac17f43bf9396271451c43bd91da28b21cfc5551562155a075ca1f0e12178c075439b93ea272c3988a1281d7287c30580eb0c110d5e4e78356870f13bc25743838b22058a1bcc32710390dde334858486cb18dc31d8a3886c339d41f88e7686af1df440e43479d0a06ac74343438e660d0a19dc33b14390d1633e867b029d0d0e4e885af0d750c9e3f18326868327cc509433b8a9e2b0c2a84333945a22bc107432b8bb2250a06dc0db0c110c9e3f0814e830f061c510431f829e1de447343178a4a2b0c291430d943e182456a86068613209457b881e860f048c0b141c19992070466542c7858e28a2182ca2d05ba083a181c7e7029d022e04584d71449)) (q (ReplayFast.packedGroup 6 0x195616281630ee2209a329c4b3095d194621c80ef0a6d19362758abf03c9191e50e855d09921462322c391044d190e26784ae87530ea41c4463d897e1c4c29245d58e12175231bc1190ad90fc64e183f11451034628f80d1091918c65158397143e16544aa854a87930f24512440986361574204423d842e08f4514448b89161b6c36f863089171b5c36f86e10db6122c51c46318f82058a26bc4d707661eaa317c95d128a2502316c75f08c918ae5138397007609e22eac5d50e0105be50f816f14e205d209cc13902990fae1f58a2c8c5309ec547827e8c4f12ec2ae85288c4b152c08e84388b0b164c2c246179142228c0a745838bc61c021e4c4c70d9a0f2456985828c2b23e447d816289fb0d2c27e4611945a2744512460f845e1552306c10f02e500ce51380330b6d182e11985548c1308c40a6810d06a206a42f3c117020d16ee0c5818f02b116de513823b074209e22ccc35108a30fa41ef43f188a20fc451544ed8a0612ba26ec7770af11356513886b064a28a210bc217144d132e1578a26898b36d46e444c39b6a3712260cd931b4d12d66b58d7e896335ac6c244a98996130a252cccf19c5127e6518cb8849b0934648449d98a631b209fc13f18cd10a66298c6684bb091c26e8d94848f08742628d80843b10a410e824704ba34d2214c4b11ad90876214821d0b3233ea214c42709da3392213c38709aa33421c3c387098232ea1c3c387096a32921c3c24d0952324a126c245049a31f2122c13f048a31a209fc237027e315219bc88b066d0ac615987bd0f860ac425243778bce228c0bb85ab0b1a0dda0b8c7e3096605c433884cf070d0f5e4f085ba867f281c3b4433d867e0cf219cc42906710bae21382ea839f073c2db41f3839e2f7c0f9849f17ed08de0e78237093a2f821b0c3d706c1168e2d183608b670f5c2d946078b4616ca301ce311c7d18067178e3e8bfb38c471e45fb9c5e38f22fcce151c45178670a8e208bbf37ac13545dd9b9e37822edcdd11bbd17466e78dde8b9f36b46e045cd9b1a367a2e5cd8d1b4117261288d7683fb33bc0fe45c799e207f22e2ccc719b5170e6638cdc8b83326465745bf993632c2005c00b191116f60058c868b6f2f7c11b41cf8b6e073c5db45b797662f2a115ce8f04550966746822a84973a3c74942419d1a3a4a052c0a518e1086e0528c6e801702940058c7283c7086c62b40a58b6e090412c824b014a078c60f45b78436316a2dac21b18b108ae748822a868f3a0c1a343619ce60d822d9ce7106c113e673784f88b6339b427c43d79c960f5a2d1ce4907ad126e723849a866b391424d426d9c8609b2135cdf704d5099e6fa8266832f37cc0cb83351bf9065e0cb8e0689bb35f4262c4b11ad1094669d8250849f34e412742499a6e0922261cd33048d12c612e84c3098a34c42588d40898b13146a744c3898635720fecd0103f908e667f8238844733f411144cb99f2087212ec59904ba132c67b84dd1a0d132e2658d148b333384276cccd09ab32dc260cca1096b323c254cc79049b3194122c13f18a108de5fa81f2827f127c09f824d048a305c5f98236827f04fc621449f97ba12765d98bc683b72d1c0ed426f968a076a115c26f045612d474d422b84563a8a137c26f093a12d474c449d84563a821ebc3d71cbe130472a43d787ae39a224dc49b1cba1304729449b87ae399a136c26d1cb61304728426d87ae3992135c26b066a3802135c1971c15099e13383351bfd099e0cb8e0884a3094413384b11a91099e2628d5684a3130c6b2424f849e09442588d4684a313146aa424f8986358a124c249049e12c46a2424f898a354a124c4c31ac1091e12382490962350a124c4c51aa1091e2618d5e83fb07f412384dd1a1d091e2658d1c847309b411c84dd1a1908e62658d1a844709ac11184dd1a15088e2658d18843b099c10e84dd1a1108762658d168437086c12880a51836092210dc13f188d07ce0f9824f048e08e460c41f3827e31120edc2230952076c10e81f30436135223ec59914450a06456858d0cde153a114c6c90d9a1b3c365849b0ee6058c23d87af092e127202fc001144e0a04011805f0451112610a8445029e120423e43f787ee1124516446580021e5c3bc8756886b288431a849e86cf26bc51589b5136211941b34343935e0d0a219c16b08f90d0647a88f7086a10ca004c009068110c60b88386873700241cd4411928e256c49e42018402287a1c9c527157214b20d7c319035e0e4c2088430897b12f40bd86dd108e13b206dc0db143d0f0645b83c08b3b18ac510459b8d26288a2c2c6911445160e3608a248b031af45124007800e1d322bfc62d144115f63178a208af7184450f42d385a628a22bcc0010ead066e0cd897c8aef234c515457591d228b22b9c8f1145915be4758a2c835706ac4f5456d91ce28b22b5c8ef145915a60d784308acf05ec276455b900228a22acc7fd1451155e08c8a1b0b6d155600082288aa71ffc51444a38006128a1afc35f1455041e0bb810685a30b4451442d585aa28a216bc2d714510b6e16d8a2885b30b64514427984f2289a13bc277144d15461b38a2a86bb0d74515436386c628aa0bfc17f144105d60ba8a1e82df05bc50f417382e6287a2a7c1770b0906d60da8a24836f06dc512421f800e087a2a6c281144d09fe13f8a2684f7) (ReplayFast.packedGroup 6 0x1f1c3bd87be8feb11cc2a647f3945a04643f8c8af12c6083a3f4c9bd0a611f9e041814e8b330d3c1a8814c88a311442cc834f02991e5651187950a3d1e863d08a2a85ef053c108820d0416288423f81b901ca11d2041c08300f6198417b47d789521782126c245049a101c0c98c6085cf0b9c2708a288e97375c0cbc74b1bca065a3eac529155e14aa35dc6390d751f4e39487008f9f1fd43fb84388eb703cc0b142e79ba60b9c6ea46178c2e1d6c2bc47bf88aa1d742bc47b99b1e2a6c6c847af8f46075a3c0ca2102921e023d4c86910c5194e3be82ce82eb287c0ba8a5102e50fc61f88a2289a3198c26886528413258c10444af89f612cc33184ae827704dc09d814c8f4f25940dc89368f4316544a584388f2b2b6c22c426384c6289a3c9c06102b11e4665e8cd28dbb26c436e478f83ce1e8c2bc40098e7600223c6c7d90fba053a257c7dd09a212ba3c5ca2b135e1c3226dccd909b632cc65e478983d629823c3ca2d113e18542b5439f873e28722ebc4830bae11ac0e1436d8bae10ca1b5ce331c6a0dac1b6478599921b6c6654597944e09f4546827a822304442cb8a1e8ecb0dbc516815912161d923c1c7491c391e061d981ee8c6f18dc08342d7951a0b5a28ec4bb02c511f6515847d0a391db643e881c847b08f451344d98e5213623b3c76714551dae516857315a215ba3b4c66d136226823b3c577159614da21eca2704ae10f23b2c00302c51d8e3bd85788ebf26bc4d0475992e2083a3abc9cf145916f644f89cf13410446088847d145514166bd8d991ace12d20d3c5050c85067e2de81a71449067663a8c77033a067c0ac444d8aba11323aaca2704760e3c13c4753943a079455e823e8ea3289c11a854c8e9f12140f2406580ca05623a6ca1f0b2a252c2a046ff89ee14a202cc05b00b20b7a35ac18302c519e651489b1042d181e11e8a268bbf28a41fe855884df09bc35a45b584de19e22d1c26f0b4512a637f85de84db09bc13641978dfe065a0fdc1fb0b69087634784a883b707ec34781db043a3612124c68f0491093e347824e8b931a3c2e441e383f6078a052c1fb0149091e0fd868f03b6091a1c3c1fb03b60e1a12ec1db03f61a3c12e8da6827f076c0fd813e884f076c0fd842719c509360fd81db049909160fd81db048908de0fd81db046d03660fd81db01b1170600585c08b7f002c2df45f984de181a1b0c26f06c116ce13785b2893709bc24d433584de0cd2273c4e70bf1178627385e084cf1bfc133426b8dfe37b4135474b89ce38423a4c4e71c25051e3838734804305b401081728287050c0a3814c8e8f07ac535415389e217b40e1415182a2054c0a647458cda1994512820b14d607aa39cc46b08da287c1c887388e87136c64e8ca68e8325144a48a388e7f28740478479087d1b6e36f86db02c51cf636681b08e7304f40b647358e5a17ac380472b8faa1f5c0a746bd935a1af2393c17f14fa061a390cd8f0562364236ec8690db91c7624289710f551c5e12d8261029915965f8856517dd1c5627b8bb08e1b227c30a854a8e170524382c20b03d5032e41880cb10451bf650f846b0e261502339c1db03f60914203824d0a02318a239c2a9055628da234c47308d2070a2c0c58115b613620e7c7290ce6073a333c1d7126d16f63338a2284371d7421c400b83f616f410d8c610e061bf4005421b8436002a381c1931899139e70688bd1c1d07ee60984e71826305438181fb14451c0e0888a1e89cf28ac23e8c1484df139c51641db8e06076c238826e8e07287c513826f007e076a347c68f144d1bfe6f883251bdd1bf60f180a48c1b062c30646fb93a222bc4d046f988fe070a35fc6bf0ad519de4fb867685ef053c20585ad05ed1bd64fd88a513411bc628c80a7086d1bae4e986988dd3074425f82d88dcb2adc29346e38ac2158c51c42179452085c36ec4bf08750ff655c83fc8daf047c08485588d9f28740b1847b087d1b2650e855d098e1462266c4cd0861161651186cb0b091b163be88f28d870e8c515459f8ac21c3c296459b92da12143d54589829e06e42cf858881db147c076859a8d8308bc51343258d820c9451346c190e628a2291c0b70166148a19dca1d09a60cea35fc1050ad90f861f083de8d7b227c4cc46bb8c6a058a067c81d0d1a209c06781628d73274c35bc4d310391ad671686030cf238ec7128e28873b098412d81a085670acc13b419998ea066463b41f3873a0fbc2b441cf899a136206cc1cf01b207ca359cd6f1b05193e63a864f18ed064e63a819318ed1ac616283ff05da1dd426481628d5b133c0a7458983ce1622354ca210b4a15ac079857c8d4f03c42a346a59062132441146a19c3638a234bc69714411a56120825883db28840f685af0d29192663a864918ed068e64f8ca6834306840d1814c8d3b1ebc57187b0846708cc0a6469b904e033c40e45878b0e153a34cc99b1606266234bc5af12ca07b434ac0a90af91a4e077848c8b13053c2c4854e8d23372c6ed468f9a5a08f4697424384861552346c771104e047c3da468b8a8202c42a34687928e253451c46839c5638e233ec2150a8119ee3be89630f6907a60f481588cf3181c19a83470b6209041e382588cef25ac29045f78d9a058a1ebc3d70bed19a636685668ba7174c2eb814e8cbb329c65e465b8ee2058a32cc001029d))) (q (q (ReplayFast.packedGroup 6 0x31c22d81010206289c4c782b713260c4c4ac882704aa222c47740c9883e241408080c7145a1dd40648093011e1dac30a890b02061bf444588270fc2289c5338a1d018228ac05f84fd05de08ec1c783630222288c337889708fe10cc09e860312ca174c34e46fd920a116c08080c7145a1dd4064820f06160c4c51345d3851a1532219c47f143e174c219891f0df9219e4c5891b10cd083e3f2891b01762872064ca2d04c603244b8820f01c2053c193857892b30cc4222861b0f6110f601c843c818f040c0638a2c92af08ec2cc801f04f1254e212841d133d24ae3c18e2a8f1f11c413c445b88b6288a0e5ca2b11f214da0a0ca2b0476072a09cc1410271031e3ba80c68edf129410e445b8fb62414516867108b6225c3b7878e8aa328ac11d855088e311c401f8a1e88b727ec22d46dd83ee07ca22dca2d010219c43ed8103120a024c047899f1256289c3ba876b0c2a242c5158349071e116c36e855187d215424a8c03f0a49253e11d854c8baf13fc3ce85d6925728b43d389651066038435f4767945623e43b34101820204843b5445b945212fc22d4927999207146654923838e32746658ca70f21040e08181230ed5246e51687750ed6048c1ff48218c2a28aa33bc8850ced1c564108af5103d1a76222869c848b02f450e8bd90aca091211bc237017b2ec438a80bd143924466548cbd0eb5241607f811d0ed523fe24288890f6d120e3d28d86819309a44b8826309061a72063c0c9018e208222dca2908b62bc42ac4237846e03642b28bda91e728b451285af12ca1afa478c965113a24f2477c30b14d523b61de8ae70ad51b7611e823b0db90c6629585290faa00fc2d4816c86230c4418c44579b1e115c6c848eb8446334c67348e9808206ca46bc8d713292016434880491cf12c43a448e58b5e23ca470c04f052a1eaa36ec6dd1451237e16483cd11bb04341af402f85a600bc16d4805897e201246cca29097e2362111c68f04450876347821c84731a3c11c45c78d1e171a0fec68f03f9091e347824684bb1a3c12e48d9945226c421d48d795ba267a46ac5930899234e157854c910f221c513442b88561522468c8af12c62502301c4fd071e0e22023c047008a05ca137ce25145a0944715826f0c06386c2da8e19085e38e2407ca23097e203a1f3c3e307ce06422b4c3e70ad1233e269888905c923364d887c913310be63e882f8919728043ed8994919313cc3838700915322a42a741a399ae136c27181a2917f26bc51143a3874622fc45e835e8db71b6c511465798ea195c63b48c79b1e1f0c6c8475b99aa327424f45478d161d6c2a343998732289a460ca2d0ada2bec2ba43719c6638d44868370915b26b42de41118222288a32ac6a50ca9147628e8a2891571aec2ca81de80a7014c2a8451d8a3a0b1a424ca29105a212244dc6150eea15ca44cc011001a0b2244bc66f0ce2053a37dc6650df5225643f8373127d224e3f28994911f0fc41f4899c910f0e8c1d38a2b1296287a41ec83d155e189a347ccf50b5233ca052c68f014a220c63540a5814a320a441cc7518ee318c5408c6086e338cc1b88e3490ff258c5164879944626bc28f48778e66219a43ac8a51455141e11882788a07140c283814e832306440c68a3690e72074577881e90d72224433c0bb143921964a08ad7126d218651383130476008a407ca2313621c4c337880e90bf313c24e8a1f18fe32040c98c61085121762a98859863a289a42bc255108521564eb852090a7274433289af0de90e361c683a88b0727f439484f30b0521462798700909b1f8417a484b945a16bc4b2856c8bc317840e148498ec2177a423c2c502c61dd441347ff81021ffa422c4450bad0c6618c8a3690870c4c18547658e561d9241ec4bb0aba14aa19dca1d11120cea41cc03d0e351ffe10a84328fef11ac29647499b2e139428245e1807e289a2e2ca6503d5170e2e285c31992332c6608cb5150e32ca273ca2b135e10e2254c4a909cd09ae13584e6849309ac2f0422384460922347c0a51909139e3a484e684a31d2470f424f849e1a3c1288d788f7f093c6ba47a5849e35ca133cde904cd1c6e05f87fe89ef02f427b8a1c8a1f02f42878a1c8b531c6c511450d817a143450e445588aa16a230bc76f0c2d1d9604287be8e7f020403c87a50f4d181e04388b9088a181c2bc470d8e1a28aa0a3c4f3028d1aa63548a2c8e4f02143fb4209841228b2004c96b00111b5e4e78a2c8c1b183450f466b811a1cfa316c8a10c5918c61c783a10746287c2f1849089db0e3c31844b78cd612dc27642bd857a28aa041c08701050db623f836c834f1f740d346b58f7a115c3e186b486e30dc43b243fd8e4e28820e7c1cf1449047e0848a29023e0ff436b41f3864207ca314c629144d086611e821880fb074403e449d83f612722c0c581144920ce3d287a3029d20964e7899e9037222450e80ba903302ec4448a1c902b19b44cb48138802053a408c4430aa9203e2c5851e8d7b1f244e786bc9017273c5164809944612fc255c7130955201e6f3826681cb28844b280e490070e942b445a9829e06e42d486610a9d20063e489b10dd7199437547ff8182053220bc47104f10cb6196841706151ff650f846b0e99153e2c6854e8ff728941058117037511b60a9846d04f1054e23f81528ff31afc0b147f78102) (ReplayFast.packedGroup 6 0x69435e8a2a835f153413e81af144d05e65168809144626fc25f870b03d62894108817913a216141e4817312120fac088844d119e11ec23084eb10f61a7a070c37306fe28b405783b300e628ac4528a23137e12fc33584f710fe03b41c6855d089a03844818773123e198a3a1c37306fe28b405783b300e628ac51189bf097e19ac27b887f0e0e03b41c6855d089a254407087730e86198a218c4cf0f9610c24adca2b113a26fc25f837306fe051c383891d071a240c2264959824614da43dc89110f60f0a4a8c0ed07660dcc1bf8a2d10fe1574226853b0a721dcc07087ac8d3f1a7c2b54935926617b42f4872b134122b63e488ac8a4322342904909811e024c1f548cf8d921b3a37cc08d01220faa335c4f700e628ac1b9837f07020df443f86f9015e02ec4678a21121224d451140e5944628842c985a501ca15fc10880f10cd607aa49ac665144a19c433784bf143a28b44d688a5033e273c315872700a2113417b838d0b5207aa17bc211143a053c17b847f0b391c36515808d0122164c38649098f3e1e6444b8a22920728ac3b081ca919f02ec50e8a2d00e6233c51548df8eba1de42bc48cf8766237c43f877d0e4e148c46748df8f3e1e64467c89714451476424851c88771d7421d46f98cda288a346c3130c6d041608286628cd716a422c438d871a289a31bca1d109218ac28e85d3889a19ac23c859d957e13aa2a2c8331102218a1f5ca2d0c2a15cc1f587730b4e058a26dccc919a5113e4ed8208816b029c05a859c888f05ec0b1438d872611c412ec4db0a5101ce3e48072820f1c643878a3880e728b451189b1020e01cc0cf89cf0d31038651380ed04ba0ac400c86b480e728b451189b101762874083887f00e60384086871b00020e34498826e871b041c51189b1115e273c4cf426f939e1df434c8523112d038603988af144626c405d8a1d020e0dec1b9838110fe113c4e7877d12621a642918447112d01ce0838a23136211b451280e1021a0df41c0826f04060dfc1bd8373044e28841d7838d1446041c039446d8cca274434c40e18176287438d800106fe0dec1b9837d044e288445784f7139e05c434c899f112e24c423682f101c101ce45784bf136202ec50e837b06e60dfc1c0887f089e273c4988699088e225c236815308ce289c192831306220b1c3158072888f00043bd86370e350b96000871a83e3174c1854107945a041c0d280bb0e7228720d7c03f088d041e51688af06f60dcc1c0887f035e28b44e783cd1132030438d88df021a041c1b48119154a15aa0d7c0bb143a28b439c826f144e06bc43f838106fe0dcc1bd8a2d115e273c51184bf13621f2405d8a1d09ee0df41f086f9144e28b44e787c90176287427b88af10fe240c0f8820910d61df434682e50d4a1eac2b9854501d21b3a37cc9a113f624c410186f9041221ac3be845f0d1a0b9435287ab0a8a1b3a39cc8cf14491be61c683af084107c605d8a1d02e228b44e784f7115e0dec1b9837f07020df443f8227071a0ebc51080e10e36043408381190ada1dec44b846d02a60c440f8873881c300042aa889703720a2407086f887c30fcc1f049038cde02ec50e81710889080e0f8820303d51ec6481890914711bf651686fd029d198e3d88ab30f6908160f8820503d5133633184cc8d1f242c0b146738f7a058a0d7c1f7035d0f963be888909a6276c43941af87ca06ba2d8c5b1078d108651382eb06221532175c06b062228dc034830a84df1f24511866d136227f41fd8421134109360de8a2c818f0bac13740bd818e02f412645b5818e02f433944c185d616d2174c2e90981076e06380bd0d1e076a2e7c2e90b9d0f4e17483d2870f02f40638386827f02f409f4427817a031c21340d9817a0362203c0c7080d170606385c08017031c0058c9919610d1e1758346878f0bac1e3490585d236a2479c0c7192d219e0638c94902b0ba46d547f588e218140b6444f915e273c4cf844f07e20d7a34eca270d3a153212ec54d064a289c12e895104f91d0e49a89310e0115de51387070a2215dc1c944038806146237ec40b0b5a15b2291c88909021eaa084c523058a058c084855a8da31df42b946cb94ce0c2a34ec32512a11a4e51685a501ea23b2315ca2d0b4a23ec47645f786221fd22dfc6cb0bed15de23884db864a09e223ec10d020d0c6e516831b08b203bc07188ec88b722242cd41138226041a219ca1d09e6222432386ce8637039c07a83bc80e70d7c039836284bb289c18d862a848f031c17480bd048e1304177825c87f722bc51643f9822215dc57e847c87df26bc40a42ef8f7235ea175ca2d1cfa277473f42e99b460ba46d187cd1b490ba651482bb1b49083e0638c970b7d06fe66184da837b27f4457899c836b03d434941358da2071c51241038bde04d451040e1813a025c51385e1074209f2064c10d0bcd031e645819f191901be5128cb519821d0a028c0511452040c48287c90bbd0146513820f08b628b408080c70126023c3ba876b0c2a242c06489650d7e0bbc070810311e6067c0028867145608ec1898119109628b44b28959133e095419687c90fc223bc0dc888b065224fc1848887011621842a6805107da0fbc2398203037a06ea028c2db005e0d740ac8051036a01bc1fc82e905d60fea0dec1bd037e0562177ca2d0192259435f80e10eea)) (q (ReplayFast.packedGroup 6 0x167430c89ed123627cc20a898f04aa13dc0348a270b521bfc18e82930a0501a64228a21145a186c43f8a21145a22bc31580bf09ee273c50f80bb143a246c0348001080204ec162874708f22062034c87f144228b4457862b018202fc27b89cf143e289c3dc80bb143a246c20a841d101210c4034825502e212fc4d8814f05ee11fc3a3843f026e04ec39282c9088223b42b9824307a211dc1cf888b101a217413b484594560e8414981ae9033084421f444191ea0f0c197886f0881186e2d582808c3321fc5108a2d139e22bc50e891b03721dec2b685a50c36186421f84f68b3b02ec51689cf115e288450e817113622684337833110fe288451689cf115e28740b8891b03721dec2b685a50c36186427b843f943a11342ce843e8f731ee405d4809936227ec4d086710cde02ec2a28a1c898338945168a2b1c2e10bc26048058e7614823fccc9d084d01a65138255056e0c4c42b80690a051ee650e8a21145a16045114743856e215a31bc9ed1352267a0edc8971199031e510862b1b6228742b28bd918c2147431b86490e6632d40ed82471b2e24146db8dcd098a376c6eb8807018d10565168561089a158c2d2841511d910c650e8a2d115e273c218877d090a222410487ad0b4a16ac080844d0e851e2622284308a8b21a427a85448ee71e6c2184769910e0e8444a889d14551d4651689db0ef622c442547438f32111423185e1899e0e7a218c77d08b509de25f843104ee021c3a14277913a06e42f082768e871d0c39345e18b56153a13bc1b910fe118c0a7847f0e8623c42f0888704ee1df4291474384c620cc4774581944a276c26987330b5e160239ccd99120911865108c630326091a22fc44d08c614aa203c407000a248c0ce40f580ea0baa064c12d019103be51189b108be15ac07780f508c104165168773020a15ca397c09b12791cae249871a8cb3196438d448b8b26039c22c41c59992122c66540999992332c0e280988e1f2f146278a1f143a2f642b280bc862328b447c87730ae50a261448502839304b40d441c1944e09540e081c9038e0c4237cc59308b9198665a8cd30eb61be43c241c79992332c0e381c504e109461288e2a89bb198426e435d86c62a8c1ae46fd8b32124a339cd8f1b22231c33946fb8ef21c7237cc649080d1af66b388e7144d1a9623d87528a0b240437140ad815a1492090c9050f721412082c12102091a7e0c181588d0733ac11c4025804a1e4a335cc7f10cd09de13b82788cab221c1d08875127d18d61538750850b365c4824277850a09da0ffc1ff0c2917de49e8ad9128117166ed87d7100e13022c2c40719510c461888502818f09ac0cb80c68b07101c24f457d84da13e41e344eb9b2e24146db41ed83da13aa2b8cce70445140e2818a268a5f289c12a85f68a270bcc13c45038a9a294413f44eb8d521fe2260c5fb0f061a0c26044dd8b5a153a25bc503029e12040e141a983520322202c9b10df50f3e4de89b914710ede0a78373899e12da035c8af13fa273c3b4406980ea01ac1468069076e0cdc19e83ba85d312d417443338ec2236a17cc9fb05f104d62228522816b332409a8cca80e713dc1e78a2300e6287c389837f06e621fc1998a2300e6287c38980b506fe0dcc19284170bb20fe451688af15721f244e7891b089a02bc1c6433394420ecc51688af0f920cca1e7ca1d01750cce51689cf06661df426e80e90ae50e0651689d10df90df6237837b8abe0e4a15fc6750b050af60b58448818b031413c40e18df20af205ac073143e02d43898a22816b02d40cf87c900e6287c1bd83731446202428989b106be0f3c34c89cf145902d63e48073143e0dcc1bf838106fa21fc0708a21057e288c25f89b1080a02d405784eb082e1492275c313144d0afe0398a1f01c228842ec87c907020df443f85a90e1207ac2e28211143a28b445789cf12360afc40c864687f7222432a40e18f9201cc50f837306fe0e041be887f07f60ecc0708a2d139e0ccc3be857301d2137450e80ba857f081c510816308f20afa26ec8890d4a1372070c5a90e1217140708a1c89bb1df4444884708de157c23d83930f5a1f0c243445380f22112227c77507fd02d650f85d90aa60b1c415882f08de0efc292852f128e25342b880b5147208443978788880b287c2ec8a230402163c48b869308b10fe650f86350b1e15ea1f5c9c914710f2651685a5121a23b21dfca1f0c7211bc2294319945626fc3b0895910090af648488ce815b02b42944179889e28b2078c2c509761102072c75d09b903863858a2d07ca2892039c0e100e628b2070c0bb1439026609a815880e703840398a2b144626fc335887f013203940d286bc813328844528a250132274443b85af098e24d40f6878681cb01cc33580e101ca13dc0578a211456229451189bf097e0dcc1c080f10b521c3c38c81790ec2240c15e88f907f2247c48e89450b1a289c3fa81530e56268420283bf10de0c620bcc07309ee19ac51180e1144202bc072895b07020df405d80f10b5207ac1088485111210fa078ca2b114a288c4df84bf09ee0dcc1bf838d089a240c48e88ac81cb28845158a23137e12fc1c0837d10fe1694386859301da2484230870701ca03c4558857c81c328b439c887f06fa0e041b98073145613dc33588a5145a02ec3a180e10b52288c387871902f2) (q (ReplayFast.packedGroup 6 0x67644484c91051066644085c4832b31d463b819d143e1404510819903291b4651383130ea91b2e4e788ca8d8f1df444487aa8d7b0adc44945d593a2131c363435f8e5a1752029c05306bd08b608c822c8c830844320461d822a1872357ca2b0ec21d9a2c8ca2b129622742c846a387a6174234ec9c90dc51646515859111f611722b3c8a10acd113e162844f02c51a563ae87a08d1b134c5124383945618542a58903070519fe239844b0a9919de2a3854a844b08fc5638224843f087c51b46618e12214232fc149083e0e220cac19502b110e64a588a508710ede15c83b68c83046431081ee8c7f1c0c335461d832a0ff230cc46b0725185e267881c83ff23d447b81fe8c0f1e442b84227872e089a2d0c2dd0ec5161e2d085868beb334c11c448f8d9a123a1dec57315a60ef22e9c6cb1439173e37185188b93366c229459d8b3a28722e3c76f09c6288a2e2c4d31045136614b84d884971994466422b849608aa26bc04f09ad167644484148b131df4444871c830302340c042679bae099a2b3c75d0ec514be2d786be84b328b44e786d08483090412c44db8b4a15d2203c40709b5144e31f86411471039645380e489f7036421444f99b3610c2261cdc30985137615b84d986261b2a160c2c10e350a3651382550e860c4c14644d1937e1472266c12f0e09130632f88c8894b287424287330675124e51689db0efa2302245cdcd1bb5101e65a8a250cc2101c3ad446d93a61bd2146c28d0a050afe38482be868f02040428616849f171c12741fd83fa093a125c347049509061a3824088a720542e74441902a36f2218c8151b75029605288f2847333b411c44279902219a1ebc957144d04260848a2887a3225c2c443c79142237a072c7c701c90ed603d8452874f0e9c3fa43ad80f21ffa1c6c0850c0d0dae0cf8744840b1c6410241c986a207221b0c8a309b90d7625984cc863b1cec33b431991da28b217bc887112908763fc821c85870d7451542b38f6238d213bca2509a61362137ca2d0b5a05e2136c0390565088e51688ed0ae6277423b420f884e0872102c8710fd1078e501879b126d070616182c90b32072201fc03f145a01ac51141b18d3a09f20d4cdc31b8d060650e808f0ba501a644588ee807f02bc516803f115e273c7358d67144e287c034812f19be38942708c4f03c60294479820f10fe39045e2823710be219c65685c303fa17240d48a23193a233440089b1097e067c3a286710cde32d40378953133e02ec10285a903ee33ac4fd8a1d0e1e13dc11c8911093e1e9467382231ade06046c488150b96173c13683a1038228b44e788af144626c44cf89f3097e18dc0d8838d04c60954393826e8383386417b8a270742378c6b383b5075a14bc0e08077094a0dac10e84b10e9224146de827685ef1df4444844506361eac23d86b084db06a4516803f115e273c51189b112a6233427b80bb143a267c4fd8801196a19bc3388c9d10fe28ac13680f50efa11143b281da84ef176c13b85c48363288c51689cf0aba157c1a087870ae61dd4245844c835300fc5128801144500fe0578a2d115e00fa09ac87d0cf503d63be813481370bf4289403f883a289c50f8069025e28b443f83d10416069405d8747040a287405f80c109ee288c2d481f7097e0c6401f83a10b3206a438d87170592124c1c683e10efe157c07a831d062626c418d82c6807f28b44e7887f143e01a409783d1041606943a385a9144628ac4df84bf145a02ec27b8a1d03621df418d8a2704120c442b9844d0a5214b418e803f05ee287c097809b01be18742fa83d70aad0bde17b898f06c221e4462893c81eb289c28180f511dd0d863cf8799144605c444b80d708890bde513887f126e1da4131827884db359c66f8c4f03c6029410788f3178a08dc42f8867195a170c0fe85c90e1e32a40df8ceb04721e944888ce7044635bc6c485cb030220542e7849f145a28ac2178e171bc628742b28bd9144e287c03481931c4a138443f8e41076a0eb412a81c1094a08742588749120a36f42ed82770fae376c2fd88070f0638ac4e78e39066a0d841a38695078e13e41368e371c52386c0cb8dd705ee091c104829318c6140c310831d0d1906c65118a2d13b613440d8879511da1afc2b685930b1a23143bd844d029e14b404e872e863312fc27b8a2710d20bf417986ff0c4e0c5c2af803f04f2221c1d083191456113430a86f8882b28742698a2d13b61b2428c86f10c2a23b42b985a70eea11321e8ca25017628b41f28a1c85ef36e46e18dc684ef370c6e541b18d5e1a8c0d841af89f613fc0a74069815e01a451140c78992159a034ccdf189e078c052820f11e62f1411b885f10ce32b42e181fd1ace17245138a2d139e22bc03486371cd6370c51084e110fe26c423688cd133e254c65a806f00a227ec4f980bb19d6378c50e870f086208e420a891109ca1e9467385cd044635bc0c088150b9e17446b38bc5046e217c433870f1222339c1118d6f144e21fc510843104aa139425f89b1145a22bc2708c4f143e390427b8c9d093e0a4c28181af063a0e8451584f7143a359c5138bc50dfe14ac33f803f1996129410e86bd120a36f46e580c71bb60c4c40385b704d61302034ca2d115e288403481a5144a16bc0bc4069944612fc50f8a2d139e22bc43f8a27017628740b88a210862) (ReplayFast.packedGroup 6 0x3aa02bc87704b9012602b80490ced042e36b824c818b289c19180c481d7289c13e8471090e149a002c9fd03ba07642af85610ac603ac1298a1f0bc60afc3848947129a2894145866106be1cc429a853b144228e4511842d054e03ac1298a1f128e15842b185e313fa07643948a29110e0a2c3308731144610b44a68a3906be288429d8535144e08ec15f8a250e12157c0ee81110a3e123409386e10db204ac226831304862184002810b0ff6056401588230fca1ba2153c5e7144e27f439482a70b1e090a153c9fd0e52123436c8242851719b4511425394461da4510880b13fa1ca45148a2d115e19b444780eb110e07740ea8a27047613fc189854d054e1844307802f04a60a2c32244ff8a1a07640ee855f0aba03ac405870713fa1ca45148a2d115e19b444787691442289c11d871b110e27f423e80c90e4e04645128787121e13fa322c5bb05bd184644c8892845b032430840eb845a03ac4fe81e1145a22bc322876914451916510864510fe24fa13bc119144a19d413b422d81d607740ec85eb0dde17cc37b85f11442288c0b8814f00021c6c064822d08f903ae075866d144503ae3948a29144e08ec50f87090bc627f40f081dd03aa143439a80eb08e20c4c36884170f4609fa075c9fd143e1c2428685e30e020afc29d85350e6a28845138a250abe1ca40ee81d901d6150408885e704851e8e516817d855a0a9c5148313047622bc16b82f70f36273c44786bd005e215c0ac828f02f9090e514823b01820c4c38d82970486202c5168309115e103444782da85bb0b7426141a78966069a3cec38f00e60e22063c55d1062031a394ca2d00d6288a089c8af1049042e085811286d30fa4187823b11fa0da2073c77d13aa25bc2b940e381c6039c246452f8a5e28b2001c0b509c61e145128003124e0562346ca2b113a1e8226dc90d09b519de510818514ae061a21ec4d313b610f2312c8b10f462502285ca1d09a62204394850b0a3106563278447032913fe33a87d2877b0ef451644d592c6111449e43d58742221c1ea8a1e87b722941ed44ad945a258c18841e98a2a000c0f44437943e28ac2ca894b054a085433b41ad835a11f21edc9af10cd0cee0a684fd08f90a9651585951296189213dca2d12c6096204fc7db10fa1e7427f809f13f6218a04fc9fb013d073600c872082ab2874108820b0d1a10da04fc8af09fe289c3ce809f0206097c26a877d10fa258c4a183990386120450e80ba820722bc4b18936813f01e426a8a270f3a1df443e87db0102027c32988af095a28ac081887d0efa17cc513809f0ca61354457879d139e1f6c20f815512c617942f687ab0f6e287c51082af044e0e5c13d854d07b6017405d833b02ba073438d80410549040e3b288d10f4e258c50f888714421eac3db8103055e09ec2a68869145208bc511871b10a61c14512836b0416045c0ae82a4895b027c26a8a270f3a12b449487ab0f6e0abc3b38869145112b626a8a2711a2258c44387ab0f6e0abc2a6823b0959194e12a86528387289c3d587b703860abc3fc4667810201e445789630ccd0a960c282a5030d0f6e0cf83da86771d1c385821106762892232c4651455130e4e7882515ba26520cbc197098637621edc3db132903963cc80e4873725bc448839a90ef14b42dac471144d09965138265006502f62da80bd143d21d64ee8a2c90bb217411e8278905328a40448091058a1f242ac478f943a13d4440839e81ab035430a467f944e095c3c745a18e0e288a144c2570cfd094e12982888a8b1f142a244b783ae12da042c0850b4111b63ed846c8ed319b441440f580f203d23adc769145518763ad8a1e89e71874510435f89e60d7a113c257044d130639484c08cab0e5c32a406b8f9201aa1dcc87f0771219e4ce8af7132d08961128a1c86e71f2c1b941e983d2374a42fca27062600ca428c1a50405005e20c825f09b9004e00b80130329006600e80190329212e2ec8488851308bc144860e908b0d940cd47f58fea28a2021c04311d120fe5118595112e1c4c43c46b793b61ada1c1c94b0705209e4e78826905327f40a34819915e28b240ac44d0ec107a66ea82e703d120463b887ad0f7a1532406c093011e28b44b2889a901328742268163099208fa1eec3dd14591ffe50f8709082e15023fcc47104f51fd611782d28e9b287c389874c81eb258c07a4597872e165a3f4c963113a21923b2c8af0ec90b5e16b893a82ff29dc0bf47b9823207ba012c02f004a0b6a255ca2b0b2a26bc31242d985b207442558a228f6326bc4cc4795902205323c8c87d139e1df43ed869a8ed316544d7854a8ecf289c1c7894e8ecb27ec4b1879b10c91b0e4aa86c28ec30e4c296852703a20c9416943dd916625941ee475f906e20fc51c475b8e260fe23aac97111fd1d262708db28e8b28b44b888c089cf19b43af443d91020bd20d8c4870361005651383970026005421e41cf8232073a232c59509cd0c0e16e814f06061192378c159005b00b4378472f806a0562396ca2b07221c9e46e8a2a8e1f00bc0314705935e1f6c2de46ff81a206d40b142d795fe24e20fac5a903ea149216aca2905ae0b52378ca29006a0b5c37841a3994e01bc66181a28df312fc43485288deb21f43cd877d0f551bc601a802d05a912de22284b68b8b0954513420f996a083a159c2b31c65))))) (q (q (q (ReplayFast.packedGroup 6 0x12c02088871296008c2598021005a0b940eb402183c2001451589fd07b6074c0ea81dd005202ec50e8147018a012c51482b70082289c189830b110e252c26080211116022c112804f0ad2287c51088bd0062258c5164031926e028402a806d0176078415b8a2706260c2c4458225009e28b445e8005145607740ea807702ee00c438d805d051901de51680bb044a02840a7877b01fa273c40e406d83de061c03a806d031a11141dc817707761c6c19e805d066e01dc21040478c9a2872011c0af03ba14340e9887700ae05b402e8838804328a45138313056e02bc38381dd03b2075428681d30042153401180468083001451589fd07b6074c28681dd03c200a405d8a1d028e03140258a29056e289c189830b1116010407386ef013a075a073c9fd117a124204ec4cf0a3101c623887608083078405d88bd03ba07640ea850d03a6000438d8491005b010401e8a29056e289c189830b1116288450e86ef0bc614640f28a1f02ea022c269804f031a1fec0218a2503de01c41e283f5100600b417585bb00c308d4281404b817628740028a2b145a03ac05780290e0e22f428683730a220e4c438886f009602741e1871f119201843ae81d6813b28ac4df837308ba14dc2c6875d076e075c04e89388097001451588871296012c50f40c5945a03ac45e8a2b0aba157c2b0856301ce18544df80c5129225143a0832f139206ac36c84ad0899039e2b185610e0e22f45158a2d01d6039c3a089c9020612b422640e78abe15745158a2d028e2884085855f0aba28ac4d780e6821711342c9878a820728ac4db85930db21232075c9d50e62258429040e7945628b430a8a29117a219c0e5854b054a0adc513823d0222287c18981750a06062c1e58024818b28ac4df890311aa1172030ca2b137e240c25f8a1d0a6e19441e1843f0146185436a80c680ab046402088a90cb1011e02b86e900c2074416983c5036606dc023872e804328a415b81dd03b207540e9822f046a1c6c01e8041008600840b981bb078a0154378404b944e02bc0ee850d03a615dc1c9805d10720e9a018c54f06ee1ee2014c00503b2075428680bb13fa0e1445e8a2b04c628745168a271112258c317877d0ca624dc2fb847b0dde25242ce8647144a18540738573044627242e740279452289c11d8aa307ae00a401382d2800b02fc00288bd0a1a030405780bb09fa166450e8a2d13fa03143f287e30fc21f240eb8a2904f612441cd81030f3e012c092888704c60d140188177144e219c38d8313047604a409887f50dc607442d08056818b28b44fe8599117a130c511405f92ca18aa025c445020501164b181e280771e6c0814037924e137c3c24005800a02ec50e4005944e001413181dd03b202fc12f8717145a27f40bb8667020622bc4b185eb0bc6288450f822d08fa00ec08c831e8057098c0eb837f0205001600280bb1439001601587990f3e00140bb814f02e2288a002c729145227f4057800500561e7c3cc8345006222240e9850d03ba289c0228a2100960c4c0608aeb04760a5c38d860b0efe1fd401781d1006e18c42a6805700be157430686b50bc61eb429c8700806f22ec0f383270c8500c60248a2302e2079a015c02b0cda288a015c50d0e5202bc0028045144200dc01589fd006228a44fe8049144e08ec189863104f211c42a688610dce031436b86bc818b2224514831305b61d8401780610abe157429c869f0d6a196c3d9403180622324511404b8e0e288a018c1dd03b2178c0eb8a1f000200c438d404987e20fa443340458ed2288a01dc47d019208b40e7402b8e5228a40608a27062622ec45c802b02e2288a01bc171144500ae51384b70892287c23885b6803f289c191803b0b6d0016511800513fa1ca451481e103ba0754286866d0ed21c1c510801f144e08ec01a80af062600dc2f182bf144a01143948a29144e0c4c0ee81e1144200d411d87070cda27f40ec81d503a200ac06485e7022215043ff84710c5205f4516404590ee015c3d18628806f1ca45148a27062602bc11d876914421c1c336800513fa07740ec850d143e0e8402b81d1006200aa01ac38f07660e22018c47d045a032413b402b818228a414b880b0e3620644478498803f221c3b487070cda00143948a2903ba07542868a270476031402b81d101d6012402282710062007c1f883e90215007e3948a29144e08ec18988870ed228840ec827905a2007c0ad80350056287c15f87fb025500c6024850d000a1c1c44387291452289c11d80eb018a015c0e8876913fa07740ea81d30cee00dc018835b129622940b7801f04e60b4c3f2827507dd00c602481dd0ed2075433b80370a1a001438388870e5228a4513823b01d60114062805703a2074c0f0866d03b2090c1388a2903e608ec443866d13fa0afc51688af00960d6401882e306260b42018ca2504e20aa41558a29139e049c15b802d05aa0f7c01883f5043d090e0b7801f04e604ac1f883e9021504ae514829705a5049e514889306260b4a025c3670aa2219a022c04b008a19da024c7291452289c11d88870ed228840ee81d503a6049c306804912960d8a093ca27110e0d0c28680050e0e1ca4514823b01d619b44fe81dd03a6049c514823b110e0fa418783a3129605b40b98273004a1f943ab89a0824f289c44383430cda042a075c54d064a) (ReplayFast.packedGroup 6 0x7f643e87910ef21e5c45a89630096185412c40818102021c1908a2103f90c861938779116a1e642bc41fd8ef222d44b880fb01f2273c0fe85a5019e21aa18fc7c9078d0c3e4fb896110a90bee1cb81a685f3115c513416d845605b462742ef80be160a13bc4f904ee0bbc6c142f7829a13f439642eb88de0c5a134c2690766197a172c41b06920e22171c19f034a0be451141418222165451583e902810b562228864841f28b42ba820f0d1d0b4645e826e845708ac33584271106040a0b9c17314410afe64e8a2311d6090c2718cb50b05035643a82bf01aa207a066c0cd057d0b3e43e80ce857f21d42b942bd87e60fd423942ab82c6185419942a78fca2092146ca1d17b20a3214cc32710490a362b2813e85170c9c26142138b061c0c05e404d9442084c026406f846e01ba144c88910e501962a8805300c909f66b38a2709f209dc3908d830032249c6b785850c0d036606c866b084e220c27d415b8b82056a0f1c00b046e170c03781e280ab015451642779b3a10c213acd9d088109ce6ce8452824f1efc093425d8f7e3622129c7a5024d09363d28d888473335411c424399aa15c2052c0a5195508de0528cac8017029400540bd817a127a116c0bd195108ae11b849c83f708dc0fd40d981b212720f6c1ed145908961448a2683cf02440f3417d82fa289a01ac2570069075645b81d483a722c40e941ab8fa206aa10fc635144d06b61a881ac841f136c51641fd8eb228b20aac21302a907e61c783d483e7100c50e408581020212094c3210251010e440804281eb01ec07a41ef8f8e159a0bfc08d02fd079e35d858f0c25079663580130cd5056e2e1815a83c71a0c0fe415b82b607f201bc79f006d078606c81fa806f12041d64013816a004c32b803683bb1b3401441d98efa209a0ebc8af0e7d04b60968117030d072e1c381ca83ab16ac3ac41d38f321d8a067c04b019d073e5158a27145208ec15b870e8397171c107413982720cea0deca2b0a9e1634471854a819b033430a40078e22001a042c087064e0212025c04b0f550486090828482f3046408b8179144906ee142873905de12d20dbc191014608fa03ec02f00fa0b4a0d9c89d091106ae4fd8404834f097c20c8388830b28840c384d70309067612b8149006906562f08a1c83231b94295418d8482108c115417f812a1b6a026ca21009a1e020beca2b074228a411d87270626217c14b870e82eb287c4a581de82e705fc0f7416f9172079c45d82bc82db2884630850101cd056e0d18682808328840978040828f03cc074857e808b0114516413190620672095c77d0ed904a60fb840f074a15a2093c5cb0b9a0bbc6c341258e9e2872085c77d0ea9040e11b842881fb101c2b840eb8f8a1ea2073cc6b0cd5031e0b187c30ecd03160d284cc8157273c3e489a0813b28b42b78aff0ae9025e31c84a28117330466b40778e4a1cec51c406d943a1ccc0fc405f8cae065202ec96511c9015636480458c2a0ef2020c115031619da015c4b3086d0086237842a800b288c38389fd0082008405780bb143a01740028a2b145a22740ee81d50a1a273c273876902e21f840eb802b145628b444e84ac8057058c22684b90a5a222410488090232013c04b81ef064e00ac17b817700da015a010c0210cda288a010c9fd000a28ac02289fd145a0014515805513060084511805d144e0c4c3f187e103ae27f405d8a1d0abe022405780bf000a28ac516889d0a1a1c1c21b852708ce11c419381770e361c5c360827912c6195202ac8bf0b7901161ed8a22804327f40028a2b145a017405d8089143a2274192805f0fc61f844c18a230e0e10dc03b808900aa28b40028a2b113a01740f08021008a289405d89fd00be260c3f187e114461c1c21b8a1d0ed21f6c19289cf0d7a03040ee81d50b8a0c04196808b07ce19dc08b803d0e35022e3ed800514561f8c3f085c5065a01740f083010112260c516889d0e0e10dc05d8a1d0ed2030402a8045144a00840ee81d903aa074c1ef83f3144e200c0c88677022e00f438d407791121df44b1847b059e1b1c3d684450f8605dc281806d8d821c6a02fc9cf000a28ac2738a2280bb02ec5148041000a28ac516805d145228ac4d68a2914561f24424405d88661bb437988ac80ab288405d8a1d0ed2288a025c0ab0f6901160028a2b145a227c4e989fd008a17c42f9832709ce288a022c0bb143a27f42608a2280871f7430b4041800a28ac51688fb113a258c12c403d944e09541898297045e183c42b82870a0500c602f8a2c805b013c08c86230f0100860108a22805312ec06340218cda0082011c5950c25008601080290e0e22f40ee81d50a1a074c05780bb05e60bec50e8881034e28b40118a2d117a008436580bf0182110c016804480471b2c28586f9144a280c0a380310dde17c42f985e30f5e075c0f285190f1a287c0008763009e022c513871b047a1424021803d0a060f140114031817e030422188bd008900b601088bd0d96280c05d8a1d034e220417d82f300521c1c0028a2b03ba14340e985f10be6178c3d781d70a8a1e3450f8863068e00043b18a290a36113438d823d144e060c2c9803d0a060a64011c02502e900860028a2b018202fc0108443145a26bc4e781bc804302ec50e80290e0e001451581e103ba07640ea850d03a627f40a383db018a)) (q (ReplayFast.packedGroup 6 0xe261f18a228117022c51242a7856e0a9a130c261144d0026446800882b71a0c0ad83888853287c41e8713086d109e43689490a61108e51489bf087503c60788a2885f704f417d4281943e28a44a589bf084507366bd81cc84b703940ed424792da121444487711022098c2cd40b59af6087405a824681c7096c38d40cd94460cc43378087090a25b42ec8a2706260f143898171111216544d7894b00460a0407187710b361eb413187bd0a060332198c171088a0cc20e6c1cd048d008e3898022884728a425f8201077e0b1a030c25500c1086e50f871304361f3c3138436880719943d842218e661f9419388ef08fe0882066ca27143e252c3898595078a085406685408663116c3bb813e82df17640b8816f06610db642e855884c3098442f41c7943e1c4c201413f82e20db204cc94b027d01860e380610131103e20b874c812f11e404b440784160954189812f018216dc0d081670e8d1016235863c804718e42378022880717943fe43fd8b4e276c1fac8fb12c6227436243e389721cf20e5ca1f1442064c6318a1d0aca2f646278cdf178a32740e54283898e0f8a107c77f041d02f65e28a1d17b2159405e421398c6288450e85650425025e2af84cb012d03f665a8bc504562f64122822d01f907b61168cbc82ff28b44b289cf0b4a05fc2b6411b945a25944e8811b0b5e1a5c14181ec87e717a430d40d781ae053a1eac3d514390fbe3a58749032d0a0e332828287c712e42ae8668870728a41978382879f16941e786a882ff05c43bd83d0823705fc51640ff823603fc1ff43cf9562051c2b5436d86da053a1caca2d115e03a21c8c13d072201cc1724383879e154a141c5af0e660a0a07eccbd01f90c5620c8a37072a0c540fb856886a30f8c1a84197898a065a0d4c1a907050fae4ea8a3887af113448383d684272f145ec828d04250f9e043827e87bf08c41a5879c84df03a4137844502090f5e282844c8093085402443d58abe1a920feca2d115e07f413783a487a7106c1a4819c855b1f244124039855a00e2191c4c9073d0bd62a182f508c500e601c8322851b2f1414640f181e2058a046c08d1b6d040650e8a2d115e06b44e780e9020213bc3c443cb883a137205bc0b70a590cae4b688a50f3627ec4a5832a848f359c1234101943a121451688af12da06b44e7877d11121e243d68195020211320b6c1fb02d90f1e51587a10eba10da09fc215092100264e680088007000c09f43c5847a08ec5158595135e10e21ddc7db13f622bc26140499452124402483ac82df05c40b7430f8e6e221418740e781ce08aa19ace410669079671c849a811732d403781e501150ee63ec843c876f1c8c39b8a38843728ac453821a82ab12040aa43ab8756197a05cc0b301710eb64a586c30e1d0e9e24081c281cf1c0c07343a591121ab41bc43a3864a09021cdce250c010e1670d83848713359c12943878f0617f21c2c7831c590e0e6e68ddc86ef372c2ee43739b963772005c00b0b850d9e73585f8867739ac2d943259cd616c20f3c09503cd04b60968a2085ab0c9451442398cca0cea119c2d51445075615a8238835b07545164137826e06b2116c22b045900be514802f017e08ca082c04b020a058a1adc3d30bb50c8e1d08322839b193c0e640b981721522030ca270626018217ccc6308c208746648ccb003a0ba436f867285df1a2c3c542838b7e175209fc2ef0edd03660fd8c6b06b604fc06c828284db07143b7417f92ca14ba090c26d144d02366b88d8302410076665817f1991006e00e801b05f10226044808d0ce50d8e04980950ce50d7e6b3827c868719b41a1435b8c7e08aa1acc40d05b50d461f983de868f273c4664345837636da1a1c9fd07b50c1602781190c460ff20f0c11902e5035665a80d481d328b43be89630ae603a410440d9845a1c0c2c2407197b2036450e8565048a078403780710326287c626822d06850b76515889d0705038e07180d102c5001e32585610da6001a0c3c187145101c62c28070828b05141f54283997a0afa029ca2b14520fa41d0823b06260b6c192825500a609c403280390505037e51682dd060a037c193433d850a09d211cc25b0c1d061e513831304760c9416d88610f26140a0abc16102ae061a038ccb5197a0cf411c401f856e289c189823b07d2007c03885b6867726bc236432584760fa401742f7944e09540be42bf91d6004c15f42d5996a0bdc512427d9ade0d1213bccb5144a359c241827d04ee193c15f8d6e84ff258c16a40d58b0a0c92066c5b504fd02a606680d4814f029c19d40a38152028c2a4434584ba09da17bcc9d0cba0bda1a1ccb5197a28942fa823900260cf664e858285ef0afc00988ea84cb28ac513823b04ca0bda19dc0a30a590b6e514823b07d20b6a169ca2904760fa416943338b2e289a0e6c0bd0ede359c51382e9039a091a05ac2e9124e02d417c4325997a0afa191c23b05050c7e4b186f4849b35bc1264035869200d207dc8890d71020620c8779010203ec5158349144e097c1c781cf0f920e340a4879c839f289c5158a2907d20c4c0e741fd8ef21f8444486b681f70c8c0fe875d01f60c7c4e78a2704be106451482b706260c2c44588b50ef21a6c30a887f04b10c8e3cc8084864335c4258431f92c61e640fe87790832012c4458a2704be0c7c51482b71085) (ReplayFast.packedGroup 6 0x12fc18b88d90aa611ac0a780f9092a1044417882b065e01dc00340fd945a0f0409f87630fda1002078ca290f92002400e84f70e2628a44d88a2d115e0df44e782c508661004226861903b502c634a8a2a803b28a40048801001228b41dd8a29001226c451688af003a1094156401d9bc6337c5e28c4f045607ec037868303c6287c5168009115e15946d88a29144e02c400e85a51b8613840b889cf068e19bc05d878901fa03c46b384e5024e0974190834504fa08b46e3848b0e96099c135804707ea3862078ccb5189e337c21d40b189ee28a43e48a25143e28a400489b1145a22bc0b88825139e0d1c4f68433033e19bc05d80b110de03aa023c38507360d9c1208047064903ae51689650efa121444483fb088a0ffc21f87b7105e1f0403b409d93da25241024095870e0e14048c36708620e8a031c8af13e6272c4cf4009801216045164047866a38943504009883a13dc00480f1145200242ec8a2d12ca289c05d804700c621a43e2809501e603fa031ca271452002405d804707420df42ec81a5145a2594031809d0122169407984cd039210f407181650e360bc4118834f0aaa273c10782c2813b002451480bb06fa28b407587cb0f8e273c04e877507ba0ed40a740eb801228a405d837d145a03ac04e40f1817628a438985d9145a03c41fc846b02121f2c4e7840b01d104265148a2d0e261764100810910de044445780e882131c4c2ec8201128e25345148a2d12ca12fc3ea85630ac20e0c4ea8805122603a2078ca2906fa1c4c51680f110de21c408489cf021a1dd41ee83b505710426514837d145a03ac0844111928e253451689d5139201dc0038686821b11340b18393099211ac1cf82b9102e0f72084ca2906fa0b1438985d9145a259425f844d02c60e4c2648029097a11ac1cf86d5111a1a1c1b281df0d12162c34085df0c86102c0a780f9127903de51489bf109203da078ca2906fa12fc51687d5107a04244e780f0821311342b0856314520b143898a2d12ca12fc22782c70212156c4ea89c9137a04743718687108903fe21e82f281e710d4558820681e31f2c5168965097e1f54202844d0572102c2d586be81d7024c4e7844e813b11340b184c911120e7a04aca2906fa0b1438984bf145a18f43ea883d058e156c2ff86050ac615842268109089e26f44dc811d03360faa031ca2906fa1c4c5168965097e289c44e89bf1096252c2ca803104c60aac16284c90aba10241cf887711160db43e688ee808f0df45168a2b0b2222744df894b0b2a0a9416e845d089a132441e8029097a23d41cf886f10e21b5421b400989ee28a44d88a290012220450f806301d628b40d280bb008e273c18e8a29097e21a43e28553105e20ac51685a5012a144c07883d70efa0272078ca2d116222044b286f9032a16a420581b9099a11fc2bf40eb93de03ac48a8204808f28a43e2886901e6023c0234063945a28a43e281a5017621a444080f11456259407f83c90b4a26c403140ff945221a43e280f3011e011a079ca290f8a220443480bb034a11340ca89b1016103c65148a2d113a26fc018884901e202c422684cf036d011e51484bf145a0b14163855b008e273c07f4063944e0e845168965042e0b0c08682c1139e15b43bf800d0e35011e25f844d02c614a43428028801328a450f8a2d12ca22bc00487c9139e246c088886f10e2011c0bf85a50bda11fc18c8907120203cc51c87250c65011e50f8a2719be36c40d28a2909c2313c05d8de31b8628b445789cf0f92246c088886f10e2359c0a383a110b2040412a89b100c628b445789cf0f92246c226800902e225941f981370302011c162847f1025018e70c8063178a07ec11582370aca2f640df800b0d06093c12986a30fae289c08084e500123894516864903021ccc3928cb501fa0acc13e85fb0d22201c495843102da38dc350874b1b8e13ac190821d084e18846304063858a058c35885df02f6222c11e88ef07b20f340314147945a22bc4b28a2b0c5611340924137945a289c39283c3017e030418c876b0b3204643bf813705921caa088ca2913621f2451688af02e202ec0d28965097e289c33c822314560e8405883c902fe169434982c30bda11fc18c8111028e10e422c40b1945228b44b284bf089a0b1c294819108f206042d484670162084426681eb017e17bc09d857f0002104a111ca29136228b4457817112ca12fc31583f3084614740a7846708bd04963be84851112049411f82110e761c941e18222887b0e840d284cd0392059c38d80e30a0d0a064d88a2d115e05c44fd80ab0cde15120bac14f088a1bea07bca1f0bb228a450e87130b2a10b43a6828102ea13242ae802910e221bc28b80f70c7612f421b839e88771dbc64e80bc887316a42664437911a28e2216ca1f12961764455437d8e260df219ec33d050a0dde0d48807125610c41398dc70fae17ec1bb8241085a38dc1f786a087c726ec1f14433945220b407f85de82db0ddc2168240812f370c139400f88de025a006c00d001e1bf2073c1fb01ce05b219ace3b06690cee71c833a886338e419a425d9ae20972216ce410af90d9e720836686ef39042d1427384e60dda116c5c90ba106fe11681be84eb16140df41bb837609d2215c1bb1b710a161428db8884f1fc451642f58a7a0bd201ec00d002200f21f1c9ef084d))) (q (q (ReplayFast.packedGroup 6 0x3894350413f944e09541898049145500fe5138007056e0c4c20e80c1144a034c01f885704aa02ec05f8a1d027e059411d83e9087a16640b88a2d115e1c4c14880f1084e09fc31483ad0b6a036a0b2c0bb143a04fc5168a2b02e2026644e83e70131051e062816702d209e209fc41d144e001c01f80bf056e030451281a5143e04a40888a2b144e001c51280d304160adc189841d007e095450f80bb143a13dc0248856822308ec22885990221012644582a3054203b43f98172807f289c00382b7062603045168963027e051c11d88af10ca098c3cc879f079602fc50e803f02e2225c2cc8048828f001c5138a2d145622743f482630f320f2c04c8171143904fe5138007056e03045128d6701a628b450f80bf027e07241d08599021d04fe5168a2b085e385c6e18d7b19be2f14627822b196a034c50f8c9d0cba107405d80bd04861acc0388483143a03d42b281fb046e01bc0ad8bd90326206c6f1805702e236cc09b835f016a0be47128376821f22bc02b80e304f6061c0878368826f0fcc0ba40b59af62f1463180e719be313c08180d50d6632d45128a1d17b2072c2b280b50855017e65a8a2d144e2f14023892b0e9618046e3836704820c942188e331c6a0dbc485890d00be1c8410e8136802702d400981cc827713ac0048d9106c609b209bc2e90509042e12a841681f303a406740d3945a034c3b280f9143a02ea07cc10b145a034c51083c1115e001c51380f904760c4c0b8833104aa049e5168965144e1df422288ff03f2234a07cca21145a2594515889d109628ac4a585d900461654516889d078227cc4f684650eb61e2c07c83410972049450e80ba824b1c4c0b884630fee053a085ca2d115e28b451080d3000e289c2ec8965126e13a41e0810b145a288406983c102dd042e50e83cb0f3e0a2a069c0d301762872018ca2d113a00c40858497145a2594092844d095a1eec34e40d381a6288450f8053944e001c1898a2d05021dcc1dd82b704aa014c51689fb03ae05c44e788af12ca1c141f9889710661dec042862511861daa029ca2b00a60e8401340d381a613da08fca2d09de28840d6878881a728b451080d3083a109445784c30fc21f8c3d381ad0889034e5108007144e0c4c50f80d3021a02ec50e8171145a095411d8503055e04760d684450215044612a80bf0626140c01e82bd02762142086ca210212287405d4109945a1df451383a104760c4c4b2858901ea091c242888902e202b4131879904c21eb40bb850307a2136407fc7c31011034e05d8a1d1112288450f8007144e0c4c06980bb143a28ac12a80ec81f728742ae832281db05c451683f3113a2594513877d090a111447f82af0a0608f4042800b0372135444381c281a728b43be8a2b144202ec40d8a1d0e3a03d43cc800a815b28b40b8878880170fcc1d24007801628b43b28006813728a45168a2b0b221342003c0071442287c514800b10d212fc4d887d10cf2154c14d809b145a10741dd409b945a06ac51288af05c626c443484bf144e143c26681f50b5216d437c80ad01a6058c076809a81e328b44e787c90efa04c41ca844f06fa13da06eca2b137e28b444e8713078e0b74277837c81af0874004400b801628a403140cb945a22bc1a3866f0ce211143e489cf0efa258c25f80f50d8e076c042828907fe0bd429987ed0fa9018e01f8a1d017500fe3e48a2d0efa273c0988395089e0df427b400b944e001c5108a1f01ae13946318bc5189e040c07381fb046e064c13a800b19be1a0c127812f145213846f18db1145a22bc4d887c9139e254c01f8801068e02ec06a836b143a2f640e581270b52097427c835b1ace0c84275848b100e09ac6e18dc70e96011c70c8e25145213846d88c63178a040c07381fb046e28840c9827500161a0c127880101aa049c12e84f906b632742b28a2d115e0d1c338866f196a1f244e786371362018c25f842f1092359c19084eb0916201c13585fb06ce0904192843104a21d2c262846112c61df444480cb088a071424087b6807f02ec50e8a29145a0f9451487c9136228b445789cf12a6289c0038a21143e035c060825509ca318c5e28c4f0206039c0fd8237032609d40058cdf0d06093c09784e11bc612fc6d88a2501aa082c05d81a5018a214409381cb09ee02fc2d481f704ba13e41ad8dc30d22201c13580f1074207042cc81c90c120f8438d803f0aaa06c415e8473050e0372078cdc309c228b45158e17085e0e1c6b3832109d6371c3a58385086205b471b8e250d4103b644383a10e19035e06b8a2901da28b43e4877d01f503b650e80ba81af001c5108a1f00ef28b43be8963145222bc4d887c9139e015c1a3866f0ce202ec2228a1d0d8e198c098847b023e0e540b140578f9226c451688af139e254c512812f097e289c05d80c5143a13dc05f80c10b5205c407a8889019628ac1d0860903921c6c07180570abe000403b889701d9032e072889701ad02565158e17085e0252048c04704a23864300842f012102364d88713145a28ac2c882a50162113404684f10c31023625f883e80ef032c423401d945a020c43481af080a1f9a004cd7b0119001e0038a1d0175001e51487c9145a00742ec80f1001228a438989b1115e001c15680fd1232079c235817e800f28a4004801d0e2603c451685d902e226c403183c1115e) (ReplayFast.packedGroup 6 0x28b400683bb000e0fa40698057001e0c4c17e802702f9006650f800f145500461898a26801f28b400683bb144a034c062831f009e1e6c1058007144e27ec3ed803b0e0a027c468831305fa187c44b8887000218b413c871b02ba04b2006ca6b000e003415a871b02ee030427b80d3144e00fc11d8019008e02ec15d8a25080e003c50e8171145a273c457842701d209ec44481d90892155c091804903a616e4030833f0431003e50e8713144e095451689cf115e0c4c4b283c1005e246c226800f02c612e4092877b0ada188c31084f7087d003e2ec800e801b00340038a270626006405d8a1d02e2011c3898255007e08ec51688af144a034c10588570022017c148842700c618a42a6814b0b6a221c06d84d480c7109c15182a10f71017e0038a270626006405d8a1d007e011c0b88255047628b445783c1024d003e00783bf110e1532024ca2d139e1f241be86b0805f17640bf846b0c390046513885711160c4c27b80c1017628743898255047628b44e788af041604bc1d084070a0616dc0b3816103e20044147836b05be06241a3896501f6003c08c81150d7e15ac1388163005e0fc40da4047944e006401f8255000e0c4c5128a1f01a608ec28182af025e082c51680bb143a05c41498295084e04743dc401994d6006450e80ba803302ec00680d300c600fc0658db3000e337c5e281fb144a0124626822b1ace01bc3418d7b0aca32d45ec81ed048a09dc15f8de300e238640458c631b862f140fd822b03c601bc34182531af6120c35980970fae28b44e788af196a389407480471ba6375417381e90a2a210400c808906e2087404c40479af61acc65a8bc50d22201c023805f0e96006404a409985d20cf204ac0d71b8d0246193844501f1022e51683c1015901c60658a2d139e22bc074827b095a0182024c0bb143a01c44448a2d04c616240244071944e098405d8a1d111205c451680f5074204bc3be8963047622bc189820b0a0616dc0b384f703d60dac08481a1000208540a782ff0b0e04640ab804f0f5a204407f4063801a378c6b380bb00c6359c6bd8cdf178a313c1158cb501a6287c64e865d017602f412186b300e2120c50e8889001a05c451680f50aca2f640fd823700de056c0c989cf115e378c12d81371b6602d417c827d012e06a40cb88070952389404840639c32370c0808d7b19be2f14627822b196a034c50f8c9d0cba02f412186b300e2120c50e856517b207ec11b806f02b6064c05a81cb05f2371c0dd837307de09cc4038249008d00fe51689cf115e28ac4d7803f00c610944a987e30131018e01f8a2d145626bc4a5870d115e0a943ad80bb143a02340308007145600fc513831300c602ec51280d30416287412a83c50182140c5138255062622241488293052a0c2c14b84f7022e03b40b9406380c62894069803f1456001c00680cd1af6359c66f8bc503f632740528c6301161a0c24180e702b632d432e8a2d115e02544d880b10f92252c5168171006e08540a78897037a1a6204acdb3004227b44f989af12961c3415284a7085e385c6f180bb17b2084c14680d904ee1acc04b813b0fae06a4403838706ce090419284311c4a24aa031ca1d01750186516877d12c616544a58007144e0f1438989cf062605c44448099019e058c26482cd060e0c244c5884105b10126097820b145a289c1ce865301c61d1c027815f025900fe5358a27143e034c5128d67001a00fc00382551456012427b812f145a030414b811719be2f140fd8c4f045601bc3418193062602ec12280d5049a28742b28bd91b86078c1298c9d085e385c6f1820b196a222407686770396063c19081bb00c211842158e2506ed01260698a1f000e289c18980bb143a0954512820b10ae13dc024403f99be2f140fd8c4f045601bc3418d7b0906078c12980d3143e32740c98e17145628b44e788af1bc632d440d80bb143a2f64122856501ea05c406a813704b61acc05a81cb05f236cc0dd8197012e06a43eb88070129008645784c307b61f8444b80bb01ea2872006ca25000e0adc01f810f00c6289c189841d10ae030c0108a2d034a034c05f80c108a202ec457898d145a28944e78a1d1116289c3be82a3053e0a84078842701d20fdc34d800d05b620ec36781430c81033e23d80b90d1624bc3db4021821e28ac2ca894b145a2274513800700c602ec50e82b7062600fc12a80c3083a215c445871301a628944f989ed1302263c4c683c50eb61c340b8814711ee086c16c8a2d139e1df40ec8307106e0082031c10f007e001c0678a2d12c60adc1f488af0efa273c2b980e9144e08ec189881b0e26263403182db03b20c1c27b80bb107611bc40a8a1c822321cc40f884105b5033e0878a2b0b2a252c516889d000e289c189881b0efa258c389803f01a628944e78981131e26341e284ab0eb61c34067841d028e1bfc131804a819f1a6c067892f05dd043e5138007056e10740608a25034a034c1058a1f025202ec50e84f7017e043c42b8111027d043e51280d3143e02fc5138007056e03046b38a2d02ca0e842cc81c9021d05965168a2b085e385c5e28c4f0456337c20e8a1f01760914069819301aa35ec359881b143a03d42b28071049a07ec0f1825317b232746f18cb500ae05c409b8db3016a0be41af8097032e06a43eb8807070e0e14218816d1c6e)) (q (ReplayFast.packedGroup 6 0x288c50e80090036001c01483b3144e095c51487c9136228b44e78149097e1a6408988af083e0dac48e893109ee16a406080bf0c0628ac04689030e1a07bc50f81db072e007403c4029945a28a4400806b00ee032c50f401b944600240238a1d005228a43e587c7145a001c0a48a27083600d4515889d137e13dc02880070836289c00d4051943e10a43f5868c8053288c0048047143a28b40038149144e106c01a8a2b113a28a425f84f700a2287c389894b00a6037404d859508ba20c426480290daa21c443783c3111a0bb2028c0070836289c113835306aa1c6a023ca290f9228b43be8a1d144e001c12f841b001205245118a29097e258c02883490f3a08f40238a2500f628a4038407b89ee287c389805300f60b144d88a23143e163c38980070636116449689170d4d01ee51489b10ab1011e444804714590146516877d143a288c51484bf145626fc44e807b145a22745148a23137e21244b18a1d111201440238a2480f7287c3898595129603742c8808908b2152c264855d026221c443784f70daa23d40a281f2808f07741ae804680a3001c0048a27072e106c516877d143a22245118a29097e13dc028800d063601e6514844d010501462d487070189006e113835306aa1c6a004c007145201e43e48a2313622874516807b1456006c51084bf12ca22bc08989331262002438980f301fa0222004ca1d1452288451687c91362273c0038113126622bc4b28a1f079e28a43e489b1145a273c34c88af000e107c513825700a204f4004808f047a1e741a6871a811f001c5168a290f9226c40898931115e273c25f88290ec6058c0ed846702a501e651487c9145a01e450f8a2112ca28742ec80f3145202540478093139e113a04aca291446287403c8a21145a01ec5158007143e289c00d825712ca1764079844d13621c4c5138007071e28a425f84f71452014c041c8770105022617582c680f3289c03d8a2b0036001c12b8a29072208f45168a2112ca288c3e488af0cf221c44378a21143a288c51489b1145a273c3e48433097e05c400380891262263c3b180ef035a01e2044ca1d144628a44d88a2d139e1f242198171015619bc444877d090a0e5414481d308ea14fc075407b9452288c03d8a210f9203da03dc0070036288403d8a1d144624c4516889d144e001c12b8965072e18ac5168a2903de26fc25f81710f920fcc0a781530b6a119c041c2c506d901ee5118a1d145228b45108965115e18ac4df87c9109222b43378171139e0274111886f143a039403cc46301d5006e5168a1d1442001c2c48931143a28a45118a2d139e26c43e488af0156235c07a80368013001c1ef8a2680070024275801b06c6000a009cd67002501c6003841f0266289c12f80c1017e180c27e807304620684064814c80db001c0368a2680df030405f81a1027101b611d84fd0f3901965158a230e26001c51680810055018650e8a2d0e6e275c070405388de014a01bc007145a020444b402b9446165401b8897107e0344015405f944e001c12f838b0755017620c81a510a20d4418a40578b2a28b44a585d900461e2a029c55f0a59012e5168889006e0de201cc0f501ca053a003ca23000e001200ec46706f5006603c807b12c61df422283a6801b029c3d680b3016d001e05d8019000e28b41dd82b7003228740068a2d007212bc1dc8215010620cc00e88af0821007601c8019001a12bc5168a1d077200743f380070776012c02989ef08d61c4c18783e9144e08ec51689db09ea0c4c42d876105b606642b0875e80a728740068019145a00e425783b90fce289c2358215003a001c025808310661c4c1dd89db061e13d418982b705ae0b6c169894d128e0744292859f0ebe213c0cc404b803200342578a2d0072020c4198a1d14560ee410a887f036500e6003800d003228b41dd8a1f00962874257805300ae28742698881145a276c27a8a270efa0f9418983d5056e1c5416d82d505c210340c1815904aa00e202bca2d0772289c1d083e90476220407a879b07ca0c4c15b814f0cf60b6c16a82d102420192029c00d003228b400383bb009628742698881145a276c27a8a270efa0f9418983d507fa0adc1ac8714805f28b444e8a1d09a6220425789db061e13d4017878f01f61dec0ff805c8097003400c82391455006605d8a6b143a22240068a1d02e228b426989db109a006450f80370fcd0066516800d143a134c003801905760d5a00cc007001a012c5138857145a22bc00c404b801a287451680f503f901264448a2d0efa258c07a8665115e276c250840313e627b419383610b5a24bc3628229009623d447b86150baa0edc41a8282808f1df44b180f513b6102c137403f945616544a58713145a227450e84d313b605c43ad84ab0076213447d844d0fce08543a980a108d100ee5158a2d0cca26bc247878a805f2874036847f08a9006627b888b144e095450e84d3062628b425282a305220a845108503045e1c6c0bb817906f205540b9400f944e0c4c085400d801a006400740278992044200cc9fb145a22bc3cd887f10c9003e50f80190176003450e8281144e0e840078a2d07762894069820b000e0adc12a80530082061a00cca2b001a1e6c516889d13f6027c46887050cde19c418188c304f5003e516800d0eca28b400683bb083a287c00c8a270742) (q (ReplayFast.packedGroup 6 0x1acc001809703521f5c40385fb12560cec0c6832503ca38dc350819700262f6c444802b010e024200bca2d000a227c4e7820902320e540078a210416288c4b18007004224c400a8a1d017500560038a2714420524004831304be28b43be88890cc604140c2817b031616ec15882350a05004633887e31331003e5118a2d07e602b450e80ba800b00545138007144600141e98a21145a003c2c080bb143900160088005144628b44b184af145a1df40038081013e0e02008c005000e00541a48009144e08ec1f4838f001a005c12f8313056e02fc25288ef05b601f4510806700fe197c19c83b1066d0016003801b029200545138035144600240068a25000a007451689630f36273c05d8a1d10fa28b43be8a270022010c291840b01d203e408287df004d00765138007143e0504389834904760fa41c78a2d002e097c18982b7143a105c1d6808102e219f200dca25001f02ec51080091446289c0038005143e05043898015001a003c50e8a21000a287c0048015145a25c424285d9086a28744448a2d12e21df424287ad0b12098c513823b000e0e3c18984f7102203ec063400f944e001c12b8a1f069208ec1f4838f06260adc00783ad0619001600a8007145a273c513813d003600d43be8963000a1e6c3ed8395059d001600d8007027a069400a8349001a0024513825f06260adc17d805f000a0b6c4778351076221440338314803702ec00a800d0036008c00d8a1d1442288c3b48a1d000e00541a48a2d0012273c44e8a2704ae203409e89650c5611340d2838f05ca0ebc00e84f7110203ec0b18181042207ac2d4801e8047001c1a48a2704ae0e3c0e7401d944e1d0c194801c8037287451080150012288c5168485063e13dc0864015800e00541aa83530e35005605d80150046006c5158a1d144612bc0038a2d144e00dc01783b91442089c50f81c70fcd008e5168009144a273c5138007003600545158a230efa21f401c87130282008c113894b0416143c4b1889d0f3603a410484ad023200b43db80b910120cac026402394422894018820d145a1df45158009034a273c3a280150072175c2d5878d025611dc4b88a23144e001c0a087130bb2252c44e8023005100c600a8a2d145628940d289cf1446287427a8037006100e600a8a2d144a06944e78a27000e006c5158a23143e089c27b8037144202ec018c79b10fa287407d831d0061006e00a801b144a28ac11c8a22806f1c641f140039af60afc3598002803728b400380391456252c00d80091446289c0a08713139e005444e831f038e028c07484ad02c612e4511803710f100a643e8a2d0efa288c188857311f602a40b184b9135e116200dc0151456006c0144039802a28ac50f8029003721f40038a2d12c61df413187ab009e273c44e837f0036288410581e1041100a60d28015000e04f45168009139e28ac513889d063e1e6c0278135003628841058005041203a428481eb060a0ac40ae8332803728b43b98a1d017500560048a23000e289c00b825f06260adc27b88ef1116006c01c8a270012001c00a82b704be0c04189832d0036001400b80c1017e110c47784f7144606941a8801d005100e601f8a24805328ac4d7888b145a227434682a5047a00a407d842c805306940038443144e097c5108149076609a4105870b0896016402d829d0cee045c3ca401d856e289c003825f072e04f41d4805c802b288c0048a270626001c12f82b711de222c27b8017002a28941ea801b0e260504515894b007500560048a27000e005c50e80151446006c5168a2b135e22740324015802a28aa00dc009144e001c06080bf08860c4c12f82b711de001400b8a1d144628b450f8397027a0bec03a801b07520ecc18080288037001c0048a2710fe28b4515825f113a0c4c15b88ef111613dc00b8a1d14461df400d8a1f002a28aa00dca2507aa01541de849300c2011447b88f50d560e241418835020d00560048a27000e030405f8443145a069415b8351027a00144288a23002e287412f80f5062623bc17d807502520e5c4458171010204dc0a78a2102ee1c6c02f822f08410036003841f0176003450e82811445003605d8009144e001c12f80bf0626288c25f8a2d143a003438989cf0f9205c44078015071e08ec20b83170fde10041ff814f0efe05ac27e801b00d9005650e8a23001a203c00a401b83aa054200aca2d136228ac44f86af097e1644058844d0249003650e8009144e0c4c003825f144628b450f8397027a00e44e789b10f9222bc1568347049628940068053145601441b5820b09ee16a400d8931008e240c38681ef043e005402081db02b2007422340518012287c0068053143a28b401c88af00a22882029c007027a289c12f80bf04761e7427e80c080a3289c0038397008f28ac0048a27144628b44d882ad0f92273c189800704be006c498870d03de076c0a984670cfe1ac41658068801b28b450e8a1f0072273c5118007027a289c12f88af068e1f2400480bf097e1df444489630262011c1b584f70b52030412c800d00da2082023ca2d143a287c01c8a23115e0d1c33780ad144100e6003813d144e0e5c004825f017e0c4c5118a2d056e001406088ef00da110c51581a700e601d4117871b02ee05c401c830104d20ea4014ca2100ba160200dc007145a247408940098176) (ReplayFast.packedGroup 5 0x15e001c20f80070002002c1d98149144e095c05f80030c060302001c007001200040028a2d14460eec05d8a1d0006289c18982570016052445789cf14561284201892512661f941b088570186222c11084150422018a005c00b115e28b2005c003144202ec50e8733144605c43a881b90235000e0028a23145a0eec0008003000e289c005819d06960d3438d400b800200245138007017628745118a210016287c51683c1115e05c418980030476095c093400b801602ec50e8a2314421da40018009144e1b74003813d0626000412b80bf04762894006876700660aa430184fd075e00f417b81a107da080c112400b8012001c00080bb143a288c5108a2d144e000c11d817104ae22bc18983f3024d000e05d8a23000a28b41dd8a1d144a002c10580070292002451383130002095c4448a2d0efa288c00289cf1456227c4d780110006003c1ba820900c60464477878105760a9c27b82950d3224cc00c854d071a225a007ca2d12c622243be80051456227c51189af0002273c0038a27044e09a450f81c7073213b438985950e1a00ac04387e10532033c183400b8012289c1898001143a28b45118005139e28ac44f89af00222884001ca2d12e21df45158a27000e095c1f9844511fe0abc0018a2b145a0fcc02b84c90095000e50f8503066608f42da808502a6002a000c0bb0002287451680f503f900065128009144e000c11d8007071e28b43be8005139e00345118963115e097c18980bb143a003c44480f502e20524105820902020464009801b0002288c0028a2d0176287407a8171000e289c001801300120c4c12f823b071e005c2078a1e8003001c5138003001202fc189800d00020fc400a834b04c90056513800704be05f2000c0071446001400180bb001e28b450e80f5139e22bc1048119002a225c000806e802b04041058a2d139e22bc1048119072a001c4b188671262005200dca1f0e26105c048858b0cde036c3b3801b0af6007448f88e10fca0fc40c284f30049007651688af139e001c4cc8867064e247406d401b915e09ec444877d12c6273c26180f907fe1a6c48c81230a8d004e5168963000e24cc06f400f944200145168a230776000c0048a1d0116047c0868a1e8007288c0028a2b135e00240038a2d144e0eec12f831300061bac02487e50ba5000e0028a2b14460d0c66f8bc503f632740528a25001e318c07381a30d06056c65a865d000e28b41dd8de312c6273c4d7889f002210bc70b877d1af600346d98e25095a0e542538017143e31340e387130206359c13b82330906))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080000809000000000002000000000000040084000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080000809000000000002000000000000040084000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080000809000000000002000000000000040084000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 86, 91, 102, 157, 204, 207, 215, 235, 243] 0x8080000809000000000002000000000000040084000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
