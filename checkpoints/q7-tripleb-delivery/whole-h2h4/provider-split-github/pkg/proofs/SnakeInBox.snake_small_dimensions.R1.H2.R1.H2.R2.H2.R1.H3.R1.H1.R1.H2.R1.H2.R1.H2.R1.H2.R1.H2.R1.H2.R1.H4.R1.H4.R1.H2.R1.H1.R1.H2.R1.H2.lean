import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a324628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xee1a433847) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5702e)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232463889)) (.fork (leaf 0xd619431823) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a25449815) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762dc59893) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x1822f45d89d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x10e1c5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0xf61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c456831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be344678cb)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x110a1f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1622a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xee1cc1b833)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da394628a5)) (.fork (leaf 0x14224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45a899) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722d452835) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x620bc1682b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3a473867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d61b43584b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844e821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822e45b8b5) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d22e454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xea1942a845)) (.fork (leaf 0x18e31461883) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742a84d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d239462865)) (.fork (leaf 0x11218f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635469893)) (.fork (leaf 0x108a0f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2b45288d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce19c31847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6a054)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c69897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b435865) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x116a2b)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1941a825)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842f85d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625449883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1b1) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x19222424809)) (.fork (leaf 0x1762cc5589b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0xea19422825) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1722644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x2023045f8a1) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca33462845)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea39452865)) (.fork (leaf 0x16224446889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e3346584b)) (.fork (leaf 0x1ca19431845) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c728e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1622b41882d)) (.fork (leaf 0x1fa2f45689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xce19431843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x10f1cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43b839) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7)) (.fork (leaf 0x1722dc5a839) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762b45588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da39471865)) (.fork (leaf 0x10f18d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbe16c2784b)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3a472865)) (.fork (leaf 0x10d18f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1a433827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x10d19b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6604c)) (.fork (leaf 0x1f22e45b899) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0xe619431823) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3345686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10d1df)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xda19416825)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e324638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12e25449883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1622b448831) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1d22a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2344580d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722d41c835)) (.fork (leaf 0x1161bf) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10215d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da39452865)) (.fork (leaf 0x1a224447889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0xee1d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2ec598ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ca1b432863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ea2d452835) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac2682d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15626c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2644a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462895)) (.fork (leaf 0xe618c29833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762d459893) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3184b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde13c1780f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5)) (.fork (leaf 0x1722dc5a899) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10e1d1)) (.fork (leaf 0xde1ac3382f) (leaf 0x124818))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xa213c2684b)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca31461845)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x11518f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x72064)) (.fork (leaf 0x1822e45a839) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d439855) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16a2cc52835) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023846f8d1)) (.fork (leaf 0x19623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13625c49883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227448821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x20220430841) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca19422825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722844c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc778bf)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63d479873)) (.fork (leaf 0x1722c454889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xba15426845)) (.fork (leaf 0x202304588a1) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xfe17c2d84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16228448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c32829) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xea1a432825) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x114197) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e2dc53897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac32863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62d459893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1541a815)) (.fork (leaf 0x1822f45d8b5) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c6288d)) (.fork (leaf 0xee1bc34867) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1021e42c839) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x4e01c)) (.fork (leaf 0x1822e45b899) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae35469893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1a233c2884f)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0x12581a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45288d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5b036)) (.fork (leaf 0x1722dc54839) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0xe619431843) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151c5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e22c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x102151) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1da1b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1722a453889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x1141bf) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da39462865)) (.fork (leaf 0x16224447889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f636c6985b)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xda19431845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2944a835) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x202384688a1)) (.fork (leaf 0x19623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d61b43582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b875) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xfe1bc35867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63dc79873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xde19c27847)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354628c3)) (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239452865)) (.fork (leaf 0x11318f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce19c31827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d638c6586b)) (.fork (leaf 0x17a2744d895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6b056)) (.fork (leaf 0x1822e45a899) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b43584d) (leaf 0x121892))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842f851) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625449883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043e871) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc5583b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1d432845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x10e1e9)) (.fork (leaf 0x1b22644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22a452889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x2023045c8b1) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca35462845)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224446889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc29833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102a03) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11620c05803)) (.fork (leaf 0x17e2ec5983b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a473869)) (.fork (leaf 0x111197) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc2a835) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19231c62889)) (.fork (leaf 0xce19431823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e62d4598a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10ea1b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e434839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x87)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2444788b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf61ac2d84b)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a84d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d2394628a5)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1422744d88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x1722dc4c839) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1141df)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15a29416825)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13625449883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10e1f5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744c821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3785f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa33462845)) (.fork (leaf 0x10c15d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea39462865)) (.fork (leaf 0x14224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12689c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0xca18c22825) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x122814))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d639c728e3)) (.fork (leaf 0x19626c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619c32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d61bc35863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62ec5583b) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b62744d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e43b859) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x85)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba16c2684b)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b472865)) (.fork (leaf 0x12223c46889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422744a88d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023846e8d1)) (.fork (leaf 0x13623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xee19c1b827)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec39863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2d459893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1341680d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b22844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c71863)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xda19426845)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xd219422825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ea1b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x114a27)) (.fork (leaf 0x15229c52889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0xd619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x112a23)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822f45d8ad) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5602c)) (.fork (leaf 0x1822e45b839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da3a4728a5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xba16c2a853)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9424145d1875e0eb424145cf86f20dfc24445cd9fc23fc22b9c5731cc5172e2b98e608b9315cc72f45c78ae63972265c4cb1b0917162658d828b87132c6c045c1899635fa2dfc4cb1af913e627c8d768b7b13e46ba45bb89f235ca2dcc4f91ae116de27c8d6e8a17142c6ac45b58a16355a2d9c50b1aa916c62858d528b5f142c6a845ad80163522287c50f19fd16ae2878cfc8b4f143c67d45a58a1e33e2279c4f319bd13f627e8cce8b4313f466645018a023302275c501197d134e65884d309d6328a2cfc4d3193d16765bd86028b2f2dec300458b96f617fa2c4cb770be90bb65bc82ec81532de4054409b96ea026a025cb7500950b7e16f881b17191616596857d906e28fa2bdc3f707c915e6257863f120a18ca2bbce711ce615d641c8b8a8ae739640008e5a8ac71dc43b987750eee124447688ef173115560d68b808a6b015c1b9803501dd14ae5c080608a3f0224040451b93ea27dc242419383261c52018cb8506a200c41ac451996fe1c4c60b87108a2b335c66c80998c9602645c4450b9a9a12d46a744f99ad635b40a3cb81028e1b745c144f79ab62f1c6ae44ed9b0e3624274c17d1701132e6bc84b91af5132669d8d391a2a2f0468b400b801634ac69b400b8a2a14642878d010a1a33cc2858ce309fa335427c84cb09d213b427b84c900163fbc7f68c648017002c63944c98992320227bc4f7191513b62768c9889d313a465444cb899632e227cc4f9198d14666818d128a2b143c28684f31a4e34a468a8d171a06343c67f8cf119be335c5dd8cd889a7134c64684a5191d134e2698c908a1f33d425b8cf68a1b13cc2858ce089e7143428784f309d6134c6598cb5195a32846518c9d1922082c647450f8a02330a286c4fd19a1142e285850109f23312285c4fd19a5140665d8003197913f666484af199513e626584f3196d132e27484cb194d13a627684e9192d13b627b84ed191113de27b84f91fda3fac63144f9801631c227bc4c918fd13ce26584eb1949132e27484cb192913a627684e9190d13b627684f31fd63fa463044f3801631ba276c4c918f913ae26584d31925132e27484cb190913a627484eb1fd23f9c62f44eb801631b2274c4c918f5134e2658c8309a613a47f28fe318b513a60058c6889a7132463b44cb8996134c7f38fe518b9134e0058c6a899731e4264cb7918e9002e5ba8c668013002460a800a898b0024609800a897f0024608800a897b0024607800a89770024602800a800f00245f5800a800b00145d48006897300145d38006896f00145d28006800700145d18006800300045d08002896b00045cf8002895f00045ce8002894b00045cd800289232dec5bb8b9489132de45ba8b92890b2ddc5bd8b9089072dd45bc8b8e88ff2dbc005447d96da002a23dcb69001511a65a1800a88bb2ba4005443195c2002a217c9d1001510b64e6800a8857272c0054429909a001a203c84b000d0f86424800687bb211c00343db908a001a1ecc843000d0f1641f8006873f20f4003439d9076001a1ccc7fd00050e563fd8002871b1fe400143898fea000a1b4c7f300050d963f8800286bb1fb400543418fd6002a198c7e900150cbe3f3800a865b1bc4003432b8dde001a194c6ed000d0c9e3758006862f1ba400343078dce001a182c6e5000d0c0e371800686031b8400342ff8dbe001a17ec6b900050bee35a800285f31acc00142f78ce2001a17ac66f000d0bce336800685cb19ac00342c98cd2001a163c667000d0b1633280068587198c00342c18cc2001a15fc62f00050af63158002855f18a400142a58c4e000a151c625000509ce310800684db187c00342598c3a001a124c61b000d08fe30c8006845f185c003422d8c2a001a115c613000d08a63088006844f183c00342238bae000a10ac5d30005084e2e880028423173c001420f8b9a000a106c5cb0005082e2e480028413001c2e38004840f001c2e28004840b001c2e180048407001c2e080048403001c2df800483f7001c2de800483f3000c2dc800083ef000c2db800083eb000c2da800083e7000c2d9800083e3000c2d8800083c7000c2d78000834b00242d5800a831b1684004418b8b3e00220c4c59d001106162be8008830715e4004416d8aee00220aec5750011056e286800882b310c40044157885e00220aac42d0011054e182800482a30c0c002414f860200120a6c2ff0009052e17e800482930bec002414385f2001208dc2f70009045e17a8004822b0bcc0024113858e0002088c2c5000103a6161800081cf0b0400440d9857e0022063c15d000903060ad8004817f056400240bd82ae001205dc155000902e60a98004816f054400240b5829e0012059c14d000902c60898000815f044400040978182001203fc0bf000901f605e800480f702ec00240798172001203ac0b7000901ce05a800480e302cc002406f81620012036c0af000901ae03f800080d301f4000406780f20002032c075000900d60398004806701c4002403180de0012017c06b000900ae0348004805301940024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c0424244f9971a10f42678470826312942ec412f825e04c45bf44f797061b643b9876689e72414480848489973ae41c78eba801713dc45f84cb09f213f46b4850b0016340c2798d0b0b5a132468f400b8b5a13242868d231a6a002c6a548bf89da364a27bcda71b4a22fc6ca84f71b2d22fe27e8d650b7a17142dac4ed1b2113f62da88bf0b4e34d427e850d1a4922fe6a385a71a5634ca2d3c4fd1a42340c280c4d31a0d13f626984f31a19134e2d388bf118213f428088bb09a5230628a8cdc917f229c67548bb9956018c65648b79c9a001c72748b39cfa001473f48b19d120c8c74544239e52108c79548af916222bc5c68f89157e3e1a458cb85116222bc5c68f8715823e22458cb7f1f0e139c7c448af9f0e138c7c448ab9f6215747d745ab9fa213147e9450f9fb200247ed450d89e6344428788a70a1a33ba279c5ab1156145427948ab914e33b228accd70a2a2df404a8cd8847b08f45c148a9970206fc02a862684d338341348e0e914f33940538ce6914734e469d88a18d5a1a9c24841b1811602020d6c5df0d2d02d65c081ad016a06c2447c4b709112236407889c911726ac4d38b989107000418888828c8318ec31f864116fa2e242ab83fb05a60eea442cacd154a2a62441c2d10595220654d8c49152921fe321875690e3298c524479f96fa10041fb879f0c3121667b684a11edd215e5558a988ec3051c05387610479213642a884b95522a62424c86b10e20f92423cb8d144630ec512484592762e22123c2471705210e03680710431015e2e7848900ae195a420c9e113c61212387c70f16fd20fe20f83e6907b07440e9848282a32e141ac8031171a11e42388151017e122241dc83712b51a7634e8b7c90732ef410e4827849a049c10f48258bfe122401f80e09047074c040482190d221bc242406380c62e0240fcb8d09a210fc238481d89361274244481b88a2113c241481991d623c424848059712250461d89428ffb09e41418be90f751fee49e8b888ff3287c5c642c59716256c16289508fef093412247f5847a090c05b87f3849e12223f8cab115562ad45c682db06a1035e04980d68fdf1aa43558b988fdb294c5278a4d14a2124435186a517311fae7b68a551edd1fa610c8bb70439138e2718ab317091f9e35786b117311c8e31e86968e3f1c8c38f8b988fcb2e0439384fb0dca0dac0d681170fa302d424447cd90b612123e0c97512de12423dec56507751ece5e581b28f5725545c547a993da27ac242479f8c8a2e223cec85d11291e5e30e88968f2b370c6ec47939c1a094c7074791901e124217cc2f917051b9e36386e717191e364a28b888f1710f4335478592b6308c4ac42f396fa0bcc16486948de3290c61f8a468d131bc45bf42fd85fa1a223c0c2b101e91df636386bc8ef73e6c25e8f9c88531b1c24242c5858a10a23b6c2ab0d151d7e7b68f6f14c62994248475d977e03ba3adc3e717fe0f8a3aaced51dc91d4e79a84bb1e6d1c6e7dd871a804b2e0420f802f004a1d1e15880ee8e8b18244aa47398eda2e0a394c43d0a7d142633782ff14890bc628482f08e4f13ec1b74721921a245c1f146dd8dba3f1238dc6dd1f850f061e08b888e33217c44a46e7886e1b9a388c54717be14f2203cb8507ba101c449427b84f62f7413b439d970a0e741cf88928e0f2dfc3e4871085c30b8438347118df61bb2383c81917191bb65bf870f060e1c32337c6ed16fd0b96172866e8de30ca418b870a8ddf1bec5ab8a9a8cdf19bc24842ff85fe2dfa376c32b064e1c2a375c6cd092119be5c2866f07c2224a374c55b0a851b9e2b7866a87830efc5f883c08cdf0b9433746e5970213ec31346e39532316454b46e19eda127c7b746df970a225462188928dbb3efc25f8fc08d97300c1f542ff85fe0c0438546c38e961d242424685922a1a1235dcb4f16e11ae617b84908d6f1d1c3a284848d6b1bec54d46b393d228fc5968b8a8d3f19dc34b42f985f60be43b642bf857e12122c2c9e90b091a2e0f382768ce3268c338468985f21c32342c913090906de0db8b808cbf197c5c242ed8aea0bb2341c2f50921192e3258b828cd707543354671935a26d45c483a707c919be1ed8490885310a4248466d902a2c3450f460d8c1a2e22335c5590a8919a648d87470cee18ca333c395090919965c18743165e1d8a32bc37317e60dba2bfc4bf0afd04c609886d31719029e0538b830cae2e2a331c2b10501192e3a1864a8cc32dfc3e486fb0cb1197e428865d900e225232dcb7d134619f434b40a997062e2c32b80a88cb32dfc2f68ab10e19193e1878309090519365c6847108f202fc24d8488878b25441e289568c972e0c59887628c7312d439d86c50d7918de5c18139048d18c638c871f0c1118be25a86c50dee1af2316cb8b106a2542315c9591882255a314cb8b165a23ec4a8462783622e02312cb1116260eea310cb7d01260a2c06d461f93e227cc242461d91b2234c248461b9716256462089568c331a6c5be4447888e185e2b7853c8c2b26dc4de8b988c2715c459e8b828c132584304461187fe0f94307c3b10766120a306c5d5128218264b284908c0b1a7c5be4603970615bc300c0a5047917fe07b80f9091117de5f287568beb23e447e84848bcb2e0c1238bcf0485175e0528b8316622e2a2eacb89127a0f6c4a045d38752) (ReplayFast.packedGroup 6 0x134c2d785cd1a611dee3bd88aa90cb219445548ef90ca23ba4fdcf6b1ef127e67b48f7893e73dac7bb49d59ed23dda4e9cf4b1eb927467a58f5a939f3c642e449cd9df23c2a4e5cef71e15272677c8f0893833bdc78449ab9daa3b9a4d4ceb51d8d269e75b8ec6933b3adc76449938aee3a8a2b9ce310ae5260e71985729303382c70f49799c12387a4b8ce0b1c4125be6f08df28017002c6e8496d8016373a4b4cd2f0b5d134e4b484d31a1125a66828d1c8a1f3f2428745c59f8e143a2decfc91f9916d67e38fcc89fb13f46dc459f89fa36da005c4fd001636ea280c59f1b3d13f64b485b50b8a16f428084fd1acd25a62cf8da292bb167c6d0450f9f96143a36ecfbd0db922ae7d688aa91df3eac45548dd9f5223ba45dcfa711dd1dee7c2877a90cb3e0c3bd47539efe21922e5cf7d0b95172679385c88b8f3c942e344239e461d4c2118f2e8ea71d4c79d45779cde15da2e0ce6d0b8116ee73585ba8b7339a42dc45739c7e15ca2d8ce3d0b61169671d85a48b4338e42d048b79c2222ce6fd88b19bca22be6eb88a79b8216fe6d685b789da36622d7cd3f0a2913b643884ed0b7e16dc6af8d3d0b5d13b62768d8a90e334b42e6cd051a3113ae64e84ea8b57326c275450f8b9a143c2d58fd68a1f143c7ef45cd8b9a21c42d58fd490e3143c7ee477b8ef63e644578f8e8ef71dec7d1486590ca3e5c4578f8c90cb1dec7d045cb8b963e544578f8a8b971dec7cf45c98b92108c79945c98ea63cfa2e3c5c708463cc22e3c7531e79170e2e184231e59170e3a98f388aef170c2e385771cf5171e4598e868b8722c474945c18b82170c2bb8e788b8722cc74245c191623a422ddc5bb0b8215dc73b45c191663a0a2ddc8b11d1d16e62dc85bb0aee39d22ddc8b31d0116e64588e8c8ae715cc2dc88dd1c9516e645b8e568b63172c2d888dd1c9116c645b8e548b4b17242d288dd1c8d169645b8e528b43171c2d088dd1c89168645b8e508b3f167c2e185011ac616ea2cfc4ed1b1d145628a85c10b7216c46b0451589da3632275c5a5114e14542d084eb0b3e22ea2f7c5ef008a2df241dc9e70d921cec35e469b9e3e100478e4353805e2e1407c8035020e2df41a984010d3520e642f8865083e0f8a2b8c57110751fd63fa8b82904712bc0528822823312d40bb813f0231209e41688708fff000443388330ffd13162628b4716cd0206257808701011e7e1ff879e8c830ec43204713895e029404046d396fe2aac36987128fef09340938839104d1df625a877c8fdf2e0c09c87f68fdb293452787ef0fd91aee25a817502820462004c0090d751c8e5be86750e4519a625786688fc30acc3f045798cfe1cd42bc469996fa1a6460f860492b709e45ea827c8a831514601854085fb0bf45bf475d8eba03ca1e2c3c51715030e25b80c28ed71dac5c147678ece2e0a3b4c76917051d963b28b828e2b1c545bf43bb87762e224acc0010ffd12fe25f8b44909f001442745a3898a168a06dc0db16f91a5e34b8b7c8d2b1a545be49578d322df2339c4b70ce5250e4a18b8892ab25645c5495392a62e2a4a8c95b171524fe49f8b8885970004165494192822e22311c0030c45227644e8b849137226c5c2447188e22e3225dc4b502310ee61dc8b88877b0ef45c443bf877e2e221e1c3c3171110ce25d84328de712e4379494f895e020206fc0df16f9037606e8b7c86a30d445c2494d894a00b20d9c1b317010d3e1a78b8488f311e45c6446f88de2e3223ac475171911ce2398b8c88ef11dc5c6415f8972057a288c4bd0a2106be0d78b80834306845bf419b83362dfa03bc00300ed065e0cb8b7e833b06745bf419f833e2dfa35ec4b50d7909061208b828487090c5c14245848a2e0a1acc35917090d5e1ab8b8492970d4c5c2494994462e324a2ca2517191c2e3858b7e927b1c4c5bf489391262e12386c70d16fd24ee5138b8c912b22545c24933898a2d9a44cc899170918ce4ab8b8a8c5725445c545f380122dc22d9ca1d171916a63158b8a8b4f12bc3194047801216a2022c047008a2e142f98b7e8a0316cc2d38d43099235146958d2f1a36340c28045a79a56169a496c1cf12530ab414143259df61f0477e419983322dfa18ec31d064a120a493cb7d0f8a192430c4925880a26741f349238e4a1822314cb8b106e18a248fcb8102ee04fc2aa491d970204e40dd81b681372df404c809a92370ad402d80ea8cdb19b45c649058882120a47ac035091123ce54d8c45152522ee45d8cae8b4f169c69948ab91563ed2477c8ab1f65145628a8cda914f229c67448ed95962a6a472cb89102a26bc49e4897912e2e12471cf9115aa3e4a063c12b018e0872470ceb907023aea0d8c4af075206c23bcce0d0ef2383a46fcefb12ce3bf246ece430566390246dce1b1c3a38347078e0117ce37e246cceb911b63aea3b1c76317050d561aa8b8481632e141ac8bad06a902be05880af0aa9235e16d83ba91ab183c2a448d395562202446c61d111a1242468c591050506d60da8b80919f0acc5c0850300c21552466c1411701232e1f48bf707c5015e185841f00ad23265c682db0aca11c2463c96312be2e62462cb8d05b6155c23848c189f6059c26348bf90c6178c44a46f78dee1bf424241ef83de07b424145d9825e1fa22d6cb85045e09b4449450d8796259c5c4450b8dfe))) (q (ReplayFast.packedGroup 6 0x2e2206fcb7d01f200f406f4c6b8cea19e428d4c69971a122440e82d908e5319e0ba8179090531960a2824498c71e4c70d4c6195422a9c5cc40dd8922295c4168a4481b703745d580da972320cc5c84c37927e30dc4a04c5f920e24242424c2796fe1c54613870e98bb2dfc02182971449316e5c2803914e9316670682671c1d31265c2837f007e0d5a623c59916ae256a621c311062a120a61fcb8b166230ee32987aa98732e241fd83c098671fac7b94c2d8fa61c32611c2ad04f916de27585ab1b5616da610c37b06fa2e5a60fc9bb133530762e782e706e9035e5be80430816035a5cec5651739306e7548ec31d8a30564708ead18273a5474d4c118eca30cc3b14c0d8a162a4a5d6c28b0b22256a5bcc855153125b65548a9c801716ac4b68b791b522ddc606800a96f3167c0054b77974636525b6cf4113de3d0a2d5cd5b025e3572275cb6d09d617bc2d54b6d96fe2db42758bad16fa17c42d54b6d970a16ac02484ea8d372ddc5c48b6d16f22e12208cf1f1e3a303c34d84111709303e2068b7c981b140427e4ae395c62e22605cb850bc622fc1ec8896980b187440c865687c304b40cc439f873e0f844aa405380a600944a64c0182f605f454a4bff965e27a45814bfb900220a44ac4bf99a7603fc69c4bf7854a08342424bf3890a1ea436d862e95ef2bdc5c14bf180ba2fa25f5cb5513be2c0a5f4c03712992f9660e895697c72e2416f86490ff51e3660f878c80a30094028894c97bf13d4263418b971a11cc238818b167d2f7641b8a4a97b705ec5ebc2b104f52afe55f8bd389c62e325e6cb7f0bda2ac437b86ec97970b4c4da4bc7912e0f6444a4bc39702017c5c08503028a05e42aa49b585d20b2a4d9c3e1073e1eaa206c9b3136a10345c249b393662e225e0c03b1299092613682490d290e161c2848896d315bc2a44b2b85562da2004cb2b00112ef67b389fb16822eee7b98f750dc23d7c7b04bb7900625625cec093173915866de81cb1b7d145670687831c1d134e26e85610b45132626984c90a292eb62d5804509d52ea675f8ba79d363ab25d2cdbd0e3a36fa5d1cdbd038636fa0cdcb7f0912288c01e819a974320bc2484b9f9bc637aa5cec12d042d2e6e37b86be93eb27d45c842f79c1a1e1c70742c985ee0b244a04b95825a11da56bc76906061d8a004cad700112e4e5588a949723201c4ac4b8f86420c6c2414b8783ae07642414b799cca0b84733482b90562e2a208cf1d08223c7a5bbce6505be399a59fc499167d2dd640a8a288d7f1afc35e47778ee21dda5b9c6cf14a616ca561cb830ee62b0a5b8c2b101d51dde3bb8b9896df3bcc7824b6d9cca0b747334b6b85622da60bd827696cf017c51e42eb85d60b2a5b2c315062207ba415c82b0c1218ca345c2ad0d1520ae5c58c230ca620aa5b1c3fb07c92d86386823f12792d7e5528aaf17312d267b28f72968b107c1f14b438a1a12225a0c8ef0ea61b7445d85b50e36171259fc497172d2cf63ba8490966f0c8418d81ee966b0fa45fc83e4964f37ac7004b23970a17ac5588b13912e30dc44c4aff8c7e169a57ec647128d2bde3ba86530ed120ae5c58609092220ac4a84af596fa2e142f4889714da09b460e869c95d718ec2d34ae984ee2f4c13e42738bd6225c139870e95cf2ac454b4ae5970a2aa440a889504922272571c6090922203c4a1480d971a2aa44eb880c95c3076c56fc55b0a7d2b7626888c095b72e2440a8b210ff52b665c285ed157a225256acb7d135a17b4567cb7d0c921f4c34b4ac9855a03aa536c26d0492255a406cb8d14ae29b216ec2df05ba2e223ffc80d0ffd2b1e5c284d500860d42562c2411796090a561c6d90ed528760f38a1c95732a8c54e419b96fe066c5e281a0956f17840984ab596fa1fb452b8ab38bce1a62547c2ab05052a2e37c86f509092a160908a79828212ea53ac94b17de0d5a539c1470db60902538c6f50ef929b65c6893b128a2044535c6cf09210f764a283dd0ff129a64ed89dd0909299e4048958911b22345c24a5f8e7230ac3b4490593b6241252ec483107a046252bca5114a6124204cc09916f91ece5c087b30c4d295637d8aab153d241640587fe887f10fc48240d796fa0a5c06b4a4d854e0adc5cb4a3d806e05944a64a398ab2077c29f4a35970a00ec50f4a3385a60b2a518c13f0975289e226844b090528965bf84e1025a065c5e88198944706ec0df84889443024c1dd4a1f970a0b6c2708350943b0aac14781630505285e5bf8041037e0672469c6fb11a5205e01c817f1299104620889af17110e664188958871b0e341cc8a3e85bf0b7c40b8b84942323ac1c08b848b873d1479085c2941b3bfc7874a039db63bc2500cedb1dd927fe75e8ece93fb3a6475545b99d323aba2d0c5a10b71270e7098e2492d3384c71548b78b7e37f2459cde71bf922c66f38e028b6f16dc6ec44ed89da36d2457cd9b1b6922ae6cd8dae914f21c445b8e2690e3182c4598e148c1716fc4588dfe8b7f16fc4578de88b7f16dc4538dda8b6f16bc2df8dc48b5f13b42db8db08a3f12bc00985d10a3d13b62d784ed1b3900b6007800d094a0174327802c8c0f109c4e145cd95be182a2cdcb610c0d0aee5af8b26809b0aec02644158b3610521d1c59b0745043e2cd810e813b166c04e44d389a625a228ac4d31a5e14544388d408b5f) (q (ReplayFast.packedGroup 6 0xfdc16d80309a5f07bc67884ba9a5b3b847b98ef31eca3c146898ca8986f250461b8d2988022e12693c41f171e1d6a636c30b18d92a3e0e78a8e9a4b0acc15587689a472e2c489862c99172dfc2f38c8a9a0b1b3449e4cfb8a561552676c093042d245e48b8b8a9927204c3c6495197161824248882f12a1322e1158c2698df0ff45cb4279851609e2636c3f707d9317e62f8bfc97cf0b1c682498190e621d435b4971930225c47068e0f1c0a37e45f38df693a721d454a42c792ae0b1c34b49d185161aee0ed82828d37049435d41a987ce0cf41ba81a906e517262e4869a8b7717244e845a58b4a16ea2cfc59f1b9513f627e8dcc8d3731b44e945c198da3d62211c4231dfe3c4a2bbc5c10d3615dc75247db8b823a822e3c5c11d3d108e2118c6e8a0f3c5c2e341938bde064a14fc50717010a6e14d8b7f053e1f6c5be47e599261f925fec1f717f92bfe0fa8afe97e71654145817b151d2f2e18d83a517952e460fb8cfa94432e242b28a2090a321445c849f590ba27d23ffc9db0ffd2a1626784e109c62dfc37d8880943b164450e481782c22a1218cc319102d22fe45f8b848c432df41fd86208a3f003428f4b258aba2c925f4c1f917e5112e02d8be8859f112c16749e59232279253cc4ab191511262248a78986f30dc5c44009937e0022589cb131709134e20484d294eb1ccc36286f50d79241653a8b849203240448248af90e222ba334c63d0caa19a2078c0a301e1125e5c684e3092d1cbe3978cec982330445c14d2190ea21cc2424d1f95622f1a68ec4dd09b22e5a68dc22f09211e163c28b8a9a3320545c24d139e2a171a688c9ef13d214fa687c1791a1b017c4a64d0b851a0a145cb4497892e11e2684cb85156217b444a4a339466120a398c8fb0e61341e2f685ef06a134165e384909a032dfc2ef8b6c99ff1b2435e4cfd94a220bc5214cfb83e623e441a8bfc99f316442a14cf7963e24ca398c51b0e6133d629f894f19e11cc6588873105bd33ce5f9848499e3110c222848299df176c0984ced8c7e2332675c41f07dd2fce0fa81f10e5a2fca674c81515b12ec60788bb101e5104620889d099cf217c5c24be982ca2fa21e6c3cd1716237c5c44ce593422e22671c0f1176603d210dc06d00e2086a52ac9d715a62952670cf0119bf31bc7888422958b008400c8b830fe6028c5624cdd80c21d1a04bc07b012e086a66dc113090501f603a807d04353366010801917060ab43fa4c1796fa186460b869c99af1bec3e48cd50f75248e6de8dbf174a248a66ac7410e7e1212669c32b09210f3677d83cd1df9334669d81011a71332e03a8cca999f2c6c4994bfd9082202c4ac4a0d9d722ff475d45c3941a170a488c911171533365cb84f10382189a430c8730a151f3643087cc999701f410c4ca7970205ec6534cc98d0219fc3d44cc79342266a0d0cb7f03422ebc0cf4cc587ee2e22661c0ff0d4e2df2660c72f0caa2baa2becad30af932fe33b863b0e5e233265ec16b02de120a06dc0db16f92bfe2fa8afe99772dfc2f687db0e19053e0a7848880f3085c03c821c99732e0c6fb87791c02385a616cb7f0bda30b265bcf730ea532d64dd8b8a9967146c43989588fe709343f949b58ade07542a048cf9216243c24248cd921e19542d343ad919a233a167c3ad059e0c244da4cb180720d4246dce1d11b637dc7004caf8bbe04c2656c51505ee1242655cb7d134617b44ab4bed970a0d545f6894a8d732b5c3b486b90f5531d630f8c74991b32342bf4c8b895212245318c8a995331b47ab4ca789f61552652cbed077d328e322849099431a0433f8484992f2e2416c8c96993f029c3154a7982ee29e264ec0a70f55326e4dd862a99331d0c16fcb3116050b7616e82df1709325e5c483c317720ef264ac0610e4d32065c08c8119272e0402c84fb06de019437240998f8a192434b4095812a0262648c73716222c0a647c743165e2c0a646c9671715322e001849099132e145c682db02a1321e41a8958977f029c57549e593ca299a120cb83048a2efc12042f185e20bb2642cb8103662ec40da4c83852e085a640c0610fc931fe092847094cf216c5334c7d95622a7a63dc85b12b131e641787aa98ef0ad42aa49d993b231d65968b02977b27645de411d823a04cc25d4c3381de01bc07542bf84460e5415f4bbd965a1a14581462587f60eac59a42d5961e189416d8b8c817b085c05e821a81fb2e1416a835881f703ec07e8b96826f047409b84ba96db2dfc3688aab0e191ca62ab872896d30b5c2374b418ab22da24e7c55b0775238e25c84908f1b2e243c6893e8b5716ac4718bbc8b572e344718f6713f630cc5a045018b5636ac5c08b7f1b2e2e8c2808db31b8d25764718b4090cb238c43244118822273a2e1cb6d0822170a2e5c8e30b95108e208842290e316ac4ae45a18d3616822ddc69b0b7513ae2d584eb10e238aa2e0c69b0b81264e34d89928b3f16ac2cf4c738b561402276c4eb0b5613b227ec5ab09f922de2d584eb116d182e2d584eb0c15229e2d584eb114d31c627585ab10e238922d7c5ab09d616ba264c5ab09d613222dfc5ab09d616fc701496f801625ba477c8e311dd1dee471877a8ea7238c3a949d396da274a4e8cb6d13a1171e20885c68b93104478d85c898df2db47a34c6d96da3d22170c6750cf2121216fc2df05c2) (ReplayFast.packedGroup 6 0xac44684e5d8c1219144024e398cfa38e272dc40d13420f9a1ccc80b13c20e6272cc80b073139063248e408243077c0904d6591f63592712c8f71c491bc610182070de1395e40a87fa9ba32e344098dd09cab324c6514e5390161fea419c7490e962084361883318bd394670682671c1d33be2fd850b19de1212378ca5714921bc441686d90921048609084ba9c9f275c726cb390af92b7e1d38ade911b2c4c2f4888c9c7f12dc2484dfb8aea37d2027c8fb106a27d2012c025009d2986114869494b7296c5308b989beb38fc2424de18d5a12426e9c94d0c1d086e4dd821a917722ec38d454b8a9615a42a24d039aae08624ffc55d161a11c22d5cdfb0b5516de6e98d030b6d25766fd895c87570eac4ff44eb9a06374c27549ab875626aa3aac3ab0ea913b668184ec916f340c6e988b68c17340c6e9860a914f340c6e988a698e3340c6e98c708b5f340c2d744c99a0613223cacdd30f2916fe6e98d030b7d25be6e9896e8017374c0058de11be91b766fd86dc8e3737ec38d4e4b87563b426efcdd31bbd37766e98ddc9c930eac7694e47970213ea722c50b153d37367218b851b9a0d62721c9ad0be21a5a720c9ad15b538964358e2495232a4454687ba9c7f1ea436d8a3e87b30924304849107b2250a71ecb3913ae2f8641b8a48809f013c4a645478a8e2f8429f4e3b967634d232dc65b07c538e620f83e29b9b10346e64e37883e0f8a59ec773167900ee01d802c9c6b028c0764123824612ea719c03b005938c601d8d829c5704b42ac84709c4f04d425d4e2593422d6c33e8c1e9c432d6c33e87ba9c3f183c29f4ac7970a0ffc5634e1d8f2637da709ce191bc622ca6b3ce131acd385655586fb1529384e58680931711097e12f8b9692d325a42d24e0b96fe010c7054e11825e11221a7cbf5069d382e5bf812309c20662704caab10f9380e55489df152937fe5c284e1069d37f65068ea89bf72e2c7db8b3b1f710eae76583ab1d962e2c47f8ecc87572e241d58ecc91b7381c46d4df3903a30cc20d8421167d37a630c8c190c0916b620f875a84db2e142d6826d188a226a133c26704c612226f3c169170137960918a309bab2e2447b89a11281374e6e981dd1ba9318e5c18df91c0a318a6edc557074e14fa394c58d074e1ca26cdcd9b0a792f2623c8bc908e9376601984889baf0ffc6dd4bed80820dfc5f6486d99523d92433c86710da1212658c40b196137465c68a51127513e65c682db09f102463fb80909b9f270c2d040498bde01245bf4dcd80921a5a10fc2db06b102463f984890122087a6e5c2ad15d1371651181290339370e0ba81790c1d370620f83e69b77107c1f54c519a0634ac5fc85ae92a72e2c3d58c5112a5256624288cf12b136e61da83e29b6f13ec186836a998b245c48688fb198a0faa08cc125023136d627d831f06d536c64d1840d07d936be3f982469b23340c6c84dad95d22dfa6d4c5c71d61369e5c489ad0c9221126d2c557087a1ca45f0854698f7242c63d4b95971a13445ca4da387f60fa26d0c7b11c45367e42e8863090936765c68aa91275366e60385429b331ccc39a848484bb173c12e8c20989f2e244228c4f127d364e09582189b2334ac264487d9536312c54c42798b2209e243dc87b10fa1a5a6c7c6ff0d7931065228c41148d36360bb817f0c1d0fd620c83f507cd362e017803506a900a6015802906a9362607b8101182d31be1f98c6e9b0f169470b8e289a972e3421b88c48503073c1404abf824611c203dc3bb00f60f0a2d2cd4b0b4916866a585a08b63352c2d849839a96260a2b9cd4b0ae5138e55f84e3170927ee4f48ad3153916ae7af85c11eca16ac4fd8f5312ba3d3c3f58f72909321545c283a707ee21226c2c2ab04ed360e02d894c9b032e2c309857c8aa715342a981c09aff154c2d142df921a0b7a6bec237046215526bdc289151d35e65c284d709a22f1c2f68b7e9aef2df44d685ed0d2d35d60308b709ae704b41448b870116085a4f1c9e319fd35c65c6812b093a11da6b7c8df1dd52e7e70d88db0ef22e7a6b6cb850c3a22342f58b129ad7159410b4d678aba2c3c10b4c5397162ce432a8d34925724ac6298d669ad336f43928dbe99a72d84669893c925724bc49585b29acf24bc49587f889af135c55f8b849a933db47b78a651a91132e75c8ebb09960e126b2cb0d13b11f2e101820715c51efe3df87cb1731328e6518b889ac700142484d61971618244a886530b51357e126821c9abb087410c829b012a1a5a05fc0bf08f1328e651860c99272e244b08c9299b3028c66c4d5b814e1d9a6accb59191d355e128824b172d355600b80110c1d354e0be876c9767028c671413d9706093409e82408e7b0dd45d983708e771cec39e84849aa33ae440c8eba9a9f140c030836a97d72fac5c64d4d8db61af2273c2ad15d112b614f84ad1535138e27184e7171a2aac5bf46a996fa1aac2f486948d471a8c354875e9a9738dc14d8e3489fb13f46d58db29a933db453c8f6e956f19e455b4b63874e2d8a6a3c5b318a61fe26a2c28902e224b26a1c2590921350616c846e97e32dfc3e18b6c82e705cc5f84d3f80c2107c1b541c1838206f45cb4d3d93be1b0c5814d378c7a169a69acb8b0c5631344a9421b884e0f8a061c4890fe6024403ec07d012e086c0614d33953a30bc5494d31970a)))) (q (q (ReplayFast.packedGroup 6 0x260416f4cb38cf2078c67744019342100262fc017002634ba4c9c015001a35ca4c1c1f303f2317a360c1f303ee32ca34dc9ed0e661b0213cc1db04f110ee21d81d70d3515de4c185768ae715cc2bb46dd9306264a2dac6dd0b6926ae72489aa9bbf39247714ddd9c923b822cfc59f1bbd13f627e8dde8b6338bc2d84dc99b9237721ecc3d9171134f65ab8d3c8c3b18745c24e519ca22e226f2cad31bc9390e47c8e5897db2fb45c245ad8cfa16b2658ccb1170939067218b7c8f9708243e54d818ade36026bcc9bb084e01841b7492b92562e326a2c4cf1af12ff62ca8d4497bf07cc5fe4aff83c62bfa21ac43502ce13445ef4bf3839e2fca43bc32310ed07a622281e885431604150472d93ba1cb26f4ce4117112f2e6f48b7c84db08bc13644ad89c612b20c9c12f032510e621c8bca93eb241c4fa4b7b8e7e277436d8a708b2f018c2cb45fd80c62dec2fe458b80c6162a79ec1f503e21ea201dc16f00753cee3d48ec088eb11d45c64da3874e368a154c0fb05522e5a79cc1e1010e085a79bc0870e2523962ae855911ca2e3279ac0ff056603ba799c3a707f62cd2798cd2703d60e9c6938b35014a0edc4a748a196fa1a543e588a0925b0a2465e892c94b7296c7b74edf96fa26b404c85e11b3106c60d88d26875727f41d58ede9e5f07543658f1685c7156429f42cb85c60b2a796c5ff01dd3cae05280ea9e5338d42444f278d9638c618a8e309e4b022c4114f238db63932041c09f01053c864d88cce9baf31045248b3b0ec135ee0b18d7a98e305940b084828b4331c42d042438486091c0a38d8098070c2c1ff8dd718063702718c1651c6137366e68b7c9d9b3b347b64f1f918e16a271ac1011c693c765ad886b152507fe5c181d503fe0912419cb5710663592365c3b31e39100620086cb1cb53c763078cf103d137366e683549e37385c4b440298052362c3ae41b1814a06c21c8c3910fe5067e3048a57033e1242696c6c31ac925764ea8ec312ba39246964f1996ae35922bdc3a70af51696401894289d713ac2d2409981322df2622c89b188a224a78bc5591e2b33c429f47e38b9a1f8a140c28905013c4e0a183729e2319dc33d848484ff0a240ed827e98f32ce459e860918f13c3e7af8b8d1e9a1fac74c4b4993aa2d22785c2eb1a693b066cf8e8309091f5e4d68aad0fad395e67885469c5733c47154e4b92ca250a705c795116116ae7778f050b55372e185883e8faf1f5c67b4bc5874e31b2409c59110252eae4eb8b8c9027079c6e5419f905e204c427419d833e2eac0ce45018a0237725d4cec11c9523765bf828f02d6382a38dc67f1a4116f65d48e568aa334ec0838d388a1f1dec2e586dd11ba16f438d850e89bf2e3423c8bc508e50a8626f85510541168e15882828543100c15085a2947b11146788b8f14792b965c68b2115c93a9e0848ea69e131ea44794eff9a6e121277cc4b909953bde4eb887c9387270c2d0488f9eda3dbc3af84ab0952223a528c0411bfd20b6528882d149107a60b081e894d729ac4234ef1856a03aa776c1e70b22366a06ec2090406081c06e4e8f8b823d922cec0630b39301e6788dda93873af44e1472d8e5a3a3a23ac475180e11ba53cce97170a3aa44708e848837106c34b4a6594ca29e268dc6971a361862775cead1d7d32e665c87931c2d3b9e25c84889c5b38b42d84ee586d21e3276dcb8500863a0276ac065029d371e6e38ddc98ab2a5c62a8a9281fb0de407e4ebf9d7e392a714ce171c510e461c88d569da7077c0f084828c3b26b430e4ed183c22e3a714cead1c52169474d4ecf953230c454e484d90aa2132766c88d1edd16ae6898f010b551bce36c8a530d9e1dcc3794ecb939a3c142088d131d313b260a381b6830b06140af4ec78f2a37b22d5ccdf0b553af63ca88b29d77172c75cc8dd0e350d361a68e949d6f3afc72bce4b1db939465868e569b3b20546ce41a196fe0a240b181a09c2739440028cac997337b46fb8cb91c02384a75acb0d16053abe71485a48107020c4a74eab970a01041bf83549d4f042c5cb4baf975e2e124b6c9d712d90d5e5c2830b18de30841ab4ea58aea0dca751c88f14ad3a865d48e4a975f0d645d783569d3f2e342ac812d09c233c423848a7914e168274cc9d519522d265a4895c9d2711146788c431c61397e14481db1cbd223625484ab0911187630e888c9d2317a444b484d93ae21345698c3112d92136569884c9d1f1b6c67f431980b60c626f2c9e916ae31f637d8c7c85530aa407746c18d821b5c6c741e983d237922fcc59b0bf131fe145892c963f2e342ac8c7e96332c7c58c8b989d1b183c1f14e8b91c23a52715ce2b17193a264f48b57165a3242743c5690a9e1512572cae517193a164fe83aa9d07201c6434e81970a0ffc1a84e7f902628a261bc3e70eb630da6d2c3a71b4939ce4178e729cfb1b1c4104e7b84b21a5273cc0a3091139de09284ba905320a45db4c7d90aa31f273acb7f0bda2ac43764bc997922e32739ca63148139c640a884498772e2c4b28c3a9cc31d04730430196fe294c3668c4106021462737c67d0d151bc661586f0883708bc30c43f388360fcc1f34e6d90160b825d4cea9170a3a5c4708ba89cd712d44108e698cf20b842fa8e589ccf10344d083e49ccb268434b4ae595ca2032731c8210731398632a8d369cbf) (q (ReplayFast.packedGroup 6 0x12421c3c7f3070e355a0b9c173090529de5c5896516fa26845c588f71706075427d84b70c8a305c160893d8b52109c6bc89bb1b6e173c2ba89530c261fba48fc7c30da224f2460cb8d0d9a294c42348079a5e0c6212dc6470ead060e0c1825a8f23191c5f04319894a0c647d08b7c84e709cc5c246e7970a1bb440c88968da70ad448f4449805a206a17ccb5b05f110a65be8b851aee17b465586450dda1c3c5e38d4287333b4c17142f996ae107c030831f0b262e2c17c89ef087a11445c68f8f0eb636e41f38d8d0c1e2aac2528d830bde3eec5be87c91cb61c8c22486f10676325437d8a8d073210a43864449971a2e1440a86df1126392c7cc8fb885f32e2c2c98a771f6a0ec46c683b3151a2a2453f817716fa1e442248b7d0f920c7c2c98a89151a13ec6c684c714ee1bec20f80610f460f9c72d82f919d20d2419c8d830cae183c25a8e6885f32e3456e84cf170a17b473a8659112a2c8c40382f30c8a0b8434a86e705820be2224cb7d0f920c7c2c98a8d09f636342638a770df6107c03083e71cb630ec5be87c9063e164c1d88a7f15122a3427d8d8d098e0e9c1da8a770df6107c03088c119d23e4426783490672360c32b860f073212d476984491c223ec43698485065618f47174c3b971a2b742678b851aee39d43228b228f23351427d831f17163ddc3e48d8d098e0ed420f80610cea19e41f38e5b0f222e4467482e1069212d461d4791971a2b742678b850f2217b47608b8305fa28fc309866a9a8b2df43e4831f0b262a3427d84c714ee1bec20f83e71cb635145be87c9063e164c5a98a89169a2a3427d84c714ee107c0308db519d23e7c5c184cf0692211c6c18d6c9a8b2e3456e84cf1a8a2e146bb85ed1cea191434c8d430e1d3eee2f784fb063e2e2c7bb8b8d083e01846018405019a2e143ae881517061b7c4498f99180a3ee640c87269f6f2e144d68ce89adb04bc52e4ce999d22e123c8cb8517162ce46028a3f0db235b439388190f2130ee6c1860e980b2e2c59c8c3a96472e146028791913a2c8c3c84fb5863e164c20f83e294231f245c58b391f4230ec2ef86ed033e12446b08a11115a32527bbc575106e34fa460cb7d184e179c4608a8d1eed36d659c8b7d0f922d3453f8b531f3e38f452485751b693ece1c0836e9f63211c09784490976051c6204137826e38ce17384888dd72e3452b89451ba21baa4f3ccd3128901f63f9807d091107465c286ed1c6504660e881188cdb2e3455e86c713ce19b27d7c17b0b2a131a7d6c1c70911180615a86009f5701641b745b3971a1b342d9832b0e2d3ea606780bc9f4f047c0998c5e84ab0954610472f8cfe1cba7c9c0b901823212538c06b01d509960a3855484c31af4538812f08ed060e1328261091105760ae818302bd205e5c182b51f25077e0ef88169f4704ec0dc4fa196f609a42424c278bce1a6412c8c269f3f2ad43f68645182d3e761348b391be930d60bd84c68ecb1d943b38c35170502060f080809f371a0433f8f4a968b0c7c5a24f99971a1b3452989489c2312942ef860f1c221c327cbcb5b1a42266a45fc8bf108101f6046807c8ff32c843fc4f958aea20dc1b84f93970615bc0a2823c98cb2e0c2b78c649f2313544604f8b8c3e321a796c0b51e5905de2c78f8a828305dc0ef81411ced2ece07b8bb29f1b0a54110473d8bb2353235fc24d1f19052636b86be822b04540a4873c9e570c64241417f82fe05dc79584829f1f107c1f14f8d82561fa27c5c17b0562274279ec8551c8b2aa44eb8e4493e33cf46c0485193e2214270bce170b613e264318f089c5738ac5c64f098a163c227c3c4e309c22eac7674c2b93de2a4a522ca49185629122cec5f90b393e1610086cf17c103764eb80dc9f071ed43dc8a9298132df433c8c089f032dfc72c8b809eff029c52fca5f1705369e2f4895698a32df468b8c50989b31346d34ec39d8626aa7becdcf0ef2180a7bcc603116e1de46e74f7789ae135468ccd191129227e40a889e9ed7107c4654f6987fe0f9230ecb8510aa1872775cea911c23baa425cd9f10950f8614b83e0987b18cc61e87aa9ec71f147104f5d83de3d027adc61f1ab13d662ae8b110a8d251e4a38a568a0f3c04283428185560a0228ac51511453d5e3ed8eb09df33be46a84f51800618220f5c1eb0e252bf64b28afc9e9729a453384849c9719147254f499a761f9c69c49478c8a25944a34e339032224a3fcc48514d21b243fc4d2f9016321a563cb8506262b1a5f0c72b167a1d5a2e2cb2d17c116d62da85c48de338cc69740dd8de203727a3c1db0512168a7a2c63d0ff530265be89ad0bc2026229ec6470ca619ca246cadf18121ba2243c48d090e14f27a1cc090a7d390e1858cea93c327847214f41851e058c2d14f3f899222aa771cec31bb93b861d383f707c9185e30786168dd30e9c3744e6396423952730c1ef11a109fe0b1827e9cbf2dfc5c08e5982c6397a46cce9511b132e66f18deb116232e246cc5b91d7e2ea446c8ea913f9143e7b8850e936b10dc2ac89b48c07378c3058dcf1c3a16822b3c12f08e90e5e0f586028723159c2a7854084bb355c1cb839084b7097412d8c208feb028c3fa4e498dfe398c285460397060ad43014e2f8c1220126b9c20503f6328a134c6751cc1097e7068e0f04d2097a697c41f19df183c46542df96aa) (ReplayFast.packedGroup 6 0xdfc5284abf9012321a28acf790a2a373a08acb85022a0de4058464d971a122416b864c8f8314342ec83170f82099a55dcc9f01e92a367818cde8fa30ad45d947c180061f02341c03f0fe50b4e16984708737106c341439381623732032c0650fa10976126824f04ba0e4c1cd848887070e0c6ab4a89852e33b209dcb811446122409d8c8482e70c740b94a83957e2e320a8c07b02a129fe587890d13b1037e33e8b7d052e02f406f848885270a4c10e481f971a04b440f46d3970213ec03086d294ef0a7c295836b14bb2fd41b648e7970a205438ccb8515521c622b1cc571529135e26b88e70ac5296e241864f14ab319c6864a11971232941de49af9bd6318c7038b9e80eb01b4079807f00ea0ef2036c06d00e60ef24b4cb7d0c92268430c493d89d238220e3c1c7170124ae191885f0eb524864d78d2880bb120c02e8c3291e301ac1f148eb9b3a2e32474c3230616380c5c248c187f633aa45fc7350b4d22b65558a94907f156421b853e9037107c6ba4807814e18ca2d0cdf90b411f9652d8f6c8f2b0294778419d833a2dfa3a0c087082d1cfe5be89ad0e4513365be864509991c5e32885a68d73029c35c4405880a303a2b0cdbd1b7e2e042b08fac8dd72dfc0968299032d02ee05380ea816702cc05d8c8483332dfc14d812d0331072e0e5870e87c30f845bf46e7971620dc71d46e5863e16b230ec28b039e308a309c99f199d13ae6c888711b66371c45587951972378c30584eb1c3a25a202bc0190036007402b45ef9b3e2f7c2424033863e00ca289cb111eb5135e3bb88e90ac50b9e5c28abd1a3106e60dc82e706d913365be89ad0bda1a52227c12b093a11ca214c6bf00f9033609580cd08dd105e0968c82873f17b4387438f881a0f920c6c18d1a0d060e2e781831b250e162c68b44828303bc0a085fe83730e3c1c2404b8bea3cea019c033009605dc5be87c90cfa05ec37d8b7d134210f427d858f15ba131c26b84cf19ce10a205fc0bf08e105061cf8c94819b030405c81b8809b187c6a6404b806610f427d858d0df605ec26384cf170a012c2c6817b00c22d146e0841f0762337406680cf129a113a025cb7d0f9217b42c68b7d009a2e2c1d383b107660ed420f84fb087a131c2678b8515ba198409789ad099a135c20b841f09f610f42c684c7099a133c56e81411f1e0ddc1d3804a882f3ddc20b8b8b170a39d44d68c050c3a3254373886310ba2a0c7ce44179706012c52e404d883e0f8a025ccdd07ce014c6c181590826012c0268416889f0ac4730444986de0e7e08b836a84cb0acc13243778c1e3e3a1a4cb610dd50cae5c68aab13ae230218cc755138100ce2c6803285f31d0c6b2413795763c82019c03317062e2c0bb8b7d0f920cac5c681370632018415a82f913de113c1bb841f02fe03ac200875d1556029c05288c1103600b42f78699058e1ab4248819f115a0e7a17ccb8d13ae05dc5be813705f20cac3e48b8b00662e3418c86fb06923e446138aab1182182420f8b83056a018452a88b90b52029c0754377876a23dc7c7434991ee107c6dc43198f920be427d867d0cea38e420f8d8d07660ec41f38aab0fca114440d86f1005a17bc37d8a551cfa1c3209bc03302ee2df43e4832b171a112418c841f192a0dfc1c08379026e2aac4f78b83056a01840ea87f314ee2e2c47b8b7d13422e34460819f0bce1a6456786970d5a38d404a80ed0912029c3f787170a260d24495413780662e0c15a832b171605dc5be84490632268420f8c9506f20dfc0308db70aea0e0447b87c9171a1bec5558f91184e04dc25c88c10dda173c2ef8e35067e29a21a4c12f04310cfe31e8c1686330cac18c8451067d0c66195817716fa11240198b830f922e3427d86fb15563e446138061083e0ad469f87270aea0dfc1c083790632107c6dc4319826e275c4604137970607543f98b8b0c12067c25b84890fde18dc3098c9c823b1fbc2e7403382ee2df41958b8d023a16345c58e25171600cc4f7845116f63e3c1da860f04d220844034033971613ec0ed8061083e0c64159817b194e1b94263883f028e0ce41a488cb0e8e30cc1bb8d8307660ec40198483026e393a18cc6fb06321f2417c87bb0e821cfc4108a54823b16345c6811d13de0cac0bb8451067e2df42248061083e36dc2ba8b8b16fa268420f806111ee09a45bd87c9117e262c6978fa11516177c4ab817b1e8e1d1c3568aab142122fe5c588f71f2d0c6627d867d1c72107c1da8d8d07660ec41f387e513de206c403886906311f9633c8675098e21041a48d831cd6120a19fc0611f1e107c3938d8d0c1e0f9c19d802c823b0cac0bb8b7d08922e2c19f811d056605ec030841f18661f9219fc32b09f622fc7d7411d91ee09a427d87c9186a268417c86fb03b61eec0bd873f1f2e109c6bc806105620ce419f802d186633ac2e7811d0c1d22fe20f883f06723252224c4fb0cfa018420f8e390e4e0f9c6c683b306720cec22484c68e2f2e0c0ea8b8b09f624f236fc3ff0c1e33aa0c1c37906fe060a32dc2b9008d16ce173837906ed0cae0bb8b8b170a2df44d68b8d157a20542f686df112616cc3e48723083e163464a86fb0cb620643668717065622fc423465b96fa0b1c2d68e4a8b672df44d687c90bda1c8c5c68abd102a23fc47c8a8b083e163464a865b11d623c432289210b66))) (q (q (ReplayFast.packedGroup 6 0x1f6c758899d18361d546ee8ef3139a10444ea8f051a2632a47b28f730ea61dec2da8eb90b963dc47b08f5319be3c047cc8eee9f0f1f147c34fb9895a0dba66cccd917053c861748d4e8f9f2d343e78f209f6b2dfc7d8c7c91f610b361668b7e9f631bec7104faf89222cf4329876e8d2332fc2858f628d1f1a4434788049f3b1b6452989d714850d3e1a78f9c8e172dfc2f6870a9a0b2dfc55586fb0f92341237ac3f701fa1bd238ec1c30e3a2dfa4edc4850f9a276a7d5c5cf0a063eac60e4fad967237d61348df48343008c00f8b7f024e288c0d04fa786de0a7c5244fa18ada3e7e28280469f2b290c14f8f949f3b138c61d835098532a4c14f8554927724ec61489489f333a6c7cc472d90be2aa42b1423d8dfe1cb2038c23d048a01c45114c83990633fa67dc29f19f53e667758edc8c6f093431b40c386f20dfc0614f91904238ba6afc12b1abd3e2e5698f1c9b3b0c2c6ce4d6b825e35aa32ec9ad0cb93e1e3218bca985b2af43688c2c9e0709cc248488995623c0a443c889110e1c326e6c12f025a198210fcb8505b60d6410f8dcc9f0b138c2678a9a8a8b2cec5968544943f2e142058043143d030626784fb098d02e606080b90369389e2678e47098d0b362f6870c85970b34165432991f623fc171411f823e389a098c87502610c1e18383290ead3de642f8e02830f06bc0c38554903f2e34168881e9eb712547af4f4796762cb46cd4b3f971a10dc59f84769e87178c1734f3d91f618945c44b2b80662caa29ecb3d0c1214f42484f3b8a161ed431f88fd0caa22fa79bc9eb12313c0e42f8ec09bb303046ec4ef196762ce42a281e717052ed659c88371481295601c8a54836b2e040da8bb5036d3b560ea87e89d831bec5ad85629d133ad437b8e8910ea158a75ac9eb10e62a72744c6f70f5221f271fcba51c7e15825d6c1db17593a0e37d84e91b0a2e0273ecad310422a62418c4851062256261ecc3d171507b65bf8b8d0da22aac1ee86f713cd048e0f6812299331a1464c49db919e276a591c093164539ae042809f129d39a61898fae9cc30a7c51f4e4f828e30423b5cb830db635343a7876a87bb2e343688aab07b9392e1d38b88983b3074244476d98ce1db25d5c4e30ac62a7c2678baa9c772b4c2e24b6780662d9c5bf4e2f93d238765698a92981b27a45698c0c9c230c142484e0981761d9a6dfcb311b7d278643489e09c0f3d0c2a14dbf91f6277c75a4d29971a10dc5c68489103a34a25f5c55d0aae2faa44fc9ad0bda2af444f4d738d461f926a1cb7f15161c3235dc2890d7534f634c82c71a8534365ab851b1725333e0198b7e913b0e9c4604899970a226444e457f80922e12251c251094615fa5cec297173932ce5bf812903760672639c05109052fb65c68d7117de113a59dcb3b17150bde3c982f717052f662f687c90d4102ce7c980b308dd25b6595896c8deb1fdc5f6459f8b3e36f427e8c731b2e36545ec8dbe88272e2449084128b132e14024858886930d245bf42618dea098263ccc791715309e6868b8c8dbf0c2c36f45e5984e2dfa121c5e504852d060ea8b408dab07d436a4a5580222952026c1f1009909ce1398b7e841308247c241f783ee3e2a62fc1f319652f7e0fc8cce956f078c55b48e9863e23a20ccc7c90331276e4ed8abe94ef2b4c53b444f889e2e325b9c00f1f4d2d9e1868f9089ab13547c34b4396e62e3258dce4b171128b61038d7291cb156c472491991f23a0a483c8fb1d1122d60078c5e875f0ebc5ef4441864622d205dc2b30175046622081188fb30c845b341378fb204da428c90710a1074e0e98f3684d323f413446c192321b02515cb431df5260e00e80190ac125b66a982ab163523ae4f48b8d1c0625b4586870111d628ac51689831a793736271856295732b2c55c4dbb944606726d6cad31e792c6e54c8f1d155636b2471c8e30bfd1c5e5c6812d163518d631a87169637138446448d991b22e1258acb1516362e626dbc29f153535b66b68b889b6b3e7c5be4daf853e0dba6cec5cf06eb0dcc5da83749aef12b41ba4d6d8ab607545c4809307760efc05e814b00f9351614d87c904f9350616e84de80bb107c02e4d2f887a2b723f1cb7f156217b438347e18fc21f8c2c54ccf96fe1bdc5588cce87f31c9438741c187f20fc40e04d2985b2137a686c88d1a8212225a1cefd079a2d0a5f6c28917da030a676c16716fd28865c482db1441339e18f8ce691532e0415888a899d32dfc3e98b6c99cf13ec69f4ccf8d8a30b260cc595183132e620f80611865306618f8e3697a715941694b9b97120fec04483ba8dab1b545cd4899983222620e5c1bf03952ade431850b156d08760ea8d5704390f864f48bd2832f2dfc14b812d07c22f440cb45638ac62a5a655c265194f2f440d74ca593de10f45698b78993b2e2c59c86531a6932161fd8dba9907051c2aa4c3b95562aa45bf8043170930d633e80d694bb140c0308a5d1a9d308e4ef8e14981f01ec76a83c297c336bc5c14bdf811207aa45ac575116a0daa10fcb85099e087a3bbcb830eee1cac52f4b938df62e4a5e9cb5515a621ac69947f7839e0a243fb4ac195822f4a5d9c1cf0ab233c42c88e1f1463073c0ba8125146103d607a80ef1716029c2138b31121a18aa5cfc28b0ab6076c6764b2383b6156c05e496b92d625cc5cc4a51970a) (ReplayFast.packedGroup 6 0x2242c88013001a05341d9804d17122e2c0aa859101120ecc5a2415591f6005400689e916ae2e4c4758b7f0ab23b4c7f1414d970a18441854089802a0034769808701120ecc389414180c21e5206fc20503f63582044c98f0112029c1d98080811312bc340861f171601345c488fb170635642ae8b5903ca324417c8b8d1fca2dfc5848743002a00347698d230b5232845458b810db618e4019864b0ece1dfc47687df118d013616a861b13d2022400680130ba216442578015171607941d78b830e8613942138da30d0224344de89b71ab22fac4dd897d01be2e2c2728591084e368c0f2890d075e2e0c3a18beb13d2356434082d50c362d5c2578a7f171a10f40268b571716109c6d183af17061d0c53f8b8d087a27a44868d5916162c1c4838beb0112003400985d1106a07dc16e83bb077a103c0aa840b170a050400a800d03dd050628f8549014e05b47f087ab170212f43c1850d09f601840c082a905723cb2026c50b19421b6c026819d0e9e356a06fc0811da6020c0538b810282142c37d883503ee2dfc3d582dd126e037c1e583bc828307945c5890d17061d0c5f589e91ab21a045ab83db00c213ec5c1874313d21b6c026864b0ece04bc2ec82b31512098c0a080ef16fe12c426085ff16f605321edcca1106a07dc3d582dd126e11a41ed83bb077a102c4ba850d170a037c3c18b7f15621efc13988e319b9139600680130ba21394053808089cb16447998b8103ca0b5430d8b8b121a18ac272857519cd06765c68b830e8627a437f804d17d21dac0978b7f056613446718b8108e211dc07b816705b237640ce47c18d36121216acb5713d2022400680130ba216442578b8b03ca0c8c5b1890d10be2624690886103b62e143a4851f075e102c5f58b03014e2e0c16a85a90db6013449887670f82284230dcb5713d2003400985d1171607941d78b830e8630d448388fb05f2351c5c6855d126202047f280a70c362dfc3d58427172634cc2ba8a77170930d61d78b830e862d5c4f48089001a004c2e884af171607946428681121a35645f588d716fe30d400680130ba2079464283af17061d0c5c5890d17d60b745cd4c3583ee142c242804d186a14ac5c68fe5083e38227f2c015001a3b4c3a04e0997061b6c3b5874f1c1132162c88f32988b0c8c6424127988a2e1201eca89052e049c24485ff00793f8e4838741010e208c5c682f91705235e5c48b9318462e145c6840b11ad23b655288ec9fc32e0c4de89b70c2a3de63ee8776986b2d5c5bd8f7916fe30d45c24eeb971a0c845c78cf1150539c6187864f19e22c7a672cbfb1679329e7c984ab093a0a7c52241e5965a2e2a0a6c261029a11c2050c08501420ea40f2894e989f17445704ac79702140c0a28c77056a01846534845964239c21f6c845189e10141f6466785ba205456341f783f21a140fb4045808a010c38642bd857a199a339c6470eea2594339426d970a17a4136869497532df42f682c6941b3bac5068ebe805700ac01a875c922321ac48883a719ca266a4fecebf175237f44fe4fdf87fe33aa27fc42509fe011a709cdcf130635a47094a219712102c5104c77970201842818c769d3f2e3400a8e9e83c32e340f08ed31d3f0b4474f485793ae215a3decb8901161ef26a1cb0f1c0d226e1df83bd080a0b7444d4be5861a05ec060490396fa19f404c45139206144a34ecbe50d39078e5bf81f303c62af42f18d429fbb107c1d383ee8f072b2c5518a9e84a71e0c1298b8292ef3bec4bb8efc9fb72dfc55585189fb3029c40d4fd7876a23ec29f4fd5970a26b44a24fd38b2235ea745cca70aa9185e513861686d73aa44ce89a91d16171a08bc29f15a614ac3d9836b17020dbc08b8a2281c32e241fd83a701c135b60b18bd681c32e246b6809301f200f601e80e09fa334fc08b836e9f9f0ffc1858dc08cc7058c3314fcd8b2a2f6a790c41f1e413f2e673831f083e018408b87269f9326bc7164a2f9702058c5174fc796fa19f468f479d955220243ce4fc598ce36127e1c46308d63a027e0c40516693ac65c28b7d0bda1f247db873f1b3d326e5178b8092b3268469e4583906a2562272cb8b106e326a226c4e10df62dfa148c2910b0613946bf41df889a077a70ec3fb07c9269e29f89ef087a38724cec99d134e37f47584fad90aa20dc79b8fac9f7f09a40254ee7883e386a455cd9111551cf61d3873c9d1b1f143248b21041139962c08587172d33be7188cee9c372e3c3ec8e8c88bf018420f80ea833b116c22f819c98ef2e040a28c76998f23dc663455199a2154477388a2983336cc6e3493b92762e3219fcb7d134219dc19f4917922e243460c473d971e321231cc6390e7934a653f8b8a80470084011801d171a155c6944d47965a23ec5814d1f9cca2df2630cd4717192f9e5218c57148125165c285ed1a3d1e3e5c2885f16fe2e145588be68f132e34367832d0f1e1e2463089449c0b381470d439f95620e7a7dec5511c250d3e554834e97cf2df45c289a30bda39d41398be6827722a409d4e3f9ad238fa7ddcb5718453e664d086a18c921a827b2c0650c4d3ae652b8a448d6b2aac35a4e4595561bba66fc85f1c89306e14f84fb0ddd28be09c81bb03690d3e61d84e3069e2e124f1c50b16b62e344eb8aab0da2385443e89d3128a34845178d9913c5273677485cb9d52)) (q (ReplayFast.packedGroup 6 0xce41bc83330fe627fc04e812f00de29cc35e410f96fa182449786ad0bce1a52086c0a7159102ae5ab8b8916fa12dc5168b1b0c8a1a9c58682dd0d2a13345c28049013a0d542568a8506dd02762e78339017d026e04d82b11701026e5c18743001a2df433e804f1c720ecc29d851d0a6e107c04484050b5a2e245c58721022a038461286790cea079407780eb1866056405380a901562e0404e810f0222026c5ab8bff021a241c5ab8b8117061d0c30f88f30096373414f8ad30db608641b78fd102921d9a086cb85021a2e0c36d87a50cc9043624288350f56182449780030d5a1a5408685e70092039c5124149806a099a027c0e1001a2df433e841f0cea19e430f81e506460c7c190831b06162e045c28b570ab2018415888f31c062a5471780eb15a2138c55680a7009e121425a8483014a2e0c36d87a50cc9013e0538323063e2d5c1858b8517262dfc55c8b8b106a244c0278d23190e1eac5c4842b0c0e0b741d389c51dd60aec052806717060ef4647897312d63de4592411581c200345be867d083e19d433c861f184a2e2c0f2811516ae15640a4832311d20c8418d830b15262a547178b81170a2b4429584e3056239d455680eb014e055441a8913009e348c64387ab171210ac30382dd074e271477582bb014a019c5c183bd0e86323c4b984f7164905260f28b8b022a00345be841f0cea19e42d68e39171205445c08b570972107c30f8061056203ac61980a7029207e441a804f1f222e142e78fab1f4d05265ab861f090a1b0c25a86d702921af43078b7f062e05947188767170a045c7844155814e187c24286c3096a1b5c35e8483062e02943b3415196ae12e430f8327060a2e0403082b1186605540fc8835009e3e445c285cf1f5605420aac4850d86363a0a8ce6106dd0456070800d16fa1b9418f843d171204445c040e1971a00345be8b8b16ae23a42d68b890f5e359201bcac51f5500365c580370b1a05445c680e1001a3ccc5c48b571ac900360a88b8d006e00345c5890d02aa0c3418e8b85096a04520aac0370b1a03840a88b8d17162d646b28b891139045665088351f3503863a18b830e6e1d243a58151171a00dc2c6800d022a038400086d302e5038614b84851942088c1068c0301c20c7c20f8b851552249468c411596021d243a58151171a00dc2c68b7f022a1d0c5c181dd02a22e3401b858d171620d40aa816d1e660c344f28b8482db00dc2c6815103ba1d0c5c18155171620d40008b8d001a2d8c4f28b8517021b4c7954115890a32841118f3318060c7c20f8b89170a249408a415596fe2e245958b8082a300dc2c6831f087a2e04088889d171104565c48b8505ce2fdc728411195ba333a07acb8d170a2e2416d83a702a103a607784271575035615c84251f3d00de5c080371cb22dfa01bc0d50df600dc5ab89e9115a0c8c15f871b1806107c5c280891b3e061c15288e481ab1bec01b8b5713d22e2c5c680d509c62a5438d8c03170a367c0c3874b01d103565c6803717022d5c4f480d503ba1cdc3a58743170615643e886bf02aa2e3401b800d17162e1460185cf194220d436082dd1ce202c206acb8d13d22d5c01b86fb02222e2c0748b8d16ae27a400680f50a5e14dc22280d51f1e22247ef8b8481eb0a7c01b8b8100c22d5c4f4800d171603d41918b93170a300c3278ca1106a1b0416e8471056202ba07acad3053e00dc5c08061171605b4569829f00c219fc3408d21194222240fb8835170a045416e80b1017e173c2ff87d117060ac407a416d883e3f4404483fb03b62e24483816d19b9061e01b81db064627a45ab86fb02222b4c14f8b8100c22e2c444841f1fa202241fd8b8919ba241c0b641559b3e2e4a0a6c445163d04464798a93170a1c6c60140e98aba155c6a38b8881ab0c8c327804d97262e1201bcb8100c22d5c4f4800d171607940f881f5096a1d2437f8155053e067454a84e3009a27a45ab86ff033a2a54271815515a60a7c25a81f903ea07c45c0800d171634b401b85330a762e3c06a8d0d1fbe2e1206acb7f01d234fa01bc9e90e922e2c5ab8d470aba07e40f88d2d171a241c37f819d152a138c25a81f51702003406a814d0c9e2e144448b7f032e00dc24181111c5505360068b8103e207d425a819d13d22d5c37f8a9509c62e2c48381f91a5a2e343a48d470aba035447d8155053e01840f2898f083e3ddc31580a716e101365c4873d0cfa24345f5804d14fe2e340a684b5171d05360a68b8d096a112c0c3414d96fe34340fd814d1772023c6788c88809b2e2425a873d0e9224345f58b8f13d22d5c37f8a9509c612d40fa81f10552380c02642a99712024c5c681fb16fe2e7422580e90a7214ec5194187890633c4169812f1a9a1af45c18147056a061a131cf7d0b4107ee5c48b571a1a235c0a685d081d3112c24180e91c550356601841f171e2e140448d0d16fe065c06a8416833b0554569829f0e9212d45c0806116ae27a40068b8b0646076c0ce8997180506765c2885f0e7a107c5c48fd10112241c6a3855d02da33720c0c0a70db61d8a0b6c5ff01923ea20aac6ff03f207d40f88b5713d23c245498b85132e300a0a6cb8505b632c2026c1f903e22d5c6968aab171201345bf40d78b223cca044c3eb0a620f9a026c0d71709003604483b30b2201341918013001a184441c8b84809b) (ReplayFast.packedGroup 6 0xc2c1a882db1f8611b43f482dd01962e02058c6fb0161032e5c48b2113ae065c3ec8aab0da21f0c5148b6114a6295c30486470d8502c662e8b80811b2e141ff8045061601f41a882db17120b4422c846d08c20b747e18089016220f43f48b21011a1fa4043822117160a7414a8907018a1502046c483011a1f0c46e408d8fd20dfc1bc801301960a5c110808d0b9e32f408f40cb93ae2dfc55586d1070e2d8451481351d4503162b4856d184101f62ac8b850092010c5bf86fb17e230ec1ff804506160224058837f06f20314097812b0e1a0a6c0ea807c818b2e14024804316fe1bec5f883ff008a0c2c0448ed481632e14058894b18b611ac23682d10086012441e8b7f0fd21bec5f84089970a093412785cf0162252c16b8682808b2e141ff845508c6119c23284dd09b2275c02281cf0fd2094412580890a8215b40e8825d061631241ab8419018a1fcc10b80cb02d503165c284dd04ba092c12884d907fe0c2c624835708321fcc062816b8866046c0b5859316b60fd20b5c44d150a35da044c045170a07ec26781cf02e62e2c044816a808b079c0c48735170a133c4eb84e116fe1ccc02285931c2a3484601404583122e14267844d09c22dfc55583ff0da21f0c022830b120a137426c845508c61cdc2a0856d08ca15a41ab83871bb6151c5c489d715560c2c5c583ff038e1cd43998d211f9d071e54c8b911d820a7c6cc83e7170212941af82a70392183c09f81ae83132e1422684e117e22dfc5558387047e1f0c4eb84d909ba1194233846308aa16440c48b57161e2e2c1f589d883132e145bf86d1008a15046ed85470a9615b45c48b8b076a2c840c48307012a0d5c1258f8c831318240b786470eae183416185a9084e25fc1858c36826b071c09a815e82df124452b8e7e81132e1418583ff0b2605bc267818908c61134233846509c2136435f87e916fe0d3c128824f0496308c2e78905043a0c2c1ff8593053601143638a1913b20224732421d9ace27642c3821d0e9202220b7cb8506160ffc28b86bf04ce0b5c23687e9049e05bc3f942678a2e2e1418583ff00623b6c74080b116fe0de421487f30536176437d8aab008902263a584191a4202220b7c5cf007f00fc482416b85162e143a08b85061609d4133816f09c2010c76d816b1f860b442f5426796ae2e141858b7f18462e040ba817904ce35943a4874b1a4218423a0c74116ae1d0c6df81fa8e832e0c5478b808bd71d0424143f98bd60fe23a7c41f170232e4640473d9c16361c2db86658f261992390cb8100c20ac405a471b9b8e2ddc26447139d7a2ddc2a446d7970232e42958fd119f60dbc03287b28503058c14046d5853e13ec54d46d3957a2dd2361cb89164224fa360cf4317091af61978b98835b0b843e481ac87171e9c3d88762870f247c5bf438387060e2c3f9438387060e1a34ec207033d1a465c5860912a519ce2d08c628ccb37dc75e4477970a17b44d1889688e711dc5f784728cbb2e0c6fc87930c9f380470b44c9899237246d58f3e8c972e2440a8b21189a37a215dc96f057518e64ee8c8289db0a9427646379d8a377230fcec51bbd186e76289aa8c171f6c4ce45e58fb63aca2e3c5c71339174e2e38eb28b6338642d845b79c323aba2cfc59f1be1002e2cf800a89fb13f46f745a189fa37c22b9c4fd0015157e2db88b08a9316dc459453b8b6e37b229ccd91115d14ce6c888708993132445742e7957a0b9a297ca111135147e39586908a3b2d6c66f43338ee631e204ec333013909b61368b7c8a1b16447ee40c1861a0302272c867106113062f28b7c821f043c5c544bd90be3112258c8451711128e1858fde893f2b4c77b44698c6e2e0a225c65d170910967c38b7c81fb03f45c2441793be3912207c55f0945048e222812288132cb477843eb921a3cf2187c30f14a907e60fc86d487b710dc5a043cb83e2317a0fbc1f303ed0ebe3298672869b1e745c243398d3a2df2193c0111d3d0a462048290863b217479b431783e62ada0fac1f517bd0be60ba8b7285cf1b4452b8815164228a216ac853183d0b4e37d8ab10ac50afe48a8cc0857725c47e48572807300e40bc82a9862a360a152c4c910e1099e5c485d31441098e5c18df90f263812111cb831bee1de4702420d85ae02c20fdcb89074e28820f2c30b063e22245c241d18ada355a0cec03319d9061e1a68e9682e723ec5c5402b805612220b6c60b04c505660538b3b187905565bf8b8516fa2ea43f18945092105461d48f2482932df44d68d3c822b107c0a0410f92ca0b0461e410d893e2f72070c22714c102ae40e888d1c7500362c8800c813714ac14f8b81035e2f4467d406f97020acc0a38caa809f07a45c7400d8f6a00340308b80801b00345be804f1c720ecc6aa809b125a2e2c0068b7d009e16b45c48b570cfa107c04d875d1c7214ec28e852d0a6e02242028721022a038433a86790c3e30940f28b7f0156043c0a4804b0bda37945588749114231d449a892f021a01bc0e88ea50f5505260068b8b16fa013c2d68b89170a309433a86790c3e19f420f8721011238e429b851d01362dfc5ab853b0a5a04540f2806f0f5e2c0a087cb7f17122d5c202841f161a20cc5558e5505f2000c5c082b119721fbc60d8fd1091101be20f875d080a187c5c58af1021a043c3d58c3d0aea20d41b984850056))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc4d08c931baa11b4651895f0f061b3c682875702c61dcc196830313ae310423e80490f110b261d38b83005a2d6c2ad8d290a8d03d65c48b8507ee2d6c5c685571f162b4c6888b65170a27bc4f680f510422eaa12ecf570ba500b60168b890be62e120adcba5114500b612e8b85005a1e740ad82c907660ec463342c986163e3a12ecb8d04ba110c0168b83022a319a12ec02d1716241c12e83b30762319a12ecb83171a15642a3424b9d3609720adc2b300c60b2420f859d0bc203ba068c38f0d2d00b672c802c80932e2c4838b83170a018c185808d00920454749408d97821b2a024c5590a8d00b65c6879d170a2dfc01689ef088a01241988b5b0f460c2c20f8fcf06ee396c19440498f4e2e340168445088627bc5bf8649170a1f14046815b01a21e941d9824b14b6012434b840d1b95056e0468b85171a00b422189ef16fe056c3e8433197162ce45f482690fbe192403182c90616065c198841f1f9e0ed472d80bb035a33cc2fe88350c5a17343d5842b138e181a0cbcad3032d0b265c588f705910ca66c18049159d03465c1879d170a0f7c1eb83b301a1056e5c1879d170a0c2c20f811501a31ec43eb408d805a27bc5bf879d15a634cc45e402d96fe034401687a706520ed45bf80d10fba1f7c3ce806308fd00b601683b5170a1f7c5c58649171a1e743e2806316720b247e7830b083e0e6420f830b1f9e241c32487a51b9635d466e81e71cb608cc1fe8d7d011a152c60b80d502b63a9a1ccc7a5045233742c58e5b0176173460b84f7138e1a9c358860712a10b265f48b8b04d2192415987c500c619f44d08d211f2e11b420f80ef1d8226dc05d85e1154a1c2419982c90ead00b65c687a7171609a45c282b300c60cc420f80ef0bc2082c0c48731005a33cc00083988d570144244447f971609a437d883717d22ce441086c30ac62abc46387850f56109c31b432996fe03443ce87a71716389413487df0fba1bec5c68b85106e2fa441086c30ac62abc46388cb084e1e140ed832886630c2c20f83e281a31e9c5c68b7f0d562e0c3ce8b85066222f45bf86fb17062e343d281e70f3a11fc5698a931716241c5c683b317062e140688315176503465c582b305062dfc3248b8500c6107c3a380bb0802034457f81ad0f5111fe5c181e71716241c17143318f4a1f441d883b30fb608545c28b8b0fa20ed432487c5103617f46e58fcf014e166c206822910f2249c43b83310ab21f84204847f0c591f6e03182b3170a2e2c37d86491036372c7e780a7081a2bfc56781ad0f520624614813f14b51f461858e368d572e0c37d8b8517161f14031867d16b638940f387fd120e0b8c1d883d707661f4433e89a108da23dc3e2899b08fe33743f080d10d551f5e5ad80631a661f4666e80bb0bc215e40c48d210f7f12d452d47b185660a7c36b479d8b1a1e72115c22b044e1c3a06ece3d01ba1fb429e479d82f61e745c48b8507ee0c34286479d856600cc35d8b7e8f2f2e3421e8b85099e0c4c1fa478397121dfc3248b21060d1dfe7318b888c0b15a42a68542845308a43024773828a140c065476b96fe1b44330404d863e01323b2c16902ce38ba3a0cb4d0fad179659089d70da22aac3ab877502dd1676105859c84bb179412e46c3959a2a9454b4017802e2dfa35fc8cf05a9005e36880168d570cc44b445e1934219f43e285e1120511b6114822708d91a8e02180491f8d109666184248b3b089c2ce46a18452369a2fcc445150516262cb85f90b111a0e65f84668c0b089c30243c397120b6c2ab83c28b3b16742c4449593ba33fa247c48f092a032a31bc0a716e10b263ef87dd1631096e5c482c904b50f5675583d514a1184648682d483e732d448841f1899e2b042268a94835b07c40f981ac8c0305cc58145f3874e0fdc72145a5892218242d245ab97123b5c46f8edd0b5500ae619802a8be32e0c6fc8793138517ae2c68da48bc303fc7cc45d98d461d7c35587e48ba73b8c60a863686b70b6c1ad45b3941a23622c7c093139d15fe3008b828a7333442b045178dfe2a5203bc1bf00b201da27cc31f190113765bf8fd51e05131e74d85d288db1f14350446b87c628e476882e2847736e461b4233846608ec0754467890a233c41a8a66818310f40604465890a142c6a6446193462f2c19c85e1119e18ec7a5443395a22ccc2f944298b2204d21ffcb7d1986190c34a407f80fe2ec21facb85171a2e242ab83f701e90fae5c28ba90f2d0b564d182d4875710141fb87fa86bf3a742dc435780661f645bf434f8a061c82187ce8512ea3be2161c55d1a850a9e0ec8082853b140c030841f0b650a5e5c18e7917c10a566a88b8511c1093e761824f0c3500fe1ff803e84cf3cfc75e4265849a364a12ecee30c6e093e6fe8eac84970c3c241420d970a0de41064237970a30841aa4231971224247a2421d970a0de416b835483f7163c21e84c683a31da41328764839304bc3688b8d0aae13e200bcb7f157a0b3200ac017002a2e3c79041c7971213cc4024197904234ca026c323061601320c4c5f10afd05ae29c8dc91b5622aa09ac2b104ed047e633828b151d032e7458b8081630eac777408d846208dc0db40899d06215a03ecb3b0ade2922022cb85016207540468b8507fe0114185807d06a20b6c5c484591f8602245c580cb0b223f5a065cb8507fe) (q (ReplayFast.packedGroup 6 0x241c0f3818e807f2e14185837f007d03060ce80c083e70a94339842b1746365429d865c837b2e2459087c50c92300c114841f0616372c20083ab01321dfc405820b0f8106de0f48c710de1063e20f82b5170a300c18586490f8a319c66e83f3080232e423e80e70c32026408381891a1e296c67882f90a9612247e8821d0a0a34720b4cb850616011c71b40f583d21e5424140a1967a0e62046cb85008e01c618585910af5011e0238071197e2e2a038c0711712011c0468e2517150236395800b08423d8c7d88d21042608540db8b8a80e32e141fb830b0a19011e03881690b2203d437d8b7f00e202345ad867d03e62b4c005842104262e0c5c287c5008e12bc39a863b0556079c50e8229031e0c545c580dd171a275c050418f8f8a011c31d867d01ea1bec5bf808d1706002c39a8a1d0452079c15584af00e22b4c2108213031e2e141fb8a35180d063e5c689d701422e2a0b4cb891c4a2e2a050c837119e18d45758a571bad011e03880471c4a2e2a023c07101ea084c0058421170a1bec5bf816916b619f40f9830b1706018c569886b170a13543d483f7008e0b742728b8a808f2e145d7835106c60d841bd837d0f6606ec0de818f181e35fc2a68553018a2934023407181ea2e0c10f85910016108407a82130cfa2e2c46780710e6a3f64575407184262e2c5c286fb16fe05a41fb830b00c6121469087a90002160c16e8baf06f20dfc1858b830556079c1488a2f08fa2f04244828701420314038421f97121924109867d0f8a1bec5bf8215143a347a10ac2270b1103d63e2867d011a03d41058b83042a2e342268b85043d11365c486491a3e28745b6421f87ee0c2c2864215841608545c581b71712164425283a7022a03720dbcb5b0cfa1f143248cc71f32347c21380ff19b903d65ad87c5001619f43dd87350e66087c5c581b701ea1e5c5c483a70b22233c43389bb133610345c2831307de36645c588cf0ffe219c5c28ad317560d641b040f597120e9c2c88f8b108203d210fcb8316b62e2c005867d00c62e14185821f171a1f143dd87330e6a3664534844d055616440f3828301a229a45c28d211722160c5498563115a2e2416e829f09c62dfc1fb87b3031e0d42226c16302f62dfc6908e14843f19f45c2800b00c62d6c2108f630e6a36642c882ab1a421ea45c5858305ba087c000817902ea0f7a10fc0c1152630a409c829f1a422e1418587b3043e331c21386d6843f2e145c483a707ee155c607821e811b002c3e287370cfa2d643dd821300c61cdc3e2867d16b21eec5c2844d02fa2e0c155808d171511362c8867d17160afc28985f3171102365c2830b08c22e3437d844d16fe241c48e808d005b00b45c4447d85560a0a230c73716b229fa215cec70cb9108639986ff1ec5107618f858d1a5d106618f858d09f63f2c7bb841f113a288c71a8460836f26ec4338cc680171e6c00540719706120c638813f00e206da1efc11509050f5e1d38cea82a7054c26f43c3912202621d6c04f1f1d01a620f8069171d0e6643f849080d301a407543318cfa0cc21cacad30f522a7a198cb590c210cb637d8ab116ae2a5a188cb8d102a1fe2005c7a700150c1e18f811081a723c433883e30eb60f9c6dc83b11712034c5758c71181201220e4cfc102a9002e3d0800a809f0454027414f809617d469b40dd8aae395a005c5910015034618f874e8017002c15981630d7501265c486490f8a012c25a869b0c1e22840c48d828017002c20f87c500c62dfc3308ab1009207d4191885f10ba367c1f182e10c760ed405d85a68093158c18f803317121b941d3889d03921e3c1f1402b853e026c224836f027200aa016cb8507ee0b6c16483c31a62053c5d7400b8b222e2c183832d171209a40168e8d0c921f7c024879d170a0acc3e28063047a241c1988e310016278456988210a160b842428c55041617ec5a680dd03be183c068831107ad002e0168307065a2e241988b8b120e3e947468b210c921de4024879d1ef62e143e28fcf001617941ca87a304510e5620f8b8b1672275c59086490fbe1f745c287c500c61bec55586d11c2a23b409b87d10daa1d5c22088c711fe1d643d5400b970a3f3c68a830b1c623c346958dab1b2e16741cc83b30762183c0058c710759002e7748b8b1712237c76b8ea9170a238400582a51b661c6c2cf89711d2e2e8c79f8ec711b61b744d48755138223fc3078c93114616fc70b8da91dc63bcc7828d130b923c3c2d581e91d4237dc1ca43d79da6121c065848b09261c42068cf6901a10e6671c80d0872b22dc78d43319d1a19243e28b7f0df6322c2f2432d970a0124770830a860f1e9c3ce802d17060c1c7e98b7f13ae234a183c7a717063f4c016832d17122c8432480490f3a2e2c3e28b7f0df62aac3688c8b1a0214642cb83070b36182443c856310ee0e54772432d970a0124185857a80932e2c016804906620cb21c7c56b0842196a198c67d17122c8447b89a11d1a324c2368ca2865b2e142f9432997ce051c04d4303827e026a164c2db0aae01ea024c049074e0b2403182b3171600b45c1804916b6058c53f8b8503ce0a44141828707ee0c2c1f7841d0832181466642c980920b244f78b5b005a1e743e28b7f0df62aac36888d30d6a322c28c847d065e1f82024cb830cfa00b45c582b30f8a018c5c486491642) (ReplayFast.packedGroup 6 0x2fd46ff40e197061cac329877503a1034e10982110f75032e5c68b7f0df62aac36883dd13cd014e30783da80932dfc6ca8ba504cd011e2c8804700a6032c02486750cf22e345548311063a2e2a024c0491706032c023805301a62dfc20e80490196011c0298b8301a62dfc33a86790f521cac33e89ad0c92002c3e280f5096a1a6c36d80e117062e2c59c81c081eb032c024804700a62e0c33c8fbf1715038620f8323107224ac6dc8b8b07661f2c59c8e1b01c23eba069c6750cf233cc18e8b8a8093018c065804700a62e2c15a841f01de19f408a841f0cea19e44d6804b096a07d47988ee7171e38e46dc83b118e20122065c591008e014c00580cb17061cac5c5806d135a11b459c8af70922203c13487c50e820c7440d8f3b0a3e029c3dd8a5f0ec62d4c26b86db0096082c0de8126819716440658a1d0016014c5c5804700c60c7476f8c091036045420f80a70e8e053c25a8421171e034a065c053008e26b43248b7f15aa2f64031841f01fe1d1a00bc4e902ce005a04fc9a31f8102167af82951a922572029c59100a5013e20f82b5009d01fe5c4809f010a01fc1e0404f809e00aa038c9fd1db9014e03880530e6a2e2c5c4800b01ea032c03840f597062ce432a8af714be30440a38cbf0cea18ec02387c5083e368c1148b3d105e1dac4eb8eb90562026a065c0471fa61daa038c0530cea18ec2578b8b1712011c00587c5171a0e9c0388b83197e2ce432a8f331f82304434b81470bda2dfc0b181231a4d01c639a800b074e1f1433a863b008e107c41c80710cea1cd425780ca80e32dfc7d88071111217b46d18fc10d2d032e0f48d27121e2efc40d406d97062ce4561405380a6011c72c876a80a701b45c6805301962e241d3872b17060eb2065c06d008e1d34330406d808e1f140058b8900a62e3403686e5152201c618f86e5083a01c479986710d420552036cb8d00a62e2c5c480f500da032c5c6816881972e245c68557074e06440658b371a21032e5c4819106ce2e2c5c180631c9a051c15880ca80db2e340b4800b17162e0c59c806300da1b6c3b1841f0c6d01b65c48b8d02d2002c5c58b8316723aa402980f517463dec7a78ee9008e367c0c8806d0cf21ea40e0406d86163a546cf8b89074e2e0c59c8ac315ee0a543bc8df71e1a3b647af87c51e663f0429986a10ae60c943af849112f201b46cb85011b5622ac2d08ec70446380436e8e17135236a43aa8ee313823bcc2088f051a2632a45a48fa516ae1eec0ca850a8383058c7c1881b0562029c7278cfa832b20040fb4191874e38da0b4cb891716014c07a83a7075903d6023800b0f8a2dfc0fa87e315621bec6cf822b0ac62d5c07a8557074e151c221844502d20c841ef4169874e16b470e8071039103d65c18b3915ee1244036cd9f074e01c47e0894480a72e2c5c480530e561ccc5c180f5008e01b433e87c500c62d6c3b589d702ce05a428e8dad053e1ecc155841881eb2e240298737074e011c39987cd0e562e0c0ee8b8b171a17ac7a38ddb111227bc5bf816301ea2e340278b89171a0e9c6cd85690ada07041eb40f596b6018c3d9829f1526142c41a8a3f056a3b22036cb5b13ae01b43964053808e2e2c00580f500a505a642d890b157d03d62108f6313ae01b6109846680a7011c5c5800b043e2e340058053087a0c7c56e8fb480a72e3402389a30cfa2e2c5c4800b00c622245ad842110be3d8c5bf82130a1605f41d385570f52233c000883518f62ae440d8bfb13360b742f980a700da26f44db8169083e0ac45c68557074e079c23e804f193603d40158f471b06014c52481950322309a0b4cb8314be1ddc59e8aad02d1087e33e8b5b08423d8c10986be83db051c0654169845a3a42046c1e708f9011e02387350cea02345c48b8b15fe029c40d40478b22011c0468169170a0c2c3958b890c92002c3e2806317162ce40de883511f23014601841f1cb603840f680a701d60ad456185a483db2e2c59c87ab0666182436c876e837b06f433c82e119e612d420f8cef16fd06f632487c51ed60ecc1d881bd041606243df8484837b0c2c601841f1cb61a5a0b4c08d171219240238b850f8a2e0c0b486790f522e2c15a81bd043e2e3459089e105c2142c6cc84b50d9212542fb814703aa090c12080a7014a1b9c62184271b7233bc72d825b03d9089e5c585a90ae21d8210fcb85011a2e240b486790f5206f456988bd01823e0a10ac9bf086506f65c28169171602345c48649008e1f141858c03083e396c6dc80e1042a2e145c18169061638e47938b7f011a2e2406087c50c92011c601841f1cb603841f383fd00c60ad41d880ef07e632e408a8b8b0cf21ea400687af0f72079c633847d037a039c10f830b12ce182425c85cf06de14142788b970ad22ecc20786aa843f107c6dc894306d23e0c14f86d6837b1bec33c87a900c60b8431781470bfa06f46144215971a2c843bf87fb0d3639b20dec59b10f221da0b4c169171506de41b8ad314920c142be418f8a762ddc7634169811a011c5c281690616107c6dc81bc82d32e140468b89171a2e0c0b48047083e300c06087c50616230c45e8ad30c9238dc6dc840107660ec430c8099036e082c5bf881b19ba1ea437d88851a66029c3578b53169a3c7a0b4c169076a0ec41d9808d008e2e140de8047011a2e240318b83171a))) (q (q (ReplayFast.packedGroup 6 0x10c0228b8d1712155c0398b7f074e034c06d8b9b19e21f6206dc21f16fd034e039816316fd010e0398b7f143a01145c6807316fe1074040807316fe2e240228b8d0086217c5ad855717061cac5c5841f074e0b9c0a980db01a632fc0b187a9025203ea06dc04500e62dfc5c68b890aae0e9c0a98b8b1706107c040804310be036c039816316fd036e06d86810cfe332409485ff19b904a65ad8b7f171a32cc2718a9d0a2e0a7c14e8f931a81036e0228b8d17120e9c20f82e700e62dfc2ab8153144603ec040807316fe2e240228b8d0086217c5ad8cb309c6158c0408b8b0dfe1c04467807316fe2e240228b8d0086217c2ab80db0a161ea414e883505ba329c26f40fb851e066a06dc07316fe01145c68cb309b604a45c483a705421f641fd855700c22e2c59c872b010212bc4668655059219040d98c3901b60eec241850501f6116c099818482a72e245c682d902a5023e5118fa3091101ce5c48045171a0e5c2ab838f171a10f45c68b85061a133c106806117120b6c20580bf191217fc0478072872f0e5c1d7817b0562379406843af911202021d6c40901d10eae5bb8c18873f0b4c6a48cb680e701cc1dc425589922ddc12a407380e61e021ccc67d0d7d0e5e5c48045171a0e3c0ed8728871f02045c483fb11122e14185850c86f33d4c1bc412393822dbc208812286f70cbc7b985b50ea60b4a1bccf4f171a0de45dd875305a616d43bd89f906f61b847af43879ea60de21c2cf0108450e0e2e089f286f732a44f9437999523d9a1adcef51e0d0d5e77989ca869f3bcc78343498ae625c2197cfa511dd0b4e7d288ba859302542d342b7880a16644c383e8809f2b4c02742a58e6618e214ec58309090a463d4846483671ecc0d942878e6a0de2111c2c91711088615b8fa0835b161c1c7418f8b1e2e220a6c34f1701047e185829c81ff19e414840f9835a2df207bc14d171903d62398b8c81af035c2af40e390de0f2a06bc16b0a75033e1cf8b7e819313d4143408595a62de2040c081170a300a040c081143a16440408085022a20e41d8811e810b035c5bf8033156202045c5890705a6166407a80d716fe00cc169859901020ad4030841f01de0d445c58907008a2e3414f8ad303aa1564042844506ce37041b7844908060324067838301c617fa07acecf13de0212071c12b044102160228b8d022a107c23583b1023d02062c880f501ae2e2c4838fa518063a540408df71a560a942b98b830ef225e43958bf9008a3d3c5c68b7f1b2a1f0c37d8ab117d213242d082230dba107c030832f006633740368b711dae3dec16980f701f203fc071832310c621546cf8ecd075e3efc2fa8ea90c7e3be468b8c511352063c3aa837b1b52164478688df1dae3be477189c90822018420f8b7f124a3ba45718ef3010a0fe476585031a9e3d6c0d740818b3202045bf87d906920ec47ae434981022dfc3ec841f0b320f8c18d8f5c8103166404083b307620d22040c599083e0f8c190831b1eba166420f83e306420c6c7e0883915621f0c0308c031716035c18e8b8316722d5c618872b008a2e34139846b1da633c42578087129e33cc05385e3181613dc386853d1e6a02021a4c2b118ce2742036cb83167201b21a0c1db107d087e16c821e81af035c5c4432f874e12f41c2856282a7054c64b42e7971203dc0478bb100e630e2022ce59008909562768dc680572b4c15a841f00c200aa104c72f1a41078e4eb8aa115963b3a0b7c755139105960b28d8281eb076c7a040e189c20d6a022cb8b01c22dfc3e186d115561bec1c389d703c62d6c760822b13a621f44768991132e21cc4c58ad11b321eec1978209164203d40b788c7170601142d483490ca2278a104cb7f0b2207945c483a71181078e2c8820901c2275c5bf8b8b04aa2d4c0f18c031709095635a8ad103c6300c5c241e393ae2dfc55586fb0f861b445b08b21070e0c740f1881505ce1b4c6cc89650c8e117452787570682222c57e8625096108262c88b891e6505be59089d716fe2aac3e186d10df62d8467983970c7e08240b740e197e616341d5803316fe199c20e819d09f60c7c5c58b831642107c030839916723ddc0708357170a249412a8855192a2aa46308b430d9220640cf88930bba17d456d863f0bdd0d5e1ab8b6708a21b7a1d5cb8907330c7c44e4397840e1e4215cc56b057213fa0d9c1b30c4e051c1598c10872b2e0c0a2839680131f7c0044267970a2dfc270821d04cd0df62fc8b8c86f72e0c6fb87790c9d034e3e283170016034a1bcc67515fd0d9e18d832107bd0d8e5be89a112050d862c98b5b17890d462c383398ada0352199cd730d4a17620eecb7d0bd20772040c7511efe020214acb7d0cfa1bec3c742918df232ba143c4cf1cd1099e6e2848884b7029c3bb425595ca2e12129cb8d1642374452b8a6a84831bec5588394845b09542e74169974a35a40b4422b96b61cb2114c46308aa150210fc45708a636ea109cd3b0d5a34e2108c9d711a5082e37d8aaf169a158a0fbcb8d0ab2070432640778b9e01dc24441dd8d5a0ce20e8cb8f18e5072670b8da883832e342ac8d70837b383c1298e0c832b006400d84ca832336540b541699ac615820a7ce9511b216e430f406d80da02ec27b41239a263e9474c40f596b61f1c553861281cb03941f34043970a010c20582db143e) (ReplayFast.packedGroup 6 0x3f2010c065170607e41fb8b8d083e0c2c02e809d17020184066802100f503365bf88890b220e9c63640c38b9e12240a18374814715645c181cf0b9e1fbc6af828d050a031204ec05d13d23dec0fc88e1170201945c182b50f2614cc6f184fd04c637e40308d2b1ebe3aa47a78b8d0756388c0e78e2d0aee0dac1858281083e206c5bf8d95014e028c26480df17163ba46f58b2d198a38046c38f57049e02740fc830b07ee143204ecb891dae237c7718b6f03523a8476e8eef0a0e024400d87ef1d9a06542ac8429079616442948f0d013a33aa048cb8b11be3ba45b7850706163dec7af85cf1b3a0dbc2ba829f0c561eac699896513163524786819480f70a245c684e1025a073c16d85650fee024423780c31e2501760328b8317fa2e040328b83171a046427d81f9099e0c3415a806116fe107c7e68fcb0e4e00cc1bf8b8905b615941fb815100ba1224095817f019901765c4805d074a01ea066c0cd17190b7e4f48b5715621bbc026802a833b38d45e5417f883e0ad40308b8d098612cc0ce817f17a62e22150c59917ad07e65c08e5900ca2e0c0ea8b8d0ab22e145c082b500c22df45bf82a113d22d5c3308ab1083e04bc0768591077207e2150cb7f170607545c281a903aa01842c98b55083e10a40ba83cb06ce38da0fccb57083e01844f48ab118360134224836f1eca15520d4cab113d210a42c883b881db210c66580ec83070c8c2244065970239640324113853e02d206fc5331bc613f469584c9135e388c71682bb056237ac2cc8b551e1a372c185841f1f9a08b440d8bd707ee0f8c7bd88f102f205d46338b891dae3ba406f81131716068c29a81a911be36f46d58ecd1d2e0a842e540df883e38dc4788cdb1a7d03566bc844911e901962c8806481772e843484065971a34542998de309fa34ac6ca84c9135e2dfc5978b8100c23d7c7a783ab16fa01941e389e90616107c06a8743001a1f2437d8dab0f760f242f98cdd11561f743ef80bb1ef623b41168b891dae05cc200860116122c147a487e71732035c34c8c1712ee17b42f38645125e3a5c3af81690dba084c27581f91716185431940d5971617cc5c4817316fa0c2c5c08061083e2f5c1e583ef081a0ac40ed827d051a206c05383e3045a35140bc8fcd171a27a41e38559165e02742948cf101aa019c06f8d33053e060c1b741f99e1a273206fcb7d0cd227a459789811316265c16f8d210c660f1406f892f03f2346a04ec0a7061602741ba836f0aea0a7c315898b1a65031e5c6812b018e03d21e5c2b11aaa29c463340b5816a173c1b743c9887a2f921e3cb5716aa076c18583c1826a0eee6e18e3680cb01940ed8b8105622bec57c8b7f16fa2e142f68b8d0ab22cbc40d841f15622d5c5aa827b16d633746a280a702f205d42748e750c1e19641f188391f8204bc5c783670dc6251413980670922086435387870d2a1d9c1728a3b187d01965c28b7f170201840ed82b1083e2ac44f4822d077210a460d804d0aaa189c1b7844900c90ee60bc81751802183c41c42039a5634545be8f1b040613aa1d7cb8d17120b6c1fb8717051e10fa1d5c4fd069100861bf80208753159421c899319790e7e5c68b890aca2fb402b82db00f630721cbc3f7051d0e3e18f837a870b0b7404a893907790dee20f875a86f3107c3ad40f1820203c21adc2d717910cce5be83331566223a1a0c9e90b0a17140a384ab14ca006414b416d9d420d0201fcb8911be3b5c695816d14f2280c283803f070a3ba4500434b851a30821a2c105172d03861a2834b08e1008602080e0803f2e0c15681cf003e008466c8bcf052d0d3e0e78b850aca1bd21a0cf4f171a2e2476b825d1dba0d5c777841106b6344c01f886d19c227e477d8efd079a0cbc4bd839f0b69093e761824f11c2304a0b6cde31a2a22ac75e816d16f90c564ac8b7c861f397424840439ebe010a173cee30245037677083a702a20c5406e42139c2e19942d8420384263ef20b6c515040605b216cc5911dc10b264518548854322ac39e4133971221242b2813316b60e9c4d3413397120b6c2bd83f7074e0c54099828f97120ea43de416d9bc6373c7de816c84af16441a0422d856232e210fc595086901ce24484d900e5083676e8d131dde0d3a104c5270a42256a0f2c86d1ef60dea0cac86d1ee61d4c4e48ce108223d4c1c18f610a1d034e5a580d280ff3d3c0918b6f111e344c4c18195007e3af475f807e839b0eac0b541b39ef61d4a0cdc2570459061636d8c1082a7288c0d941338aae3c52094c17b02fa158a07dcebd0a721c4a021c86d0fd6010a06dc1cd0a21034e4cf87d519ed02c658889e90e76351a040c2b119ba338c213880680ff373c0588ce080e70f1c1e48b96808b3a545c288d91dba3bbc1ad8d130b92275419785b505a61d4c7b98e8f19c22a3477e83cd061e2802021c9d506f500e601c8bac807f3d3c1bc40399f0200e40218032807300e41588cb880730ac401c8163051e076c468403980fe0ad45bf808111122e14021845f014e15e401f8d21096a164401c86de807f2dfc0408045171a222401f81e5170a3b04560820d09121644039407f97062dfc0408b8b00862fa41048ec1158222245c28045171a079401f820d09121644039c03905f21b7a021c045171a01cc5bf804301a601845c483fb074e28f420f807e81a7)) (q (ReplayFast.packedGroup 6 0x17474b8d150a66378c1d584fd1a5613244d786dd13521d546f5830b083e396c060855900c23d3c1d98795010634447a38b831bee3804158881b19ba36ac0538ee900ce0334455809d0bce062410e856101f601941018ea104ba3b747778091097204ac05e8d61043209bc4c580b71851027620f806116fa1a6416386ad020e037c25c80ba805f00fc00d8b81171a00cc02081db00ba156478b8cf107a6183c09280f50616107c66e822d05f2030c2e7802f1209017637d830b16fa1f2420f80610bda2ac42f98b8901820c7439f88890ac60f9c7c4833d1b5d00ce020803f170a00cc191831f009a315c04e4033970239645be8b850bda00fc3e48041083e2e04030867100ba2e24019831d0e7e1bec14a8ab10fc60f8c6dc83e70ac60ec47c4829f1a7e0dbc2248cdd05da055c01a88a105de19141d184151032104c0d283a0813b1bec573405d96fa1f2414a875a808300fc5c6801b1702164c04e830b16b601740208d951cb22e0202ecb7f1c620ddc0f4844500ba28e2020cb7d007e1f245c68b81013a164c20f836117122d6c185855900c2010415a81d504420f8c1f38e5b0eba050465c83b107fa038400787b918ce296c028818906761a5c34c836f06ea025427882651d4e12242b4811b081d01060518b7d007e1f245c68b81003602742c9841f06c22e240608f7b11be2d6c786830b11c234ac6f18b831bee2ce41f18db907ce0ecc1d88ee900ba003c0208da1103633743dc87a714b6029c56b818906761a641ba86ad0aea1d12070cb81083e05045c6860f19e228c2020ced71d523a5c29983ab09fa13244d786dd13521d547af8f4f1c5a01046d48f6d05cd01761d883b317062ce45c68b81007e183c092881b18ce22d4053805c80833b5c7548e970a660eac27e84c9135e1b744d487551ebe3d3c7168da91dc6048c7b78a63008205b2051cb7d007e1f2420f8b81171a02741b08b8916b60c2c2c9855900c226b418e80e1025a138471881e106ee12d40b08445024203dc170854501ea051c19b8ba9014503865c08b8d013a2df42f6841f007e0d845c489ad0f92164c5ad830b0ab201843f18661025e03b45be89ad0e462e3418e830b083e018459c83e307ce0ecc070833d19e20dbc1ba84a5053e37ea076cb8303aa08846dc83e707e61d741fe833d11420dbc04a84f11a05028e1b78375053e06ac2ba8a4101da299204ec03f17022e1420f8b7d1cb21ee43cc87b70fc619840678b7f0e061c1403f8b89135a1c8c0a48945080e29ec5438d9f05fa310203fcb7d170a19845bf80cf0e0a164c1d3892b056e01ee1398154807f107c5c6801b0ab22e046958ea91e9e14cc6f184fd1c463f34158881b1cb2076c2c88f7b014e32e45bf8d95085209f477484c902ea05e41468285135e0aec3078e2d19f23c5c6888f4706d604545c18df7007e2e045c6801b0b22076c214817902ea183c78b81151bee2e0c7a3855919f20ac413e8285051a05f440d8ee916fa39645bf8d451972029c7e68f7b1c46107c0308d2b1bc601ec18585f311962e244c6807f1a6900fe04e8b851d2e23842f988cb1b522e2476b8ec31dc6237c1ab8b6f0b7600fc185841f00c201fa01fc95312c2248c6d580410b7a00fa04ec59115620ee203fc5751eee0dcc6ce8505034e068c095815d184101ee20f82b71a2a14cc27e8d9509920aec4d78e2d06d62dfc7af8ea91e9e2e345be8b851d2a17b45588e75107236a45e382731b56228c0208cad09220c944558549049e3a6c5d489c11b9e3ab44cc814f1e1a104403f40659bc6019203bc2890cc50196705821280bb051c1c54041899237ac68a8b7d1c02361c2db81bd059100867a78b8d1d9a28ac091401b9716107c0fc830b00ba02744f48b8100ca2e0c15a8061171a2cb40108b8911f615640ea807b025a138407681190006006c00e81bf06fe01046ce836f00ee15d414f850509e2040c0828a49147e051c18286090f56029c12382511aae31bc37582df120901ee20f8b8100ca2e0c15a8061186607e401080651702018420f8b8911f62cb418589e917060ad403d800300360dfc6ce836f0aea0a7c5248a3f060a18243d580a701d501ee0108065171207e45c0806100ba027420f8b7f0df60c2c5ab89e917060ad45c6814317020c2c5be87c900f61bec4f48b8d165a15645ab8b830cfa268406f84b9025609342348d5d014e179c348857501460dca0a1c5911c6e14b429b83cb0fde044c24480c31f0a0d6a08ccb8d09c204b420f830b17060ad403081190376093409c87ef1abe057c0ae829301360a644468a490aea3ddc1b98505184104665c6848901862da206fc30b171a2df46ce84890b9e030c2ba800505ae112414f84ad149228fc2378355060a062418a819280f70c2c4f488891562164460d836f067a0f9a010c1f9061601945c18b8d004201ec270834e80f701945c181cf083e2e040328b83056a01846198119171a2e0403081f913d202745ab841f00422dfc37d80df00ca2e0c15a8c33039e243404e8b8100c227a45ab81f90616107c1fb802116fe1bec03d8b8d05b62cb40328b83056a122423480a7019a028c1ac4119971a2e0403081f913d202745ab841f00422dfc37d80df06160fdc03d856500ca2e0c2448d5f04e20dea06fc30b06fe3ee469840cd8df612b40f88441131618aa03dc449095a) (ReplayFast.packedGroup 6 0x1a45be806b135a21547188b8d09c221444fd8765181a2244257872303320d1c715406b9c622e34270812d17120b6c1fb88c9051e33c2034cb81002201745c68313043e01a421e8b8c80d32e0402e816700222e34270812d00d2285c0078e31075e00d45be8ad3171627a45c68b2d036e38ec2c28559028e2e5440f84a90156209c2558ed3056212dc248829701c63eb2034c00f1bca00d2033cb570069017601a800f1bca2dfa02cc81b083e23c202bcd1500ad00d65c0800f1f9a164442a8ad313d200d202bc05d19a2378c6ca816b1bd62dfc39e8057040e05a202bcde31a2a36540b58deb16fe2df402e815b0e7900d601a8d6d16fd00465c08e59001e2e1402c8855171a2e04008805716fa2dfc3f185ed0f921bec55880850b2232944f689eb05c20fac4d68b8903b6376a02ccb811cb22df45c28059135a00442c68b8d1702003c02b8b7f0bda1f2439188550cc21f8c37d8ab109ba0fac32f84cd05e60b0433c82e104820bf417d87a30e7227c43c5405980222e345c481db0e51015e2ac8e590b22076c5bf8bd7156205f40bc8175194a387a008c0570022003c5c2885515a60cb45bf8e591701015e5c08011001e2e1442a8ad3005d00d66998ab1054205f4371402f8b2239645eb8b7f02fa2ac43714011970239645c08fcd170a003c6f28b7e801f003c0088b8d0ab210dc5f68b810562015c20f8078802b0a141a54011801e2e045c6843b002a004412b83b30c1e2e3c0bc805080232e0400a800f0a0600440b188a8802300545c08b8d001e10ec02c841f19ba00d432b800300222e2c281836d0aea23ec40d80a7171e175c3d58609095e2e144fa82b100d22df45bf8bcd0b22351200ac0111702019c0b18bd502f205f4007881b00c2005420f80ef18ce2e1c035859100372dfc5be8b85135a20e46a2801b005d019e5c08b8d0022003c0338b7d170a2dfc2f68ab100e5019e144812d0876140c40d822d00c2107c158808f08922e3c03480670ab2085a039c503045a018420f82b1029a01ec2448183162500460078b810a06004402c807306fe01d45c48b8d05b60fdc1478c670876074203ac2e906120dc2039cb8100222e345c4800f00ea01cc0078b8d1702004403b8b7c80eb2dfc21c8565087601d203bcb85171210e4281843b00ee0ea413a826f18ce19840458d6a80ef17b43e48ab10df6072c02c856503a207644c9808b0cc204bc10b826b0c4d01d61d4899303a101ce0088b8d001e2e0421d8b8500b2140c20f82b119ba00d41b7832300d201dc5bf8ab100e6028c5c44073825210a2011cb8510be2ac423b401197122e040078503171a10dc03a8b89001e2e040308503004600440398b89001e2e340548591013900460398b89001e2e3421b8b810b22004203dcc33016d01ce5c4800f171a10dc5c0850300ea2df45c0800f171201cc03d850300c2008a03dc0a3083e00fa03ac30b07ee107c1d3839e80470ac4011403f81520e9c5c28b7f15622df43e486fb0b22027c01f892b18d601ea039c0611712140c158802300ea16445c6843b17120b3c21b856517da0ac40ed82b9011a256c13d828502f2319c2e8808b054e284403981f680eb2e1415881db171a10dc5c485650a062dfc0488b8516fe2ac40ed8b8d086e01845c485650a06217c4d1841f1a1211dc16e844f015a14c403a80b6815b2dfc1588b8d086e10a465c817d1a8a02b46344091835a0e9c21485911072027c59a817d12b6351468483f10cb20a14048407980c229746198e328047076c5c68565025a008c144816300f2023a05bc1b9091102b6097865881532df45bf87c90529028e0078b8d086e2e045be85930146164c15c8b8d086e15941e38b5516ae0a845c2817d0752107c1d381db166a2dfc15b883919ba311c1f885ed1562225407380911975028e0088b5b013b10dc20f83a708d5004621d82b10022313a048c2dd025e062a02fc1630616017c5e0405d9bc636540b58deb16fe035c2d7805c811b0a34269406587762f5a02ecd8718b2378c39e8d8705ee05a2020c3b917ad00fe02683e280672e1442e844a805f2e145bf8ab11cea1372007c00f171500767b68f6f10b23b3425381030689006e35384cc802305e413d400f8b222e040078e5916fd003e5c0800f1cb23652007cb8d170200cc01f85f3171203047bd88df00820174185841f00c22df400d80330be62e345c0803f008201745c480c10616107c5be8e5b0ab20184032802f094a003c008801d16fa19f437d87c9083e2ce4134881b19ba08b452d87a9014e024200ecb83056a1d7448d8cb9014e2df433e86fb06161f2420f806118ce296c08981890d321c8c3d48e8911da02745578b2916661f9a00dcf0d07e60f8c6dc83e707660ec4774801d094a003c00d8df91bee2ce413482b50466246c3d48cb9014e0894110855918ce296c046811306760dbc1ba84f10aea342c3d58a49094e323200dc00f07fa006c2f98ed711c23aa474b85331bc60eac27e8d2b099226bc36e89a90eaa37ac185841f170201847af8f4f171a38041168c6714b6014419d8ecd06de048c28284f11dc6097c0e4401d87620ecc185841f171a15645c08cf101c2183c09280f5103608b417c80a901863674056801d05e102460c4809c80cb2df401f87c917022e3401986fb008219f40ed85f3171223dc76b88e11d52)))) (q (q (ReplayFast.packedGroup 6 0x2dfa003c1db171616440078011000e00840148b81171a156421b85410ad60e445be883f00621f247128b8d00621bec1d883b3086e156421d82b10012319c621860f07e6360c2d1805b050a0a346858df31a3a2cfc277847903260cd406d403187620ecc633842880532e345c483a704ad00862c88020804b1bec5578b4d110100860108035170601445be803100521f245c68b810022018c20f402180a22e340038035171600c4014800f0ab2014c0088007171a00d45c18b7d170200c400780291716389406e8ed71a2a14cc6f184fd04c60eac0288f271b2a05ac6f5865d0aee01245698c7d1d2e171c3aa86fb061637e470083b107660ed415a8d2b1e1a3ba43c987c91ebe10f42928cf11ef623b444087ef158a2abc02a8b2916663d242a48f1b0496319c012802080ab2e2c41b8b8315a628fc02e876100a9014e2a08053167606da029cb7d000e2e045c68011001e2e0c5c58e25106e2b4c2ac85411d0e2cec6c0856d00fa051c0294055937e34d2028c01116fa00c40078029171638941858f8e809300d4018802900a201245be8b81171a00445c187c9083e018a024c5331bc613f401a826307562e0c5c08011171a001c0288f271b2a05ac6f5865d0aee37e4700802916fa00c40078b8b1c4a037476b8d2b1e1a237c77487931ebe3d3c02a843d1ef6019c10082050fc61d7c74b85c70eaa048c1258f1b1b560122033cb81006a001c02880550a4a2b145c182b50fde0ecc0088b8d088a310c1d8843d1ef633c42998de309fa098c1d58f271b2a05ac6f5865d0aee00a45be8031001e2e2c71280dd1dae34ac46f8ee90f2637e47af8f4f1a2a05ac6f58e01169a2d4c7868b7d0f921ee46338d83004a0ccc24480051146152478d860b0eaa048c12581871b95018e4f783b107662df45188c670c1e310c6c184a50802062439187a880bb2e2c41b8b8315a62e3451f81b71492051c3b08d35187a26e44b289630c12299400185e70e3e0a5c387871505ae2b042b34055806a2e0c5c08011171a001c028802916fa00c40078b8b1c4a20dc56985590a823a1c59d8d810ada01f40db814700a70ec41d983b517062e342ac8a3118ce310c494807907e60a146858d1d094211e2028c01100522df4018800f17163894465841e806b1644018800717020044014800f006a00a45c08011006201440074035971a1bec5be87c915a6156401a83b507660ec45c5883704d2301402a89ef13d627b43d482e1104212942ef80ff09061a6403182b118ce049403383ad01ea051c080805280ab1bec01a8b8b04d20c2c7918197087a3634713405394ca2ed201acad30ab214fc6888035087a3c72028cb8d16b61bec5be87c915a615643dc82b11cb22e2c41b8b3904d200d41da83b307623014633805113de29bc3d484a501c6177c24186ed024a39dc24880f5028e39ca028cb7d04d22ce441b8ad31c9a3c8c0db8147104201442228e7680a30ecc1da8b3916fa183c62184a51b06016c6fa818901d220a46f08698806b107c4654031800e2e3400880290df6003c2c881328053003c0038b81171a004401a8b81002200c44c6800f000e2e045c6801100521564214817902ea183c67c86e7014e206a01ac5910ab210a4018817909d205d4435860f134d00c62c8842902f205d430788cb083d00a62c88b8900ba301c0bc8428801310ec6338c4318e5001e0038e591701001e0038b8d086e003c0358b7f002201dc5c68b81001e01a45bf806b00e6001c1588b7d00122e0c0e789ef0b2214dc2948b8b165a15f410d87610c510026597843d0df62b4c717886f10d22e2c41b8df4800f2df4007806900e601ac5c0803516fe00445c686fb00f6032400383231c5d001e4f48035000e2e045be800f002201a45bf806b00e601ec5c18145039e2e341588a85005200445c6806b001e01a45428b8116fa00d45bf807300f6001c16882d7001100a65e4849b093a0a5c018802907a20f3c1ed4009970605140e78b8d08760ac42c881c1072a014c14b8c6700a1001e0398b7d1702003c008803500d22dfc035807b171623ec5c68e25019210ec37d87c90e862cc413480090ab2015463589f70a361eec41084a501c6177c3ee86c303b61644770860f0106086c16e882b0e0e2b045578497000d020e47d859115de183c3c68e6712c6257c4638b5f098901565c6800f00d22dfc0358b8100222df4039803500f603245c58743166209a42ac8a850119001e5c68bc9093210ec30788d507ca15ac2408c6f1106001c24188c7010605640fb80551b161e02047c631118d023656981970db60434130407b971a1bec15887c913d22b4c1858a851716389447d81db106e2cb42e285850ab206dc0a3807b171a0c2c0bd85951c4d01ee717859110de21a40068df500f22f2405f84a906820a5c087879f006101e65c68b83146215645c582b105a20b5c03c817904de183c063821b052e000c16240798562234403c805b05520144074834301ca2f8203ccb830906183c052882303fa090a039c01100d601a45bf803500e6003a03bc323062627ec6178e2e80e701cc3cb83e080e701cc19183130df638ba039c2d9171101ae5ab8069970201a42c88d6c80d316445c08fcd17ae05e40ba800f00222dfc1f0841f0c1e232a033c12503ae12ea02ecb8905b60e5a01acb81001e004401a805d00ce) (q (ReplayFast.packedGroup 6 0xc7c022404f971630245be804f050e029c40d8b80809f0c747848b810a56013a02bcb85001a002402a8c0916fa1f145c58b85171a20545908b7d135a1924554831d04da275c49d831111fa251a02ac055001a006c5c04055902600fa029cb810037164400d805189d210a2022c17109a2391c0fd40439632250201fc591170a0034004803f15aa2dfc72c8b808037107c15880310036337201fcb7d008600345c58b8304d200245c28c0917062e043d2881b014e00fa021cb81001a010c5c0828912b5010e20f8429056200c466e84e9003500fe59c8185009500d62ab83b719e900be18f858d16fa2e2c325841f0eb5005e5bf86f70f1d003601a800d171216345c28b7d1702005c5b5802f1715005e0068b81006a2e241d3858d00122e145be84470e522e345b5804717020ad45be87c5002e1634372831f074e107c6d8806109f60c5c7c7803f0dfe0a9201fcb7d17021f1400b8b8b056a0e644ed84f90c7638d430c4035801a2e245c280350b1a2df45c08b6b0dca2e2c0bd8b81063e245c1bd82b105aa034201acb8b17062e045c2800d17121ca45c6858d00122df45b58035091a011c4eb823d062e1a0a01ac00d063e2e241d3858d1c6d00ae5be863b0d3d00365c0859117120e9c004802b006a00340b18428806b2e145be8b7f0fa617b45588e750562107c41c806101de027c1ff8034805700340be8428804730b45bf400d97162e04004804516fa2e145c480230012011439b8b8916fa2e141d386fb0dfe1c045bf868500a22e3401f81e906ce107c03082b5158e003459689e901de03ac0158425014e2bac2c8850b1b3e027c41a8bfb03ba1acc7088a48807f2df45c28009008a1c0437f86850e6e2e241d38b831662107c2c887a10f6a206c66e809f10720afc05381dd0a16146c6728768804700fc0218aa913be008c36a8b0f0ed6326441d8061056207b2021cb8305561dac0b185910d7500fe5c6841f00c200fc02189e9009e23ca021cb7d170a2e241d3859102c6027c0068b831662107c0308b71014e0ac461989e9008623cc002829f02a5014638086ff0e6e2c3c5de402196fa107c55489d700461f1442f89db004218ec0ce404d827e33ea024c5911af501165c08b891cb22dfc05483a70b222b8471b89ef0099010e5c1872b01de01b421281dd092100a64da8f4c80471c044318a9480432e0415a8ecf152a026c6f3813f06ce107c08b400997023964004401189e23a9a007c82f00f900262c8800f16fe2e140038b7d0012004433086c7091a3ac45c44011970a00445be800716fe2e247db89ad0bda239c1918e3700622e02008c009001e1232004cb8516fa2dfc0038011015219843638eb117120e9c01082e110120022010c011000e2dfc5be8b850cc21b1c7588b89074e027c0078011000e2dfc5be8b850cc21b1c7588b890dd22cec37d87c9019e1f8c55e85ed12ae1a5c5d4825914ae12440aa82e510220e744318d9f057a213c15189b280232df45bf800700222e144d685ed11ce3edc1918065170100465c28b7d17120e9c04f800f17121ba456f80110536010a008cb851712008c5be8007001e01145bf85ed00923dec1d38f0d1d2a34542998de3075613f46ca816b135e1b747118e2d0b8e3b643aa89d7157a20e44a28ad9170236ac5eb88ab09d21bb416680851146286c7548f4d005236a4695802100ae3ba45c58e9d002101265ed8b80808b2e145bf8abd0bda268c33d8677069a1bdc24286c71976256c5c0402380460a6c4ad8b80808708245c040239712008c1d38b7d081a2e144d18b3480472e2c0078b89000e1ba459d8b8100463c346ca8dab11560e9c5c28b7d16fe17b434b834d1d2a14cc6f183ab09fa05ac4d786dd1c4638b42e38ed90eaa156c4eb87eb1ebe37ac55e80431f9a2e02021cf7b1dd2010c5d286cd179a1bb433782ff0d121cf438582af054613a452387671a4a3a6c38e8a81036a2b640db824b04720e1475483570be20112021cb8116fe2e145d48b7d157a01065bf837b08520c8c2748035928a3c0a011c00f17121ba459d8b8516fa2dfc2f686971752001c1a68abd0e32008c3c7881114da13a437b8491055e0a8c17f86891b0a1d9a008c7eb1ebe3a542dc85b3029e0d5c091841111be010c76c820c801f16440088007170a2dfc5be85ed001e1f24020800716fe003c054803480832e247db89ad0e4619b46cf403596ae277c026837a805f2e041c782ad066205ec0684029806a1a2a010cde31b2a37dc2a48b8316fe384c301400f8022001c5c28b7f16fa003c003802900421a2c01a40219706001c010802916fa2dfc5c283a710723edc4ef855b157a17b404f8e3700122f1c44b831b05ba2e2c5988b81103610a402082b112b600bc05384e918ce2bec5768af9169e2d1c6a28cbb0862022c06782730dda04bc50383bd043212444ba87870c6612fc3b4842d0d79003e5c4866d001d00d60d88175170100a64ef8b5517022dfc1588b7d1a8a2e14558885f052a300409a40219f9a2e02008c59116fa001c5bf801117022e140108fbb0152198419186c706f6003a010c9df170a2dfc55e80310852010415884e916aa00246a28a1b059900465c08fcd002210f42c6831f02220e3c5c44011970202a47e6400f970a2e247db8815135a2c341188d9e80132e1441c8fc115b1001e5c080071cb2) (ReplayFast.packedGroup 6 0x2e2c4c780bd10363d1c1758c9e807f2e0405f8b7d00362e0c737817902ea0f7a00dc0bf17122e2c47b8b810562022c03c8b7d0fa62684324803f182e106c00d8be9167232fc3d480b71a4220a441a8c05092212e436c806101d2362435786b1014a2d440208acb14b2292a052c8f716fa26840048d3313360c2c14f80a480372df45c480bf1342022c5c588f70c921f4c20d80c317022e0c0588b5d0d1605e40ba81e717122e2c47b8b7d134200244c680bd10360c2c08a801b07be3d1c0538cf117c63c2a058c59116fa2e243248b81017e26845c588f7011600fc5c180b1083e079c3e9841b01862b3c0c48c1715aa0024110895b19ba0504084810b1f8a0b4422183090a9634740c6823681632e2405880010b2204543b640c397122df45c6832b1cc503065c689d704a5022e2c88b811ada2dfa042c0851ade022a05fcb810012164418581db078102f60f38030812b2dbc68980948177330c0b440b797d22df44d08f11007e33ca00dc1e70b22006c01884431eb102ae3688fda813f2df44d0867707360cfa04dc00916fa268449085911b950236546808c812b2e347a687eb0155023674785c3011901d658e8074811b026c04f808d0b6a02543f58f70815b2e241028207083e396c02b40ab93aa0792054cda91dc62dbc2dd89d5012216d4169809d10da344c2838f0d1dde2d6c75b8e231c51029621389bb01a9028e29981cd1701027e7ba81b2813b3dcc0d9409b9eaa3d8204acf7b1d7502467bd832e811b3dec432408b8c360d5a042c61b139100d601a81f28107335414840818a3e2e2a03acb4b00e901fe33e84e680f716442f94079955e034a03bcb8d007613841be848280eb2694553893280e72e3416d855709c20df401d85d0807f00fc5be406b97122c84729406983b60c2c20f82b900c20ac4633865711a20cec00a894d144e0e42033c30b083e0ae4030895b0062195c703854f0029018e35b8dbe80bb21d45c489a11a4218f40e34057861e2e2202acb890c122c84649868f0a79014e11f8e7a80a323dc6dc404f8bea01161708efe806f00245be89ad0785007e09e80368033006400f404397060ab45c08c771786140c030814502ea01d42bf848280672dfc3e98032801b00345c0403f8bbe2b3a01ac255170100ce37e8d008013076c004402f9702140c0b1822d027500ae1948a44802f2dfc3638660801b319c63b4009801a005c5ad802f0056002400b800d170a2e040198b8b16fa164c3f18b570d36376c5c48c09007e2e0c0f482e3076200d2019c02f001a164c00b800900562e04221844500861a6c5be8b850fc600d40198b8880872e2c5c1872b083e0184036403597162df43e28649063a0b841ef83671c820592019c36706f100be00b800d16b62e145c68b7d00122e2c3258017001a164c0198b85171a00240178b7d001a164c18f8b8b06f2192a019cb5715bd00be4f78b81170a2df40048b8b0056005c006802f1862164c3d68b8d1552192c1d3883915321f8c20f8061006a01b2017cb85171a2aa400b800d16a62d345be802b13de2e040048b8b0c960e9c367820504021f142c98a530d3620344a48b17058620240238317090a18ec5e5887b03c61f9c20f8cdc8057005c0068b57002e00bc01587291712003421e859317020c1a017c02b001a005c5ad8009170a00bc5c6402b8066005c0068b570056010c2c98ddb088a2d6c0d84043971a275c5be8009001a005c0158033170a2e34554876b18622d6c2c98b81056a107c08a892b1a4e0c0c54c40358b5a2e041b382b5060500ce0158017001a00d40048033002e1ee4006403397022e145c48b7d0c921f14720803316b6164c0f4836700c2058c6e98e36806b2df45c28009171a192c5c5402b802e00345be80090f8a2e140158b7f0ed617b45588b8d00662e2402183a7001a164c00b8b570aae150c59d8b8500122e0c3958b7d0f46027c5c58af710722f1c01a8490808730c420f807e80672e145be8b7f0bda1f144d68c090e4600ca01acb8516fa17a400b800d00122e0c39583a70b262d5c2ab85431676376c3d18b81171619e4222883916a62d345ad841f0b5a349c0308b350642010c2ab854316762e0c7df81810069010e0218095129e029c6088a5f0db61dc426b82e1024e225c297883507122a8c4b587aa80872e145be85e90f8a09243548695112e1ab4551825b01e501065c488c7008500ae72c8b80802f00245c28b7d00562dfc3e98017004639d200bc017001a00ac2c98b8510720e9c0298b88802f005c5be8b85001a164c4d68b89074e027a00bc017001a2e140158b7f15622df42f680090fa62bcc57c894500822df432183ff0d2a2e0417a8080808312440118272805700342c98ae905622e02011c0511701006e1588c6704ed005e5c0801b074e2e140228b7f15622df42f680090fa600342c980231bb627bc21b809f008226544cc878f005634245e3801680832e14006859316fa006c1d3809f008a2dfc55885ed00121f4c20f842902fa1bb402083ff19b9008e0228009170a2df45c6802302fa10a200bc01715ea2ea453e83650a12124200dc0451712006c5c04045801a164c57482b1170100fe34d8fbe801b2e14006800900aa30245be87c5135a00fc5bf85ed0e4600ce5c28b7f0bda07d45588033090900fe02b8055170a0034004803f009e))) (q (q (ReplayFast.packedGroup 6 0x33cc3d4808101061b6c5bf82b3025e13840b18a1700760184008806116fe2df43e280090c921a8c20f8c3304cd00465c482db0aae352c462807308ea110c67880b903de39ac2e78c271f2a3102000c00300362d6c5c1801116fe1bec4448005171a002418580010e661cd4690856309c6008416d8557074e0fdc698803f0fe203f41b1822307ea1224222844318562e0414f83df004e02ca000c0ab16fa006c0018b8b0b2200241858b8303ce00145c68b8906c6241c0c485591702343c00084b50c1e14fc08a8cf0800300445bf8b8116fa006c00187c517122e2c47b8005171a15641b185df0312241c37d8e2105662d6c5c180091036045403080b7014e08d402380450f5234840008c671851008600d86fb00062d6c6908563154a082c5be867d17161f145c48649134223dc4b48cc7084e26f44db804117021abc66e4011800a2e0c005cb8d170200cc00840058036000c5ad8b8b00122df44eb803500422ce465f823d17020ac46908e1516fe0014380850b053a20d45098a0900563ad4295848f083e29da002cb7d0036000c5ad802117021cac4eb8b8b197e08f46908e1516fe058c1588b39006a19f43e28e2118aa158c005829f0a5628545098a0f0c4e01bc14e81c30262176c37980a1000a00bc67e40218036000c5ad89d700422dfc35a8ad11c2a1bec4768b7d0f8a01d45c580ab1322261403c40219706006c0268b81056a379c5c58003006a326c0f480610dfe00242708b5b16fa19f43e2830b083e38c479383df0042110c168802d05963aac7948968809b2e0c5be801b00060ab45c587c5045600d400484e10cfa0c2c03d841f171219244d088f712d22c843518be307aa03c410e8a2f091100b6725802c806b002403d8034808f19f431d890f117d00d64eb801b00062df433e8b8b0f8a00245c4864b0c920d8c4d088f712d22c84117860d145a3a34065841f17062e0403082b5061600d2009c01319dd00d65c48b8d16422df432487c50012249c20d860d17c638d405884b90b9e138c1c94033864e0022008c00903d238c41ef400d9e9a05bc03f40038012164400183f7074e2cd2001cb810b22006c5c58b7d0f8a00245c4864900221cac006830b083e026c0308e371b7201b41d983b1000619e407c809908362dfc02a86090c1a250c2ae82dd00ed000e5c08c6700c22e2404d841f00120c2c1588b8b16fa006c13486490f5200d45c6803300060a7c569822d0169000e004830b00362df43e2800308361ed43dc822d19ba23cc35686950312179c13340339712026c5be86490012182430689430aba0b7403b8b7f19e620d44018c05092100365c08009001a0c2c00e400d80122e2c5c48591001a23fc465841e801b002400d8b8900222df43248b810b220c2c20f809b1c6e0ecc1d8800d0066006c5c08b7d008e0ec41d98c6705562e2c5c48269167219243e280090f5200d45c6805f16fe33cc41a8c05009a2ce45c48b8116fa0da41c68943028e1b640da83d90c121c942f386230d5a3372026cc87100628fc05e86d91a3500d611e806b090900460048011061500ce07c803316fe017c5c6403396fa35ec0194011803600445c08b83003a02f42c8800907e60aac0f38b8916fa372c04d8e3700c20ce41fe809907660ec40c48c6714b60a0c09f81b50aaa03642788b970ad207fa008cb8317020c8c008801d95a60a7c1558591001214ac20f8dcb1c6e0dbc1d983b10676319c0268a5a80230c8c5c5801b1712164405f801111fe38da008c01b17162e0469580091dd20c8c68a8dab014614cc3398b831712241c46f8ed70b420d242c88f0d16fa00445c18b810b22006c5c589d7015e1ee435a8d7b16fd00465c68f4f00221ed433a87b90f5223cc74b86dd003a006c3d287b916fa19d43da800906462e0415581e7171216445c587c51042085401a8e670d1a26c42008f27084e2dfc4768a750d8a089c0478714806b2a6c5c085911c6e006c34d84b50556079c5be8b890c922e2c3e2800907660ec4793860f18ce2dfc02d894d11da2abc53a86c503121c5434a805306ba182402089b9044d007675488e1083e372c71b822d00b20ce466e89a907fa0ec402f801d063200345bf8d9508223d7c45589d5012216d4169809d10da344c5b78ee31b5200d421580bb1a7500465c0800906462e0c0f38b89120e16445be841f1b96026c71b806100b20ce43a383fd124e02641d881891a1e296c678808b0a96004205fcb7d0cf2083c04d8098815f2e24590832316fa19242c887c5083e026c40d823b00d6106c05386091b3202ba02fc05f0d9502f65be86790cea1ea47c140b783ce3bb42a083b3076233c463382a881632e245be8b8d01822c8451640af8d36013a00dc009003601ea011c02310ad02ae004807a814b2e0c2e78095027203140e281b5035e0a7c49e40959706173c09c819b048900fe0048b7d07ee00fa045c2ab02ea04fc05788b480ff104404a403f8616341a00dcb7d17122e0405f808b171623dc00d8677007e2ce405b807e80e30d7c038407f931e206c053862c807f164401f407997121924402808f015500fe5c48b8b16fa02fc00d8b8303ce01fc5c08d53001223dc01f80a506121a1c6748b8d05a201e2052c009007e0c245c48b81017e2e2c5be801b170623dc04587d31342192434a85e701860b4403cc44303ce) (ReplayFast.packedGroup 6 0x240d08b89000623dc59c84b90002001c55582b103b6000c5be8e590b2210a40be81291a8a265c4c5800d89823582005c00b00120fdc286400b8b222e2420f8b8100162df40018b8b001a1bec00080070f922ce400284b9001e39643dc8db9098202b4248819f1036029c4d9400f8002002c5c0800d000e275c55586fb000a36dc71b8dc30e4100365c0800903420012005c00b17010016002800900f5001600280030002001c5be8b89001e2aac0068b7b1d8234841348b8a801b00140098c4b001e2e045c48b8b0022018415881db0012107c0068c330b9d004e0028b89001e2e2c00888f700062ce4000800717022df415881db1556275c0048e590b2210a46a2817d0252274c6db899710e6262c0318f77098232744a880671f39004600080071556000c48089bb106e127c62986f6801f2dfc72c8b80800b002416c8001000e275c0028aab00062e040058b7b0df62e2c5be8b8904d239f43e787c91672018420f80090b2236e4116881b1f56173c6ce80a706de15d469a829f1b6e3014524847b0f722ad2005c59100c900165bf8e591701000e004807b000600040038005109a2e040308b8916fa26b44eb80091716107c185831d00162e040248b8280172dfc00b87e30df61f242f682e109821cfc5d4884b033e0a7c7d94005970600040ea800317122e04003800916fa0aac002885f00160184007859304fe2dfc44f83810019003e0018b81170600040ea800510be001c55481290851003600080070012107c1858daf0045002e5c08b8303aa0034002c00900621644465841e80072df45c4800313422e045c18001000e275c00481d5000a19f45ad800b00c22e2c47b841f001e39645c0400f96fe1bec3e48aab0d6a385409b84c10daa2b44191844108920dbc6da800f0702004425c869d00ad00461bf8b83056a173c14b8ac5028e2cec521400f970607542b7801e80172df47128b8a800b2e0c00081d5000614cc6f184fd04c60eac74b86dd1dae2e245c087931bf2001c3f580091c460aac71685c7000a2dfc6ca816b164e361c12584c7001a3aa44708061174e02140078f5f0016312c2c98b5506722e2c77488df01523d34018830b083e008c776827d053e15a400a836e801700240008b81000e000c0028b7f001a275c005400f97060aac0ea856f00320474021400b80c22aac5c182ab03aa00c42c8830b083e0d44721800b04fa0ff41b78449050a0dfc05280c50fe90036000800717062e040ea89d715a621ac2c8896c80173a0c36a400597060a045c040038b223a5c29980011bc613f413183ab0dba37e45c18793170200442e3800b1716001476b8b89000e275c0048b7d11c20c2c20f8003001a3b8c6d48ea915a620dc0078b8100922e0a007cb7f0df61f24555821110ae22e4452802506021ee46dc84c1015a067a006c00900022e04774841f06162e2446f8b8303aa3c3476b800713ae2df4010801316fe1bec3e48aab013638dc6e5801d1b720ecc1d886b500d22d4c5a687b91ebe0c042608db5001a182402b8559001e006a001c00900022e040058e97000a2e2c774841f061623842998de309fa098c1d586dd1bf22e0c3c980110b8e2e2446f81d51e1a3b5c00389d70fd62df4125816f16de000c6708eef1d6e2e9c7548ad3106e004c5bf86fb0f922aac42b88b9004a3d7c180800d004e2cec03e882d140a282c5048b6119a61824162864511fe0fb2013c001000e2dfc5558b7d0f921bec004830b17062e0415a89d7158a1fbc33582290b9e11641aa83590312101438687230d8e39f2012c41f00120c2c5c18b81056a075440b89b5028a15bc09e811f00a2029c19582971ea22552009cb8303aa3c345c080091c62004c797800d1ebe077c30b402197123ba4000800713c220dc56988df170607547868ed717021e4c6fc89d71bc62df40108dab014500865938d871cb22dfc04486fb0f921ad45558025064621bc5a987b91b4213040108001000e2aac37d8b8303aa2e044eb8b7d102e26d4053804f0d8e1df451b884680433d7c180800d0c12156400d807d140a28246da878d11fe399a00dc00916fa02dc6cd8189076a1c3450d8a190f19000e7868d130b92000a008cde31c2e2c9c72c819080172e2c0028b83000207545c48b81000e00240b982b500160c2c030841f06a200442918581158a02541b7829f082e397a008ced717122e2c46f80090002001c00281730016238468a85331bc613f413183ab1d2e1b7475489a913ae2e047748319083e01841858b83056a2df45868c9303aa3c343c98df90fd636ac0518b271c2e36a47718b6f1a2617240088b8300922e02008cb7f1b2a2aac60d88ab1a5611241b780fb1c7e15441bf8f1b114e1fcc0388e8518ca3bbc5008f5f13aa0232005cf190e961d245ab8e491f2100165c08b830b22075400480311196107a001c383012216d4169809d1d1e0e1c0148f5e800300245be8b8b0006000465f800517d201ec0104005800a002403d400596fe2df400d800300021cac5c08b8b000a004465f8b390cfa1f145c48649134223dc20d80270e02142c00587a9106a2edc3d086b91035009e0048b7f00362e2c0018005000200445ad8b7d0cfa0c2c66384270f8a19243518b8102c62e342708563045a337401b835304cd00465be8b81197e2ce45c680090646217c43a88731a42)) (q (ReplayFast.packedGroup 4 0x333a002c00300122e2403d40038b22000c14581db000e002c5c6800d171200142ad8b9f07f6024c59182dd077e04bc04b814b007a20942ff8b7f170a188455588391a12198444c869304f213a4443400d801a002c5c680070b222e045d68e5916fe2aac37d800f170a20e42b180070b22003c5c2883917020ac44e881751cb22dfc5d6800b171a2d6c7e08e370d822e3c257808703d62e2c5c18b7b0095003e2c88007094500360bb8b808017002c0bb8b80801700340078011000615642c881db000e34445c1828b10722e0472c82b116fe2744274888915622e4c0058799095e3ce47998b8b025e2e2448c870d0bc6020a008cb85000e1644251400f975a2e02006c559000e076c145859118fe18740e9800d000e1644251400d970a00340bb8b80801b344441c8b810017058c0bc8b7f1e2e311c5c9400787620ecc0038c671701001e2c889d105622e02002cb8907f6063a001c03917010006004830b0002002403d40018016001425c8009001a2e040d08b7d0cfa2d6c5c489a10006000400389d715561bec3e48b7b1d821ad447689d309e6348402e887315a20cfc31e809f19ae10bc2ea87dd162900360058b89000a12e40018009170206845c58b3911ee003c158800116ba09fc0ed8003000e2df42148999131a05f46a2800c801f) (ReplayFast.packedGroup 0 0x18001000a3f345c040059702001400180011cb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000000000000040004000000000080000084080000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000000000000040004000000000080000084080000820000084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000000000000040004000000000080000084080000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 79, 86, 91, 115, 158, 174, 231, 235] 0x88000000000000040004000000000080000084080000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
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
