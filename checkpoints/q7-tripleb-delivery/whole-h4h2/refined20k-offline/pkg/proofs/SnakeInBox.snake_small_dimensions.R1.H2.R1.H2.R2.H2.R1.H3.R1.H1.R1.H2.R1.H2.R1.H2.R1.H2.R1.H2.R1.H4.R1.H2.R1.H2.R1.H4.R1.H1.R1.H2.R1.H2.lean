import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x85)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x116a2b)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619430))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5282d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e2444788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdedb624c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1161a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3945686d)) (.fork (leaf 0x102a03) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x122814)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c638a7)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc7d8830e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac568ab)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe45c124e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45582b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1de33c5786f)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd7da8248)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf1ddc256)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x6a054)) (.fork (leaf 0x1822844f821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0xee1cc2b837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc4581300)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b435865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de33c5788f)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12781e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a433865) (leaf 0x132834))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a452889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x123896)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c43786d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x11a804)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xee5d5254)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1a433847) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcbd9031e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1ac3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13625c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe6dc638a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19623445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdbdb035e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239464869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbcd722e2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca19431845) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x108139) (leaf 0x4f01e)) (.fork (leaf 0x14227c4c821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63bc758ab)) (.fork (leaf 0xf21dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc2d7e23c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b45288d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xdfdb836e)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda19416825)) (.fork (leaf 0x1722a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd1d9c244)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb1d5c2b6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12a8a4)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235462895)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc9d8c240)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a22c448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe5dc4250)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd9dac248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39833) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb9d6c236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235469895)) (.fork (leaf 0xd219422825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d632c5586b)) (.fork (leaf 0xee19c2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc658523e)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2d4568a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e638c69873)) (.fork (leaf 0x11318f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd5da4246)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb5d64234)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcdd94242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x129822)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdcdb2362)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63bc768eb)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1d432863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x87)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de3ac718ab)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11e80c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e440879)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdf5b736c)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c4b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x15229c52889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021f43d875) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb0d5a2b2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xeb5cf252)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 13 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43a839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac5d8ab)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x128820)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235464859)) (.fork (leaf 0xe21a432829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023c4778e9)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd8daa248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb8d6a236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12c828)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x72064)) (.fork (leaf 0x14e29451883) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfe1dc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11f80e)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144858))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac678af)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021c437851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb4d62234)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce19431843) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c31847) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121892)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac668cb)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe75c738c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61b435863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdc5b1360)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x103163) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x5702e)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d638c658ab)) (.fork (leaf 0xee1cc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc357f2fc)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2bc4f88f)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe05b9370)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021fc3783f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xd2d9e33a)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee39c53867)) (.fork (leaf 0x10716f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb2d5e2ba)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xed5d3254)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c31847) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12222408809)) (.fork (leaf 0x16a2b452825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xcad8e240)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13625449883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023c4748d1)) (.fork (leaf 0x11e23445883) (leaf 0x142854))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdb5af24a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x126645488))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x14227c4b88f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35469895)) (.fork (leaf 0x1ca1a432825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc758723e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de39c578a7)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e634c59873)) (.fork (leaf 0x14224447889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf37c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124818)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb6d66234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf0dda256)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde19c23827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x1111a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xced96242)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d239c728e3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe95cb252)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x1622b4558a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12681c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234467891)) (.fork (leaf 0xea19431825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023846e8d1)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b45588d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdf5b724c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3646b857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x1171a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x104a07) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x122894)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c53867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc758e3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xeadce252)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43a859) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc8589310)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe45c1380)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1942a845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd85a9248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61d439833) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb8569236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf25dd256)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635469853)) (.fork (leaf 0xea1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x6d05a)) (.fork (leaf 0x1c22844f821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0xfe1dc33857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc4d82302)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3545a895)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12789e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043f879) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd45a1246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c437869) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb4561234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1141f7)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xee5d53a8)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121812)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde1ac3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a233c668cb)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a625c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe75c7250)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6789f)) (.fork (leaf 0xda1ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdc5b124a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239454869)) (.fork (leaf 0xf21d439865) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13e25c4781f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x5602c)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc357f23c)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2b44682d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15e27c4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe05b924c)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd259d338)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee39c63867)) (.fork (leaf 0x10416f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10914b) (leaf 0xb255d2b8)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xecdd2254)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1a433863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xca58d240)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba354668c5)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12e25449883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62b45588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12581a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31853) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xba56d236)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4d88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235469855)) (.fork (leaf 0x1ca1a432845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc6d8623e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3945a8a5)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe35bf24e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21c434867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c678af)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb6565234)) (leaf 0x1131b1))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xce595242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1298a2)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac2582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2b44688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b324a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3b4758ab)) (.fork (leaf 0xea1cc32855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf85e925a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c48851)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11e88c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xdfdb824c)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c69857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd159b244)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb155b2b4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12a824)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215422815) (leaf 0x120890)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc3582f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1288a0)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21c434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023c4768e9)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd95ab248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb956b236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12c8a8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d434865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x73066)) (.fork (leaf 0x16629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11f88e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe2dbe24e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd55a3246)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021c437831) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12b826)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcd593242)) (leaf 0x1141bd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a62cc49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe7dc838e)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61b43584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdcdb224a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x10e1e9)) (.fork (leaf 0xfa1d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d80a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b866))) (.fork (.fork (leaf 0x10a163) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x5a034)) (.fork (leaf 0x14227c48821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc3d802fe)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be33c4f88f)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x123816)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce31c53867)) (.fork (leaf 0x108a0f) (leaf 0x139842))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10d1f7)) (.fork (leaf 0x114197) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeddd4254)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1bc34867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d452825) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be35c678c7)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a625449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x13623445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdbdb024a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbc5712e0)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35469855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc758730c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d639c718a3)) (.fork (leaf 0xda1942682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1622bc568ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe3dc037e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x1d21e434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124898)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x11b806)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce19c23827) (leaf 0x131832))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1131a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcf597242)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac728e3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe9dcc252)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2b44680d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12689c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf95eb25a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c5538493114226a22eec7fb0fea12da2edc7b312961f9a2ecc57d0ff61f6a2ebc3d309e1174642985d08bab0c6418d84908ba70fcc41885d190ae12da2dec637114618622dbca0d0d5e2a7435445b581ba037c25245b38a2202440f545b1901220342494315862e0c5424845af83ea29440f843f3942220b41f988308b5b0c1418084908617281c1d5830980ee02f2178c30b06121242177c2ef05e212922d5ce7b1d15151e2a38cda8b53151c66c45a78a8e335a2d2c54719a9168e2a38cd289c7138c5f845a189c62fba2cfc4e317d916762718bea8b37138c5f4412382462f8a2cbc12317c115fe0918bde8aeb048c5ee457382462f6a290c521178915c62908bc28adf14845e0456d8a422efa2b5c5211779152e2a58b668ad3152c5b245678a962d8a2b2c54b16c1097e12f8b488a87150c59c45638a862cda2a2c5451655148e2a28b288a0b2c6c2828523161915862828b088abf28143c2455d940a18ea2adca050b2d0a7e501829e821727fc085407f93fe01fa2acca0901260f1c06845579026284c1de838c8aab0c4424845538c16183451140a3814612422a7c0d314111536679878319e9151e667800119a106560ca8a0c8a7b2824068805701a914be03b80728a4b229445384928a432ee42658bba82472f5c5ec8121824218e40918a168243048450644e9978e292c5e4414997e62fd40a444e397ca134c5f3400b96d6002c296854b1742138c5ac8b6716ee002c5d18b7f1715138e5c98b91169e290c5a8400b8a9a153c2a58b690a5a2d6c2a38b4d0a862cfc29e84e90a42149429784e300163a247438ace8017002c56e44e389c62baa297c52f15e914962928b028a43148458944e989d22c8a29ec53d1661153e5b58b7a8a9b2dfc5c745058a0a2bdc25d8af88a0b141457d454b96ba13445af452d84be151c5a5425f8a96153429685230a0a2c7458f8b1716162c345838afb04be2be22a6c5451659152e2a18b3a8a8f151c2a2853d165d151e2a18b3c8a8b2c940018b268a872ccc2648b348a7b13a42968b2089d314842748b108a4314942908b008a4b14bc2928af28a5f14bc29e8e871d0a2b3229ec00b15b514be2718ae88a5b13a42918b0e89d314842748afe8a4314942908af08a4b14942968e851d062b2a296c00b15b114962718ae68a4713a42828afc89d314842748aee8a4314842918e831d022b22291c00b15ad14862718ae48a0b13a457685050a4239fc73e8ac48a43002c569450589c62b82274c4e90a0a3a0473f8ac68a0b002c56a44e995c6138e5018ade801727fc568400980122a2400544e180122a1c00544dd80122a1400544d780122a0c00544d5801229f40054007801229840054005800a28cc00344d3800a28c400344d1800a28bc0034003800a28b40034001800228ac00144cb800228a400144c98002289c00144bb8002289400144b7940a280450f44a5940627fc50e44939402281450d449193fe280c50c448f801627f4004448d93ee002a240c9f1001511fe4ee800a88f72764005446b93ae002a226c96b001510fe4b4800a8877259c005441b92ca002a209c883001510463cf800688131e7400343f78f36001a1fac799000d0fce3cb800687e31e4c00343e78f22001a1e6c78f000d0f2e3c68006878b1d4c00543ad8e9e002a1d2c74d00150e5e32b800686ff1954003434d8ca6001a1a5c651000d0d2632780068683193400343338c96001a193c649000d0c96323800686431914003431d8c2e000a176c61500050b362f180068597178400342c98bbe001a15ec5dd000d0ac62ed8006855f176400342ad8bae001a155c5d5000d0aa62e98006854f174400342a58b6e000a151c5b500050a6e2d98002850b16c400142838b56000a13dc5a9000d09b62d3800684d7169400342698b42001a133c59d000d09962b9800284c315bc001425f8ada000a12ec0070ad6001212dc0070ad2001212ac0070ace0012124c0070aca0012122c0070ac6001211dc0070ac2001211cc0030abe0002106c0030ab60002105c0030ab20002104c0030aae0002103c0030aaa00020edc0090aa6002a0dbc54f001106d62a680088367152c00441b18a8e00220d7c545001106b629280088343148c00441898a4200220c2c4d70011058626a800882bf134c004415989a200220abc3cd00110556158800482670abc0024131855a0012097c2ab000904b6154800482570a9c0024129854a0012093c2a3000904961358000822309a4000410f84ce0002082c265000103f6130800881f3097c00440f784ba002207ac133000903ce0988004819b04bc00240cb825a001205dc12b000902ae09480048153049c00240a7824a0012052c0f90001028e07b8000814303d4000409f8152001204ec0a70009026e05280048133028c002409781420012038c09f000901be04e800480db026c002406981320012033c09700090196037800080c701b4000406180ce001202fc06500090176031800480b70184002405980be001202bc05d000900ae02d8004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x282e1ee849081ab03545044a03940e038c05f4a01929a248e4918ab5123525964b28b188da31b4472749ff8da239322b3c567173924b64968b44922324445a949fd8126095c0f5482d94221db4438882c93f31a9c50649f7897a12a4510483594220ea43b68834929f38ac4a78e2c85e735141798d4690b3365442c8d9693e7284c2d683a1072927c636481c5096e27b600284a493bb32d41288cb293b732246328c6c93b335143fe8d4692bb2184511438d871a284a25ac95d096a285a4ebc11f0891275628c808b03d5164e0f981eb089201b4429405580aa164c50449cf926223ca4dfc5e1089229a422349098bba242425b49b78a6e08c20cec19d141926be4d789ad144517062df85c11422281c1d080bc932f0be41c9498f872629ac1c6498d92aa165448d497f90aa21445114977812625c628c81ea92df1eb42bd87d692db1994335849292d708d4113496983ae07542484967806205ba42ec6790cf6124a222c445142d15de260885c8a9f12ec2bb452d8cea19bc2494521941e1bdc54d86f289d3283c4d984e38c461bba12fc0a5024a124206cca090a9e290406c412386ca0d84510400b89d2259c27181230a862f54290800b16d6097c5b98b7f170d002e5bf852d17162e7c0058bb692cf05245ff44e9982630444b384e91805259e2a18bd10b2e16842b8c14917f9150e2b889670ace2e7c2a1852d1719259e5da856717362e445c98bb3174e291c5d245678a862e245b585458a0a2dba2a1c50504be2dd2282c56712ce25a42a1854512ca14124b4c92d168d259e4888b5492cb25945048b150b262c5a4b2cb1500aa2c5a4abccc1000e330a4a4cd01000a340a4a1cd0f0f5234424a0c9411412370c1e48dc09283370443f8dc2926b388449c8e228da31b44725885b1c911b463688a148ad339ac2708e6c8a9739cc0048e748a5b097c5bc854b122214b45ac425f8ad224d4496825e926b24445ab492d9682283c5a1807d140d153667a854d142e0a746794919941e26cc31586ee922f04540d1819c922728340d38047033124465a7809516a1243e69f8d531aaa35146a38d3914e234c2485c4d1094924263b487de91fb21bc4368a2284eb000415b827491ef161c25b48f593c224d448e427584ea09ba479c923156e2472440c6f5141d119e70384671c11200e40184b68f1324844c7891e8c831904440878891e31e94497892091df16543f348ed8c1a124a475ca0f136a1bc2462c3e7079622e2461ca0f064e0c84378427b941a1aa4192827b096d22e6508882b157220ca45bca09055a0b2c2fc46fd8e021bf432b482b90562842382c1c714410c9650686a5064a1aa2380c7010e0a1772456c08b0949224e63c8c7b0e12283a443cd951b2e0da44348a10910b283435286a902420c942ae4883933e2ae44d34555861a155243cc91d15462492433c9cb1136267a42fc35302560d6242ec2990881216e4df8a0e8f5f04740f545958f5e1ec424940558b2a0154506485388a61154252484587de0fb4248481990fe2822409ca090bf60aa42fb47ff905a28423f1c4fb07b213c23f0c8ad14291f5670388e31c111f362e883550f73219443584b68f6f2194430886b096e1ece3618a228f43041c32746a58d4a28323cfca1508aa041c212479d942a115408384268f37281c0018037096e031405f8a3d07e51e6650b828f08a61e5e2258a4f08891e56147837306a91e4e63c820518f51e46728851f1ca51b467248e4b0da226dc508478f8d5a2a34355478d90ba216c25b4785949a066a359c94b0d651dc633f899e8ecf227c44e84928ec330bc622402f805e281a06bc0d714111d7e41a8a108eb71e044ad864a88db11b45104759941a067c52781988eaf38d426b8e368c070a9c15786028eab297411347539412093406c468d84961a321b4cd9506d2365a3a8ce071c1223a447584b68e9f0364504474d896e1da441a40d3941228fc069439194260e4453a838c8e9735a46bf47478cbe25543d286e68e67373426a8dce8e372554493470f9caa1c3a38aca13061e0e3235cc6b91cbd1c3e35c8e5c8dd71bac508465991ba236c51146378cb218dc30d46fb938e270c511428185021dc450a438f871e284a376c2bd096d1bae19c8a6306751ba64aa891e8dcf2484561891e8da7381c22b8e088da339242808e4a8d9f1fc454887ee8d9b1f5c55987d48d73396426e8e5a8d6b28340cf8199149e255c50b86b3926e1e9434746af926e1e94334891e8d2f1edc3e087ea8d2b1ba437384928cff205c33f469393ca27ea348ca77071d1a3e4f5889b12491a360e682248d07197c493467f902a124a0cfc19f141919f61648349096d19863528a9f0d4d19761c68a128caf1fdc3fc8a228cab1e0c50b46538722284a328c9c51392288a327c42514c6109a326cc7903f631ea325c7e915661f9a324c2f90729191e3b689b11159174e2e98a108c8b111c53484488c7714e429f8639926e197c4aa862d8f4a247a293c4dd0a4d01f603e85c51421189650a84210852032c22984a48c43283408f84b30329186e26586e30c3e186230bc11f0881185637189b51341183650686370d49182e1178a5f0451181e1b38363094906660cc8a0c8bdf283c3fb87f90dde1bdc4d789ad14461bf42f5c6fb0bb9178e507861f0dde1cbc3988a228bc31fac55887ee8bbf) (ReplayFast.packedGroup 6 0x362a4f7cd731b0927766a58d608a9b153469a49d19a4234d24abcd211a75250e4ab894292cb31fc649496398fe32624a4c59b18d124d662a8c68925b315463745738ae631120a4c14918411d5e6038c208e93052460d45a3980e306a2bfc56513ba35322b2c54d129234da2a6c54d0aca15fc2d18ce48a9b153469145658db615945418caa8db71b5c53e8c948daf1b5c53a8c808daf166c5398c6a8b37166c4b28c568b3715cc49a8c468ae714bc2cd8c308a5f05242b98c1c85e3132400982f10a5d05262b58149181101ce2648077039601ca321c6c1037a27c231fc7490c8518f64b186da8b57258c31f459992c616622a0c9d10c79133e4f786d6899b133c266410d8a820432282c505153515862828b970ac224b45d6456b8a0a15ac2d58b988da31d5c3684a85950a1b42544c75715112b9e5428a8895cb38147094ae39c06384a570ce051c212b7e7018e1095bb378c6fa4adb9bc637ca56ccdb10b512b5e6c98da495ab36446d24ad39b26368a568cd911b452b3e6b48d80959b35ac6bf4acb9a82355a564cd431aad2b1e6a18d58958b16946964547993e151a55bcca10a8d2ad663a8c8a956731dc6464ab1989a3182551cc4f18c5002e0058c3c953f002c61d4a9b972e15aa282ca9b0a0a2dc254dcb6d1709152e731854a8b4339842a545979cc6399a2b8ce611ccd150e2a18c248ac7150c611400b8a86002c61345458ac6302a2a1ca9b0ae216842cb85450a862f4a54dc563181d2a462b18c0c8a9739942a546b99cae1ae2368ce470da12a2672286d093ff390c4ff4a879c8227fa3abce1f0ead2a1670e87569223386c48849419c32244243fce1710fd16a66df85a88b4f36f42d347339b761ccc4a08dc68e671ccc6e949dd9a6625262a68d1e8b4b33bc2d2459f99d6167a2cecce70b39250e671857e8a9b168c4a1894919c2153467b4949929234124a1c9431a25151e65885468aeb32bc2ba456d995a15b24abcca90ac9168e54185a312ae329c4ee8cb692af255c6624a83992229f663e8a7598ce29ce6298965988624d6616859b983215ce0a48c048ad72eac2b04149925a05242cd857317962ea42b5414982922fda496cb950b572db45c04523960e148a2b4cb050a45152e2d5854b0ad239c22a5c54b1cf116ae2d5892d0ad239ba496c54b1ced1d5e3ab8e33126a38a23abc7571c7924464888e31126a389a488c7571c7521fe43f8e2f126a389243fc7571c7116a62d489411b9516a63998dd68b4f169c4a08dc88b4f1ccc6ea45a58b4a169c2a68cfe8b4f252468645a59286346a2cfc59f0b4a153467e45a59292342a2cfc9431a3116762ce859f0a9a33ea2cfc9491a1116764a18d168aff15fc2ce854d19f116764a48d068aff250c68a45478a8e15fc4ee8cbe8aff255c66645758b5215d44ee8cbc8aeb255c665456d8b4e15b44ee8cba8adb255c66445658b4a15944ee8cb88acb255c66345638ac6167c2a28bcf0afd158e0a48bfa8ac315842ce85750ada2f322b0c14917f1148e2b28911125a158c291856112c918be3178a0e8f67226431186e30c310f2643f83c914111a9e2ee84b70fba0f2c3f6464190aa21443d985d08bf721a43db455d8242233c14e855d0c82157a0a7ca09141a1cf42fd83c50d4d03ee265814f023203ea4aecd951b2e221c4ae4a6b828e25aa41ac3a1106927d61d08a11136220d240cc4e113c227d21e1c9370c590e4e1c983c31031298626583d7020203ea52bc4c9011a01ca526c1c9049a14e40ad82309497132404880728f43285422a87a0948f132403b82ff00e51a4e265814d023603ea004c0090d25290e43f8714948326cc44b89a08b7b132c2de4a3f8d8206f45d38ba50c1227c40758a0694670d64534835a94630264033835693f701a404e835692bf0d7452083568def089c52b822a8deb283c37b8a930de904d62698455022a068c083813491471d14004895f10fa27ea069c0d301ad193e3278a148c6f228c31b46a98d522832220c441142d1bce3798a0e8de31bc45074a2f8dee283a355c6ab14191ab63568a0c866b0cd4508475d80021d72457c8af1429235e46b8a1691a7234c50b49df89ba277a468c8d1142d235646a8a168a9313842a440c18182281a1cac395142528161c98a128bcb13442f2483390662842417c82f142109be000826e8b9b025450285cc906320c4508442188422852516c4cb01f50cde19b8a1086730ce4508433d867a28421e7c4d5079d0cee19d8a109457132403940c5818a281a05ec0bd140d02fe05f8a068187030c503402d897600b20cdc19b14190ace00282b2885310a450a441f883e2852212c4251429108e2118a14884f109c50a44d98886285a225c44b142d11262248a16888f111c50b44d789ae13620cbc197141901ae001806a8c33132c30c4263800e098a458c8b1142922ce4598a14945313844fa4a278dde283a455c8ab142903460688a088bfb17f450445b9899216e2300c601141117de2fb8a088bff17fc50445f98bf228222b7c5fb1411154600485508acf116422e8a208a8b15bc2b38baf17622e9c5d28b7f140e03945c88b9717062dac2a245678ace2dfc5c18b6b0a89289612682308f1b36543c68d96943f285c28c8a17023e15da50ec3a90ca5286e50681130346067a35dcc290d7630aa50cc2f90c0e0cfa323c6471429))) (q (q (ReplayFast.packedGroup 6 0x272c4e389a1027227845068b710cee197444c802913022e7c495811106ba0d4c0498a090b220c9435286a90bf623245e2875e82cb2cb411a8ca30dee089c11581650dee08ac506824d1662255450488770b221fac58983250ff617245a285d282cb283460a824f049a360c598895514122e447168591064a1a94354816514260ebc1d3839b0742283c50689550d4a04841928a1114262dc432e8489005205043738bcb119e1fb42ee87bd0b861ffa0b2ca171bee226c6328165075e0e845b88a0e82cb19742448e150e8e1b9c50088f1180624cc49589e5142a379c5ae8165110e36546cb83690f6e28420b2c5450ac6059460f800b189230e46258aa318be31c45598547158a2b2c3a58ad115b22b6c5078c51117a28342c88c7918f6224c37f82b1144621cc58948bd98b21e446ec8d5d18da276c64d85750b3e34a469e8d531ace35ec6c68d9f1b5a169c6f08def1bfe2b8c54288bd130e382471f8b94950b2e0c28884f1190613cc64b8a210ada119c2ce8e0d1a4a250469c8a851a9e1ae46b285711aee16846c4870f1b3627fc6d5887f0e66382c6ef8bcf9bd637ea5e6cb4708892f2e28c8a11125e28545a3844502220a7424887ed012217743de8a3310d61d7a5e2c7bd0fd92f0e5048bc1812603425dfca0f14220ac42e188ea96e30ef45048a11141a19dc4aa8b710b220c925dec3b9174219725ddcc290d9230aa282c51b0a1a2e0a0b2c545183e30cc61a8c291856168c0b28a3f0ad214124bac98b130e246a3c1c78306b925ce4b98975123629aa5dcca11176e38b45c589d91ada34c46ae8e150e8e300c5ae85450ac6307c0058c391562312c55a8c5d0a8e31c45628c871596326c3a5857515a2167c56c8d2915b634f46a98d671af636346cf8dad0b4e37846f78b971c7e262c4c3892512361a7429687ed0b7e2eca5dbc8a517452ed609088cf053a11423dccd950f72365a5d9c7bd0ffd0ac616682b110612ec64a88008975f24dc48e4bad8ebe0af43ff4bab942a22443b6892f15292ea614a844097471d8c3ae450789862832228ca170a0e11442224ba185860afc2484b9f8392072c2484aaf8fd62abc3f64b9d8b0e1faa5cdc235027208a23a3c9370e8d2e6661486c118552e5e50b8df90da62b7c6ff8b959c1a2d225c7ccdd0502337a28ec9cb0a3a285a5c6cdb5075e36da5c5ccdd0ede337a4c0c981123d2d1e2288b4697130e841d7874c970f31e43818c7a930326044904b85942a224449786290c8d2e0e4d28ac313452e061e483bd0bc2161c5044b4f95ae2a0c56c8dad15b6169c5a74b7b90a604842224b6596ca285a5bcc4b712121da4545ca8b0fb92dde1e483bd0fd62dd62c88a0896e71da41f3875e96e30f241de8a090b221fac2ee85c316df22dc4184b6d8b7e124a5b4c07d017903ae5d38ba501d603c42524b678c32124a5b2c2950f2d22061a5888096c7124c30e861896c328442e188b7105d2d7e6c68d9e80eb01d45154b5d979204245e34269849208ec134827a96b71324248490182a6089247cc90111f21aa25acc05115f92d5e03d885282bf057c51047778bba12dc3bb87f096ab0e841c74b5392da24725a8c93312fd2d3e56f8de116922d366f78dff1c192d2e71584c31c592d2657389410d722a1c2b8870f0b412d1e2278a20968b0abc2fc4b399672285a5a1c24d14112d0616182bf12d129b65098a0514da0e3a59fcc5918d92cf659e8aaf0fb716244aa87ec8fb31f6455587da967b16244aa87ea967716fc2dc475b8b221d6a37ac5c3106d0c8619086f49673113c2558448966f00042494a958fc20d2c4594a55844a295411545798af2153a2b7c601152a15ba59ac92f0eda09ae3eb826b0fbd1d3650885d30ba2170c3a64b338b9616e2598c67712d52cbe2df86f0965b08cc121822a9657000c0e286d493fb146408f89fc9653282412680d0938327042808a108f7f1efc3e388b29617289c1588880900b17845854803942226f441647bb8f821eec45947098e121c0c38388048e131bfc38387090e06200c5114805900a12da494c94712522492593c4930cda153a592c1d303a22262123c24703392c8e452852510ba153a590c1cd10b52c7e4a38b1d9256249232dc7290cb61c9258dca07006e03c405f4a0b89f6282a58cc171149205da58bca1104fa0d8c19e466d8ce219b42494b15812a024c2fb4b138fce1fac1e6827a8cc7199c3318492962315ec2a74b0f87ae0f542484b0d8ce6255448d4b0b942e047c28c8a1f0fde1fac14e84c308812c2604581ee960f12dc2ee87790fe12c1650a88b311621dac31484b6911f2234447849296071d943ae48e18e5219a439248df91be238425b4b01936626820fac1f3148a07d23c2ca0d0f0a0662505c501134109661ed8a0a848f091c12c8a2095ff284457a8af100f61baa57ec031027600b257dc29504dd2be6083817495ef09dc1374af58346069c3034119823228b21f4c3eb07d21242579c16d14a605ba578c1a3034e1292577c669126e23ca576c4fb09e1216e1258235027208c23cbc797142d140642d850114292bae01d81a702e5273e33489ce95d326c444889a09537179c2dc43af875e21c45084899858a0b1c2484897912e22642494a839b3e36841b48d891ada35da53eca1708a2141c2254a75940e031451e80be94e701ec06049f19ae6) (ReplayFast.packedGroup 6 0xe42005cb45153e002c60a81aa8017158c0054b4b9bb222a46ed4b45978e2d145e38bc902112d1650a862f1791253e4a78a171c5a2d2c5a245238a46281a5c5cb8b171e28425c6cb8d140d2f2e734854a978b285c2208445036a2d1a027c145009d2f0e0a384b109152efe5038235006202f25dec6bb18052ee636086ac976305145aa4bab9422170c435882a85370a8c14d85f6808b0114017802c8aef15dc50b44c3898612cc48f4af983462be25cac29d05321f6e3fd87da962f147458b84a494631fb419285dc93f728c44fd80c49713130c259892496f30a3c1b1895e91ab1dd43ae40e5974e03945d243f187e223525b8c29907720d72027c04f16a90a5e1378973052e25543f34b55806200b2582cb55142517f62fe82670bed1dae50a84b7160a1dac20487de96df28344aa85910a5a2c4a5b1c02f008600b25b0c3b9079217745c08b0696bb12cc2454b35942a2eac4978b350ad12d3e1dc895516ed2d164aa8a0c8d0724dc3414b3d9516283408f87ef0fe201542618194903324cc40c41e7888e079c2254b3784ee25ca545c9550b221f9a45ec4930a5a18c445e4349944e0d243794973852609ba01ac0350059234604880728cc3198450640858efa124a03ac08500e90fc61f888d08a07140c480c4f309e120ce0b18b6e8f0f08d40a382288e6f284c160873587720e3236ac44108920a3c07984a48c7b17745bc46059aca35f46c68b4e8bdf125450a45698bba12dc3b587de8a032a2c3ef44b5896a1faa267c50f09e1020e04180748593092c4804007800e08d2155c2ab059217e2157ca170a320aba1a2c9c9176106de7008ae51692043e7068e0f0da637dc6fd407985760adc5cf4007942601e450283c9000e08ac53685690dee2834598838f12aa0934504859116260ec43f587e7036e089c0a0822b049a1bdc5068a090b22058c45b8b3109122554373843f0d521a945968939005224bc49987c10f7a1fdc1a2883312e614045d88a0f135e1bf430283ad0bca02540398491021e108408485ee868b1d7c53383431706144457643438242147c4648a17055f0a745e64163855e0a9c2fc40078ad2284c03c8a6d140a0f241c783bd07620eec50481cd14ba07240e58229141e22640148b9f0002043c0888b9b141a25545bb85910cee1d1c37387fb0fea1fe43f38b130d4a1aa41928939125e24cc3de8121000e27044da8421066a0cf40b1810900fa0d0c1a281ed0e0e28bc1d686d50e6a18f439b4007824213445c18b61109a147c4648a67088a285c2af8853168e1e1c0df8007099e1b5254cca17022a11543224a858d76305c2d14a7b968e13f42934a6789fe15224facd77130336246cd48f9941e1bc454c86f28ac32dfc2b04569846a15a450a889100f20e3c37b8227141a122433b895511e123664d98a0e8ad3284c03c8a15071e24bc52e81c90396226446c8139141a25542b448d9845208d22b4c6770dcd148e2b4803f0a45231e6928d38912704e415846ed96d223aa2e9c0c1017a27ec02e84a48b7b030402e80bc8a3b284403d83670dd506ae61481ab18550fce6ca83791b2d0ac62528af1006e2c620b2c7fb167901e650983a11422059415883b90cba01e44da8a0e80f30e841d785d3141a2cc446382c10772284411a822704560934504851d1136253450086e713ca278449581411742292c048807910620fcc3768a0f141a0e8450885bd11b11bb63768a0d10d617ec47c84b68ddb26041ac451d8ba6283459888c7046a0ee450b851d0a320a641d183af0742284450a8893166a27d4416835d10ca1bb24c0c5110a3e2e0a47cc58511f1236632086a8919b146414c835314f60d7a463c3a11422231c4da8a0e918f0e8450885d3046a089c463851d1755231e506894d0c6a1ab41a6834102822e8452588c7141d147650b82990a32174c50683b9165a0e9c1cd822b049e2d1c4aa86ff03d20d4c28e8a0e918f01f447548bd8a4a2d8a449c3a3075e0e845088a1517562cd42e889f48f6f283431a88d506fe1ab22e2c1210dfd16f64e58a0d074228442c2858b171218d4356837f069a0d0446c88eb0b7a1dfc5b6451d8456093c1d183a1075e174c5068b31165a28441d3839b142e14743db8a170a3a08ac1268a09049e089c1d085d3141a2cc45968a11074e0e6c2c2858b17122eac5a3814502821bfc09081e90d5a0d341a088eb0b8a16fc51585250922186459b47b7864a1a945c48121166a1bfc5a38a148a3b14742878b828dff285c2228a670891174e1258b9a8563284c0e481cb1779059650983a1142205944da8a0e82cb284c1d189d91a620e845088b8b075e2e346b68d1d074e0e6c5b58dd91882369c6ae8c8f02ca284c1d783a11422073452e81c903962e0c507851f046a08a41588a5d14260e841d781cd046a08a45078b830ba6231c4668139141a2dc433b86a50b2201545e145d394ba284c1d183a1075e073411a822919462e0c28f8c51141e1e440e581c9171a284468e8dd91882369c64785d3141e2dc409c45d38cba22640148b9f022204e45068c150cee25543a38981125e28546f389390ba6283409081e50d4a164402a8b288ba7111463285d31086212c426875f0f7a1fc22e9cd8306a6024c04581dd1412214c63c8591006e0c9435286a9038a05b40848bbf00061ee45dc8b73096d0ac650b889b1296)) (q (ReplayFast.packedGroup 6 0x2e2e0e68bde802f004400b855505220ee41a94adb8bce17a429249b997222dac2b04247941a0d941b08af5048d1dbe50a8659144626e445745938b26285a2d4c5a90edd16762d48ada8adb15b42ce45638ac630da56ec54318711dbe3b78adc8b4b1dbc6f8459f8b3e2e2c2d28d2e9927167c6954c898b3e34a22d3cdaf0b4d25861b48a110f721b1c361895c8a0f258428342418482281a35ac7470d691b5636a8a16966f091464947b78f6e285a2d7c519011616bc04f835692a70afc1808b368013254c00448d79382235a555c7a315552ede50983b9056a0e525b9cb7314212e063d58bb696ef0ee45bb4b3187722e02590c67316612bde29b8b2095371b7c2df8a9a93af0f5414a8af690eb285c28789d685e300341784831809a32222e3c8311421110e0e5831114950d1643a834484eb0f54186829504e904ce50b81290266110a2ddc6df0b8e16ec54d407f80fa01fa3abc9430ead29ce5398a06995f007c00c8606995b272c4d44cab87922812654c9b51349329e37089a0994336b42d34c9f914e185264cc5910d493256506894d0649324e50a88df0c5222ba648c6230c312f4644d8bd094532834545877b16dd26ee4dd8a28991b094452a4c8b839a133a629c3df07c2124251bcc531429035e50480d5146e035a548ca9115b5322609d8b54947314bc2b98761035630523a7ca0901aa28e43a74bff9b361cce5ff8dab0e653206010801f01d6281a63fc6d30ea2285a538cd4514e2351a63ec7d51bf6379c6f54c778b221faa63ac679113e246a637c7a512722492635c7810bb527064e08a0e98d3285c22a81170dfd319e504824d01a931860a0814509212e8e5d18a0698af253462ac52d1235314e31589310fc103be5a380e901de214a5a6cd5d060e356a54ecc6d190529a650b84b3088e29a454e456b940e2dfc2b549178ede2d323c9c917141900263a280088c9b1e4c3268a20989f110409684488c4f285431387e0885b00cc3d742fd85fa14443f1442b885610b41a947af805a1242236c5190f5d119e7038e0908ce11b2623cc790e0631ea0e1c23502e106fe0df81c31441235e4da88d6988b36b46ff85a718871dbc6f7493d8e5624f45144c3d942e12cc2204a9d942e12cc22448e388c2238c50b4a65942209f419b4a3d853a257a46cc35914ca0d5a19bca11067a28f419b478384fa12923bfc77f0f05235e50888d704fe236450a48d794220eac19e48d3942e235c54e88d29877024c1ac40498092034a03ec07d140d30c637089b5135530be0018373094930b63708a0e984f26d45134c25864e1aaa061c77f0eb900e650380390756030a611c1bf0386048a60ec937124d03de07b81228207283c08181011839308601b80be983b289c4d98a148e5b04240b9462f8e521cb40b84109821218bc50a4c1b981e14f442f84a4983327646a74c139412035406980870092214a608ca1307420c1c53643f78fbe09ac1fb84b6981f282406e808901a901c605e8071017d303629c8786981730a461581bd181307142524c07878e2f860498352815705bc0558170972f03840718a20971b0554252465b8e7e196a523c091148d27ae6fc8adf15ce1ae45cb8dff1c1a2504543870f13d62f2a5a5c14502dd15ae2b0856b01ca2e425a4ca130b5a2c125a2c5e90cce16345884085941a256c30680850c95066e50681150346066a4a7c4d3096d06de5a2894f036d2d1650a894f1c022b945f08b488c0b253c5c68b4b1aaa359c6a786048a8b2d1460b8a0d180606ac2a28c1f18652e5e4a78b9695b3253c5a44a91971a2b6243fc94f10fd1cce5c6873292872d1454846d79716250a2cecb8b0b39148e5a285230dae32622cfcb8b0b3d2b165c58ac48ac72d142b14c05968a15120a4c523168a05222a1cb450a8515965a28b8b0a4615922a6c523168a2e2c2a64949968a148c4a4457f8a462d145c5857f1ac11d262918b450e911b6e5a285230db530062918b450dae324a2b9cb450a4615ca297cb450a4614ba2b5cb450a4615aa2b0cb450a4615822cdcb450a46166c6374ab180162ac2551c00b15452b9e4a78ae68da3253c3684a89929e2a22488c94f122125064a7894095bb2d2c56e4adb96962b6a2d3cb8d0b4d16a65c68db30b512ffe5a58dde8edf2d2c6f042818ede0a045084bfd940e037c01b80c488f311e449c86e682a312442aa829506a5017e0b7805f02e905360a68151092107ce23c89390dcd057608f81f282b7056c0ae849097f7276c6288c588e071c1c38184b697f30ee432e4bf7846a051c0b746558e7e19cc392429d853a19525d1c0c3146a0302555c77d174520c64178aab10612fd6407881109252fce1b6812f09492fc650882f90c0e1baa5f7ca07074600cc05e43758b22256c3f3436d86da0dd4510407d80fa283a5f6c2b7057612424cbca130742265a5f5c14112d52fa64f48b0c97cf28441d086ea931f263c5094be5942235bc1b489f497c7146408f81ec845b092c1164be19c1a383c3ea8df91bf52f7e126822a97bb2834125811f03392f6e37081cf049608ba324ca1307421922087c94f1c02043c5728a8912822f6635c8a870e1e2f2a5ebc85d12352f563d187a709252f4e49b8b5297a314fc29b888288c7238c2318a16979b284c15c8bc987461a463488652978f0ee417c8352971f24bc4924a9f8792) (ReplayFast.packedGroup 6 0x285c4a683f1063a1fa41128cb313222fd433a8d1914021a641608a130a721972112c3f508220924503875f199a285c4a683f1063a34ac50981cf05fa34641d789a911aa2aa429f8493097608942aa8bea8d331de4584424994262d3417c82250742281a112ca130fd234ac6d384091a8e10446cb81cf187e0fd4729825b0492285c3a88df7140a22c41ca8e150f52253429f8c5712362a841f882390eea1d7434c86730cee1a7c60188d30d3a30ac6478c15180a319446f8bb70a6e307c2b18de71a3a38fc6198c4b102a203c6248aa31b0635bc62f8ab318e2151c5fd8ac5193615d46448ac90e962b445488adf15ce1ae45e5870f150e25047068dff188632846cf8d8d1af6359c6a98d3f1a4a15b464b8bd50d4208944dc8b7d049a08d411747e9877a1fa4504469d931a165434e87ec8fd316443f44d2b8dca283a694c53f0a6e26a2691cc431bfd30b63398a0085ff259436b407381220bfc0394c0d89220c545254b098b1e1fb2522c35b148a0d72204c3cd0812234a54ec51116111a8634c8c2b0ec2168c60a86a10d3e0fc252dcc7903fe31ea29dc139046a2f6a152c20318a231ec62c8a9c844b2dac0e78c3f000a0894691853b140d08963b08c291856296c60a8c0b190215cc5c88699044a284c15283f505f90a966068a17129a0fc418e89a9054a2632606caa90a7e1a6e1268a548d331a6c34c83f094df281c03d83ab174524561268147046a14d4118441187ce104446942259426051c12681cf0a7230b411247e9942e0f241dc895b0ef2234c20487e89163284c1ca8a6f140914ee68885a3182a284c50b894d07e21a7c18e80051a56284c4a68d110b46305448a853b0d0622c451a813d17b6283a458cb6b1a22168c60a813d1426253449388b112722854694852f1722095c60686e1141d34ae0e78a010a7e216a29dc1cf155214ec1644d29990203ac578810702e5348e1fa82fc9a43284c29b8b049a3716545574915922a346415289a89a232dac2b54bd598b631b466b43f587960fd446942fd942e344450782fd129a0fc418e8bd5133a1b946688d190eb91fce2c888770fe52f56103820b0f5a265462b42fd941e3444469841105fa34844698a170dca346c2048bd5063a25341f84bd59422284c438830f17a934864ce875e97ab284c1c98a6d17a9347e6448d3c97ab2f543674d1b8a66284a17ec25b142e092446988df142a14d40e782fc9a331eac3d684929a2f124468ac09106a5344e50a892f116534463bc8a168bfb174441c88410bf9343e4a6888912411a4e1f486929a1b19e430c4d0b8736194a0a5c14b028617525a5c0311695253e1b98865129d342601f803d0fb9189650a84a504fa1892682ca0701be32425f0c51917c11e0e3c186071a0a1292603c2990a32301a683c367011228ca682c8530565340e1e487ea921f354c4878d451a8e201c6928801188e34062b68c83192d33fe06684a4814302840f54cfd8e6637aa67dc7a119f133b6676899e99f3181c5bc83590112129220fca15020e115420f433d866a026419e4add823a29822b6cadd0ad91b5e56e86d68aeb2b742ba4ab795ba2ada2a3cadd0a8d159656e85648a9b2b742a6457f95ba15fa67bca09077a0be40498a330a7a181a67aca1509f60f4c2144cf397421eba677ccef142133c6508807d19df26d43ff4ced954e26a2236c1c908d933ae50a84910202339a674c51901160d5a4a7c94f0949339e50a8b0f10a6193a25ac6730e7e1aa2258c4b10969339617d8ce3850e09ba56cc9550a5a249a358c89b12962492318c35906ae0f2414e87f089f337dc50b85a51bfe06dc5728deb15b2379c3ea8e0c868318c430c83410d6113d627a84f91981338601b81c50385337e14e829505220dd450b4cdd8126319a648ca07006e29d262ac95518a92b361ae806f06a5245e286851b134d238e4da880b134522566928d3f121e2b1c6b38acd1af62b446c68a911b3e2b7c650891715b1216644a8c90905335dc6c78ad715222b7c57386b917961c3c54389411c1a37fc6218ca11b3e2a0c413c8591b050af615e8829104e0fda231c8e308c61292381c703141d1ab650686350d7a1ab266dcb87141d336650685910e7e0c92403cd45100e351a66bcc8518a224d266aca0f0b7e1b9451346b78b121adc3544cd38dc2196a0f8c24d015307c405481ea8bef172c2fb4c3d8482289a3a7ca17023e30f2043c0870e9d334637186e509253296659899e9947270427d89a68c43283412581530c4130de04983bd06a52b7665282411945150e56e8543199e307a2a1c543186d333e6148c2b182e296c60a4ccd9aba32cc6ad45078a0e332e4a58a169993225c5b34cc78a662af61818b0491572854315876d11562af43f0460f8c12183c25b4cc58a720e4226dc9c109b6269a184ca0706121242144c28904dd2ab650b850f0c2d22c64a6892f124d22be50a88af155a22c2661c5e70bd2124a660c1a9034a2882550c9251542246a65fc53902a608c265eca09077a14f22bbca170aee130414c8a7f09b132ee6018757186630d40d58c150b452dd611a82288eab2834128824d16ea1aa2114c755045132e650983c117420e4265bca0d0a5a1a9265acd9b1b3a21646c189ee99670c4c50949119c1624425a9c93116a52ace5598c6518e132c650a89b30fc130e650789b31615)))) (q (q (q (ReplayFast.packedGroup 6 0x1faa27cc559141111be6fb8a17180634e46a786051a82381c7048d7d11d211bc6c686c109f115366018a3e88e3381c704875108e211bc48544f98a9a2b5c5418a9109f1343e4978d0e9c2700143074e11963205dc08487e09007200c504422798c2089a384cc790e1231ea6a8cc7918f607fe0ff8d50970f31e463d8b8703fe30ba6afc1371abd38161de83949bfb0ef461d4df584ae03426b2c09304ae03426a2c141028a37f463049f593ea1cca4f6cc651906335c6fa8c46840731e463d8c47040607fc4f64c63877a2812473c1a51ac916962d28dfe900f0ee415a8c628877381c70488e70876288a2adc0550ab513e665084f8900335146a388071001380e3be83749bfb0c546bf4df597761d820afc10702bd306660c8d409be700c45034df19a72372261fca45159a30fa6f7c9e90a0e22443d28b8e9bdb36546cb8de986de0ddc51048d5807a23526f2c2f902460d720c8cc17032230526f1c0ed01dd013e161804e947f1d841fa8a3f185137862928ddf8a5a248a6eecd9f1522328462189ea885f10c421784551b15376e64d85749bb305140a08d169baf0de44a74c339866312255fc91f157e246a6eacbed15f5374e0a08adc9a2f155468b4dd1849a08ba6e7c0891b9b0de41aa4973853215544b98d169b97190c6154d15862e34526e4cd4f1a81371e4da86e51341371601e81c28ab3095c2ac4bc9856a2f226e1ca09056216d46b14dc194260c3c39ac735142536fe01f803d0fad36f66ca8d971a9a0ddc1b781be9b7724845528924996b1e9465a4d6b9ad638226dcc3bd131d36de3b08c5a853f217c1a9829d053d36d663082309b671cfc64c49dd8ec224d2456c2f90c0e22b227cc4f913ba2dac3994db19a4e34e24a7c86b129d36be2888a130a6e0ee4048871505b20d4a476ca0d0a5a23b26d6c2f9072936ae6a78d411aed36a60ac818502e930964d88c249b4b1db468946c1985230ac60584d10d81368e69e8c971aa615b469d8d25159e34e43024d819b0635f46c04d999b122ffa456c35d06b20a2c4564d93992e15b26c8c76118b631b26c5c35d159a2e326c3c29106a5361604981f09b03363456b8a831522328456f8c431bfe38344a08a889aff0a441374d7591122e3a36dc6db0dad35ce03e87fe9ae3023c0684d6b88de11c42524d69911223c26b3c29d06a532d64448cb512962a945c74cb5929623c2348c69114251ade35b8a0c96d735e46c48cb516d6366a6b2c23d02e1358e04480d69ac3330c249858d0a9d307644d89e90cd23072319c61d0c6634326afc1d102311c0638085ea98c70c3c1d183989007024c06842bd874624bc4de8803106a16fc68c82bc8b97124c2b2c5cb15350bce2a6856513ba0bcc68e45f794122834631859110ee17da618c89b13d2272c61849d193a22772061c76301850f2e1f383cb0ebd357642b85c69a170ec46854ca7936a329a6adcc79040631ea669c9e919a530763d28c1c97b310a421289c117b12cee04a8b3a9a5f30546978a0c89c726f42714d2f8e9234ba6acc58f0a9d355e121823092232b7c62189109aa3080c2524d4d87e612946a5cd9506e6365a6a4c92f0f4a249a697c761177a0fd2488cdff1bd638346fd8911151130be6ca8d9707e630bc3dc4c258eda1ffa364c1211a5d1b0636086c9096d0d361a68c2498c716546314d4398f2320a136c26704da1aa25e0c3bd178134ce43987ea999b155432e4c63941a164443b881314512fe66598bf88ef31de425b402f805e34ca626c54d13b9239647288e714452a3e3f68a8f0fe1200640084b696d70da46b64a87950e1c3a51cc4f309ee2882210c4211425225628c8699142d15ae5b5856a8f2333343c8889490531e4441444f98f2213e21fac3f516d628e24f5c79113d506de3c881b6821f1e440874605999a1e4430249dd999a2772291cb6b07ea148a567cccd159d1d2e666874a82932dac0a4454d96d60fd42a6494996d60fd44a4474996d61d2236dcb6b07ea1b6a600cb6b07ea30022b9cb6b07ea15ca297cb6b0a5d15865b585608ec30fd43b0459b87ea2dac2cd4ab187ea2ac2005c3f50016313463146b98f221ae2387c7910e1d35066668d6498970fd46254c4987ea312269dcccd1acd1c6e339892f13d222443d2871a960f217449347798ef22c1c54787ec9a6f17745574d3590ee16343f346fd899617522f5c6fd0bd6195a699c041005934be506873f1a5b162c65b4d2b8782197268dc10114592f660848a268aff21dc5454421877a1c520afc42502be10840c484248acb0fd46668b6b0aca2774350857e95131e445448bd8996322a444d8b5d142d31ce5cf885a988324e40b84c3f86d612925fdc46309b12f2e28c874e96fb188c6584b4d8b222c264098b129403226c5004aa9941a16444aa86a88b0316042bc496392c615b2551c03d137129c649c891c93b726cc65349b98202235624f816e91a724bc448891c910304040b74155852a0d5a07ac15501ea12923f4c05700c21d623bac891171d1d7611a892f1272285457c88928d4329c4698469f87ea312c551469d98e6276a34cc9e91136269a33ec66d0e7e1c921cbc3971101104633b813f14191026513867d0de50466080811887eb30fc0e78c4087e331946388bfa863b284c1d1838e85fb08242c78d1a849301842524225849228446958a130812) (ReplayFast.packedGroup 6 0x324c69e8d531a762b3c3098d411a9e34e46928d1d093e0e8c15d82ce80ff283c0c88c8f036a1464628856b1976312462c8c03180a150c6258c5d0d3a326c2ba8a1312e634c434f8ab30a8e167c4ec8acb140e14fc28382ef1b4e1dcc4b28a150a5608d471f832d141e31440c881b5140e15ac65d8c49142625cc698853f0a0e0bbc6d38c8f0a3231646018c050a86312c62e869d193615d434f8ab30a8e167c4ec8acb0ee6259450a852b036608d471f80311632061407e8a0f0322323c0da851918a215ac65d8c4918b2300c60285431896317434e8c9b0aea284c4b98d310d3e2acc2a3859f13b22b2c29f850705de369c3b989650a5606cc71f82431bca35b403f8d1d099903f611780fd140e146403c864900fd03f668e85d314ea03f46f245d39ada1332196c32d142a14641218a5d15ba345c2aa827506a60d7468e81e9178a13341b08d6c865b08bc0e581c9173e05442aa827503ca0d7457d8d1d099a11141c38d6d08a6115419685d280ff003450383a3057601fa3e5cc03180a150c34f8c4b18ba2acc647854718b21a7464d85750b3e276456587a50a0e259429f82ef142a14ac0d982350a3226d471f890b1b8e315449281cf00022e041178add053a090c68b8031163206146f28d6d0f963474266477393b21e9428389651bf214fc1778a15140e08d42b589b51c7e300c70a88a9086a242c6e38c55124a14ec6328b81182a31b43b985a313da325c2b68c931a7a354c69d8acf0c2635046a78d391a4a34743e5803d0f8e0e8c3e882f906162ddc487835c92e7141c50781b5142614fc1778a150322146414c83b912e605040a28dd907aa131a4b9c1911426141c50781b50a7e0bbc50a8a0712e60ee414c85070a7e0bbc50a851907ae0f5468b82c305d62ec24b9c23512e6297456e84c705860bac5d84973845e072c0e48ba1098e0bac5d849658a7e26d444d8d291b8e248c4658b810a59243e50388a9161e242c25d8d330ec633420d0c1af034228820eeca0d01160774578813516321d6401584a48abf0a541c4826e898f146414c83b9098e25ca266cdf918ca28543698de71b06385462c83f118da326c2ba8c891a7a243c69d8acf1af6363456b8a910c2627ac6a08c431a9e328469c8d9f1a4a15b464b8b871905131e15f8d1685df327c4488b8f1b8e34620b0c29d0abd02065e48a1280ff281c11a8a150a0e127c01e879f00e202f416782ef12be01fc0b08081099a131a4afc23502721e6415842ef942a127c1d1803d056a1e7c17782ce90ff2fb401a4791851e257a2f5c52d0b2a1b9a27bcad11b1a377221bc28f094906d60c88a0f0a0e143421b8a13061e14dc0e6869b141206d429b81cd0a0e22a41e98a15125e29541258a0d0f22281a0dacc8b136a06d414c85ea836b1e94503823510b62dd45968a55141a10440f98251036a16443c486a5125e048450a879f15da13dc3ee829d055e11141d8839b187e03bc61047dd941a164454787dd14611f2e1d1803d0f961f445b487fe8f231e9459089208e1f163c51846d18b0a1802152c761000a0a9460546c391222e3a2a6c7610a9a30aa30ac6d110fe1ae44ff85970e1e152a309ca151bce1b4c6c044378322141c21b81cd14260c3c29b889b0f4a281c4b58a550822094430989228bd714340e6853707723454503896b17d617aa309c995000d17ae5d08d4488530ec45104423942a10a45248422887706fc2524191941e285c0c8843b11362d0211dca090126200c02a823a887706444f48a170322281c509843b15ee28322a4c5c310d6171a246cd67146111be5d08dc08877226c616423b86a6306c14e84d30bba1fb2112c49d09ee0e9c11f8548823304dc08c415f80aa2bf2070ca1501c2038c0af85b48323285c44d8c03180a150c34f8c4b18a231745598c8f0a8e15ac65d8c4918b21a7464d85750b3e2dfc5038235142637dc50b8a0f1b06141c70a848d039e064450b853f0a6e371c30a8d190a7628345558c56832325ac5f58a550dee10440a282510322283449185550b461e944908d0f126628546f3869b136a26544f2898514122e4463282251c7e1edc6d38c6d13da325c2b68c93047605142aa82e10e6908ee69889d90eaa34f4565854d1aa624d469d8acf087608ec62389650dae349c2378ba70c122e9221dca0d12c216446d38d83162612dc5b088730d86265c4c7843b1ada184a246ca071426283c485848d02722dd2246ca0f1426242c5038235142e141c5068229082205040a289230aaa1e944908933125617ac128848d14aa07344da89a30a3e38645468a09077a28fa2f5c507141e242c11a8229082205040a285550f4a24844998923142e17ac50b8a0d0aaa1e946878a150a0e2484495893312462e2c0e68511141225ec4f289870f6e001c1ef8c53181a36bc468809100fa171c55485fb0c621f742ee45eb936a27944d189c30a3e38643c88a0d141e164455486a511922a3c51886570bd6170c1d686f28f2328241de869b049a28fa309cd1d0f2118465d38ba50c22184c37d4d33846a00c45df8b69065a33ba546c9c30e7a2a3432b8d330df528fe51f88029c3305040a2855507721cd416c82bf1bb11f763de87c117591da63b487f50fb9385e3b38922968327a46534a3f877a30dc32e8111004e2e7a485c53f0a6e26d44d048e987722d0438a455980aa)) (q (ReplayFast.packedGroup 6 0x283c5a081911bde285445486e1136a14144f48a071426141c0d981b7053a10c414782950532108c0d787a5123e24e43cf8425020208ec50483bd01c2086c02041b780fe283c0c886e1136a141450981b7186e2822020ca09181e306c06c84a5011e0104248423b8f4a28343398adb151e33642c887c50bba16ec59142179302169a0dbc07f141a19cc0c880d31bde28545078b41113622a437089b50a0a27a450385070e7e088c10d82210b5e1e9448f89390b222aa43528ce116f5034e0c8807f140e284c18781b70a1a283c2838217142a0bbc50483bd136a034c26087a5186e024c12b8431146608ec21184fb0a91034e03f89e9141e26d450982ef14120ef4503821703220c3c0db850d0a0e283433987a5123e24e43cf8c07186e024c14e8431051e28cc60d8cf50b6a152412880d300aa28c2177ca0714262bdc17745038f822eca206c40d082a0f2e0ba8a3502e50cb62a28c4885df0cb45098a07042e28541778225061e1e940c8807f036e14345078507141a1cfc2a685c30b7e2a4c4f4878912462b6c29282350b16153c2c081cd064a1f3c3e487c5096e140c576875f0796157c547454d941a1cfc50a8225061e1e940db850d141e141c4da89e90f12248c499898b046a07342818aed0b8e157c66c88a30a99157e0e6830f0a1a2dc41b789f704863864118454d941a1644554892b0fba17ec14e8a3d06ba0f245898697106513361dc88cc887b32ec624432d9426281c03f867315ee2832177c53714250ace3e28a8e842f37bc03f41f3953616ec04a85dd151e18c414e832b06a6171c1e4886511ee1faa0eec50709821b2437f41b78a0e22a41e98a15125e1e946dd41b58b6a035a0d0c537100d06062928b4082b322a41e98b4081fb08d40a08aa280ff06446018c050a861a7c6258c5118ba2acc5078d830a0e38546478547036a38fc4da8519140e2dfc2b58cbb1892316434e8c9b0aea167c509807f16ea104409c8a0d182a168c3d286e7125e28546f386d301fa2b0c6d38e191a622764565815907920ef45bb8a0917221fec3fa87c70b2215345458c471a3a24b46418c89192e34f42b68d531a4a34ec69c8acf0c0a37e446588cf13461a940e78c8c82b3284c503807f16ea064428c81b50a0e283c6288b7f0ad632ec6248c59180604e460a85a301fa38646988c050a861a7c6258c5d1566323c2a3869d193615d42cf89d91596369c4f28411028205142aa87a50dce24bc50a86d31bce24ac49981f31b06265c4c78d6d1a3a1d2c6448d3d1aa634ec6bd8d8d15ae2a440ac8519086a0f546ec41598f3e056404981810d3505665068e3f1c2a28245c885910a9a05645068e3f1c2a31945ea8c970ada349469c8d4f1a8235dc5418d891942310c0db8deb0e66366c617895d0e7a32520acc9eb188632846cf8c2f02b225720c0c1cb02a1056639e832481fb2dd42088141028a1e94373892f142a1b4c6f38139141a300c60285430d3e312c62e8ab3191e151c34e8c9b0aea167c71f8d831c2a248c454889b098e37e469889d9159605641de8b7714122e443fd87f50f8e15346238d1d1b4e24b464180fc82b334c45ba84111246226c6fc8141028a15543d286e7125e04e450689b5191e38540ac829d052a31845cf84c90122234452a852514661524128870e82b3276409c8a0d1b4e060207ecc891b4501fe5038a13046a064428c81b5141e141c29f82ef142a07742838a0f036a284c29f82ef180630142a1869f1896314462e8ab3191e151c2b58cbb1892316434e8c9b0aea167c5bf8a07032214644da8e3f1c2a25946fc89731a621e944ec8acb1b4e1dcc03f8411027205040a28217043a1b9c60a85550b4603f41c48b7715f61f043de8c61088623446b940fd93b234c428c8181087a0a54630809103d501fe0c881b5140e284c507853f0a0e0bbc4b98da713b21e9469889651bf208d42b585191c7e323c6288e15065a283c0c88c8f036a1464628856b1976312462c8c03180a150c6258c5d0d3a326c2ba8a1312e634c434f8ab30a8e167c4ec8acb140e14fc28382ef1b4e1dcc3d289651bf2285429581b3046a26d471f8e150b2201fc1e48a7707120ec45bb8a8b15f61fec3fe87f5053a311c0ac8a15140e08d42b5803101fa2ec458c89fb18561b0402c81bd0c86114c15987830a9105665cf822f15ba09441258243178a12445a3812103d2110c4688075084627e41ab807d0b8e06844a7815919c101fe0c881b5140e284c507853f193e141c17789731b4e27643d28d3112ca37e450a856b1976312411a89b51c7e323c6288e150f96229403f829d051e0a545ca8a8f0ffa1fd43608c4701fa2e7c1178add04a2092c24885550992234429687dd0bd50cb65048093049a0ef4068822f181e01fc02a81cb03920a741478b9502a21fb460587fd0fea311c07e41dd941a04e41258bdb045e242c0e581c91152226c3cc81dd030a2e7c0a885550abd061609c8a07046a00c458c817f15e22ec41c38070830305140a08555180630142a1869f1896317455985470d3a326c2ba859f1596285428c8be11bb228245c882750a9a34744968c891a7a354c69d8acf0c2635046a78d391a4a15b464b8c6519ad03f66018c050a861a7c6258c5d1566151c65d8c4918b21a7464d85750b3e2b2c50a80311632060460a85a30ec224b46418c970ada) (ReplayFast.packedGroup 6 0xef444749ed8b8635721fbc8b702c6171a1b9cbad07ee1d7a1b7c37306dd27ae6cd85a6927724ec46d88b281c3283439f80e093af051c5ba49d5992634f20e9c1d314ad1bd642b86f4936f17743bb8589155d19b63368b66892f24e424b849511661f841a583f686b702541ad488f8a2230ea2d0c493111e188c3f045718ae216824d1c72d144d1b462888d14854b0a946a146bf974e183c5d246bd8d7a1afc511426d9412283413686d0931715842d1431b9a7a0c666a988c2844f0c6418d8226845b04e41164985807a0e8c05e49818f521a4236eca0f0dba138a21dcc230c0d0dbe1bc836f087525ce14e8a3092cb1dec2f549539b1e367a4a7c04710a524561cd83ce921f30a40e08c2a854b31944f682a519ad23a66e58c288c173184305471594260ee438a46a98b0a1aa2177ca1705de281a44fca1314be23a2349c1d500261a4a319c89f0dba18ca2cfcab70b3d151e2a3859e91ef2adc56246b98a8e2b122cbc6b90b2d15c635c857091cb34ec56748d19a7635f2461cd3b1af5158e2b18c4a8a87150c6254575993a15d245ecc351891201e3a28a8c8fd72e7c60647dd9b72284a237c46f142518c646c86308fa3334445e4327864e284a3e6cabd142515262a48a108f97318c5094789984a28423b9cd7114111d866858a128ebb252c60e4755839a2452387cbcb142d0bf610382fc8db3331c50944b5896a283236bc53f071d1b266628a128d83095459b469f86ce146417c83b901160a641af464584961d52320c3d1027a12545ae452987c2357a112c529044918561e48027072109c61388ce48c270f544a946058c8a285a2fdc7a7168917ae4078b8085f70bec4eb410b8212042a2e9cb6b17c903d604f80f48323064436b45bb902617722d7cd350b95160e5048b9701a9012650480df009115e62c185788adb188c16e456b974e2e9470980ea864f0c0c1d08a6c86430c9c190455f91ca3822271c4e3141d07460e881d317d9153609d81370921151660086d68a8335ac703452394260c3c631442f9906258a212cc6517a90d1e291856c85bf073412689b685bb2854497876d0fc108ee363864084370b7416f80d083e71d8449641ad849a073452a419198a23002070c58b0d4901fe29b807e81a7310c6f58dff1bf6383470589410c2901fe0e6869a8083141c507819100fe284c50380d3168237bc4da86e113d2141445488a5113628540208a7701c212ac25f87990f4a06b40c880e11426010417c830d062229dc03f80d31bde28545078b41140e13043d28a4f113622a450786e1136a1414283823503e616fc54d85c7012a086c2dd81b7053a2a3c2ee84d305dd086e3cb84551b9a257a0f9c139046a229c45289e90a4a21746b084bb098600fc2488939110106b650a8235027206b46e1845508450386283819100fe281c0698a0f168237bc50a8a13008229dc17c8311061a03845048a0d0ce622a44f481f3051e0d1c3d2891f12721e7c2da824d01a907ce5098041061a0c446308a07046a141c0c8807f01a6283c5a08def142a29dc17c80e114122834339889b11521b844da850503e6024c6338a2506aa2ca406e80df173e152402a88530062111458c81210c861aaa0f9c30d0622318411a8a0905f229dc37089b50a0a0e1410d822112ee024c6338add022e0d542da855506e600c40eecb690b8d03865068673113622a450786e1136a14144f4873f046a318407085bf1536171c04a81dd053a0a6411d862c83bb1e541aa837903ba214c2528117088907765068003006e1f3458c88c31771038656d8673114e27a468c8525123e12ec2c5893909222c8c080803f02dd01060c8807f01a637bc50a8a0f1682226c45388a511521b844da850513d2281c5098507008212ac25f87990f4a038414e8431052a108c0f98a0f00fe034c5a088a9032237bc0708295053a01043d2889b142a1b844da85050f32293c45388a513d2281c509850703ba13043d28a4f141e141c54781b3153602540db41dd94120ef40ee41f3884a13043d28a0f0a0e2a3c0d985bf153607cc04a84d306920904177442594120ef40d6ca09142a08d409c82531b86303c3cf81350eba12740d6891f172e21743908b3b01ad0bbe42d8a5d18e6257c5f180310136025c06241dd846a04e410d82211b86303c530810703461d740bb891f00622d6c42e41b7843608840f541b38f4a21746b087c5098503860c8804101a601fc6f78a15140e03840c8807f01a637bc0208a4f140e283c5a0889b1152285437089b50a0a1e5c22a895f043608844ea40e1941e2d0444d8a0f0dc226d428288a90f2e11544af885b14ba022c674809f17c501060c8807f01a637bc50a8a0f16821b844da88a90a0a27a45038a130a0e283433987a5123e24e43cf80e1053a10c414782950532109411d810114120ef42da824d008103860c8807f01a637bc5078507141a19cc4f48a0701c21e9448f8a150dc226d42828a13036630dc50441b38f4a28343398a0f1682226c45486e1136a14142838adb0e7e06cc50789e9141a1b845a08adb0caa1c9c45288a70e7e24ac33989b5113622a4282850707722b341a98095153614942c581dd096a0c944298b2b0db2150444241b3847633642c886a5024211140d983c9077a2c220d9c35d140a265c21788710a92000c5b984b681c301fc506867301a6))) (q (q (ReplayFast.packedGroup 6 0xf2452180b71409042e2f087f70bba02e440988b90e761d0c3dd886f0cb102e616582ad08bd02de14f848308e602dc05c82a1015605bc086810a82b7056c1ec8a1509da13ac299838f075e0e843c4807d012228aa0adc4eb0a66056c1ec8a1507c6285c276853313262044407888914d5056e1c783a3075e0f6450a876d0fae0e841ec8a15136220d41d183ed11520ebc3b68bad02b6125c49b8626892f0ebc3b68235092e00fc0b7810905b91f5e49787d694b3124c2c58b2685d30f24174864a939b01542c88b4301a1158e2b18c290a8630146018a591855146e50b851b1399079e06e81e6869709ac1a5437387460dca15ec2bd142116862d08a1496b715545ad43478ae60d1a53cc85d18ad15ce2b98c3e844f29e41134c01892a30f25e4cbc914192d666628a08965732a4506488d911a300255dc2c1189129265958a12930b2614503493b927628524f6c9ed142120265248a108187202406149a1901630c2450c9a71576268218bc31703ae01d222fc45f14111a4e1618b588b4f203c4504565901a1592007c00f0d250e4e1d48392887b169c21e4429885237923b8c20b0472272c3b84d63803a00646054d618046007c605471d8a320d52388c81305561c4438e86f2830f04840c386aa9abf1f1c68e4d5d941a04e45ee41eb84a207aa58ec9451639185e283894b142e146430b4d4f95e20f2a164cb9f059135164a58d489a87285c28c87989113252c4444d418a2e142c6604c278c0e2912314c61f184d0e5e5078a150c52334444b8397115d34ee26987a10f3a12dc4e08bac83cf285c42981e70c0a0a3c08b85b499ff0afc1618b9f057e2e846308adc8cbf24dc32f86e6814722445c34029824a00a40514cbd9412024c65e40a59122276a050c0a5014129460ce8cc719fd111e50b844b14a2111a4ebca13049634a411a8cbf058a0b1c5cf47418a72275a36cc8990db10d163a083449a6f00c40384cf581de33d2699c09700ce07b2037c09f00de07b2695c27d084534a650985391609345637089b3134d2f6650a807d00f6214c5ec4d0b973e28925c6c419020e105419b833d171903be0778de301ce214a67acc9114e6214a5c5c3d10a720b045c54ce592aa34da19aca11074201dc19a4cd78b1e25543254cc7833a01640ca4bef8b6a07f45cb419794a6065a19cc36706712ebe5f7849095af19a45d7453d9b1e2b5c5488adf15ce152c54389411c1a37fc6218ca106d2367a0f8cd2b142504ae50483bd061e093461b888f012614f409581f109492e1e49788788fe7256c3f943b7853a1e041ab40e39412038c1db80d48a6714cc5094ae5942e2e1c25240d39b062a0c6508df9142e379c6218dff142a2b9436980d2984f1ca461347339b3a1cca662c257010d309e6138a0e923324645074cbb95e206721bbc07b17450dbe1bb836e9953068c089819c92331b843948918993b01dc5d1466d8dc2124c44b86230cd9326e39c874112fd325e3cb8445141a04843364c8d96160e5c25b4c83940e0eac038460b94aa075c305409d813a01a41ac49bd941a04e44de460b846a182a633c51906bd2f862aa8be098c724e449b817498af16546b04c4b9b4a2852624c7a911a51a260848241007e1a240b74c3f9a22250c60f8c3308491c3e50b829507ca1c3a61ec9390c8d30ee14a8be0972b284c65983a31729135e706894109ad30d636f85b8985f01f403b85c696db069c01b8e10854f0a9c15685c686e721c41d08372921315541c647e18c462db21a5c7e111660d2c4844c258e02170c3794c2185f21f2a60eca0901ba358a2afc55f1c0d3036504808d1be9301e140875e951334744e844d793d22a2217ac2f509ad0ea61d48a0698031df45814249963202ac1244bdb94260e8417c838e97ab181c19b4bcb86b20f243f340a7814e03340f64bc9834e012c3c24bc5942e2c3c3cb4a67893a299a5e1c52b0a6228825dcc7a5127212543584bb7941e26cc3784bb3849a2e7c52a45cb935e172a5caca13077a22c25c5c495178522ae4558a14970f214c146844a92e3047c4b84abd861a2af25c0c0910ba52b063a58ad0937b33040ce474d936a1d32455c9bd142a24fc45545ff8dc226d4560445f8bfe2a5c2fc413182622e0222dc45f08b628825c0c12709b12a163708ca88b97277c51145b18b62172a232c46509ad189e31383728ba7143c08f81ea82bb143c0ae45a78eae30cc54288bc810f282406e808681a7360c2e98a830e66169c0694b3187720e62583ccb30e692aae3fd8b3091131e944978889160d22864508aaa9583269456089a091771fec45d8a8e96f7282412b8093077a306a5b9cc830ae92dae42e8e1696cf04d42524b5b9baa12425a2c8a912350c6e644831a96771c84391891a966f2044407885d16112bee408880f10ba2bea595c39b076222c2584c9991326246a57dc9991326248a567c01b003200741584ac59aa62392361c7a50d851cb658c872d18792b0e29c8a12957b0afc6bf49d19a6227644e84ab78f4a26da1d9ca1307360ecc5024aa387362d1a549c3a3176d2a363b984908d8f1744363897e94bf249437386750a49293e1de88b08b2f023c519454b8b2e152a447c30f111d1e8e52588988b431e8c3d385a08eb721dc3ad4a49937a27b251fc78110ee0dd251ecc65068d1de62ee877893ff0a7441f835c911f) (ReplayFast.packedGroup 6 0x222c4d9862b0eda22d42b4880f17ea3344271459792b228342c883750e8a230433045698eda24fc2e1881d11be15f436644b19966284c15c838e88af281c22b8a130e81115e5618a13196618ac4d986e10e522244503845714121f2c5ca855707521ea449f876d0bb2140445a87f51919115e5618cb3140e1cdc4488811101e198c3708a17142618ac4d98633127e1db42fd8647116a33241e8845702420ccc3028a690a0e283439f85910d6e146464b829d0c960ba41c9838d0f5215a4315872913661b845854469988e000c52d84a4872f202c6088a1081872274061419f941a067451d819e863f01a404d81ec860f05145ba430191221f5a178c28f06c60d5a08aca51022a1292165ca1107422fc20bcc24d1005040e0ea8d1a810b051c04284bb0bd228245038235142614e45128a4d039622645a44085872e05e450b80850e3e1c8c5078103140e08d45098539028e13242f38a09149a226436484b11691040e4048a15092a0f445098a07074211a41cb8179142e02140818259141a1c7c39087230596284c2cb889106020c1450383a102f2285c081871f0e2628541788adb14120c1c18f8bd88b2f284c50382350a72051c69482c5058e2e7c5128adb14110b2e45089c113661e743b7802109a225541658a0910ee336455b44b180622d540648a7488d30e5c0bc8a170e46281c23485e7142614e45c58c11142a225c4ed8a0e88d3281c11a8a0908d214e45094469828e28940e481cb19710e5e29a83970bd228243aa8a06872f11a40bc8a1707c614d40e6850f0b2e02140818259141a1c7c3898721140e1d5450485e70b2221dc50987cd06061ea464587e3138228542de8a15141e284c1818a0707c6205433f83970cda132c31184b08b7b16f450a8a0f14260c0c50383e30472132c31187b3072e12c22dec4930ef62c0a258c1210cce30e445780830bba118c25889be8b2f281c0bc8a170a6a1d540e6850f141217a42f388971426285418187e282f305e429c8a1282f305e4503808504b208d4506814714260c9c3e682c5058e1d6c4b48a25141105e604289cb1136281c11a808504b2283438f8723028e32944cf8a13160a304416282c70eb6342c504408584b21c5c3908179142e284c2cb8539058202144cb8a06810b28341e483bd141217a42f38591010905e60bc8597942614e4151417982f2284a18fc27d063e0b2a183ca07177e2e8c06e8cea82f3096450681790e3628520bcc17914120ef417c82c7058a040c12c8a0d092a0f4438d8d070f4233ac303859682f31ea45098a0705820b14163817900e622620bcc7170e4209645068591142614e450389970792040c009871b141a285424a895519d6134458941038e3e1c4c0a38a07046a00dc648806114260e842de807d00ee0c1c44c810302ee05e448c85ee860f281c01b82351922284c1d08a0f0b7a01f429c806100ae3414504871f0e261c8c0a38d290f9a2ec418385ad0996040c6618179148217ba017c2c7005d202644b87d7936622823ddc3a105951dbe3d084828e77011c06c46dd858e20c236cccc102e918ce50982b9063911a61938a068547284c34883a1140d096612c8a170e460a8c11081cd0392072c5078a131132190450a84690546283c0e6822104b2285c0e581c90e461c4c38f8a131132190450a89b315d232cc2ab880f071e282466183a90dba281c2e1831d0f4a2cd2234ca1108d222444ed4469839607245098899044232cc5828a0685470a8c29c8a128547216c503425984b214d40e6885b140d09be50982c10e29096644d8a130db211a45048a0710b607240e58899046a17a450782a3142a125438f87210e46051c34883a9074228442ff88831572056c5fc8cb3138e19744a58633053a232430d861915f2042430e8b4b173e09643d2826f16c209cc26888928c670f244a58a0f0e3e1c4c3d2863310321fc46128b6088d31b64507824b14261c8c0a38469046229340e58899077a0e4432e8a11196617fa234c235140d0a8e39d82a319661c8c2348a11101e222239dc88b0e46276c507446993ae281a102c469040a149a38ec1a3020e05e236cc53914251a563fd8b9c8ccf1b645094659905e01f405e462798c225aa30ac89b1296246a306c20b040e13a644d894b17ad13964e58cad154e267a24bc6671621120e50a84a510a634aa239c9e90a4a2b5a1f7c5191a2d0fb6506859112b618321bbc0550b22066a178ca15092a1e82165ca070b6a0ddc25242ad80aa18543f342a1853a1e04522429f820e068c1e5415b97ea329a086c13d16b9042e14c871c816f096c12a80e50d7e2822031ca1307b228543b688a913620f8c50b893b07de13b42758533016e018c08587a911321324446849314d61a5408689e713c6292c50a876d136224ec03e80770f12283c274886d0c461c9c3b7410d936202444d582f11456271c4e1807d141e13a43c4872711f9042e05b87a502b5018e03184bb108a13b42758a4a80c712ec42280b707b228543b689b107c6285c27588a90a6601f403b8a0f0f1220b43608393071e29b445887a9077a2824031858d101217742f040b78a66203c408899307b228541f18a1709da222453540638a6613b41ec83e3142e12ec4228a0f115629ac031807d09d61cdc3d38a150eda26c427288a9141216342f4810b0e6e0fbc1f683e307b2)) (q (ReplayFast.packedGroup 6 0x285c1f1850d15520ed40908605189e052c5928455081a01d460443ed84de25542c887a5152e284c32e864105470a8c5218421169e2dbc34b84b68287166419089991326202c408880f19660fb45fa867b0dee29e4299826f0cf61bdc2ca85330cf6252c49389390b1a281c6a287c5046a00fc50a8a8f0bc20a741e486d102862204437461b8a0e2bea1f6ca0710221664407885d14262bdc506873f07d9166650985370b3204e43464599942616643a08a068b3328344cc89931022203c3d28c548a03252c6ba411b82362982190c9991326284c40883210a6e07342cc8a0710b62832190c999133a264c5098811101e1a0c3318aef0a66283c314861b0e52281c2e1881d10420c842ee8bcd0f4a1402341c537039a29541258a0d0e8e1d0450345cf846a26120fdc1fb01de098a2ccc59512aa1a0a2adcd311a723062275c3a1056e00f418443af861e322a060ca07075e0302029ca090782014a267c5cf0b32156a0a5cb25099d050e5098143029621ba273c4e709d60e3a029ca0900a630324b7ca93142512de3de84b686c70d8c5084969853e16d21b1c36314c9258e50983bd132d0c761d0831c89f3282402984f892b72824049824d1b0a306a314c629141d154650983b90c92291c5d045158a2a1542043ca09049a021a35bca0d049607340a9893c88ff0c3c23f454585fe151466d86b69027327450340d783562832044ca090112027406b44f18a660f8c278437d8b220e342108a4316ee204c2ee437b86fa0dec660495987920e524a7ca17022e11542224945973e24fe56e8490927b283450b84b3019924ee4a2892b124d24c650483bd01a9246630384a5106a0d7247ac7a907291c0e12e870290c336544308d9691bf141c2598abe91bb202c5424197832e065246dc7a9170d135e62184d68fbf0c3c3e547d5860e2eca3c3c13d196212544488a148e870ef4186865c8e332244479412f86c604bc0208a108d9b051c11446ab941a305435d886c86970fc46ed42618f4e28242c68a150eda08d40a386cd06961f7c130881304a208c43c38a0f039e1c643868743127a170c3ea433386fe0ccc35548b59b662832257ca13075229b2175c05505d6192a06cca0908a611542da83bd01b2303c4a744a3894612bc51048b3942a0f443cf402b805601640b848b19a5e24d2089c113141922b6339894d124d1f963f286b09157362c22546df96fa2852096ca0f0dbe2cba066ca0d142e21d4556812d01990a3650b828d08a6111a3f9cac715921a8469e47818f021fca18ac491062a361a2d1cd110b4522763d289b6911b1e943bb40d180a60f040684883881e10641e54871804600745ea8a10854b0a946c9486f942622641c64127824e04bc1ae486d983e30ca431ca1317da0e8c1c747d58e0214821fdce070faa0fec50a48459422048c19b465994221d7c43886588dab331c36a819c906b0a3c665422d839a08b2418c3d3191520be160882d93d2226c61642438486093c5104819949e284a404c5390aad1f8e1d38aa28fb30dc463347d794120ef466e4249817e01c412446cb98e2321a362c73d0e8a288a04fcd3113b237c2036c06d013e0d62330cc2918561b143658a22876b25543304361876a0d84522479d93d21e723e6c2f9184d1ece1408a948f3b217437b43cf942a26c4625415d8a3e14444d341138226068c0cf411587620f3a066c11f198e05742e9806d022902ee05d80cd02e91cde4f488d28e6322a423a8a708e5f141c48d472380aa141c35181948e43314451e456f8ade282237bc5950c291b261dc88ac89b7147c26d41f594a207d235bca5b0ad500ee24f803a8cdb26b44e28b828ccf19cc4a6891a80772be457a860700762c62330cc991419190e40b8b328c7b229c292867f166518ce4e084fb114110f613b8abc884b068c58c434787ea314449a8d11087a10945078963068e356c6238005181518ae1398ce28b27047c2c94617850209fc45945ef985630a463c8c7b1ab61c1c32145e7942213ec58b4339942201ec19c45e3894a2bc401b81c28bb32ea450b45d785022af2234cd5b08d1135e6ff8ae109ad16f628c81508b2f281c00c801d006e0924648457d90a6118c689457b8f521a422b4c3c91161138e50b84a50f320a3c50a844b136222442318c4a896f22dc0b1882a89632eb43af8863096d11fe28685d688af252c4aa8a17141a0a5430b441b9412164445b431d9842284a181c09112e10b361818aec85930b24407881112da224449887a5124226cc31582cd0eda22d420d8b5313ca264447a831d08fe1c043ec85010af621b440e85e317e90c76164880f102222443d289b30c562d4c4c8831d0b861bc218ec80f0592204444887a516a625b4498899113660b343b685d90c5622d418e862b103a1bc218ec63d12de0ccc66442cd99660b2416687a5101e20444b68891126224845a98a130a7e281c18e8955141a01e437b8234859b0b2444889e9139d0b265618a07127e115c44589b30c561db445a8a1305920ea440783a3074215a441586cd0af615f466888df059a2eda164c4571116284c659862b136612c449f876d116a236c46e84e30e521cc439787370f961a445028a090f520b1c16283c90b7a2824659873711fa0b242cb45bd8a02195c164859689c732cc5098a070f96282427185fb0e81138e2588457127e) (ReplayFast.packedGroup 6 0x4ae09582bb0baa0ad43d483a303a22a9450283c90fba2824174812b03a20aec2ea87dd074628141e4897b05720ada174c2e912aa1cfc2c88af716250ba657b8a0c8417314410542b994121cfc2c882e8856f2bdc506420b88fe31944ee42098c5e268a0e8c12b03a219cc57b8a0c83df20d426c41d183a204ac5f684c905721ea457b8a0d12aa2c342c886e715b61f4c59141d183de2822095c5370256285c15d85d517da0ae40e887a90746024450282090496174a104ca0d12aa2c845a782090256285c15d85d503a214dc15b8bed148e28443d4820b112214dc3d482b903a22c844aa892f1241082e50a83d300ea265400382510c1508263e3891e82570ae40e8894b025628541048a0d0a6e2c846b442098a6e0adc15d8c7282572bdc104853717da0aec2ea84fb056a0ae40e883a30fba1ea429b8a0d0416020c288812b140a0f2470185910bb62c8430a8995130e27944f08b4f12961b9c21f8075149601f452384c9141e26d452a82510c8a2dbc45b814310660aac46084130de60eb42e5420b8f5232ac51f8c6b141201545ef8a57011a02bc3a9420997da0aec2ea84fb056a0ae44a584c90f520e8c2f18bed05721324104820b0f39178e3b38dbb0f8e178c4a587a907921fc43be89e916d5178e2f180c30c362daa2f1c7a90da20a7454787ed13d2015458685e28c3714fc50245e3981a283227dca1104fe13ec19a45b3986606aa272c67f09c90a2e1dc801d05161f322ccc0911741164e3d483948aef27740d5457584ae024c06d4573834e068c364456394220be458b437195e21e441b5caf106d60dc4660456190aa1af436340e1941a19c4070454787da0fc22a1c5a313b902ee05d8a16847308e461988bd199e262a299c0f9183e22f43558c031315035e1be8db718061aec06b4175956205d20bdc3e107da2acc1f8817a89e3164c50b414981f20522276cd55118513ae6aa88d089c7355447244df9aa62342259cc930fe512c66498d3e894732243f94489990a15d223fcc851b2511de2b18c5c8843158c62f400b8ac6002a1fac54318b90fb62a18c5e87c3150c00543b587ea24b21d7c3f512690df61fa8c5a869734443ab43419a22250a11cc5610ead08365068209047208344a688ec83cf037c0f342bd87420af2190c1390bc50bae2b9872085d3058c38842ad98c22512151c4b11421014602882ac84c3330c52c407f8a2201fa129c2c111b505e63a18a1281a30344504410387c2040a09bc1791411046e09b811a8483141c17540c38f56030a10cc50705d10856122870283df0e8c3ef41d797ea242a0eac53f142502964f480a4838b0ef46b24175956605d20dec7a517d106e611a86cc831f2b6c669417b9bb6151a0bac34b0a8d050e1da8a0c81f315844a140cd93d222444e740bb823e15da054c0dd00f6031a04bc49f0e3902266de81b9037637b203fc51f112901d65098075141201fc4048a07142601d404b807f101632cc50483bd0a22024c59280a9183501fe03a8a13141201fc4cc89931022203c066880f1022264c4cc80bb01121e9462a40899326203c40880890f4a13a2044c9991326203c408885d11e624bc04440cd941a1e9462a40bb8a32285c3d284e88113285c50a83d300ea025c4058a1314120ef46598afb0a0e2a6406682950176022427140cd942e28541e98a9914120ef456684e30272244a05dca09077a244c023813702762a3204bc075049a282203ac321133226744c98a13157220444078cb30b32050c42e807517ea330c2ca8a79012e094429b8725042a08640668219042a29e42ca885d142e14344aa898d15b213c449c8a07017604840c780e0819b283406682530432085450b850d142613c45038bcd01f224e424a847714861a441d4826081f300fc12080bb02f605c2066c8f3166e141c49c8241142e281c01f868915e605c40bd80cd09be181449784151429033623f82dc812f284c29b807517ea16342cc880f10221654661885d133226744c98a131966025c39f867d12aa26340a38241019a284c0e68cbe819b0c9411881d503ae22641be409780ea2fd425d8143142e283404b8a0d027201d42cc88110b2a050c0e680cd127a141c59b40bb942e0f8c1208a13007e29243448bf702e20b7407c8415044a13cc2518604812f13b45c083e880eb01d40a18a1707a628542cc880f102221744cc899307c624bc47940758b32203c408885d133226744c98075127223cc600849505da285442c8a0e80eb2ae45098993133a266419085990286203c408885d09960a8c03a83ed141a1cfc33e8aa9076a048417680970b32203c408885d00ea26742c8873f133225541a08a1319661e941be847d166d025e0e68a17075e09042868c4f0bb218142108219017609040ba81c5037a129454e809b012e37cc062417582ea105416e40bb8922024422181ef0176025c2528ce1140d10860e685b31b69103614a806f19d10fb6407881113261664151807510ba267412583ed0e7e050c2cc81cd02721adc30d80cc87db092c39281390482073411842a38a6e284a03ac0750a6e284a03ac3210b3232cc40788111572264c4cc814300ea28345098af7140d052e15d84ea80eb1e945038a9710ba285c5098955161a2b646a48a1500ea09bc4aa85910f4a2a5c509847d09660a8c32e407587da096426588990912))))) (q (q (q (ReplayFast.packedGroup 6 0xbe41de8cf8818303043ae814a84b71e9430a41f3946a08fc11e83b914220be45e484c5095a048c5f38a45015e0b4c0354183851612920a5ca071426096c5088183140e284c06089e9113630b412d894b18de32d450a87a509da0a7c5088da702960ee42e641839b4e052c1dc86488297060c5038a130182052c4f4889b185a096c4a58c6f196a28543d284ed053e284417c83a10a3a379c4ec858706d235bc1a083e118060ae41f68ab31a3a06ac60b85a31b6e1a7447b8d831a622b2c3a58ad11522043c00e8320821f28441d082f906d235bc6db8e151b06179c1018e3f18a207cc632871d13ba347c21787571a4a363469c8d9f1b923284087430b812a0c5212dc0c11426281c3d28af70cf9052e50382350295043e621825b021d052e06089e91136052c4a5892282970154509813f0616052c50a8cb501810c265c882ea8297284417c8a07007a0e8c4dc8acf012e23540ec814b162e2bf4201827106110c2e33d86791426030450389e915ee1aaa181c28f0f99076657f8b188183060c02a86e113d2285c06087290cd224dc3d2891d09861a344548adb0d461c94128811f0a3206542ec814d043e0c0a0cdc9811541065e5fa8a9a81ef146408f87290dc227a44da815b0996187c0db80910ea61bba060c9e9018228544488a17023e1e945c7824b071d03065098a070dc227a4060819b030616342c88a170a32281c0608a1314220e8417c851d00aa04fc07b88a90a4a350c2648af10eb208d456782b11632214c09a803116ca076449f40f7827e060c0608a13140e27a411a8591142e14645038a1107420be428e8055159e03dc42980770f4a065c1bb82b1051e350c5e2840307fa259a0cdc235027228441d082f90a3a066c4548d430e460ac2133ca0704ea00f4185854c833728441d082f90a3a285c567885311e624e414f82b1162e0b2c14784db00ee2f143cb803108062bca07bcacf14220e8417c8bf10dd6068c083829f033604d43ac8da9093a12fc07b4197959e14741b18b1715e2041c3ce819a8183060c133858d0182204429289e9142e047c3d2874c818304e450b8519023e05646a181830b1a16444f48a0704ce08d439182b10f4a27a45038235136a284c02a824b0e9a065c699831f0a4a01042df8281174603041d087fe88a7285c147845309b1135e50b811f16721e64556894f0f2e12fc0208883034e06945788bf319d1099e0d58b7f0682300c15c83ed0ce6305c2d18db70d3a1c7405d8d310306284c50b813f0cf619e45fa86e1136a14140ac87990f22347468f83e11566167c25189d9158a369c3698a0713d238546c187a9112214946f38a9b0be6099c5c88ba705d6349469c8dc909ae2bdc71f47a9942619ec33c8bf5140e27a457b8ca686ef0ddc0d181070f3b318c5c44791940e08d43beca07074600f424f82488ee70f5422b47679422281c567829f0c0e285c01e83ab11aa235c1248b17171a245c14784030f2d1cde2838c6e8db7314436d4731898622a454c425d942e0a7c49c873109862a6212dcbe519f9085663d821518f1062e12d825d1001060e50980550389023e50b86e1136a05642828799011e15345b280d90316060c2ec408f94120ef40478773036a062c54c4723853e2a64283862c8c43188409c45d1942217443a146218c421cdc503872314221adc3108cb5142d1c8e50b89e9101e2044444462180aa284c0e285910c4227a408f86c304961c8a39bc73701491d5e4ec831887f31b841fc471993d21c623a9c07d175d15ae6b0856a8e9b092c1c7891a8e6f1cdc50947438b7e20342e3473b87620eec5104737940e2bda1c7c0550a0e1a8c0cb412b82560e3a390c9cb11c51a264da880b106d07160e28a088cfb226c4f486890c1a056a2f6c1f904c5173616d82e117921f322d9cb911316133e0f9820a87f7307c2d943f993d20c0219ece0707f615041fc833c8553319433e426784ce17b415484cf0b991c766db84888a4f080429347158f4a1cda388cdc909d51c0e33f89a48cc7284440586628d1b19a449b89e9123d12266328c6d0d1a1222258cd25096119f66db867c8def36dc0f940bb942e146405d411d961e124408e810114591b3650483bd01262ca2363c68d085d13b609f813d0c2906c60d88af2896312c427646b794260be4694885b00e6072444c46ab97ea17fa350c8110bfd1a3662889dc8d13252c63a448791ce08fc091441191521044243891a88eb22a423a893911e518b649c862c8d0724e424a88788cfb31b410544d79bf2137c0e88d8d06d22b4c6cf8a911942135a338ca09077a200a167c27f059d198e3a68a1086bf181c17c835e8c5f125414f4629831a1812078c0f1140d01ae0d3804b00d5186e03e80c08c172f0450441b594120ef40da46019a4e255a2e7c5cf140d16b61d789dd190223a2232c1bb08c90a2624885ad0511176e56283c109c5115650b84550bb5178e15c86ab1805176e08b84d88a67305429944ed863213b41e0c6a11a71012650483c10091174e5098a070e82174c50882c10a722fe423f889b0e2a2d0450745d38a720ee416083908adf1444187835889f72334617447f942e284c5c5443f839628aa209c52517d10d6e50480df0e750d2e45f8bfa85d318042b7835a85730d2c61988bd199e168a15bc537025507466b68a111bf220a20cbc1971419) (q (ReplayFast.packedGroup 6 0xa7c13f839d083a105c5758b57143102be0678cf8808f2824049825700ca285c08f89e914260be41de8a3315ea011c50a87a511a637bc38d813f0339011e0328a1305f2285c5048093077a28cc57a8519186e27a405786cd008e052c07a87a511a6037c6ae40f583262a6445487a51619037e28384350c5a33ea057c2f901260ef45198af50a3230dc12b811f0ce604fc3ac819d008e12fc25584350862052c083813503ee048c27f849d1bde109a032c065142202bc40880df0f4a17ec23940df80ca19a44f48a07015e284c65980cd142a285c28c8b7b0f4a24dc3988aee80671b845038a131022033450a89b5142e09d406f88a90a4a350c01984bb01222e7c0a6811c81bf281c50983a3142e033450a827513d2092c03a8cb30a32047c06f80910116053407a850712aa114c07b81f507ae088443140f78daa1e9458640f5940e0e8c0668a1504ea27a4550819b0f62084c07b40df9426146408f8971036e01e434840af80ca033450a8669142226d450b811f0dc227a40ac8d4301be092c49b87a50c721a342fd84c308ae11cc2648a9b0506053404a8cc7015e2f8a06fc065019a28545088a1702b2350c503866913d2282404989370f4a130c5098a990369003e4f48a07019a2854370800f140e284c50b827502b2350c4da86e1006602540488a9b029a149425d8b9f0239003e50983a3142e056428c811f194e242c18788310336141c2248415001e04aa019c3a3049625c45f18211173e087c03c803316c62da4057c1ff11f101965088065142a02bc407881110ba1c52057ca13140e019450a8af7014902861d183eb056e139a032ca11015e284c6b68a0700ca2e4406f80950122022c08d8075101e20446d38e3f10ba08d405088a9114e350c53c8af1007e04e458c40a1940e285c28c811f13d223cc49c80a107aa153414f82b108a61e9439740a193d203d4050854c81bf300c60282b907da0fc463280651722281c5088a131ada285c28c811f13d2037c03a880f1022369c71f885d046a06cc25d813b0a4a23cc49c81af18a206320d9c9e9140e284406f880f1022217411a80751c7e369c6018c0505720fb41f88c6500ca2e445098d6d142e146408f81b3115211d44798c51035e04e40c641b3815e27a45038a1101be203c408885d046a32cc50b85191a8606cc4538a79049600fc4b88139173e1c8c14a89fb056106ce5038a1101be203c408885d046a01d471f8da700ca2e445098d6d027203d208dca170a32047c4f481591536350c578811b114e229453c885d007e08d458c854d08ae17645b2862d00821064579411b942e056450989e9194e14a408d84910a9a00c411a8b18831b281c567829f1a9a300c5bf82b918b231b460283e107da2acc5038d830efa35440758d1d16e60ebc49788f7031906be22985071245063621784f681eb27a44798d43180630145bf82b907da0fc41f08ab3140e06ac6c18723159e1df40758d4d1a3a14bc0de892f11ee1c7460b82eb09ed037e5038a11015e284c4da8a170a32047c06081591a8603d40c683bb14ee06bc25d813b0062149454d8283046a037c58c835715e2069414e80710fc6086430241af831a0f2405780f5114a229c5088a1702b2146408f80c113d206bc50880af1426063453b83c9142e056450389b50a32047c2648a9b050608d40d9829508ae17645b283570f4a01042e38695081e10646eb803715e506be2ca8805049625c40d78b9e8367285c15641af836617620c6c0af01ea284450b81591a86281c50989b5031a12ec008813b0062149454d8283046a037c5198d43142e146458c81a315e201c41c282ee831b285c28c818d142e284c188830d055906361a98295031a092c0e58970831b285c15640f59422284c4f480f5194d05de57881a519822d1c51c8526823708941878a170a320a5422b84d7027e248a07acaf7140d037e58c8af106f2171a050c7a50002115c5eb4065940e284450989b5142e146437089e904ae024c1de89fd17c605dc659880f102230ec519885f00da2174578823501be028423a80f500fa01942de854d00621cb207acbfd094a04e414f40df877a285c08f818d077a285c06f85b503ce046c07a8107093a0e9c47a8a0511be06bc213418d8aea011c07a84a50c0a06343914177942e095c50889fd14260ef40498a070a32047c0ac8139036e11b411a81cb0b7a0044018842505dd046e50b8519023e2ce46a185b517de12fc54c40af9412284c1de809304ae285c5088519023e27a450381c501aa0364026808f1966203c4088c3b183621740d18107015e2e7c1de80930236295c2de40af815e02b4579817708ea18a2047ca09142e095c06c8093077a035428c811f02b2023c6a18b390c0a25a40da84bf093a04d40fe85828a2722444f48ca7101e204442e871489ef285c50a86d31bce34c470a84b313aa1d5c3a584f6812f281c09c8235142a2b3c50b83ab007a320c24f809716320924312895f051e13f427f85130f060bdc660450598da0df42b58db681a70ae41be8c6d1a3a34c46c18949085e349469c8dc909d6363406986db15110ff66208e1086ef1e9437089e9136622440518def0d86245c3c98918811f28241de8c1d136a285c370850502b2023c3cc804706ed0e3e6938d3918310dde0c68a9909490c5611a803d012d0b4e4ec8c4c8297) (ReplayFast.packedGroup 6 0xffc6a740a1950600846c640978a5e15da010c4df078213aa00fc021003e00643dd8a06808f221c430804680d731bc14f40658fd2324202dc5a30551014633986e8809731e463d82150e0e1de2023c6bd12c1003e69889d50ead0016007889b13d22bbc4f4800f1136252c49189e90dc20014007889b00a2284c503804700ca0e8417c80c10ce604fc12581130096057426d89b3067228540c181f3159d012e0898a1305f20ee44f486c900962f2401b805b098a12b416b82e7012a024c0358a4501e203b4091845f047e31043f2406587420be42b981a70346136c19c818280b72f1c2b982e7033101465088047800a003c27c8a13140e1a4c4f483b90dc2226c4da815d1296011c65a800e808f28543d289230b4e31d4306867d10ba14a4264830b032d003e5038a17000a003c05d8a150a320a642608a1f13d2284c1dc8573178e024432488a905c6094c0148784801f284450380050176285450b811f0982146414c84d9143e1b844f48a1307721a4c007842b01220fa4289400f861e0c4c574400593d2001444d8aef001d00ee18783130bfd003e002800f196a285201cce05142500ce1db8bca801f00144f487a509da27a400280c11296281c0078a1317720a7c5088039000a27a4060889b1296281c0078a13196a379c50882f9074214743588bb9053e369c1b48d831ade34c44ec8c03180a0f8415c83ed156606ac3338c170b4636dc34e80331a3a23dc565874b15a22a443fd810f003a0c8201cc5e10fda0f2414e87cd046a2b3a019c2f90f8e17843f683c9054208d401d400f940e284c3d2800515ee19f2002c6e113d2285c08f8519008e1e940028669019a24dc57786390d1a285412584c311522b6c3b988e10066331c0ca86d509e234cc18f8211173e00940624005980630141f081ab001e1e944ec8d1d008e01941b48a170a3234c44f48e151b062dfc15c83ed1566284c17c800511a6379c01c8019003e32046ad808b06ce33a40a58a33053a2e441e48a8b18ca0fc46d3837d0a5e305c17588f7091212cc4ea8ac515a22a44069403993d200143d288d3142a01445038235027200e2028ca170a32047c2298d430a0e22a44914005940e019450983a105f21e9450b80c10cf219ec09f800509a2022c1b38ce900f628cc14e83c907760ec410c87ef0fce037c2ee88fb00a201ec1b38021003e00641d082f9142e146408f86e113d214745fa815b14160564112887514322ce40bb888280a328545c289b30f660cea002c13f0cf619cc33c8a0700ca284c1d082f90f4a011c50b8519023e030437089e900a228544d988911bde1b0c49489510496067466381950f262bc457a81a906ee02bc002828f05e204c402d809707920eec1d884d9012a1c2c27080cb08c2117c03e83cf0a421024438855309ea11ec68a405b942e146400e8023051e0bc448c84d9079215f458a87651985014609f86731426281c3d28065142e146408f80c113d2092c03982350142016c567850718de214c454844516ca350c4af829d055a286c0c2805080b7285c08f8519014212ac25f8507140e0a7c02d801d051e03a43c1405b940e0a7c1d08a1715e212941588759079600dc3f48043047e08f424381011026016c067849081d31f343fe8d02819f2c3c5b2405b90a603bc5a3805b022900e612e82b0801f011c032800f007100ce10f814d012207aa007c0cd142a281c1d58a1305f2033c28e8033001d033e4f48669019a28540398a1704ea05341258519023e1b843d280cf11522bba067c0e9019e1b52074c5070785033e32d8adb161900e60328a130072033c1ce8a07007a08d403840cf942e03a438a80cf142903a65038235140e00f40748719142a099c58c40cf95e2294c50b8519023e033c22940e9940e00f449c817104ce24bc50a40df920a24343f340cf85f2285c28c8af102fe350c17883d7012221fc58740cb867e0cec27a815a812f285c28c811f033a331c3c981a515e20a3c26c80970f9902862298cba812f11741dd84288073025c50380651426285c01c89390142285444889e90f4a2e22050c0a100f6173a050c7a500ca284c04b8a150072128449c889105f2285c28c811f13d2249405081a7034606945788919051e0eec02b40a1942e19cc6ae40578762159c26c403980ca281c509803900f6173a01cc097142a37bc503803d027e239c01c8097142a22444d9867b0cf2019450982f9142e146408f89e900ae0194503813f04f22bc46e24057814234540ad8057003a008c147887109b21f341a5845d08b20eec4578429021206c202bca0715e2371201cc039012e37bc50a40398072128424d8939012e285444889b3140e04fc339806514260e7417c8a170a32047c224824700ae022c537807b1466039c07483bb1442116c0c48617067d015e50b811f0ce604fc28c824b0da900e63d28097142a1b840608065142626cc4488def140e00f409f88e70ce60e7417c8a170a32047c2248c4f0072022c1b38a6f00e228cc074823f07920eec22d87bf100900e6503803d15e205cc3c28209019601f425280570071025e4f48065142619e433d8a07093e285c09f82f90dc2025c5038065027e19ec33c8a13073a0be450b8519023e27a444880cf01be37bc2244097812e22a41e9815b046a1d9a06fc49f053e0f4c202840b02b62bac58b40cf893e))) (q (q (ReplayFast.packedGroup 6 0x560608a15002a007c4f4875d0f4a13b4074401f800a04544f486e1002a219c40b889b0ee2268450880c1142a18cc00f87a509d213b43178096803f1d7400ac0c1142a02ec50b811f00a604544f480c1142a001400a880b193e329c2b2859515b6229442e8a79046a092c00f80190036007409c889319a61a2c2618cc6803f014c00a8115000a202c4f48c9f194e285c0608a1502b2237428f88a5003e38542b28a79007e2b6c42e824b046a06042ca8c65035634c408f8e3f1b4e284c1a083e1011e001402980150aca04544f4880b193e329c4528a79007e092c11a859511ba147c50b80c1142a056408f8a1307460344038850710a603ec2d7408f9a3a27642fd85811806080c15c8ab507da0fc447b8acb02722c640d1802d1ada1d2c04785a3182e255452f87c505f9023e6b68d1d18ca285450b86d31bce36dc2448c6d01e2074404f8d25085e31444ee402d8742043c24183310179007e00285650b2a241c3a7829d0b5d005600f80c1142a1e9450b80531426023c09c8235002a00b4567408f803e030450a8a1713d2284c09c8235011e2b3a00fc11d0182285450887a5142635bc002805310ee285c08a89e90dc238fc11a80151c2a04344548adb114e00b4601801f0ce6164432a834512aa1c9c39586e718ee1f1432b854f138a26b4381401f86820f8415c83ed1566276468e81ab1a62285450b86d31bf2369c5098de7182e168c6db869d11ee2b2c3a58c650e3a31b4078853d1aee027c692801f025606ac52d86c68257350c252410d942a284c4f48a17011e2844319813904961e945f48097053e1cdc3c9402d95b600144f486e10cd217ec49b86390a4a18f42618d5d02d2170200ac02d07a2005204bca1314220e842b18a14803f2dfc640801f0611023e016808f15de005629c8097002a043208eca171422030450a827f093e284c00286e113d20e8408e88a90f420be46a1851d0949047650b8a1114260e8450a8633083e158a047c3d1011d034650b844909e2214c1088070811f22a45774053822a0014029889b0dc227a43b88867102e284c4d08a110742272c6528a090f4a206427440539412095c50980c1142a285c08f808f0092014c5ac84c101a21a4c4298b0f08920a340f18b6681b3285c08f8a0904ae071406c884d109602ce1208604811f047408a80051016285c0608a1502b227a464f88dd0dc2284c059808e824728444548b0f0c660c1419a411d9422285c08f8a09012614640db8962816726d450b811f1412095c5098a15038a03646a1884d109602cc02a860511f2141c2df88ee8237039c2f6411986fe172a086c49511320432057c27d015d04565098af681f70a7422240e3829230ca06fca950ed503563a58ad281a70b9416d8394819f127c16740c1942600141fc8af68173347406940b58d2a1dda031c8770c95013605880d4805b07241eb8118801b126417a4005800a013400683e307a20f944548a07142614e40168a1118e627a425d8a15136615b40ad402d800a281c5098539009a12145ed400d93d202d45088005142e281c0268063001a285401688110b4e2222016ca1113d217fa006ca170eba00145038a17016a284405c85a7009a0f741ed8a8100c6284c29c89b50dc222a40a9823518e6003425d8b4b00620b1c0168109129601544f4869900761a84355886f10ba18641e488c90c9502e6026800507b2284c29c80b5142222a41608bf9168102d60028a130a721adc50340b394120d6c04980c0809b001405c80b501660134509892f0e1e281c35b8af718e6284425d82c70eda1e1c36f89e902b502e6026888b1366284c05a80b3000a281c42d86b7039607245088899022a1db42d38691075202e448187a70b42191c3f088110f1102e6059804d1366222c508876d0d8202d43488a13017232cc49783728173284c05a8691075202cc02689b3111628443b686c10cba037c1e485c31172188405c40b5800a14e450940b3800a02cc50b870f140e284c04b40b393d202cc50885a7016a281c026885b039a1a8444440b595860012059c0050166281c35b40b3800a14e4509404d800a09640028a13142a013450b870f140e025e29c8641058e31ca026ca07023a28446b6804d0eba00145098539142a2f342e985a7136a054c6288ab113b234746d38d310dc2379c6c18c030c5e125442d823512962bdc60287a5039607245678e3f07ea22646a68ab313d2226c34c86910ec204542458b5d00761a8463280e3074e2e4425384b91bee197442e88f716fe08e43268aab124e24ec5658c5908e224cc3a58c6d0c222b445b98097152203c42178d8d019d013608e8a11000a284c29c8a15140e054c50487d7038a015402680b30e52048c1868555173e132c07d8a4d021202d408d857b092d048e50983bd0a72197440c82c5016a342a059ca0914260714026853901660c34639411d800a284c29c8a070d6d046e4da85a719aa124a08aca13077a1b74484411396ee0e52087c31f14e503de17c8b7a81eb002c5598c5108ed038e60282b90a8d02ce50482570126284c0718931027a18bc40c8b7b074e02d40598d41163103c668e8d3113b20c6a067cd9f1a4a328404f8d77019d03a611a8ace81bf284c1c6894b16c1034e692809e819f366448840cd8ffa2a3a065c70905fd03060ff8be28143360c05040af880e) (ReplayFast.packedGroup 6 0x3c5af8ca100ca04fc095854b023a25047068d231bee047c5f1806b023e1032035c06f00da2e7c019838902bd019670488bb0ea1008601080b8806b00940918bb91296226c00a824b046a04e41178b750a6214ac3a0853b14220e843d286b115422b3c14f83210596158c03e89c109fa18cc6518b1f126600b45cf8287006a1f3420183b10db100d6143827107121f32016c235027200c45a58b190212330451386f109aa0e9437d4027851e232c0668782804b02ec0128a170a32047c00a824b046a04e411781cb03922dd40138043005a22a401a8555070a00c4032402d802a08d412580270086022c0168a110f4a009450b8519023e04e411781cb16ea14c429587410a76048c4858cb31022203c62a8bd3006a2c3c0188b1903520db46748359086a0ec44de820103d9019669980ce8087069408d4035942e146408f8b39011614c4295836d19d20d6414e829507920ec41c482ad168e02cc57e4027805a28444da8a170a32047c00a824b046a04e411787410246010c0168a110f4a009450b8519023e00541258235027208bc0e58b750a6214ac3a0853b0246242c6598811101e2f4c0138b0f00622c64578836b051e114c522817f07122ec2016c7a5004a285c28c811f002a092c11a8139045e072c5ba85310a560be41d0802d0116074403d836706ae0d6414e829507920ec41c48a8b055a2bf40188241018e26f404d80e7021900b650b8519023e00541258235027208bc3a08123005a26d4021802d05f21e944ec8025142e146469886d3023e37e400a824b046a04e411781cb0e8238545ba85310a5631440d8853b024606ac647890b1022203c40f8da718aa2f4c60b832d180600d4013847702ea31641f88d1d161e06cc5658ddb0062379c68f8b1901420dc42d94043915222946a181b715e2010c10483c280872b3c0358b18805b0e8417c8025142e146400a824b046a04e411781cb0e822dd4091802d1152350c0578015024604e45ba8741049608d411781cb004a00b44548d4315e2285c08f8519036e229444883a10c760f0c35a86850d0225b4021807d0b8201945df816b01fd010e6a18af105f2285c00a824b046a04e411781cb16ea14c4295853b144e28bc4e08043142e146408f8b3904ee2d940fd884480870ab4021848303fe04d2057cacf03b201ae429803116ca2e7a016c3a105f2285c28c811f0a6214ac1258235027200b41d082f90f4a285c28c811f027224dc31d8b8917ba114c57f402d804e2c3c01881d916320a3c1b181a5035213f42144027836e01ac4af4025942e146408f81b10a76005409c8b750246092c11a87a5004a022c0e88877004e14641d0810e804f28444da880b11422e0c037831f03da22a442681f904022ce459e8bc30ffa0ec448a40258f4a285c28c811f036214ec091824b027203643d281b10a76048c1808a170a3200541258235027208bc0e58b750a6214ac01683a10f4a14ec00a813916ea048c49b863b004e26d44b281db041222a40124027802a04e45ba863b126e0e8417c87a5142e1464298852b049608d411787410a76048c0c288a91a862bfc35a81f7004e2e7c67a8b64805b2b3c42980af136a22844548b6501d200b2057ca17027208d4567885307420be428c80af1152350c5b280e903b102be09c8235159e0e8417c8633015e158c341829e81b328444da880b11422e0c45480d9108621340db8d3501a21492074c031055900b609c8235159e047c1258b19034600b2067c31f018d02be3198139046a2b3c0c28939053e1dbc15880af14ca00c40cc4035942e04e411a8acf10a60e8408f81cb007a01e40748b19019e0ac409482f7198214240998bc502fe00d2104c6850d0233544b6418582722e243198bdd030a2bc2091c015049607545cd40af942202bc09141fd9216246c408880f0a5907de1d08a17046a1a44324852b0a620d441a78cf50f2d07d607e8bec8173360c1b480b883e7100c2b141eb942201ec1b3833a816b21dc05a41e7877e14c428a41e38976110c58740ff942e12944298ce716ca03fc24841db8a7e14e448581db123906561618554804b14e450b811f0a32092c3d289370786130c22b81b7032a331c2788b9f1a660c7c1078025018d076e335866517e9052e70a814a83a328241de8c1c838b0a3c3c141b78a0e255436a419d94220be428e418d939200220b9c19d092105266ed80f116bd02e65688172814334746c180b91a4a06342ed80a1027605220dac11d0a9506ce497876d1b7e102c2008af2836306c429b8a128363005411a822c835f0f244cb41a7817227d2038c0711a0106765f6842c833738544a0419986f62c620cbc3a317da0e620c9c29d151506364ec84de82e72a440b94189938a23720c2c37b14c905262ce8148830706ac43640e38356038a0bbcb250f45052e571814a82e72d7c0a44171823a15c20b4cae3027e1b4c6fb41539bd604f20a6cd3113b22b2a0a4cadf194204ac691854b1c1a05220a5c12b1c1a15c40a4c941023904fe6218ae0827b310c700413b9b1a2b52098cd8d1b41002e0058ab2825738fc573411d9c7e2a1a08ac3a90a7e2812086c1db14f500ce46c8032820721442b040fb8a6a09ba074c139062903463a18a1081831254316409f80460a2a04bc01f0b35023e24c846480e3007c1da40538282040a00fc2b906f9)) (q (ReplayFast.packedGroup 6 0x4120fbc47d089107be6c183691b3107665c882390a0a28220c6cb91141227742b5818c808734c44ea818a806731445078bff008600ca0dac183001506ae23b800a834f10840054183830610820cdc1a7084103fe37b820a80df27c403780fe831727640cf41719a6236c40d54169994207620a9ca9102e1032e0cd81531bee05a436981b4809736ac0258d470316032a0d2c78f1419066e2d28ae30256152c08e81a518fa066a0f5c1a5021e3112067c0cf1b5504ee0ce8827027504fe691813f036900ce6c18bff0e6636546cb8d4b13de2194234803280db01b46f4404b9a62012a0dac12b034a06d20f3cb5f194235b44ec8d231b5605a46c4812b17fe15c45e7819b0239076e46381d99b5636245ff81d182a605a4095857103a204720b8cb5f15be32840958d23034a05c20ebc89b13ca271c4d441d1834a066c3698df7179d07160db87b681c7124c2ca8e02800b14bc07182a905d6323c0028c1483270f240c98356836f094439f8a5483670d0407183ed07e23194297801f03631c742f78b728357276438841a9897a093c0f341838682060c00b41a78a6603e41fd419b9c1e066a0d2ce0d033504ae70a812a8277138c09d41a38e9604ea0cfcac515a106762718ad2833336dc34e40d79b9235e2019c2f3006501c606b807082ef0c3c0bb41058b5a0412035c06b142506362bb88b0813714ac04d41858392374a0bfc87b0319035e07180d682fb05d40a64173886e0d7a0b5cc291856243c382415f907220f4367415d92fe19442e541559022371a09ec3bd012609342368be081c7038c00b4139837e098a09ac29907720fba099c98f079200b2094ca15093e1e82091c7a50ff2251c5574105941a305c082411f812616f208dcda71941037e630804480c3226c06f405d80c20172087cd8306d22d7a086cc230f9904160d5854281ff0da44f540f7868e2eec17540e994260ee466640e798760ab200fc01f18d9037e500866f0cea139206cc2d50029033e15488c6819b358c6b087cc80af253431b8056817719bc33f40b98bde0bfa059c7b50f921b9a057c26b01bd028617f85ef0321026e1cf823714cd01c626786bb0bde300c038408f9b060da410b407b8f4a140202dcc0300b501e63d286b080df0da44a9405d80ba2c62036c08f094901ae1ce8dac80cb36244ec8daa80af346432f404387e6010a009c2ad00260fba025c38f1aed010e6a58c0a806b28241268cbc806734c4169402d941a2d34504402593d2219a00bc3410bc500560e284a48023284c012802d0362004450a88911366048c00a824b046a04e429d822f0d2622844d38b9f0a3e022c00b4025802a284c3a08a13005a048c0d88011142a26cc448853b1142022c4d3851f002a04e45ba8025121632cc298852b049608d41178043006624bc16e87a50d86285c43c86230a0e2f740eb81a909760db40aa8b9e805b005409c8a13002228540d8802516ea14ec448890b0592048c4d989a70a3e1d041258235142a22443d2892f079e1dd45c3876d0d62141c5958b6d142e1294231811f03dd009e21083f0804b00945098a1100f606c40088a15112226cc0918015049608d409c8b750a7608bc1d088a11602269c659851f01160d9c0f5835706b20a040828389146e2e7c0188afd018e0ff40be831e804b28440d88011142a22444d98123002a04e45098b750a761d04295853111422c044d38cb30a3e224412581390f4a24bc3618b870d62141c5958a17023e2f7466381a515e2246414780568023284c0918015049608d409c81b116ea14ec3a0822f0a5614c40e48025113600443498b9f00020ee42aa8291004e26d4390890b02ba29144088017159a0dac0f28021033d009e00a824b046a04e411780110d2607241dc81cb174227cc50840218a5a2802008c025002200cc50883a10339004600881b10a76009444d80351b4e005409c8b75121632cc0918c65136a05745e887211772252c698824b046a08bc3a08e1518a206ac64787a50d622a840fe8c03159e0a7c1908c17065a150430389d901ee11dc0ba83f11596376c6ba8b1f1266009c6f38df70042005409c8b750a76009444d890b104a2f444da85310a5608d45a5802d021213f410288ea80432e7c1438c370f9a2e44555898b00960aa44ee89d505fe2b14693855b004100466b681b10a76009444d80351b4e005409c8b751216203c4088cb30e42360c09189b502ba2f445dc894b1a62092c11a822f039607243a08e150a6214ac62881ab191e1acc4ec87a51aea377c6018acf053e0c843588de7182e0cb42a08d4d16f624cc23b817507e22b2c6ed874b15a22a44032801100622d2c58c810906d601ac4e3828f11960d7454783810e021bb2035cdf715be04ac2a5811d128238346918ca116be03c403c83a302e61f1c4ac855880cb360c0e581c9173e0a1c1398c371722262c154800f16be328409f812b0a9604744a08e0d1a4604f46fb8deb161e2d6c0d34033836214ec44d8da7002a04e45ba890b101e20446598bd1138e1c846c1812318ca26d40ae81d10116356c1f984d1129634c43a08e1518a2092c11a822f191e1acc4ec87a5124635d46ef86b11bce305c196893308ee05d462c83f1159631b46ed8d0113aa2b145688a9100ca242c65984d1104a0d9c01983590c6209945b0870103ae187447540659ada) (ReplayFast.packedGroup 6 0x5f43738933125608e46f389d90002073c1d081af06d22a2c63b8b1300860f3412e87f71abe0aac0b1841b13ca1b5c4638da704be1c445488007021e25e44c18ca10de6052c1d688c10b95026e5088d6d136a003c0d1808f079221f40cb8da712c234745488b5f118e05a2047ca0d0b2231dc34b84b7162501be509801f03920c1c02585551b0600445c88533182a06e411f8b750f4a28344aa865f1806262c6478c6518a22cfc1528477004e05f46ed86770dce24cc49582391bce2764698873d0e8a01bc0088a0d0e8a1cf40258d83191e30545c88533004e376c6988a13037208fc00f81cb16ea31843d289550cbe300c4c58c6518a22cfc15289d508ee05f433b86e7126608e46f389d9013606bc1b48a8b0d2a31dc66f8043079a1f1c6af8657188e231c26e8711021e167404780d715120bfc4ee8c291856243c06681c70e75023e6f3808f03a2369c0f7406f942235b44ae800f00862d7c2ce806f169e369c4c78ca11a3a076a037cde713b234c46af88c71b5636244f581d11b4e2ffa025cc8f002230545c88533004e376c69881b9003e2dd43d28a0d12aa197c601898b18ca314459f82a513aa11dc0be85910cee1b9c499892b047227640e7875b00c6059443b817f155e0f3434b87f71abe1ef4463871100a20c94125878d0d7e058c20d8b7f01421a240c689d11ade012c0378953029606742d440518d8a2124336401f846a284c0b3801f0dc2064400f89e90f4a00445068b2112aa08d445a812101f208fc0b3801f13b234c407e8d1d0022305407a8a0d16fe005c01388f7159625545908cd9036e08e46f389e90dc21e946c18c651722369c028801f0022283459081670f4a255445a8cd9036e164411f89e90dc208d40a382310466093c08e8a11136a04ac0cf889b041a22b434c85a702aa098446482b2833f21f41e486e1142226d403f8011141a255445a81210b22284c50b818507a204cc18985690cba1f8c0fb405197d2014430a822115b624ac4998a171bf2300c1088725005a1b4c4c58a111ada1c9c43e81d912ba06c40b84191941228941de831d028205145088555136a01fc4ad417181e2054a099ca11136a27a43708a130022329c64f8b83110a16ac4e9851b08d6171c03e85bf0886149443784bb0aa904ae50889b5116a28342c886e1162600b41fb85e90e262fd41768204823b021410840fd93d21e940088a0d1642255411a81b7116a048405b80f9944a09344bb81470c2a285a05bca1307461e940088a0d12aa2f343488be904420aec56d80fd0aaa04ca00fc1670f4a360c0088a0d164208fc63289551a6208d460a8c8f03721a6c11586e714122e4412886450d0e164407c853318060c940bd80271316376c0a682591a3a276411c89331bce095c0088a0d14262c8412c82391bce323c60a869b172214cc0138ddb1a62347468f895502ce1e940dc86e71266276407c817b029a08d411586450d0e300c4c58a0904a2050c0908591064a11341278beb060e15545968b751b0608fc63283a1013606bc0398369151631dc5898627033e0f343fb80b70556106c000825d13ca1b5c6d3899700522a441d88343055e119c46788c11bee172c5bf8adf091e007c0958661054a15c40c8811d02e207aa12bcd6d01e2068c06782570b3a27946d38961194207445ff8d891b56231c1528b7f03b1097630a891b142e229c2ae425994262fac18385550022283459089550f4a06e437387c7169e263a12bca0d12aa2afc30a8de70b3a052c6d38ca082cf284c0088a0d164208d40b38a0917be289412689e9028e095c0b38a09063a284a12bca11136a202c0c489ed048e092c02a860a84a7369c0a9424b8f4a28344aa832519c9091e50889b513d21e940288933125606f4452834512aa1ce464d865701a20bf46f04167802228345908955046a164443b81b7064a22743d28063155e1dec0b386e113d209045128147037a01444538adb0f8a180c3218a7882cf0044506875b142e25542c88a13164206dc1928877113a172426887a50d2a08e411a81b916ea0c1c34d86e708f217e434b86090cc632441d08a751026059c673424190ee00445068955048227a437089b51016228464f8adb0bed090650887a5005a021456d8b3a847f00445068a15047b1c6c11c867716e908e644889550e3606e447841539582054a11bc3b9132d063e0c789e915ad08ce1198d56826f0dd43f38a0900aa0ef409b414b9bf2285c50a8de70da6052a116c9ed0169052e691814a8443063c5f442198f4a0044506816512aa284c5088663136a202c50e89ed0792223210bca1100ea26d44f685dd136e2abc2c4858f0cc6174424986fd0725085650885c310ae20aa109c7fd002908465048591035e16ec63b420f99662c12105c4af0cc5082644b86df0925081615581630df101be5088d6f1b5601ba05ccb911412314405c42018a66262c098cd83004e376c68f83190346033c5488ca103fd033e6c18b5f02620fcc6a58d891816033a0ffca171bf21b4c09f4105973e374205ccc65020a305450680b90a8901966c18d6d00ca04c2019cb7f006507f6504824d078e16d460941fb98d22b9206aca170da637e425880d5152204fc650895313b236aa00fc017182a28343a4801e814330545068105014107e602e8c90803f007c5de8d90820b30544c588b1016e)))) (q (q (q (ReplayFast.packedGroup 6 0x445068a090e7e159456d804b04c217f40264003800e22a46348a17030a28445098011141a082c001804b1412021c12681f115ca2e84046821a8067284c5ba8307028215540038a13006607c415f87d48067284c003802f142226d41058011141a0e5c0198a1516ea19dc5048051129a226c39081cf036e09a43c040518076285a026c663007e171c1d48b68809722943398adb0af216c2021cc1501ea1ae45068017004e376c251895502a6197c02d84b080770ee439a8cff0396024427d8a4a8067284c5ba8141005e284418389b5000e0e5c497876d06e61554536402f800e08dc509402d8102001a00fca130746001c15a8b30800f284c00f830f14261e940088a0d000e19cc00f8955005a134c66c8a09077a258c0498755006628444e68123136a0c941a683330dce25d41a28739048e2d444ef402d803e14440e68a130f4a004450680070ce6255411a802f003e07343d28007002228344aa8235028e1d541188251023a00445098235003e001c3d28147142200b4506867312aa1d5450488b5024216440e6823104a21c6c09589b500ea28541e48a4300a621bc0bb80910da230bc2b7829d10d628c2017c9e917d228044698b0912ea2d14452897d142e2854166803b077a148c04982df049a27340a2821701ce30dc447802f053a15240db8a308077283433989550dce24cc4958be9114e22944f486e1141216440db8adb045a228c0958725079221cc1c98727144600ec04a82a7091900ee5048a11141a2a6c136826101660a8a019c0930a22093460d402d941a19cc4aa81cd05be08c450482510b2222d443b857f0aca28a401681630ef60aac38f871319860bb44da86f8805f074c046804c805313bc11340079426007c0e68beb060e17543d28011141a06b450481b70b222c845ba81b912aa1b9c584802f12f626540038029006600445068955003e07340db8b210b220c941164033847a023c50a83c907be314c36887eb053a01f428187ec805f28344aa8b0916ea104448d899b000d00a603980291a41007e0088a0d12aa08d4509823f003e073c52e81cb039200cc33989e9018200bc3d28239105a1abc0de86e7168a285c45288a7007614640218a11136a012c1de8093139a054425d80311696104c5fa85c10212171c5138503025a1c343f6834d0d4a0f9c12e404b8022284c00f8a5d006628343398955047e27a40608239005e06f43d28b45105a285c01d8043142226d46b68d830da61b9c49986af180637e46f38c51182a03d46328a091722164466c84b50e7e02dc04785331316369c68e887d004e2cfc0d888f712c205340b840438f4a283433989550f420c7467b8cd90e7e2b6c108403b80222834019802f0ce627a4509801f14ba010c019803b063a284a021ca11136a202c0c489ed048e092c02a85910ce100ee0088a0d0ce6282439f8240805f004450680330ce6255411f89e90182007c10f81c90396073c50988990f4a08e4021804b142226d403f803b0aae0ef404985ff143a273450b8151097600bc0c085bf0b8e33bc3ca8281116616d425287d709a2373c39f8972807700445098a0d12aa00cc339801f0392072c44c87a50086012c50889e91412164439f812b079221f432e8313007604ca025c3a10d21010e0088a0d142600cc3398239003e07240e58899043e27a40e7823f12aa012c3d28899141a19cc4aa89e90182021454f820f004a285c1e880430f420e8411a8d2916920e440188b55005e032405486250646031a025ca11043226d440588dd168223fc02589e90312202c4da83450f4a19cc4aa870d0e721c5c1a485bf03020bf42c7854f0cae1f0c4dd404b864a163c0c080d10b7e21041a487130b71010e5068a090e7e00b2019c011182a007c62884770392072c11f8c65141a25546988a13191e06e45ba83070cee27643d282390cbe379c601804314122e4c07285331316009c59f8ddb02fa0a9401980110086284c00f8a0d12aa28240e7804b1426010c18e8a08809728444da880b17060ef4049884d1096273432540339b0615541de831d032e28446b68d1d01e2231c06781a31b4e36ac2ce8ca11b1200cc0e84043942606e411f801f03962dd463087a5002228344aa865f1806301433b86e7126608e46f389d9060e323c60a8c5108ee072407a8c651a621644021804b15520c940288011141a25542c88a1316ea19dc0258325008606e43d286e702ca21dc34b831d0cc501466c18555077a0c7407381971ada285c6fb8d1d04b61ae44f28da7076605e43e58acb12c204441d38ac1186e2a440ef850b0a2e31e40b586cb10da168c6ed82a901e2231c0f3404b8086284c00f8b750022283433b895503721e943738933125608e46f389d9060e323c60a8c5108ee073c07a8c651a621cf43a285f515161a5463b829d079a1fdc6af8657188e1ae43658acb1bb6347c0288d83027a0c744438a171bee35b42af831904a5010e0088a0d0b2208fc509801f03962dd433b895503721e9437389330cbe300c11c8de713b20c1c6478c1518a211dc0e48c651a622e44299898b004e2cfc6ed817d054a012c6c1855500de2aa4192809b002228344aa859114262dd433b806f064a2aa40a1801f03920c1c02585551b06323c60a8b910a66009c6ed8d310372072c63087a50cbe300c4c58c6518a22cfc15289d508ee) (ReplayFast.packedGroup 6 0x14c42958a110742013433b851905f201cc28e802300a2014c0088a0d1426000c0ea85370a721d1c4aa86c3142a08d4508804d0cee0e8417c851d0a5614c450b802300a2360c1b480730a3219cc6478d6f030a300c60287a513b234c460a804b004e05ec6ed8acb158201540ea89550d86379c50a849f01e2043c2ce802e80ab02ac02181f50075014e01b8031161e124417d82950712253c3e640238a3228243eb8033049a024c0118107022e029c1e581ed09322fba028ca170a321e944aa859100c62abc14e884d0ffa33b4454894f03f20052026ca1314220e84001853903aa004450689550d8628543d28a17168a03043d0802d0a320be428e8033009a004450685911426000c29c81d512aa1b0c3d28b45142e285406087a100a22abc01b821280a3284c001853903aa004450689550d861e945a28747142e285406087a10dce24cc49583a1046a14c4295859100c605fc43b8aaf053a213441f884f017a02fc3fb87fd0e0201f40778015088a34142cb8b1b030e17942fc80b50e7a0462026c043006e005425287fd051e2ddc3e640439b06284c50b8a11000614e40ea8537002228344aa86c3142a0e8417c851d00660da403985191a3a35bc3a38185182a03d46018c05046a379c3d289d91a6200ec1c48da70086323c35c8acb15822a440ff8ca116be03c46ed8027009714cc0038b791721010e11185970606092201dc23512b20bec63b8c610ffa2c643d78059002900ce28c8a09006a024c1de8172805f046c0ff402d92aa1b0c3d28747142a1b9c3e38b7700e607d4035402986f20d540348067018d00960aa898c803f1b8c3728525131900366988d1f1ada231c007813b152207fc0328ca0800f3054299886d172202a460540039426000c1878011141a00340018007003e03ec416401f9426001c50b8025003e0ee439a829905860afc009401f803e284450b8025000e284c4da880b0075009600f8a11000601d400f8a11000e29b45098a150eda24bc4488b850dbe0af200fc003064e001a006c003000e227c00f8a13046a08ac128896b028a2fac5358011141a2c840018025044a0c3c00387a5077208dc2888b2d049e284403a89b50e6a12bc536846f0076003418b809108861b444a6889b0ade217c03e80b1185e0b6416889750f6e15243cd806c803f284c11a822b04a225ac0a28beb14d600445068b21004a000c18780070f4a08dc0d68b2d049e0e5c5088a09003e26d40bf820b0b0a29b4237800d0886253450085b7185e1b9c240823a804b000c003889f000e000c50981a1142a0c3c3d283b9002228345908a6b1a1e285c14c850d136622445c381150052284c001830f000e0ee450a81a1002228343d28891170e04544d9892f004a000c1938006804b28443b6802480530d74193802c804b0854057401f936a284c00182350052001c0088a0d039a06b418381b9046e2c841158b2d14120944127817f170a29b4006894d0c6a030c64a8a01034a1ab42c589e1020603443e8400d8736089450b801f10621f8c2798a3913ee06fc006401f873608940e68a170a1e0f4c3f1890113ee07ec225808305260ab2001ca13000e0ee40018011141a08dc5088b85003e19cc4f485d31402285c14c8185005e00cc5098007046e28444da801f0dc201fc0018b850ba60044506867313d2280450b8299030a00bc01283b919662c1c2cc8352804b284c00382371422000c5c2801f0ba60044506867313d2280450b8185004a1cfc4da803b061a0c441c1855518c22d5402a8955064900ce504804f17c100be5098007046e28440018b85003e174c0088a0d0ce627a45008a17030a1b844da839711ba228442188a501a21f4425d85550075007e001824504aa284c003823714222e1463f8d6d002228345cc8235191e0c1c11481b90cee05042aa87a5003e3474019802f1b06369c39a82bf026a285c6fb894d0c6a343c50081a51bce27844f28047008500ce50487d5057e05e2017ca13000e0e5c1838235045205042aa8011141a19dc11b8a1100062e144da873500760afc50b8b9f129a272c44d81c480071e94001402d94222854497876d175602ba012ca6d032a1a42001c007142600445068003004a19cc4f4802d17f20b0c15f882f1576285c50a8185026900b601286e1000600bc50889b500fe27a45098007077208d40088a0d014a17fc6538a15142e11fc45481a9030a31a401d830d062215546308cff0976013c0188653030228241d38a9b0b7e063c04a85c716320dbc08540258006360c0178d6d142200b468e8007046a284c0088c15141a323c0dc8b75060e19dc0a0855500662fe415f8ba11b4e29b43ea8b9f026a292c1d3839b14122e4411581b7165a285c6fb8c51016214cc0cd824f129a2804687817507e22dfc5d289e113ca28546f38ddb0e9201c401240339426000c5ba8141060e15540088a0d0cee06e46478d83005e28444da8d6d005a34740038235182a369c0748a6d057e2e841d3839b0faa2e7c09a84c9149628245c8822b036e2cb450b8df700ae314405885330336093c4a68a011a1e075c601817507e22dfc5d289e118ca28546f38ddb01ee009623384a30962054c3dc89610d51000e0178a11000e08d4509839700661b844f483f9004a329c5428c9f142a285c28f81850006012c02785548097229450889b51426)) (q (ReplayFast.packedGroup 6 0x2b6c6478024805b00dc01f803d142a283440f881b10461e843b48d090ff61fdc3fe801509a209ec3538251069a0ccc4ef86c514120ef460740238022283400181d5142614e429b800d002e360c007803d006225543618de7142a276450b8a11004619cc6478da7005a2e44039801e8047284c001853903aa004450689550d8628540078037142e00346598a1107421474429801700621e945a280c10f421dbc32782cb094a298c0808077051e0a241c487cc802f25544248815102e211c02b400f801a284c00185370a7200445068747046a07544aa86c31bce285460189d91a62285c298852b182a003c4058d831b4e008c6b6802f1a3a00cc647822316322dfc0448017030606d41f888f715962b0454881ff19422d7c07880351426000c29c8011141a1d1c11a81d512aa1b0c50a8033191e088c58c800d001e203c3d2881118aa229c50b80231bc2163c454852d14be32cc39f88b519b212d456d8a790382071c3e787c516ee1fb414e8bb517860e6c5b480bf14062314307815705d100d65048b9301ca06ca019c02f1a3a00445068a130006285c006800f0a6e008c6b6895503aa14e46d3880b0d86379c50a8747180627646988c15002e06d42d186b9159604c2017c011141a284c0018a17001a003c408895503aa14e44078de10b1e12ec3d28a5f10161b0c50a82750f8e2ddc3f6829d0025008e408895503aa14e440787a518aa22a411a86c30a6214ac1d08054801f004450980030a7228343a38235001a2844011866f0cea19fc6b7867703aa25543618a15163219cc6478da706d2284c0018a170a6214ac0078519006a2e42016cd1d14220da46b78d31182a14cc0cd81a70d722b2c5608a9103fe32845af80f107e2376a011c011141a284c001800d03aa14e44aa8923114e008c3618a110f4a2d1450b8a1501821e840168042804721244238cd70cfd007e1de8185023d003650980030a7200445068747046a07544aa86c3142a285c298852b030a00bc28c8023001a19dc3398033002228340068673191e19dc011800303aa284c29b802f0a721d1c50b89550d8628540c282351bce300c4ec8d31003e35b401d803d006234742aa8da7004a2e441de8c3b020900ee01d8a13000614e40088a0d0e8e003433b823503aa25543618a15163200bc0118673191e007c33a8a170a3226d4298852b049a024c1de822f014e073c48585250b7e171c3ca836f0b6a37f41c280be80772e4450980030a72004450687470a6214ac0068677046a07544aa86c3142a2c64044802f004619cc647801f1ada369c007403394121f5c1268093077a03bc11781cf0396242c0a888a9006200cc58c80a70b69009660a80f50d722b2c100400f9b0627646988a13000614dc29c8011141a1d1c6018c050a6605ec5658ac1182a009c6ed898b18ca07544aa86c31bce285454881ff194231445af8b3f054a003a00fca170a32284c0018539002228340ea89550d8628540c2807300a6004450687a5142e146450982f9004a01cc1d08d83000614dc29c874703aa25543618a15030a300c60282350a6214ac60a8b19009600d45c8898b003e22a40aa8c6f1bbe02ac2f5803b053a0e24086835c803f369c4ec8d311426000c29b8539002228343a38c03180a05ec5658c15004e376c1b4807305f20e8450b81d512aa1b0c50a81851bce1e9400f89d503162a440ff8ca116be1c444638d1d03ea04a401d403585f209340498dfd014e10ea012c08b195e064c1ac401f98ca0a946288b3e801b008c50b85191426000c29c81d5002228344aa86c3142a1d1c3d28b45018200d4006800303aa00445068955142614e43618a1501821e945a28023142e061417c80730f42007c01b80310c0e124417d82950712291200fc00303aa00bc5098011141a14e450b89550d861e945a283a1046a14c42958054801b35b450980030a6e004450681d50a7200bc64f8025114a25543d28b450046305407a86c31bce28543a38c0313b234c46d3801f00fa16fc2e78de1002e168c68e84bb004e23dc565800d026200fc53c8c8e801b284c001853903aa14dc0088a0d12aa1b0c50a8a170a3201f42218747030a124414a894f13b234c460a8b7f002e009c07a85cf1a3a23dc5658c030b46170c11a8de716d203141c28381070e027407388e9172218ac38e80eb000a003200fca0d0b221e9429c853712aa1b9c499892b03aa327c01288a5142e14644da86c3142a06142e3850318ee1fb45bb887307ce05843c5863f110a1b14434846b13fe2e0c2aa84bb003d00d650480350fae093404983bd01ba214c01984a5020e3614053821d079500ce50b8519051e0d5409784468047284c0018537005e26d429c81d5002228344aa86c3142a1e943a38a170a6214ac4b280330cee19d42968cd10b7e2694421884d0b8e15fc0118a0901ba1f5a019c02f1426000c29b89650f4a00445068165136a14e40ea89550d86285450b8b450dce03040268a090fae024c1de80dd139a2abc3fa87c10f7a34ec01980510ebe16fc41f883b00af335c6f04055942a02f405f8331065e03bc21140518f4a255437385c70a060bf400f815f13490136499892b136a1e9450689550b2205fc43b8aaf0e021a5c3fb87bd0dea02d412583330e7a0572017ca13000614dc29c8011141a1d1c50b81d512aa1b0c50a8185046a) (ReplayFast.packedGroup 6 0xfc44888a5114e379c01e881117ea369c4b783950a5a346425d8d1d0736297c2638b7f11ee193449c8933012e2dcc2518043024200ec0d280e1000a1d140238c8f01aa02e43004043942e0a6422886ff037e10640b6403d801e00dc0068a17005e12a400c8a130006008c4da8235077214c4295853900820a0401e8de901da02fc06283a919e100fe0aa8ddf1246000433b8045002500f63af83a9072900ee50682071a5900a629b853903aa05546ef880f1215009601785070022283400181d5142614dc29c8023003e00644da800f046a00341dc8a17053214c42958519030a253c012838519660c34188855518c212ec027803114122da458c85c706de00a44da81d50066210c4528cd1170500a6014810b10a6025437f81e503d208bc5a08adb186a0602012c011141a000c0ea8a130a6e14e4011801f142e14640068299129e003c0c2802f0a0e0ee401e8a13000614ac2988a17001a0a641dc802f0952004450681d50a6e14e4011801f0a32253c01d8507003208d401f8011141a000c0ea8a130a6e14e4011802f0a0e00cc00f8a170a6214ac077802510a500fe2e28016807b2b3452284a5025e049c408880f098e12ec6f0403b94121f5c04985b50fb22e5a00bc9b51016327c5068033114a005c00f817f007628340bf880b136a073c37086e519a2297c2c58933141a14b41dc81a5196e094439e822f0206171c03e844319fe31841ca8abd0752301a01dc66d134a210c06885c70a4a297c03e84bb0b1624ac2218cb7055a1cf455e88fd180d00ce0aa8ddf006621342f54033924633b433a80ba805f00bc3d28032805f0044506800303aa284c29b85390046007c0068a17053229f401785310a5614640c28447088200ec50980030a56285c2988011141a075429b85390046007c077844f001a00dc00c89b5046a202c05f80c5070a0e6c3f1807d037e090c2e3826303c2133201dc03501de146411a83b905320d4c04881e103d233fc1ca839b02721f8a01ac38b061a0c4406f8554805f00bc3d28032805f1e9401740339426000c29b802303aa22a450b8011141a14e400f83d714fe0f5400c89b5001e08d400683b905321a0c01a838519660c442aa8159121633b46308031039e147c5b48033045e13642e381e90f2a092201ac8a91426000c29c81d50022283429b8023003e1a0c50b8011141a000c0ea8a130a6e14e4011801f07ae29fc1ea88a90032003c11a800d07720a6428c84d9024200cc09a8353097605145a581e503d2042411786e11a1a056a019c8a9136a202c4508ced108621342e385eb00fa078c668402f8022283400181d5142614dc29c8023003e00340178a17053214641468447129e07f2017c003142600bc019838519660c3418880348067284c0018537005e004450681d50a72008c00f800d142e0a641dc8032806b0044506800303aa284c29b85390046007c00c89b5046a00341dc8a170532146415681fb006200a40ee4033942e14644a788aa805f0044506800303aa284c29b85390046007c11a800d142e0a64298852b0a320614223894f15ca03bc0178025070a34dc2aa402f8046284c001853703aa202c64f8011141a14e400f8019136a08d450b815519da210c425884d0b8e17ac03e861b09262e8c221875f0976162c1c2838705020a5c15640258046284c00185370116202c0088a0d03aa14e400f8019136a08d400683b9142e0a644668c6701a2171c04c85250c36110c25d875f0bae0ab200fca15125e028c448876d0f5a1eac0aa82088033003c509800d0772285c001853903aa004450683a105f2164c0518a150c2600bc00c8507005a22a40124019801e00bc0068a171426000c0088a0d03aa14e41d083b905f2164c0518a150c26006445489550059006601780191426000c0088a0d03aa14e41d0800d07720be42c980a3003e2852017c02f1426000c0088a0d03aa14e41d0800d07720be42c980a3142a008c50b803b11520f5c2198683006600d45b8403b805e284c0018011141a075429c83a1001a0ee417c859301462854012ca170d3e0092017ca130006004450681d50a720e8400683b905f2164c0518a15142e00bc45483d70066285c14c851908aa1b22017ca130006004450681d50a720e8400683b905f2164c051802f142900d61958329083e181a019c00d1426000c29b81d5004626d445081cf0aa100be50b85190d3e07ea011ca13001a28441dc802305c21922016c037074208d434189230cee017402f802b018e040403b8cf28047284c001800d001e004450681d50a7228441d083b905f2164c0518a15005a22a43418022805b284c50882f90742000c0088a0d03aa14e400683b90b26028c50a851d003d009650b86130532146403982ad129e33fc6308bb1008a0362011ca11142e184c1d082350532146403982ad08aa33fc6308b4b008a07ca00fca170c2614640c28073055a07ec5d080de802f1eb468c8cd101a2210c4d2400f8022284c00185390e8e2832006ca171426000c29b853903aa004450689550f4a1b0c50a800d1966003c01e803f0062005c01189b51022203c6d38a5f18aa14b46f08939125624cc45489890b1e35640168d6d004a0ef401780310fae024c00f80ad087d00be50685f119ae0a740c28be0804b347450689550d86379c50a8747180627646988a091722))) (q (q (ReplayFast.packedGroup 5 0xc405587cc802b37dc09f8ca116be03c46ed8015006204145c88533004d005650883a1015607cc0b7401398a211da007c40718460cda004ca130742000c0ea85370a72001403c893311361e9458e8011141a28043378675129a192401c83c916ee282409b8e030fee16440718cd1001228345048591100e232437d89f9078a053c14285f8801333b44d3800905361cf44d740079426000c29c81d500222834002894d0d862852000ca13000614dc002889b0022283429c81d500020be450881550b4e0082000ca13000614dc002889b002228344a685310a5614e40ea86b300c220b450086770cea19bc11a80070772003c4da801f02aa00a45fa8de11a32073c2ef80010bd61d8c341822f0a3e0a743bf8353012207a468d8ba1092200c402280ab03861b241b78658801f0ee429c86b3046a075450086771136253450883a1013e164c6ba868f142a24e421e851d002600b42524007802228340028a13000614dc29c81d5140219d444d894d000e05542d38de0800f00445068a13000614dc002889b0a7207540308da700f6379c50a894d18de01e43d289d91a621acc6018c05046a280433b882d191e360c60a8a111ade0e841b48073001a3474007801d1ac600dc015805d000e3144210817507e22b2c6ed8ac101e22a440878ca1019607bc6d588c701fe262c5c883bd0126093406d400f9426000c29b8539000a1acc0088a0d03aa280433b823500f601e44a6889b18de284400987a500c228541d08073001a347428e83691ade369c6f389d91a6220b46478d83182a1504252860704fa314423b81ab002a1ae41c48acb0f9a0a84560828f0fb62a446fb8203001d00566f38da71b060da44ec8d311a3a30540d586b915962b045488477142a15041d08a0d00720e545c88b770a661ff41f88ddb01e2043c650813f1bee1e7c00a4013942a041c32780f318c5003e09f8c6519421b2c0a4400d8f8e07d408940059426000c29b853903aa00445068a17001a0a641dc800f046a008c00f802f0a0e001445483d502aa377c019880f0f56010434184071696004a002c0250022283400181d5142614dc29c8023003e003450b8185006a284c00680250092003c50b8011141a000c0ea85370a72008c00f81850a3230546018c051ac621b40d38421003a006c0758037005e12a428380191ada08d41dc82990a6214ac0028a13001a00940248a170a32003c01b802f0a0e0044506800303aa14dc29c8023003e00644da8235053214c4295880b002e048422886ff01de02fc06283a9073601f40df85c70ffe2c642668281028a024455e82ac800b30dc5228353172202444c58cff0332) (ReplayFast.packedGroup 3 0x18400083b9000e1acc5008677105a226c4a6852b14220e842c9868f07720e842c98073046a0e5406982c3057e2e845228361173e00b408083650c0e08bc63181bb0485000650980030a6e001444d853903aa0044506800102aa169c01040019426000c29c8011141a00144a6889b03aa31bc00386b3046a280433b80010a6214ac5088009006e017c58c8403001d0026002800303aa284c29c807b1bce00445068537113601846d38d8314220da46b78d3113b2305450086b30026002c4168c8f129a0e843d2800700f201cc0068d1d0d722b2c5608a9100020024092838918de08d433b833d002a01cc11a82ad0872)) (q (ReplayFast.packedGroup 1 0x283429c81d500020be450881550b4e0082000c011141a284c00280030a6e14e40ea889b000205542d380208003284c001853903aa14dc0088a0d000a) (ReplayFast.packedGroup 0 0x283c5038a13000614dc002889b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a000004000001000000000000000008000000890200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a000004000001000000000000000008000000890200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a000004000001000000000000000008000000890200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 55, 59, 87, 156, 182, 205, 207, 218, 235, 243] 0x808000400a000004000001000000000000000008000000890200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
