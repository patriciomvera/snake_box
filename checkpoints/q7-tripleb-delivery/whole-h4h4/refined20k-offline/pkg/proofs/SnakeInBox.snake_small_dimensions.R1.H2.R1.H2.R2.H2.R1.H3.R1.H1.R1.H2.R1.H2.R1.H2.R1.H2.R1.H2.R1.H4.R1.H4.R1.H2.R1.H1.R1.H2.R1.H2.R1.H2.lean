import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe619c31823) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe7dc8250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122814)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1318b2)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6604c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf75e725a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b3364)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc32863)) (.fork (leaf 0x16224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x116a2b)) (.fork (leaf 0x1ca19422825) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb7d68236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea1d432835) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b826)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21a432849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe37a)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec568ab)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x115623444)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea1a432825) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c5b877)) (.fork (leaf 0xea1cc32835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeb5cf252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee19c1b827)) (.fork (leaf 0x19226444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3b472865)) (.fork (leaf 0xd219c32829) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfb5ef25c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d6394718a3)) (.fork (leaf 0xde1a433847) (leaf 0x128649276))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbcd722e2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7)) (.fork (leaf 0xee1cc33857) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12c8a8)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x114a27)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10de14266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1021fc3d83f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3546685d)) (.fork (leaf 0xca18c22825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d439835) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe95cb252)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c1081f)) (.fork (leaf 0x18628c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x106605262)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc2d7e23c)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x79072)) (.fork (leaf 0x1021e43a839) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf95eb25a)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e638c69873)) (.fork (leaf 0x1021c436851) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b434)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce394718c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x126645274))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb9d6c236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c460881)) (.fork (leaf 0xf21dc33857) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf15db256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xee19c2b847)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ce12266)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21e434865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1021f43a83d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61cc31833) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe3dc037e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc5b8b3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11762726c)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ca1a432825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5d64234)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x110a1f)) (.fork (leaf 0xf21d42a835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xed5d3254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1b435865) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xee1cc1b833)) (.fork (leaf 0x13623c45883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x109e0c416)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12620c09803)) (.fork (leaf 0xfe1ec3986b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61d439833) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12781e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c4e89b)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x114621440)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11d88a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5602c)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023c4778b1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xee1cc2b853)) (.fork (leaf 0x11518f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x134838)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcdd94242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2022043c861) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x102dfe3fa)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe61ac31843) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x129822)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd0d9a244)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14624c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04262)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11e80c)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x6a054)) (.fork (leaf 0x1021e43b859) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021c437869) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc35863)) (.fork (leaf 0x1a22c448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x110e1a432)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d639c728e3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643484))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb8d6a236)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023e478881)) (.fork (leaf 0xf21dc39857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf05d9256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc35867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2b44680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1338b6)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21a432849) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120810)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x19222424809)) (.fork (leaf 0x104a07) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf37c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1368bc)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 4 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219422825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xb4d62234)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xea1cc2a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12a8a4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xe21b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x11e23445883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10960b414)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea39462865)) (.fork (leaf 0xe21a433849) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf025c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722644a889) (leaf 0x63e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ce1a433827) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf45e1258)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4778ed)) (.fork (leaf 0xfe1bc3582f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x10d18f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10e615266)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf61b43584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1025fd3f8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe65c5250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3ac678cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1a432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea5cd252)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd259d338)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15224444809) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x107607262)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239462865)) (.fork (leaf 0xf21a433865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc357f2fc)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1021e434839) (leaf 0x14c868))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12e8ac)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0x1021c434831) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b846))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbbd702de)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0xfe1dc39857) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf25dd256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xe21bc2782f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd9dac248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xda1ac2684b)) (.fork (leaf 0x10f18d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf61cc29833) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe45c1380)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394668c5)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x117e2826c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ca1b432845) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb6d66234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xea1942a835) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee5d53a8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1b43584d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x19a2744888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10a60d418)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61dc39833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe25bd24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c4f89b)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x114e22442)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c71863)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbfd782ee)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5b036)) (.fork (leaf 0xee19c2b837) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xde19c2782f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x20238440861)) (.fork (leaf 0x16224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10fe18268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d61b43582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xced96242)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x20220438841) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x103e003fe)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe75c7250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728e3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1c61cc33863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe7dc838e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x140850))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122894)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc157b2f4)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1de1bc2782f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12681c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8569236)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023f478881)) (.fork (leaf 0xf21dc39867) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744680d) (leaf 0x154878))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x133836)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21c434865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc8589310)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x10317b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee1cc29833) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf24e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac568ab)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13683c)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ca1d434865) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12a824)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123896)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x1922a444809) (leaf 0x152874))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10960b264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da39452865)) (.fork (leaf 0x1d21a433865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc4d82302)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1ec3986b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef3dc)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1a433827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbd5732e4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x87)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf3de0258)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1161ef)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c2884f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14426)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d61b435863) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba1540e815)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1025fd260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe5dc4250)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac668cb)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3544e85d)) (.fork (leaf 0xea1b434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d439865) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe9dcc252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61ac2582b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1941a825)) (.fork (leaf 0x13224444809) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x106e06262)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc357f23c)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2102202402803004)) (.fork (leaf 0x1021e434859) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e82c)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e638c59873)) (.fork (leaf 0x1021c434851) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x111e1c268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba56d236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x20238460881)) (.fork (leaf 0xfe1dc39867) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf1ddc256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xa213c2684b)) (.fork (leaf 0x10e18d) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d21a432849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xca58d240)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1021f43685d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11762744c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xda19422825) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfa1d432835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeddd4254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xda1ac3284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2b44688b) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10a60d264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc6d8623e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14620c11803)) (.fork (leaf 0xfe1ec3985b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf225c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61dc39853) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12789e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x114e2226a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ce19c23827) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbf57723a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5702e)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x12223c46889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1348b8)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xce595242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe15c0f817)) (.fork (leaf 0x2022043c841) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14685c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb155b2b4)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf21d439865) (leaf 0x14785e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1298a2)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd159b244)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1422741081d)) (.fork (leaf 0x18624c41803) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11e88c)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x73066)) (.fork (leaf 0x1021e43b839) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf8dea25a)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c437851) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11161b268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125e44274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb956b236)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e460881)) (.fork (leaf 0xf21dc39837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0xe21bc3584f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xde19c27847)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a432829) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x120890)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xba1340e80d)) (.fork (leaf 0x1021f43d83d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc024e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x116e2626c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10413f) (leaf 0xb5563234)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0xf21d432835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xecdd2254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21b43584d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1cc1a833)) (.fork (leaf 0x13623445883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x109e0c264)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca31452865)) (.fork (leaf 0xe21a433829) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11f88e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11620c05803)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf03de)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61d439853) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2ec4e89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11462126a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce19c31827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x4f01e)) (.fork (leaf 0xfe1dc33857) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf4de2258)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x11018f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615428)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf61b43582b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1541a815)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x102dfe260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61cc29833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe65c5388)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1a432825) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb355f2bc)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xea1cc32855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xeadce252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde19c17827)) (.fork (leaf 0x15226444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1328b4)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xd219c32849) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc3d802fe)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x1021e42c839) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfadee25c)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021c428831) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13583a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbc5712e0)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x85)) (.fork (leaf 0xfe1dc39837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c828)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1101ef)) (.fork (leaf 0xfe1bc35867) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12581a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xde1ac2784b)) (.fork (leaf 0x19e27c4780f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf61bc3686b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde13c1780f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1308b0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1e61ec39853) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ca1b432825) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023fc78881)) (.fork (leaf 0x1ea1d432855) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xba15426845)) (.fork (leaf 0x19a2b44888d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d21a433829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc758730c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12222408809)) (.fork (leaf 0xf61cc3585b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe24e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11562326a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc05792f0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d8aa)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdd5b324a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd219c32863)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x110619268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcf597242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x12622c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x131832)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1daa304c8d51291181e41f884108d118163ba876f08d917fe1f385048bfb14cc27c45fb901e20544aa45e58fee1fc44aa45d9861e0c4423145d7850a118a2eac0ff020211aa2e9c30d0616118a2e5c30105fe118a2e3c2c9059e11aa2e2cdc51ba915ce2b98c1a8b8715cc60c45c18ae6305a2dfc573182916f62b98c12899b133459d45bb899a2ce22dcc4cd166d16de2668b348b6b133459944cf899e2cb22d9c4cf165516c62678b288b53133c59345a7899e2c9226cc4d91621166626c8b0e8b2f1364586459589b22c2a2c9c4d9161116460058b008b1f153c555458d8a9e2aa22c5c54f154d16262a78aa48b0f0cac54445498a9229e22c2c54914ed152e2a58a6a8acf152c534451394b6159c2898a4c8b07159c5244581925e169a2bfc937011e15f61e780f08af70c1c2314579928612c412f82ba8aeb03d449b4573981e0004608457182e624ea2b7c93701e2014407b456b914a24ec2a8c0491285153603780668a8f210c42284688a8b250415480590561145e49c8659139e195a03eca81150601f2049c5d3012624f226ccb05093e2c1a267cb211646052649d8148899b2cbc2608b308997179449f40eb95e22bbc56189871589039656c80e515b5002e0058aeb15b22b6c196800b0a86153c57580eb15362aac55d800b0a9e0cac57580eb15da2b445698ac3158a2adc554856b15310cb64c28aae81d72b6c56c8a9112fa2a4a005c56f01d6153c5568543153e1534547854914fe0cb426684cf09b2145c265800b1ba63744507400b80162872265c4cb1455145e2a28a3489b3145c52144cf89b2294a266c4cd14c50cb62a38a7081d7153c2a1832b0a92152c55f8ac1155e2aac54d8a9d15222a4c5458a7914d603ac28984cf149629345238a3b065a28e2075ca5b14aa295c07585508adf153c2a1832b15aa2b5c5618ac50ad22aec5558a9d0ad72a245408975150515a65628ac313062aba2b3c567146e120451c4567899e28ea2a8c5fd126d153e55084a11545150e195854d15190cae2a785510a86144c2678a5d14be295c5258a4d148e28ec1958a388aa3152c536454f8a9229ea2a6c54d0a96151c537454d8a9229f22a5ca650006299a2a4ca73092e29d22a3c4cd0a862982266c4d9099a294226cc51709b2290228bc5450a2e28ca2a2c5450a8e37446e78a0c8a8f002c50d4545899628a22a1c4cd0a26293a266c4d9099a28fa26cc51709b228c228bc5170a86373c6e68a0a8a87002c50c45178996289a289c4cd099e28f2266c4d9099a28ba26cc4d90a2637346e58a088a27002c50b44d989962892267c4cd145a133c26c8dc91b8e281226cc00b1425133e2658a20899b13342678dcb1b92281a267c00b1429133651184cb9262287a005c92d1421002600489cd0015132600489cb0015131e00489c90015131600489c70015130e00489bd0015001e004899d001500160028965000d13060028963000d12860028961000d000e002895f000d0006000895d0005127e000895b0005125e0008959000512060008957000511b6499892f12a111ae498892d129d11a649789331299118e4968931129510ee005892b001110e60058929001110ce00589270011104e005892500110f8e005892300110f86005892100110f7e005891f00110f7645c800a87b722dc00543d9916a002a1dec711000d0eee387800687731ba4001438f8dce000a1c6c6e500150e1e318800686f718bc00343758c56001a1b9c629000d0d4e3058002869b1824001434b8bb2001a1a2c5d5000d0d0e2e280068677170400343358b7e001a196c59700050cae2ca80028653001c2c9800485d3001c2c8800485cf001c2c6800485cb000c2c4800085c3000c2c3800085bf000c2c280008573000c2c180008527000c2c0800084f3000c2bf800084ef00242be800a84eb00242bd800a84e715d400442718ae60022137c571001109b62b7800884d715a400442698ace0022133c54f001109962a6800884c3152c00442498a92002211cc547001108ce2a280088463133c004422f89960022116c4c9001108ae1f0800884530f7c004422787ba0022111c3d90011088613b8004843f09d4002421d84e6001210dc27100090866137800483ff09b400241f584d600120e6c2690009072e13380048363099400241af846600020d4c2310001069e117800082df08b40004167845600020aec2290001056e113800082b3088c0044157844200220aac21f0011054e10d800882a30864004414f82ba00120a6c15b0009052e0ac8004828f055c002413782aa0012092c1530009048e0a880048243053c002411f829a001208ec14b0009046e0908000817f047c00040a7823a0002052c11b0001028e053800481430294002409f8146001204ec0a10009026e04f80048133027400240978136001204ac099000901ee04b800480cb0254002406180ca000202fc0610009017602f800480b70174002405980b6001202bc0590009015602b800480a7014c002405180a20012027c04f000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x272e49e808f0416074a39ec73d12812726443888d0d0d271e0e1898b038d0b4664182d1190901c624b82fd00e126f65dc86b117751f5e66987d719a926de3a18899127126c65fa821317e526265e38bc917722eec5d6899b1749259e641877719091a7634e893c92bf252443988d091cb24d406b898101a9237e12f84468fa7051422242ad92820ac44b382ac8f9f029c05285708b5f24f40ed81d3088a02543c0404b809616bc49b47bf9116255a305c9430c1611144d484428f1b18144af846c82f705ec49d46dd84261b6449d8937097a01242b84641828224ea31ec8e511be255231ac8ef048e10922fec2470a3a10922fcc7d30f9e25522fac5fd129116ae121844f0851164649a80df12ce036a2c6c2470a1e10922c3c6350c7a11a22b4c9170b55084e49f8569042624ea2b4c6dd126d153e3df89488a8704c447644d98c2a24e2160c2c11285133e31f864108d113361f7849b08490dae25e8930865711343a640fb8f1a1e2423440e5926e15d44bd80fa81c70dac1b38952817b320c16e8c84801726244d884cd099e152458f84d90b1a161c005832b0a86153c5808aef16062abc2b480e3155e2bc45778a81150602f42fa893481c72a2454e80e5155e2bc45778a911526038c2fc893681cb2aac54c8aa9157a2b440728ae68b0f161c55b859101d62b322c6c59101d616345688ae900162c0a4d8c643169126265a58b5a8b33190c5a345498b3226242c58ae90a921634569498995fe162c5718ad915b62bf4578898915dd162e2a48acf159a15a42a5c5131565152628985871571144e2c589b1136e15242a589a30a2526de03e8a869363197c54b49a39362268c49b8a550b5e295a4d8c9431276295c0268a54934729540258a56933b30040038c02931f30ec0028c3c930f31243998c4a930b261449b8d0907aa341a4c2cd0707a234224c1cd69094635aa4becdb5099236da2c7cdbd001236fa2c6c587157a163c32f85431535161e2c6897d00fa161a4bec65f1531190e59e893f0c862cfa4bacc2f04c630b20e9c1d3127925be1f2866492cb1bfc467465f95220244549407180e2019a0bbc94911aa235c3cf865e82e724ec0b9811f02ed258e4a085a10ffe1ce24b0c259051e08d24afc6f70e85257635686ab0c092566000828312b1256e446887a92b308f411a4957910227d443d42eb85d61ddc4a0495187ce114c22042e385da0b8c2354911927a2444043846a929f252446789f711a915ee181857a83bb077449e494d80ca02540e0494b814602740e044ff89fe25224a3c949120e20dc467494586b207341af493184be10f2497c82f106211a232ac655127124b64a183cf008a0aea31dc63b127d24ae0c7819108c524a64a082b10a8a10b4212821f028e11aa493c0db0d9e24e2492c5d508d600cc07045198a32079c0e149238322019a025c04b12751e06227845108d51016203840508c51df63be878108d924862e382aa923f011c16049138a1e0fbc282491183a60764090890183ca11aa449c88f1126091c15443ed87da21e247cc8890e3a21ea476c1c112e20712251c4a31122250205cc937011602e407b48bd84ae113c45cc447131e11023dec2f30f7922de408881912a922d646782f30f4d1e4e29a8792916703ec23680050ba922ae49d89430fb212dc3d182bb02e6072c08f846a8dff1e8437f48a78d0219fc450c71b08d1219e258886690ff1c74421887a8de71bcc28e831c90e326340bc486f8d76255241dc83b107211a2436c71d0e750afe15f894290d72dcc5c24869977207a45dd486784be0b1a07cc0f9126d00be01788668f830f9c3e048678d8224fa343c8fd0d0d219649d817d131e18a2431c633109b1854306483d9afa13146bf482387de140a410ccd306de335240fc937041603ea405c0fb126d202617984fc81eb23f44828750812724dc4bc80f48123024404989369007329c65d44c39a26130c68a47d19b3e1f423efc3f909f11a9e353893c8fbb0fbc27d47db8bc624fa3ecc943096e0afa3b4c7691b511f463b48da687a3207c1e889428f8b1c7c39d47c18a1e140a3dfc503132e13e21bdc9390caa0dec32947bd8a1e13f23ddc943096e0b023dcc515032613fa3d4c51509fd1cae4a485330e551e9e19089a306451e8e49d84b70c511e766a684531a9d1e6e6c9851f1b291e4e0c985048e73250439d89f10e711da66d184c71b491d9e44787170c7221f23b2c68d0d1611a23afc607119d1d5e3ce87568d1325043b988950e791a1e48289548cbf1a243438468839f05240e7865e8eb71c5438747578f3611a20bec17d12751d463b8877312a9197e32f893c8e9b10a44d1842a8e5725240c9872a8e97151c442472d927e18e4362472b8a221402388c44313521112387c79710261fba386c93d0d06242434e46ff8f3e11a2374c71710f91b9e4a182c3134e0afa161c2c312851b9634189488cbf1a0c32f46bf92721b3c31c86be8d8713f44a446c18bc624d235fc9390b42223c329467d850209ec2314667928611b430286ff0ed51996212842d028e113c23546619276051425985708baf0a2c2eb465f927a242c34e465d893e19f4309860c8c9f051421e4631929219f4317c8eb11a118b624f86130c6a1832315c36d06d211aa314c1771275188e472889b1235187e00488ab12022472305c76713de) (ReplayFast.packedGroup 6 0x1ff426486d30c4527ee49a80df12e603624fbc53d028610f24e6c07501b526c66968d428b73348c67f85b893473364675499d995e33224c7ccaf1985261e6448c9e8b0b1614639498398ba31ca4becc5d18f125d64ce898692332efc5e946438c862ea248bcb93175122ce5c98bae8b6b16d45c248b196a22d9a2c9c59316c122be5a88b6090c7218c5038cb090c716f45028ca08b7b168c4d88c8a8b4716144c78c748b0b218c2c285a30b7a3092431c97518bd1616431858513f62faa431c83d13ee2f5241ec79b139a2f023cdc64313462eaa321c64313062e52321c5b512fa2e1a2dac54d0c862dd22a6c5930b6a2d8a24bc4970026172c2a645938b4e164c5a9466f893e20d43458862839f024410981ce8c4f22c43134599923222ba2b2c9170cdd085e2b282168a27144c2cc45678a262b7c2b388b315ed169e28985a7107a2b8232fc65f0f352826504879a945b35246ad4a2b9a963562514cd491ab1289e6948d38944b34a469b4a2399ee1702510cccf19cd287e6688ce4943b333c6724a1b994e32f250ccc7f1929285e6408c94942b320464b4a138b6e31a22b9cbdf0ae528465f08572941f2edc5e54a0d976a2f2a2ddcbb7179916ce5c68b9e8017002c5be459995be169a289c5990a262ad22cccab11595163e6d6858e8b0736b46d8432d865a2da2005c32d00162daa2a4c58316a90cb650685990b7616cc1968549163928362c18b589417160c5ab458f9b5e163a3b4cda10ed11e6e6c7879a939f362c4e7465f9ace197a504cd650cbd170e6b185c2930b35842e145c19a0a17022dfcd030b7d130e68084c3130a3432261c4c31a31281e64e8a05990e26c6638898f92ea316a2dbcc2b0b6d16c661485b08b53309c2d449879846168a4bac5bd130e263c61089751861263e4c78c3e930f261c626457397e215ca2cacbef0b2916265f68588933b2fa42c245bd93f616f44ce8be713622fda4cec99d180927ee5e889f7977a27365d389a39722260e5c1897d96e2190e5af85b58b262d3a2d3caf50acd164e45986430b6a169c58b8af30b25190e3218b4091672b7441ecab1158d01f6523807c8b8b291403e458f8b8a163c4be8dba8b1f163c6e145c58b8a20f44be8db8907b163c6e0465f8cbe35ec4c18d708cbf20f46c245c38b8635e44c18d6e8b8720f46c145c18b82261468845c1898634722dfc5bf130a343a2dfc4c31a3516e62dc89851a1516e62618d168b6f16dc2dc8975187116e64c78c468b6f261c62a45b18b6216dc4ba8c368b6f263c62245b1930e314a2d4c5a90b6225d461a45b1931e310a2d4c98718a1168e2d185a912ea30ca2d4c98f1881168e4c38c4e8ae715cc2d189b117fd168e4ce8c0c8b2b170c2ca89b117f916564ce8c0a8b1317042c489b117f516264ce8c088b0b16fc2c289b117f116164ce8c068b07160c2dc832d163616c22c1c6431689159e2b385b70b52165458c45678c862d0a03ec5890cbe01f42c285670b06268a1eac5a3006a24d21e8c3d107aa24da2e8c5d1126e02442e688b2824f127c0b0813f024d1bae00087250e061baa48dc4c91235019e24b806d00cd1ba644786e891df23a447782470859237e29888de92c300044b049bb892e02ac0448066924717ac49f463591d218d2411c9490a1e208a3dec7bd1291213624f884c923b125c4914235800208f41f482348013002448e46df84261b7a10ac213042925ee1af89a906c125a603d80a106b924ce1b1897b06b914064ee87ee89fb252428089bb09f9024e04980f88153128405449158a02252227cc4f91291140e28189488d4b1a9449e46a18d4224f2351c6a312791a7e34f893c8cb7196c49c48bb80021baa262c4c51175131e26389148ec71d8c4a1456d899215b206dc0db1269187e40c861e91af000411a47438e8625023a0c74112811db63b689428ed71dac4a148d5893e049a312c49700cd035606a893481bf037c49a40d781ae24d206cc0d91269037606e893485530aa44a0402d890200b20bcc17912750a9e153894082bf13040af44d1898a13420bac1751275018e00180628c1b05244998624844b127c30641d783ae24f20ecc1d9127907560ea893c800f001c11241db83b624f215ec2bd12850ac61588940855f0abc4a042ab8556250232bc6571271194632889388cb3196449c46538ca624e239dc73b1281234e264891a8e7f1cfc4a042c5858a250a15dc2bb1285233e46a89488d8b002448e45a5919e25222cbc6c5127d162e46b89488aef234c4a4454b91a22522079c0f3126d03c6078893689f713ec4a44459801215da22ac45508b2254a01ac0351282169449c432d8b2e0cb457c8afb15e22bbc075858b065a2be40758aef15e22bec3018adb15be2b242a584cb155d162e49a8107126e2b6456f8ac90a9617b4557432d939a162c56d8ad9065a162c56c89fb139a27dc2a58acb1562162432f807d0b0a159c4d18583148a25a452349fb8b162b644e68935158a2b244fb854a865b2b0c564832d0a9527de0588aae93eb0a3c14a846293e725244848683129d27c629e814506d502de05d80b708c527be49d8161027e15c24ecc9370416010c07849d585de18ac19343f387e6118a07bc0f7126d268e4d18a588b17162c571479b8f3636624e7c79b1b2d27362c58ae480fb01f4542465f8cbe2a5244ec89d1101))) (q (q (ReplayFast.packedGroup 6 0x2c260078013161228c446a4b0d8be21bfa2f6cb050ade251423540b1816217b449b4b0b98da250c6468c8f12ce31644c14b09828224ea583c9090b492c1649b80ff010a03da253c495094d2c0e4a0824709360aa2580c949121205da09bc1bf026e070a57fc94104820ac256cc103020a254a51dc2f104ba28ea552c22108d51f7649c861b1116194a026c9490a1e1f72025c04d0096250a2fec49b0bf91d7e4a489090ebd298e1d283af076a1fbc38a894094c303ac2d3810715b1288e2888aa4935b250415389ad055d282e505831a942701e4571851d141726d418e438b8a2a0c720abc62307a20e2c3f7415182ae05443144719849a1c6445d43b18762288a2dcca63076216e2261c3b1098528265308a0a92eb29a44ba45a994d216a22d8ca690b61218e5348a128a9329842a4432d94c20cb203ec07d14d229844318cc28b472984534807d0b45161603e8a6114d21612321ca6100fa190a3cdca6100fa1e6a2dec07d14c229a42de8c9e8b2701f45308592907b01f4530883d17a51536530807d0a99169e530807d0b4d03ae530807d01d516ce00585b28b8b1714504465f8b8a197a2e1c5c50b8526162e28984944f298c5134a2594c628922dfc3b10b7d17061d88cf90b812bf65318d248bc3298c69345df8bbe178423445398a7212bc1e5820f0aba116257dc5df0bc2151a0a1c14311a92be62358781048a109a57bc14503b52bd64348bc695e724dc1e780f70aea022c022846294f31c0c53c4aed896605042b84aeb926e02bc07b4ae986e2264e10c846a82fb05d44c9817c95cf0bbc31587a68557250401882aa95cb2ee40fe8bba86f31a0c396437186e20de44a9428985060a242314ae380f2147418d4ae192921a0c48585a495bf1a0c49e4add874a1e9a301caf10c062bba2b3ccab1042159a56bc93d0a7a05140ea45b580fa29845ae85b485970b2c166895281b324d406c897101b92b561688c7718ae3182569c769139e1f4456947198e261c642344a65911e2992568c6cf00f224d2005ca6116962b440054a639a3e211c6904a61962604c458a45c594c624ea03ec93900fa0f542e243b199fa33ec53083b112692b4e6d9858e95a315241964acf80f6019406d46099292242441b8608959b097c565c4b1087900ee01d802f00592b264a485310f8112fe25f84b310f92b1e1d583b312a52b065488a5308d52afe484883711b12af625f84b311052aee12b83691265041e578810715dd2ae649a8451089e1e042ea802f13f518b6234883b0c4218b255bc82d11b12ad649c84690b0e184c19d4ab39292242c2bb4ab1921614fc1b14039805e00e40164aad8966124a448c94111221cf2555c23f10190eee39e83bb0e75203612d88d6876320341d8894095531e043884aa7887a111412b814d08d51bde4a086050ded1be64a0860508da1be43a1411982321d0a169c2d308d52a962998504810302040344903892a254a004c90300110cc6198832f11711bb637688ba95470cbc3d34aa196da062c5b74a9f827611443884a9d97721ae45dd4a9b96ba22ba2b3ccb30a27331c66e40eb8a2603ac2b34a99806a168406b4a9798c231da331cb6d0cc62dba54ac0db01ae25a402a846a9527036c02a80d6952301d41b687a686fb334c1be8cd48edb1db44a149a78882269c2224a8f927218643318658951b34bc6a04a8b81221a72544c53f0a6215da543cb8f172d2a16288850494b71dd452d4a8381f225142ea4a81820224da307c5870c1d29fe4218a788d7b2ee435e8bba86eb1a8c1ba869c801322a40044a7d911e21ea53dc25d087929e637788ba94ef12fc49d4a75810602a2539c03d02e929a660e824d183d298667d83b519f91e362268a608c1f183c11246a98d5229a237bc46d0f1a1bdc08cc9d30e81044e5788aef022604642354a71844a11a2537c25d117129b625d845894d706242684a698d5e2552533cccb19c101a603486248677194c19d865894cb161c43d476d8e1622943b64a639ae612fc6ba4a618896254a52fc7010de220bc45d46ad8d5a11b252ecb971759296e4a0859f14b3223c4f5c73d13d61cfa255c44b0956111252bc51509f526364a085a111321cea253c4a7092502d649e853d028a272a059c0b3016a118a0ecc1d7131a076252ac5310a7e1692362c8a90d8929062878a4094a709141b483248d6f252429a854e8d67181435b86b294a306640cb880083bb24f40f1813903b9293e1e380af0741293631b863308d10fae1f583e908c5211e423894908050c1e0a088d4811b0c1c059808c85570aac4d082ae940f02dc5034a4b8c662132524c829105611a2523c6f111751e363c6894093bf1a9c4ef86a2947b20a451e451f8a3e143c2bb4a4580ae016c06e4a4382fe0614315497f88c624ac09341dd927a076c4bf81dc90e324ec43886289483147c2a54a3f8c72222c4424a3d8dea1baa1f9c3f107e528ee11d88d69473097446b47c18f8225223dcc7b9129128de0ce819b08c528d611f88d6946704fc46a4a3188020ffc2314a2f80f20c72503c3c70741247631c888f12ad0236046806d12391efe31c87be940b2524473882d0a95274601881630059200614b829908c51bf64e88935006a188c06b80788da720cc41a84688d671d4435986048c470ec440089408497092c37e89408a53113429484468993) (ReplayFast.packedGroup 6 0x14342b649d38fea1c543f740bd9906321405e82d28cb7196c4e9865898571b243688954985300142364c2781322ef2612cacb0962308e09184469843133424d8c1f828e10b260ec205026d26ce03989b2906b20d44264c1b828a2d5a60cc1e703c2254a60bc083177d25b64a182c512da0b023becc830efa321260ac943097a012415d4c1387ae0b2a608c93501fe2ef25afc3b716bd303e3108224957f19d455f4c0d8292188449d84bd0879302e25e85e898130bdc2d24c078a42143c4674be5811e0f1c1ac46af8d5e1a825f1cbe5040a2f8a196c32d16ba2d92602cc9b19320bda538c6d314e1300e0df815503811bf64a0873f0dfa1d0a600c3a107520e8c4a94bff836207341914bfd8442086c1914b7b8fea188c5a8864f84320c722f4c5330c9d00365b0800c8bcf179c2f4846893c7250c02483c90575220e44189e310f115be49b83c70add0dae1b584bd04be26fc21f4b75999635146708be116b529a637780fb1175289e66e8cdf0fae32fc4c74a259aa2170a507c181031218aa4bbc32312ee0c924cdc9490a222ea2201c53108060daa2ddca0f0b762ee45dd8bb1174a266c5d145e18022005c2bd825907860d622c5c9490a9627a42c545c18b8217822d4c5c1144916262c485a8865b0cb45bd45e18bc2289a2dbc5e11a6916c62d88a690b6e31aa5a0c5b118cd1b562d88c648b7f33d42df42059272081436a893491572d04455480d802a203253ac02114e92dae49a810116c2037259ec9f508c60fcc5b54af7879e177449b4aed8f162cf23fcc6230ff128be28e8a2e84971bd41254541921624f42a08af686f30de449f4a798e2629e253fc16115d9297e38e8a7e94771c7452f49d18936128c49c863912ad1bce37786f291a32524473882711a126de14589d087d30fa412e8a348fa714cc3e94497936e2502006c00d092d18b6172862c903b0ffc5ba4709850a0fec51d43fd8f3e1c221f8c3f105e208fc4b0430787fa0c1a0bec17d1275002640e800893d727ac4a0495987d20c0c12e895897f7072c10f843e97f319dc3098633044928f63c48a3c916328244584bf785de0f0c12f8360939b273449a4bf5926e020c07b4bf38e621cbc2344bf1920e162a5f7c8eb0aed2fb6485857697d70fec1fe846297d319ec2a547f98fea1fe45ef894097cf1bec4a04be199e616fa318c949108a18c2023c04700592f7e49a803101b92f662a385a4901b28c44064ab3956625225eac941111e168439d4ab38f0e23ac33a8ab297a71e1c5e946178c2e08925e9c54711d619d45a44bd18c5a11a25e6c3f507ee118a4eec3c9074118b616f82930ce618b2265c4cb0bc624fa265c9dd126e02c449d83d10042007c49a85d5010a2f2a058c0b1099624d24c6c6fb13192f2e49b80f712d603e21d8c3b114492f2638f89409783175406d404b809624ea5dfc93701ee25b4405406580ca02540e14bbd926a01cc2c84bb7904a229451f4afd99ba130e57e8cef098507660108019127a240404181d8976b2db40c68b6e975f076449e4bad813a028c0e140998132027c0e146818d0219fc2344387870e11b24d9c021003e00644808a748213008400f8af115de044c08489350c0624da1bdc37b0c0909b6137826d01ed268e4a1896712810bae64189b319090b6e17582db128516e64d185b8975724dc1e7804901f1228639088a09753252427d89b912292e9e2f885ef1075275e49f89d70b2d045e228813d134d04463c68111022e1e025cfc21d08d52e560df809b03892e4e49e8ba3137a2eb45e149a98966110c4d48b5494c324d45628a6097231fd44a04b878a8e1cbc45d4a758baa29d2480c1e312012e1628a8504970710f40fa844496fb2524299819309f91b763ca879908d1190632086dc96eb0bfc11d827b10190aa601882a892df1474122896e96e7040c08284550ba9240e24c890293132f244c48ba317592dc61798535122526964a182c1134a0afa5b5c25905e228d25b4ca9d0d7a11b25b3c47708de18a2490c941093624825b1c08b0c492d8605580ad08c52d7e1d6895296b71784699489784be24ca366c6cd112e234a5acc07916a1267e4cf832096af12cc21e4b55896611125a9c5f10bde11a24c0c24512e503ce078898101e50c1e0b0830696a3188c3fa8320969f17c449f4b4d830a1e325a4c90b11b12d1e13189328e0b1c9445d87010e0a24ca1aec35f134a0d724b9c32512e60c7a5a2c3cf12852d0e02487d89683250c49d8041096e0afc02f87a2967f00fc0494b3d8cf623ac46c4b11962224ea59dc68312122362490c94104fe2482125c6ef049613344a04b39807e03e259bc14108792cd601980d896572504123892896131c1c45d497991d22362419c4eb09e22c222f9c5e30be62a04595470990662cb20edc7070e11075e49e81db12f2075a599c049126d2cc649d817912d605ea597c12d08492cb638d8a46965724d401983af01b91c26384843c96530ebc5814b099652029408d8b0896532ca40b0893a965304b446a4b27911e2212592c04f01c92c8e10281be9643015c0278178845b08a41168952963f1c1c3848446963b00cc2354b1b8c461fd418e4b1988d2181c3838b178e3622ea58ac5e30be62912589c5e30be62a0406f4b11807a082c2b84b0f8bd624da0a1c90b02852a062f185eb150224d20a1c1431279)) (q (ReplayFast.packedGroup 6 0x286e6528a1a9717329465c4b89994a32da196c32d171516565ee859496f32de45c449d5874a27522f3c5e7127d249e1028926999317ac49f48099012252264ac8a519912e364148b8c85530aa44a047b98f722522599c1931929205e409894307a2205c59982be901b00444064a75803e29d24b7c021003a25ba38cc2e105ca1c62619c5db127d19ce415867294ff02ac6194a5f94fe24ea3c8c79114bd33fe33f882b0c42292a1f4c2f107d12e060518b80998b24dc56c8cc512a52bae49b8ad915d52cfe49b8101167d33f603689ba91af084c2ba44fb8a2213ea127c24f11ad25d62ea857480d701fc03546e38dc61b7a41ec83d12e901de03b80a899f71ca443c4cf990261db20eec53503b921ae43588b299ef1fd438f87ee994724dc58285ed01ca11ac045803708c5144e28985be991f323c6514cf58426165a679c9490a8e2fa2678c84707ce2fa2578c5ef17e52bbe56d80ea821b2bc40868aee99a70f3c18647f18fe220443f7457f8afe24da642c82511012cbe597893681e7023c10580f2990711ac01e85748ef716dc6a246738ce6334a3bccc83190a1dec3bc4b0b8a4a1b0a175cca305d62c2a677cc771919301627884d5037d2f6e602893694af25242988a56822b04540884b7797b6165257fcb77171127f643e89fd10f10d661648afe861b0c341ac48098a2a2022646cc8d194515fe105857e99db01cc2e349d580f22752675c1970332118a1aec09501460d72673c3d1072e1fba274c19709da13a21acc08b06b133964ca81d499c724f40c7813f1395337e34189d699b721ac5cc4cd990d6245a5ebcc6318ed2da66468ca319650016557800516d118966638afc8b132f5c2c4406b80d618921b1c36318762a9266bc08f13b113a60cc84e908c6335612c88d694c3064c530459d8b3a1cf2669c6210c2d33460428bca999f010c05689b6999320dc593c639164d331610485748fa31f442314abf91d62afa661c00116a52cbe04780f2930f204c39487ee8a1b080c1db850c91eb144459748f191ea23c44aa45858b0a168c4c38cc185a2315a2b6c3a90ad932f64c1898699771bbc5844cb181e624da5f4c94911d62fa2488c71f110907760ee8910995f04b446a4cad860a0e9c5274b278e2e2c9a602cad901c928965148b5b14492f8e2e18ad286fb0284235437786fa11ac669837719a928966a28d2f1aaa35045128ad2974308741ad4b8d8dea1c0c45d4aaf977207f45dd4a57860a153a521c94905f6295a4e7c4a108d92136310884c8d5b00bc35647798ef211b24b0c5b910411f462e989608a4f273c3e845079292141c29389149317148447384248b6b262c55785b4930f30144c34a1b980a286a401cc05100501f66028aaf13162f8c03e4585955e262c2c24643955e262c321479b955e262c3cd4593955e164a41ecaaf131620f22a6caaf0a9903ae55780ea90d7262c43545b3931616ca005c98b00162e345d0476994861da23e8ca430fa1328e6028ca29717262c5c54b8993162e22652cc05194932a629085110a9526664a485070a4a140a356c03700591aae4a48503133213ea2dec6ab0d5904d609a88d48b47262c6028aaf0b46261c57a85bc95a7290c32f8ad2994f21a45d14ca18a4201e4505404f809e0b1a64fc88b0c7221ea64ec53d1835326e53b84b310f132664a488e917d10c8e17b878b06452e06110814f08d50146028805b10c92dfe050805d173d0f361e68458968725243c58bee95eb31b41758c6e9487366c29f8d9c941f2d0c4a146b19486283c07141ef8d6207bc49e41fd83fa27060fc846a93172dfc0ca8b808d0b24f45d28bb115e9065649f8685032a24f227cc949060a14d44a489c109f110a6216898b0851325e02d846a992b14d45424c8b96b63512644c9490a221b0c215812d0ba50aa61d782a8990f18ac18f4c75875e31d2640c2470999246648c8974924325042358033124131fe123850f085931e612382b098eb00cc1594c73931e16e2638c62b05e60c9a635c247084531a61d78a1298cf2abc49b8adb020e1532632c4690dba22ea530c5351395049e09681268b4f2abc2d38a60955f02c45574c5f8daa31ea58bc795162d1c8e38e872308d11ee629a82f30a2a1b0c4e287b8950b0fbc2af8305150927064e084fe8cf319dc33c846898bb0fbc4cd46038b8e07cc16545a78b4e03ac3018ada98b71d9449f4b379462097c59b4c558c7e08922ecc16102c61762509c247142516ae12185ab131610b2629c46b048a1992628c36d010a25ea171cc8305c63212627c08f136931362c48bc317ad312e178846298930bcc62249b586b226d41ad409f813e11aa623c3e70b1931163158abb06be310e042846a813b0c7404e83248b132f8c2c4497597c625d22cacbe30b2928465f18a108ae72f8c2b945a397c6168a2c2cbe30b0916f65f185bc84a3094446b4c4187e6126c24940bb8176010c0164c3f84be237c091843c914f174c36147218e42229a5a4c797169130f6310814916ae24ea61dc363012e0d6261cc5310a7e233a317c9490f1618ba61bc9490f2e169261ac8310c2d30ce0cc830d0116019a618c12f08a210aa543c7d7197d26265e38989137a2a1a617c8310f7d30b6182850288bf24dc02480e488bb117422f846a8cd32db43348b6e8ef7320c3bd8c84870f0cec1c386588a1b) (ReplayFast.packedGroup 6 0x19e2f180b107de019c14d8a79091a266a14dc5eb126e24d453f83cf07de012425b861f1ad208f46678d3b19d6118c657813303fa17540b48bab05460a6c042892108d60a840314d69896e25042f58937049a01241e787f51ace097a69dc1631a75359e4a082bb058e1c543bb81189acb048c0a68b30823304644a04d63829215c2152c225149604c4215429d8d962c8a14dc29b053a0362151c2a3054a03626b0c12f0ba9089e49a8937198a2b6411380d883f707ec0fb846a9abf1fd438f87ee82ff2d2c0bf42db926e012416d82d7198930fe2988c3e965f24dc024820b165d305e60b8940800f180c00382ca9ab730ac6acc6d70b2d249e49a85d501b20f54019865308d601cc4934d4b82762d5269bc13b1883060c0be49e799fe11a234fc69f0d42279c49e4c1785760b1c38a87770e8529262f885ef14912ede3948bb69537064c29a86c2879b14b41e64a79832e06644fa42c184c61c2c160450d927a14cc0a281d283bb077449e449d893a14320bfc8b115362de2003c17f000d27060c98511024e229e29a88a680cf0fbc31c806692eb24dc0b989748e1b1fd414fc8a119cd07f649b861f12e9019e03385e3053e250449a85eb04fe07f21edc12f11da053c215429f87b617ac49b878b0fea0a7c39987ef07a22704109820b0e1927061ed87f50f160a7c39987ef07a217ac2f18935126e012405885750f1612dc53f89f5093e05845a98b2114f205cc4e04b3782c2065c0a08cae8e1b178c49a8937096e29fc4fa8161032e2c8424f8b530bc624d4058893700921e2c53c8d53195e0524099870d0baa02445d54b218a622cda4e0cd530ba90a7e1ed87f50bd624dc024878b049a12dc1e7857904be274c38a82c70e9e0a7c44787428c3f06c40ff82c686bb24dc07f8c1683fb24dc66784b714fe3102033c5eb126e178c49a89c11a961a0c1ed85e3126a02c427884d509de17ac49b80490f1612dc3fa81fd0426165c10286cb0da21b241ae8d0700ce24dc07f806517961c7c67340679066187c399848b13ea339c03680671aa604dc0e780e708d62c8406f49c19282333c11e8895926e29fc231883286bb178c49a84f109aa137c27785eb126e29fc1ae883313ea187a1aec35d00e603fc0428bad0151187e1ed85e3126a17ac49b8a7f079e07f410582130fea352c27884d509be012412684b71066187c46f8c3f0af2097c10d846b0e2a0b1c16e888f053e1d0a30fc6830bde17c43c584b70c0e242459d88dd0c3e06c42f189350be202c4131815b14d2118c5a981630c42303c01d86a51382150a30fc7f50f16093415d82c713a61c5430f8751053e22dc44a874283fb0f6c6a585e3126a17bc2f880b10bd624dc024878b096e07f46838d369aa706c40ff82bc9a9f04ec22889a69a9b078c6994d37926e0f3c53f8cb106aa20cc4fa82ba83fb13c426a84df09de154c2ac8937009212dc2bf83cf14fe117c6588b05020202444198d4d13ea0f3c34180490f1612dc303890915da34dc53c8b530c42303c3508543112e08640fe4d4d91be30fc5b94d4b8bc624d42f58937009224f41058b2e9a9306c40ff896c9a8702142e34d379a6e0aea597c937079e2cba69fc041059e26921edc3db0bc624d22f0c937009214d42bf808f0bc202da620c23d188234ee0b0846287b70c141ed8941074e0a442af89dd0bd624da699c12f11d90f6e18283ef166624f43fa82910abe1e2c12684b7111e1c7c05883db0c721c7c44787f50522157c12685eb126e0f244ee804905461d0c2bc87531a66211444243db87860e84151874307b62a7c46f825f0a620d8c02082dd058d1dfe02483c913c61ddc16340c9926e14144768239198a08442ba80cf019206fa1edc71f0bd624dc4478639106e2cec64a888511c6237450783db11461dfc69cc95518561b5c1bc4d3782b6118c0b188aa830b05fc0c2846a9a6b19ec36589da9a672d4c15c8701108629a253cc83f14f130ce2bb8a030a952fd649b80ff17e9276e4ed859697872f0c2ca4b0b81d6169c56d8c33158914262848b0a9a231b5468841f183e2057a4efc9df1279319e49a8ac518cd34b66488a1a92c324644de890c80fb01f44b04d2992920f9c29886c29a4f259c62c4be797ce1cea3a2c6fb0e892bbe57788ae9093212439d4d25851a3352691c94318da259c65e4cad850e32b2690c0bd09421df22e7c5cf0f9925ee4a18c6f05a233ba2c7c6d30b1515b6045897a8a37146c2b645838b06163a68fc71f10f9347604280f89a37181c59d45bf99ba16fa4eec0af13b934665a08c7a937706744dd4d178bde24ba524ca49165a11a268ac8e71a11341628a82f30f252e4e2928944815724dc0558d04948702c42f58c11126d16f633885bd0d21270e5c985888f53290c4e187a89a2703ac4574d1198f6343e6488b888f530bec3d44d0d8a2a01e40e14611906219fc308861d18a9342e53f87d09a13209c59d4d079026274a682c08b01f1340e01f8062999b33346704d01807a1e0265cc263117132de0478bca994f02dc4ec4b7d87ce14445be490d971e1e6c48c8ca710791b1648686c4994b14545be4bdd8a46142427e46038c0607c41654b8792162ada59bc013001e2cda006c013002a0032534c71b05ca29a2508c2b905c22e1a2d8ca110b6115ce2b985b090c7284443147698ae6218a2c1c7690b05)))) (q (q (ReplayFast.packedGroup 6 0x1ae035846289f70fbc66a8b2f0aa6156428889370092342c274889509f623d465785090a7e12540a48ad911ae1a724ccc937009212dc058846504a60d8410e82c68e9712dc2f58937009223dc1c382d70ab22034288800707de019c232874b0852109447a8147010a35d4685474b88f20b5a27dccd5112a13a43614465926e32c45e58209020a04042ea812f084a109c232890285af23dc3fa84b7101a0fbc44780c90bd624dc024800700ce18e425384930e3e126c24c89a50162271c66a82d70f16357c2f785f10ec21d2a16bc937009213ec2a789991a4a14b41a88cc507aa0b1c16b873c938f17ac49b804911ee15e24d2c9370a220fbc658821101622f2c0808ad908ca109c09785d5070e2e4c493c7831a0d0e1e1c38a0e91ef17ac1e7893690830e14193446588ce099413084650baa3604235480d8bd624dc1f7806702c6058468548078c0e303a3e8c40f04ca23b230cc937182208141de406b99d62d8403540c98bd624dc0248639079202bc06486cb077a18642f589370c720f2406486cb07de01240338d151ad918666b780e7060a0fbc2af84b70926126c4a08499094e24dc08180ff015e0f24024806713ba033469283cd180230fc4cc8c951155172654786288b7b18642de40c9860a157c25b85c907de124c24d89410e3e1fd424c84a3094e17ac49b806713ba032405d83d50e7a1dfc12f40c987de34541d18511126e02bc1e4855f0092342c675812d019117262f5893707de019c0b181611a15138e4208224877b24dc0248cf50ae90e1e0e582ba800f18e400342c98bde138a003c067096e001c365859713b6178c49b893500920ef45c882c9096e001c365838713b624dc0248597077a2e442af85ef169e24bc2e442c99282126c1568c3505922d4c0008d6a8b9317bc52580fb09c72cb45a943bd800e178c49a86cb13b624dc1f7806702c2058c685438789c6001c30d84b707de222c365865311ee17ac1c3806707de17ac49b816102c6342a1c3c4930936250437d87f50b361c7c3a187d106760ef41c385c90b7a2cbc49e47d190b217bc49744e38bc624d2003c007105e20c45a94007911614441f780670bd624dc27185590aa6001c27885e3126a1f4449b83ef00ce2cbc4e3893d199e0b3461f47d19282126c66782ad0c0623b40968d0a800f138c2af85530ab217ac49b80490a22019c25b880d100e138c2a985590bd624dc2888067040a1b3c49a87d10d9e24d410284e30abe154c2ac85eb126e14443fa89270e3e2214003878f09da357c67387611486269450749278bd6271a3e8c9410936333c27487d0900f02c42cb82130bc617bc2f889351722292c5a980fb165a1cbc4a0849b199e0ab440382c90c0625d42a1817302ae249a596c7f511422cb43f78ce70eb3098c3ac82ba9723084c6b149a58b8e180c6994007926e333c2a9855900920fbc03384b709d230fc2848bb7000e26924e3c6fb0fea24dc25b8c1704bd203603383ef0bd624dc0b181610bc6342c49a480789da33ac40647d192820ab430188ed138e04bc67644e38bd624dc024851107de019c25b84e30f16201c3c580490a220fbc03384b7040a1b3c49a8b9111ce236429f851107de058c0b087d10ba614125c8c4930936107c4a087f50e3e01e45f381bf07aa065c69287d0900f2e44249849b12821bec3fa871f1ae62f9c49a83d51a4a165c10985710282342a271c5eb126e01241f78067096e201c1f78067096e058c271899a900f124c24d89410fea1c7c4038be7126a0f5469284e313352e4647388d90a7e058c0b087d10ba614123e8c1990fa1138e0c98ceb127a00045a98a4b19fe05245c8825b09c610f2692c0ad005930fe49b8049096e0f3c46f8c3f16421f445b980aa988304e46204d1586063492166c78b1a290b2e4018a1c800f0b3449b83cf00920b2c56c82010412001c6a18cb0893b154c24e460385920b3c3014d93842211626c8c51500f20ebc2e583269b1f095416482c69b1b04e42354c1780920f3c60b48058da220126c5c8a5164d310e365861b0cb1180e0fd86029723252440684fa93df082c4f7498d8e6609fc5c887ee89f733ac27d48079282201c4c6894085431bbc15088ba8cc318845fc4067896e093403389490cc21ccc148827f12821e2c3fa85e30a021fbc08c8935016217c42f7893707a21d3c0248d53165e24f4341875f04be0f9454f82bd0baa0b746218baa9b0b24dc024820b1b0632c404489f48cc319841f2462f929219ec31740d181a60342330c6610bd62cbc2f189349b07063c0934d8180e602a2068c0d103792186231892b024d0a96152861510c221626bfc8070b421ce22c7c94911ce163a330c067129224f46648661106e27ca6bec2131515198625b8937079e012430f824d04be178c49a8a9f0baa1984490808501622eaa6bdc20b12792fb64a4868317d935e60a28b549aef060c23548d3843635da402c80511a535de0d8843e97df252433d8bee9aeb00ec2354d7392821684447871f0e75234e47188d29833254c60c8201038535c60a381bc83ef07dc4764d6f99ea03c260ecc1d0b2d35b649b85971a76084c0458cb09ad724dc1e780490d9612dc2f18597016224d41098cb1011634ec4ba4d69910e2212490c46b0b8e0104163466192821fd46b342a384161982150cb0904c6302a14dc9030855) (q (ReplayFast.packedGroup 6 0x250c40987290e161d8a04dc0a301360c7a4a2c18312750bc6178825d126524861b6808501fe02a247bc247064d235e29e8364912b09741fd8c9c912335544c28ad290c325243c5854a907b0e944ee480d911621ea3e8c08d0e9d1e3e49b80ff19a11e265d2883c8177118c40080ba8eff010c2314593926e2b6c08385928e9f0fcc430474b8d6a1aca268cc571a450b0e4a182bd135e0b0a16cc2d909a11c863818a468c932db45b7893b154235da300c0910c0203c209cc93d0272272a323c9490d062c1a30cc11d024a2cc2301c9090a7e24f404789448bc31a0c2d2458f92921e5c4a3457b85de281a2bcc935126e2d844fd8205079e24dc02483bd01262b7a297c949120e30da28dc2f706d225ca283c62b12e513ee1e88762823f047c0a581d4893b2ca44a043cd87d622e2085c9370f021e3401e8209021615d216bc7ef05431c945a94067958a24d449b8adb020e2432003c00704fe019c14889410d821ccc3fa82d70a022cbc49e828f0d962634058867105421bbc08c86390e9e2cbc49e8671126e01241e884b7077a35b46b780ff01ce05cc4ba82d3079911364758d1a87ab1924323873a879b094c15e42d78d820b5c003878900ce1b2c33882a085af24f42f58b2e854317ac15085eb126e01242f780b1149a2d4c6b7849f08990a861e7893681f7250444c8be680cf0f9400382910bd624dc02485e3126a17c42f780b104fe25043fa828f052a1ccc03384b701f61e2c4c683d10542181c6c2893d0d060b344f98ca919d6342c44a849f025a23d45a9824b084e126437588bb02321f4413182bd05b608441e642a1800e0a4407d878b131a0f442f589370092178c49a85f10bde02c413f89410fea0a543998067096e361449e868307aa097c1508529093a178c49a85eb126e02c4055808b150203fc081810501e21e0410882d6893b27d424f812d02822d4c56686ef0a7e14dc08c8577131612643a7849c889b022c4fa40fb800e0a442f589370092178c49a85f1016209fc4a087f5051e0a543998067096e252467580fb131a0f4422685111336342c23a85590aa6127c09688f516a62924125842f11da2e34131811904ca127616d82bc889b001c03382950bd624dc2f1893512920f5625b8b211a150afe29986c281f703ec24f8d0a855b1e0412a8446844f04bc2288426800f0f9405885eb126e01242bf83d5093618e42f189350be217bc05885eb126e001c4a4878b00ce24f4341858f0852113c22684510baa0ab411385e3126a17ac49b80070be225243c5893d0bde1a0c1ea849b00ce163c2148451089e175425b8639016212744e983d104be0afa24ec5eb126e012424e42ad855a171c60886190402080c609449d879e15e2150c94911ce0a821eac5eb126e089c4a085f10bde012400389490f160f3c2bc89d30ec20b562a38b26859312642ab82030a35089e11383e4818f031c065812f0379089e05885eb126e01242bf8007129224f4113883713e50afe30c8920844f17ac0038949127a1a0c49b83c9009202c425b8639093a18e40038949127a1a0c49b83c9009202c403384b7057e281416482d50162001c4a4893d044e21144218b52844f24dc1e4849b12821fd424c8495000e25243418639009212dc4a7853f1a9e22f42bc825f0baa1c5c294877f058e0ef42ba88910d9e08441ea822685ab124c21485570aba112c2278451089a2dcc66283bd17960e8c10286cf159e11ac16a825f058d127649a86cf15f635bc1de894f00f614fc6a788bd04be11ac02e82c6859324dc1e480490162058c0b0848f08fa10a4225844f08a211342ea8575041208442bd8c00857f001c3c5894885431b4c2a54007800e178c49a41f78f1e1e2c54d4007800e17ac0fb8671165e24f20fbc5eb03ee2cbc49e41f78bd624dc28884fb000e06541f78067096e1274003867f0d060a8428885eb126e01240ca83ef00ce12dc3fa87210a0e1e3c3f780b116a61bbc29785590aa607dc24d8ccf0ba630fc47a8ba7059107de1e88511126e012426581190e9e0afc16982db025e07da297c3ef1751141e00381950d061444694449d9282126c667849d055a124c2ac860311da04b468542dd825a23b2150c5110bd624dc02484fb000e06541f784b70abe02bc1e484a70926126c24c89410542157c1f78511000e06543418ba8854324f46c185e101261e0c08181050be20a8427e85070a5e254a169c2dd05a50a86345868d1196316c39182a08a1304b423144fb82c2058c1f780670bd6342c49b4007800e178c49a4467926e1754235807f177d119660f842485af240c21440c9825e109421384671205001e2f58937000e0fbc033851109f6142405880c9096e20341f7888f09f60b5c2f589370092001c033834705760b1c38a877708ca1fd41f784b7093e23d45a9849b0dde305a232cd0b136e119469245099282126c6108639055a171c2f180ff01621862232c3d513d5032627d82d70bd624dc28880c90092001c1f78067096e32c410880b108ca0e1c49389b904a62e8416344fb8bd60f3c49b42d78bd624dc00383ef00ce142440685eb126e1444064800707de019c47b82d70ab21d2c49389990122021405887150fea12dc1f7888f126e144402484fb007626dc69283d50e7a1ddc163825308d604bc23c84248e9702c43a545099282126c66788f51a15) (ReplayFast.packedGroup 6 0x29342358c0f023a051c5aa41dd92860f3c25b878f0c320c52066c93f1276030427784d50aa615640ee87150bc624d403c80cd19ce2d44358862b13ba0474021817c819b13c449f85e3126a26bc49d8317127613c42af893f0bc624d44d78d3b09de135426f85530ab207b441980431536040c1b7847f0952349407180cd06410dbe056893b008618644ba862b063e06c44d543179962010c2318832862b354c23541dd9276250c1e784b700921f3c0da8085011634ec4fa88aa836b250c02480b101e104e649d84ef09aa137c278893f0abe24f409c808f04162ebc0da81dd127624f41058ce3027200742f1893519fa0b5a0eec1dd0c560c7c0d889ab168a0d9216bc5d5153507ce2f5893e838724fc2f5893683670ac449c893f038606cc4a18007127506ce49f86830d16230c5a9893d09de24fc2f189350bd624dc03c89bb09be13c415c84610a3206cc10081d706de02945348463128200c414583af1605070e15880c1127213bc26a84df09e224fc2af89c503e624d40e182b90e0617ac392893700f2118428c8201071e17ac49b872505ca1ed43d888bb0e0a0b5c18a83170e8e04bc08c85f318e10e3e4f5836f14d222ec4a086f50f5e0ebc3878ce7025a126c4c5838e8e0724e449f8943000e24ea1c7c5d716550dbe49f80c10bd624dc27784df0aa615644e28263071e1c0c18c8705015a0dbc1b480e30f8612943fc843d023a175228cc93f0182157c2f589370e4a0b9449c87b30f6e0b5c45d874713ba0464667893a88c324fc060855f0bd624dc3928935127213bc26f8461071e0c6438280ad07020c544a08a990fea274c3a3874088c324fc2f58937057224d453489410702277218cc93f0bd624dc4ee42a5952618aa0f9c5e3127d070e49c84df09e224fc2f180b10bd617bc5a98937149a08940a481c30d962bb42cb8695042624f404781d28387089424f8937126a0ac4060893909aa137c278893f0aa615642af89c514fe118c0e182050b2e24ec69d804309662e420e1c93500f224dc09b83811282070c1228318838724d403c81c3026e08940a4893703e624d403c8225029224dc0fa893d0a32232408281031832240c230842d11ce1bec44c88d9054a12945c148c981be009404983d119ed07ce2ea80df01b600bc1d5890108d607ec49e81f3181e254c255893a86330c645e04381926a0ebc01888e483eb08940a48c0f187a24ec0fa8b54856324e400084df09e224fc4e285f10bd617bc5a9893700021d945268225029224ec158862113950ac612e8b5684a3005c0088251126e24d403c85d5056224dc4e9892707a2262c64142b192820ebc24d85911b2231fc59582b1040209841c0822f12a5106611f842481831e2c0608941127e178c49a83af1425030649f8939119a1e7c3d08a4d0bc624d43c5893b00f21e5c27784d509be13c40608943096e10642f5893e883324dc02483cf135e262c41989f515060aec12c8b611ad634ec23189750076084c60e846a818324ec49f8939119a1e7c3d08a4d0bc624d446484ef09be13c42a98559138a01e40608b4f0d9634d437f8597016224dc24f861317f2084c5b181491396303c61e8b5508a209745b98a9a818324fc49c88cd0f3e1e8452685e3126a1e2c03c893b119213bc26a84df09e2154c2ac89c50182125420c85eb127d106649b89af083224fc2f189350f1601e449d8131025e106c56989730c561ac401e8b66883306fc6018b2301c6165c586831f0642084c24f8b28818324fc596893f0bc624d426a8b0712762c645258d611276292c57d893b149604bc0988937127e24e4466879f0f4229342f189350f1601e438a84ef09aa13c42a985590832108418e851b12e6188c1d785d50c561ac401e8acf040a3434060815301c62c4c254805914d52bee4e285590aa6137c49c88c9119a24ec49f879f0f4229342f189350f1601e449b8131025e2b4c09684f1135e13bc26a8a9b047e10b44b9862b007a2b3c57d8937127610544b98b81007a02c40724b2d8bd624da594c23f019e2a6a58cc5eb127d2c1e3c582450a352bee10281c2953724dc5b08a9a95a724fc3cf87a1149a178c49a8213041608242cb80b1127a2c341028c0f044a22f40a485d516aa01fc06d40c1927624dc01e889902fa03940a480c114e2018c2cd87770e792b3e2cb80b104260392525c4f1127e24e4466879f0f4229342f18935126e26bc03c88c909aa137c2a98559138a300c591859701622c34109849f1542226430a8a4b0ca6052401a89cb19fe2d542288b730f1a0eac06e4aa1926e0f6c2158425043608fc2ea8a9b88c6010c0724a8f82422cc2541cd4912e608744b6c1cd12d929d62378b309493051410581de948717c42f78a078c0e11a437f86ea926706c44994a058f2e2c6203fc3ab0f1901a603f8068940323a436988d883db022c0f649f3950624da4f7c93701fe34724f5c08b0019277627889af03d9271e1318701136926de3fa8d0719ce26924d7c08b001924a604e892883db20cc23141eb94ea07ac0f68952935724cc5a8875a934b24dc49e808f041604e42f642bf857e25220fbc78b03ee25224cfc93b096e01244f7456b928629dc2b582bb133326ac15e47c5928222243e2435f940221ea03dc0a100f60d7a4c6c99f063d1a165cb8685176626224c5c01f00320214315835e928f))) (q (q (ReplayFast.packedGroup 6 0x22ec131894313ba0a5449641fd948a119a0f9c03501b90546381894109de135404a8b510c4624fc2788939019a0e3c49a829d001a2714212823f048a10ac058893b0182137c2a9855902a21c0c4a084ef09aa02543f087f50c4624fc2788939019a0e3c49a829d001a2714212823f048a10ac05880ef0cf624ec31982250b2e052410981f3093e00f4021846300d21e020f9c17d029a29140f9846a82a32d4c38c826303ea1c0418c84b30896114454a816302a2038a0f6c14d0ba9025649f84f109aa24e4066838f126a0a7400689c5084a08fc126842b0abe17bc0608703128203bc33d84311276154c2ac80950e2a1fbc08c8747135e20cc45d8463149a010c56781ec812b24fc27884d5127203341c78935053a00344e28425049a10ac05880c10e062504077867b086224ec2a98559128612dc024822f0c6608942cb814904262e440ba848b029a02540fe422f928617bc058894116a6228445d8ce70232098c16182db065507b6081811083b724ec4a181b50092025c4554139829e052c0908a75085503be26a80cd09e2300c1c7893511da24fc49c829d001a24ec3818941018213bc26f85530ab2271405885eb027224fc05884d5019a13c4601838f126a23b449c829d001a24ec38189410aa615644e280ef03da076c117829b084a0c4c11f80dd005e27720f6c0cd071e24d43818941127603bc26a84f118063014476893f12720a7400684ef0ab227140f68101020a033c193824508d607ec48183da83db1c0c4a0893f09e2135449c80cd071e24d42f784ef16a2025449d88330bd602c460188ed018207b43198a4d1142049c45d81f5039e15d20f6c93b127e157c2f580b10e06250427884d5127203341c78935053a13bc5a8809517961a0c26f8597077a084c4a185750eb6010c0f682f0827324f44dd81e7053e04e4212890307560a6c19341e3884a109c18e849504ca0eac4a94139927a078c49d820b03b2091411f89010baa04e401e894301261c5418b429f88ee106469d429b892a038a117cb81084e10ac122847708de11ac0a58a8e83b7099c080810517020a6a093c24d049625ca04ac0c1012903be49f85eb016213c426a80c109de03fc4a5894d16a22f2c04acce70e2a0f3c4a1400d8e06250449c893b071e24d406084ef09aa24fc0938633001a03fc49080a3012a2d4421880b10bde0a7c5e5400d927e24e409386330e06250444c893b019a030426a84df09e2271422e8833127e24e409386330e06250444c893b071e24d406084df09e2271400688e913d6076c21880ef041624f45a98d090de20ff422a40ef88c223a449d80b116a6039437883fd02022164131885f045d003649f85ef09aa03342788c03106624fc49c81270c6618dc31d87031282226449d838f126a030427784df0aa615644e28a4d1142000437883fd16c207d400685eb127d00362a081cf01de03a40ab8ce70e1a003419080dd16f6118c1338223006a00bc4a9865108d612a40c68a8e8a830c5c16b445d838223a437a8d0916a61bc41fe845590b2098c22988b8886317ac49f422f88ba22e20edc6330086118c0008b52839f07d41318001018213bc26f84f1127e154c2ac89c5039e290c4e3870506322d5c45c80e702d22e04071802f045e018a0e7c263128612dc15d89f5001a334c0e781da862f24ec0ab8ce716a22dec133822312a612a43148173162a11aa16bc3fd04c600045b0893b0aea0b5c01187af16e622e216bc575020224ec4ba81fb09522b620fac00100860c62093c703128224e444c893b071e24d406680c109de135426f84f1127e157c2a98559138a194c01a859b03ea19ec34686830eca23b449e8001024e35341058b610bd611520fac38f126a1c0c4a089391132194c01a80c1127e276c2cb80b1042607d407f80dd1242025407b8bbf062d07d62cb82130abe24fc2f780b113b61c0c4a089391132194c2cd893b071e24d406680c109de135426f84f10aa615644e2883305ae084c2f789391132194c2cd8935006a19640fa893b0e360ff41318455029e052c09088b902fa1c842a841f5842617bc49d8b5314e205240fa814912761a5c4e541f5927a33fc0fa8c3d16aa10c40a7846b007a1d0216bc1c111d211844f585410dea1a546848a71000212cc55d8a9f05ad11561fe82630e36000449a87af11722dcc4fd80dd02aa188c1d581570af211543f789431026328a3d7c3fd04c61bc438d800105ca1c845028943168e01241e78af316fe0b0a3a0c18b02e901fe49a8463005e1c945b5807f08551c96017803708ee11d46924703871e24d427889eb1066146237ac93d011e2eba28cc70908c6333c49d44618cf625e21c7c5e3127d0dbe122836912e50c5e1e88a6312850ac6105835c83e724d403a80c109de1354531836d064107764d784630d5a18ac235893312e5070e1238c20827324f449d899f03b234ec23189f50d5a11aa066c1c3056224fc49d80cd0272178c49a41b3823a04940be4139999e2772066c1c305622504066893b106613c449f85e3016224d44d78d3b08c6123401c40cd856206cc0e181f3027224ec060893909de135426f84f1127e157c2a98559138a0334104896b0bc602c449a8079135e34ec0ee893b0c56038c254861883bb0c7c19081dd049a178c49a85ef01621a0c38a89ab02ae06c4382878f16a6) (ReplayFast.packedGroup 6 0x24da076c24d063d0336156846a801b003449d40c1927a240423588ed023a075a04ac21906c901fe23582430cc901a60338919008f2b94324402d826208f4266400d801a250404a400d801a13c449f85e3135e24d2006c833127e003403c86c0801b030449c84ef09be13c449f855f138a03b400680070fea049c4a185e3016217ac40987e9126a26dc3418047127224fc034802d019a18546618d3a808f12cc4c585e3126a17bc2f580b10be2001c4a188c1118a181c55d8a9f0196175400185f3007a2f2c2ba80930122084c34e83750d460d4c37b8b5306960d141dc87c2801b24fc023800d0be217bc2a34047808e01fa074c0790d8101fe03f813101da24e427784d509be13c449f89c5005a320414f88cb069a10c4074893f00f21b02074c0e9045e24fa074c463008604e440985e3131624d414e8b6101d2054407282450baa03bc237842b024605f40f685748273118c0218431127e250c4fa84b7070e1b04077c131127e0a7407780e9869a24fc10985970fc21fa45a983b907a901fe09880ed018213bc26a84df127e157c2a98559138a17c42f180b10bd617bc49a8047005a0d343038b53114200043f78463008603a403c8b5116f601fc06580a1012e2f2a065c46b0f02352a023c93f0bc624d42f785eb0be204c407680c1127213bc26a84df09e2154c2ac89c50c2a186c36980cb16a607740008d3b03ea011a076c93901da04e442280ec827301a430a802c824f001c4e9894281db24fc06085e3126a17bc2f580b109de13542a98559138a2d4c450800119ce118c02180ed107e03a45ac82230f1a0cc2076c93f16a6000469d80cd079e250a074c27704ea08245ed40cd89aa01a409881dd09e224e4016861b1806070430a80951282030427784df127e157c2a98559138a1c542f1893501da0f440ab89d30bde0c8418e85f101622d4c4a5824d140e00041fe81f508c6098c18b88b901d203345c040ed80d224e40168615127e03b4021846300022d4a076c02d018224fc04a89410bc624d4065893903ba01a430a861b026213c426a843109de137c2a98559138a011a066c02f01b1032e26a80690262077427889390c36300c0e08615012a250449f8b530de2073c1fe4047838217c42f782d716a500b60ee8095128201a409880c109de135426f84f1127e154c2ac89c5053e011c4e284d500d204c414f81dd018224e427784df09e224fc2af85530ab217ac2f18935053a033434586330c2602c42cb85431806084c09c80ed138a13540348131053e13c449f85e3126a24e4066861303ba0a7434586330b2e084c60280b10bd6010c5678aa1019600b2076c463047e10940f1847504a1011e4a189f50092049c023867b0d1a1a2c34181c11806228449e81d904160c5c4554047928624e449f800703ba01a409884ef09aa13c44e28047127210c449f81dd09de135436580ed04261cb2076c943127e001c0ed8245036a250c25b804902e6021423588ab01da00e20dac3cf0369011e0e08c050272250c05887db0072011c49a80d31581076e4a1831f079e076a093cb3d128500b623a802c819b030449f85e3126a1354034813109de137c132812706da157c49f84d509de030404a8941045e118c4e2806902620a7c0fe85e3126a03345a941fd927e178c49a80ad018224fc2f1893500d204c427784d509be271400881fd084a109c0a8846f0e4a35945a9824b0c561c12093c1270e0909965a9893e845f00045a941fd818213bc26f893f049a08bc02180c1127e02544a084df0aa615644e283670d622d4c12687190dd6098c45c81fd10c908be3828b5283fb08243c641dd927e01e43604151906613bc26a84df09e22714212842708ea11bc6b281dc819b24ec066870108ea1c6421240ef96c2118c0218974819b249c0588b5300021c04231871900721094213897308de35945524095927e178c04a893709e224d44f58519106502562f5893e80d324fc00685eb126d00361c7893500f21c0c4a0838f126a030427784df09e224fc2af89c5127603bc21880b1012a11d423781fd0e2a003457687f5124e27ac67389a51066242454f83e9188a1c94231400d8e0625040fe8715127e13c426a8939019a0e3c49a829d001a025424a846f08ee02c40608431127613bc2a98559138a099426a84ef1272025423780ef127e19ec1c7893506de1c0c4a081fd0e2a128c23b85ef016210c427880cd053a24ec11f840d00d2093449f85ef018224e426f89c5042625ac2cb8151149a290c65c871880d30a6c01e804303ea29345a98659093e0894231814900d208bc598429b88de11dc05884d51276030427785530ab225d431481570d620c82132c42712e60c7413083ab02ae331401e86b10c56048c598422f928a11aa0fec09508de11d423b893f0bde02c449c80c10e062504077867b086213c426a80cd071e24d414e800d127613bc2a98559138a250c003804906de05445a988a1079e0aec4ba8a0f04c6082445d824d024e109c130822c82a324fc31982251722165a04ac0b1127224fc077867b086213c426a80cd071e24d414e800d12762714212842b048a08fc04a862302a2250c25b8049045e18cc11285970292084c5c881751a7605340fe422f927605444a184b709aa02543f2893f09e224e4066838f126a0a7400689c5084a08fc12680c116a6)) (q (ReplayFast.packedGroup 6 0x111a437c70718c91dce50a8a1715ea31ea35ec531189108de11b88ac8d67169c457456b8ee61dc42b5886f0d6516764a087ff0e2a250454e86bd0b391be62ea88c304ae22e207ec0ff010a03f22cec6050b3a1be23e0c2fb0f8122b6011801d0a0d125e456849693bf2d9457f49dd979e2dda4edc0e312e5275e0098a4e939b250414582a88e031b6c35442a18bde17c4150870083ff2dfc2ea81ff0635272e14d8aa702f5271e43d82510805270649b88c31795177656d85dd158926ee2648750840f081c57543b9877225024dbc33912e526be25e8b2093572ec45e3480d925e20324d2c94318da259c677499992920bcc56449918dae25524c6c8e719411f0e33487c293170bcc28a898c92f31ccc3948758929b171c1634945914a2d142a8491191122442499c53117091f7e3ef89488d7f1afc4a04921927612f42b8424f846e093a3f2c46911421f9208ac0790a2a0452489c04b14ee15c2472c87914ee15c2339c63f0ce5092612489488e4b1ca43924829911e20a246bc50f0bfd234624d8aac919b015c15741438a7e050c48a48cb8a42143c23740418d620102464c49b096e124a141c2ef14a504d63038282825704ac09a48c396e6115c22d8ad89183143c560424b80ea092a456c9ed0e79229e2908247141522466a28a2b112119464f08650894b1e2c46842a39276058c02182a286bf1294225835e913717ac49f4871825a005c6758511172912c625883f911bd219611e8cd48bff14c42ff47df8a621f7a42fc3e70f1a10aa42cc3a5153120ce6bf894081f7166c07d44a9907212a2414c71f100d1f560a68c968b9b17343ea87cc900f18e412845878b0e20ec44048059292156c61647c38cc6273c324470188d21c0463245f5832a19ec2fa426b925e28fa124c82d0f8505560aa824904d6254a3fcc3a515cd1fa6409878319ed1f9636e81388a5f181c29747e1826e321a3edc53105e62aea3e7c2f30a951f0e474846e8f6f14842878bec8f6b0f942598a9f126e22f406585d50f5f00f4072451f8a3e095c55842a5854a0c82347c93d0c42303c34786a48f53240452444d58a421354467475992860f3c12f8c148e9f0f94554474b9292143c1f382be822f14cc1f381168e8f001c49c4741815e0362392c837114a21e20e9cce503a50a0e483828313ca1692390ca770ec51c6626180879042337203bc08700ed031656280c515851c360a481450d391c160a48621127a298449d47039272293432946f58a8e073a375c2190442108a374c94907f2157c52b43c58aba0f1422c46b7926a2d84608468d98622684113468b90d21af449e464f92e6178c49a4637801a244a31ac32d169615222c0c935006a1602020c0411275183e4e089488c07064c511431385be0c4a300c293100d02ee69d80ba8a371e2c28d45df8bbe24fa2f0c8a7129115e63cb8b868adf241c301456b87c21d2a077c68b01dd0a8e151893a85630ac449b4139905204e22a8c8a50ad5151669a893e8a83310449d45198bc624fa28bc5db127d13e62f1893e89e3100459b44ef9a7e250a271c7a91291137e5ee8948899b32944a444a98f0a32ea23aca77115911be4a488cf13f2152a0f1c30103c5119e03a892088c3084c300445d913620121e6c3d10eb10e764ed893e8323064467e439996fa2522146c79f14210a0e5f88948835f007400c8648834f008c00f864880270e6c00981a709f103c6120836912ed004e00985eb127d027e2908635137e31aa009c93f073a0e5449d83db034e0e64399853d051a03c4009809f128209f44a1829d127103c60788847081a2402078c93b126e023c14683db028a03c431c893881e3326c4808257087e08841b2409f8e6624ec00981a7035e0e741ca8283127e24dc1ed84310416023c07880491286027c49c428d926e023c524409f811e0a7431c81cf0dd2211c53b853d013d0a0e0d3839b09f106be2f5893e834f0e541ce81a7127611542f5893e834f0e6c1cc892b035e1adc009892b034e0a341418941072a0e641ce8943079a24fa22accd7126d0f3649d8455002a24ec2f5893707b6023c1e6891d127111562f58431996e24da1e6c8370a7a235c1e680a10f01004e009893e87b724dc10583da881b14f445e401385320a5c49d840d00261d3a20cc20b161d1036400808d0d81027e45e8a49153e027a1edc937011e15ba1eac82d19310ee624d8544871f17844a4436f986625221b3cd511b0e2f8a1afc4471322110a0eac0a3012e07521a6c67b11d2233a1a2c247145d08ee03a87810851045611d831c8223250c1488344821f044408a810f0f010d2e66f893e868b12dc4f1433187ca1e343a6432b8c9e0c82193c0ff13990c665fe8bff08850c5e1d2806f06390c4e30e860e85b711ac0c5851685af08fc21342ad8a2a0bec18e429f8bb624fa020c87102f601046c641df8146025c0ef429d906e070214dc17b00a615c2132c8a5174e33ea128c35f10f9092e1b68320846b097411a422f928612f40248999182907f64168c9e83eb25243cb8bed13fe2b820f6c8e710c1078e03789ba83bb250424d8c7883b7095460541d9927a1aa433889de839f18e453e41c1914a1ca444141b58426082c49f8adf13ad06ce611843c82a306cc0de814b024205f209cc6f11611048e49b8105077e03da077c63309c5003649f800d0bd6) (ReplayFast.packedGroup 6 0x1dfe4528c84892f125c4a0474785de275a0f6c1ed12910d361a689488e7f23ac453435986b2250213dc27b10c91c7617988d6864f0c9c49a46cd91e61b32252cc5d12910c4e252894885cb0b94189460387ce180a1eac3d51291101e203893e8e3721b44a044ff89fe252232dc00f10e112a638e84a882731c6c3ca81388c9f157c656417f979e18d449e8ba30c9e2c2c2b9817f0cb503ce1e380f28e6f16ec4b285728e6b223c39a465b8cb62dda39ac71f10f51c9e318884316a51c8e0758a088de70c0c52746eb905a1efa330cbcf0ed218d43308cc915b603ac0bf46a5828a0daa300c93d174626f44d542df8ce20b7c31986130c0119860058b9d0b75196e5ce8bb1131103862ea80e08ca318d45c7800b173616ea327cba3127a002c50685bb137a2e3c5cd452585f60d12270c651127113465188a38895b14c43da42538f36094a230c4d11281116632d8938889b24d41da80da879b0f445e543878e4e2c221a8c2450dd60c7a18ac7350e6e1fba16cc1931a990a3613f8d3b11910966399867d039e2502129c9610f1107e6443889c83b317942fd87ee822b1b5c0ec402d805a17ac49b40c9895a0b62016c5e3022a03244a1802d126a24ec5a9849f14fe07e4414893883f3250433e8758822b045431c89388253018c2354115805a20dc08a82e105ca1c8c0e78938822b24ec08a8a770192250c02482e105ca0f3c016883714961a0c0588941128a098c12985eb0bc62c345f98b3b051a24d443d8521049a213c3c784a30252113417983af0c9e282c19b8d6f15a224e2094c94314fe07e4232812f09ea04a421141f988d613bc140867d179a23d2094c14f11d9045617082e517e600b441b8883127103260168837114a045439380c8822b00b441b88a50bde1ca445640c9910624e2016c02d0bc624d2016c93b149602c401680c916a6188439f8a7f0a2a17bc2f886070bd60bcc3418a03022a24e43308cff07de293407781f9046204c453f81150f1e127c03c851505e60034457846b093212540948543037a139c10282010b2e084c22c80e313b62ca4190423186d226020fcc5eb01622a0401e8bcb1afa0392094c1f9029e1a9435082d70efe118208ac2f308aa0962064c73f005a02c403c8a7f0a2a17bc2f886070bc604544a082f314961a0c50180010f3e1c6c3a386f3016204544a085eb0bde17c4303873f0e8e250c38d879f000229fc28a82f30c460e941d587ef12761e3c69d8049096e03240588a03149600b408a8941001a17ac2f785f10e7e1d1c4a1893b096e01240008a7f1a761e3c1d983ab0f3e01e428a82f30d06138427385250a5a331413b82311502033c3f08a011206129c4fa8129062a23d2118c943096e01242bf8bab08be02441a882130d3a0b0c0a482311661032631b84f519d629e44558039070e0f34104821108d6291c45d824d01911bce45a86f304960da445d82631276250c69d8049096e0b0c15d89f514f204a423585d500b203623f0c7e1026e0c523a3cc9512711cfe08a894112720f3c64a8942896b08241088902859b250439f873d049a2c6a08ac02d1276333c1d782f314fe01e408a8ceb1a76118c2f9898b025218aa016c5e3126a24ec5398a4b14fe1e2c66782cd0bde17c468d84050a421d1c24d8939128612d424f862101de00b423144b596a6290c000824d11ea118a22cc4b508b129ce49c8a731282325449c4a739286001c49d4a27933a289a226c5ef0be211324ebc3a513ad29c601e881e949724ec49e81930169280e50185e3126915fe49b80490afd280e49c893b0bd624dc53f8909127a064c538853f165e338c4a18b530002118c501829d199e2502501c909127a280c48e8a4a94e317ac484893d0c7e29c41f7800d121224f46824a7184ca250c597893a806f24dc23585d5006e024a46ac93b031604ca203c6390a8904ce49d820b14e504a60948133080e2352283c2f30a0d29ae01a865294d324d45b085d500ea2f7a498c5311261298618285fe94a7128c24d8742810f32ac4ce808692f7176c49f47418e8224d2175c97b05d6323203bc1e506da01da525c00d16e129164a483050abe140a12cc00d080a14543c94111926e250c08880490afe096405b407b926e021403d8bca944725242a9899880ab015459242bf929214441f38193057d285e4218956942b14542824a138f06261a282c4ff001a0fe42824983991a323c57a898289730f5c25c845894232464002c1af0cd200121a2c3af068924860a48920941f00bc2314a0784b6302a32bc9490a2234a2328c6510cad2816143855f092527f62f1893e889b1e2c22649f9929218bc5018b4293db0a5c1f4413d827a11442204703927e2fe4586459b97d62b3213cc939057209e444c859b0e0527ae123849b07ca119433285c718e92796422884316a51ae649b83c701621e3a0f4c6b903d224f2499c2f31265278e53b84b313f91e1e4a4878717dd278663789430ee6286466086d491232d6c448420f841e11623ecc3af0229193637f875e8c8b1934322887a8397250c0888291079201240e587d8938b250c12c828f057525963428b7690db2224378886c89ff13fc4e286c28e0324dc22784510baa0f1c0728b051a011b1635487010d8919d64848675106e18b44b2481b87a2206c65848af844a04c43a68780915b133c43c436386c6))))) (q (q (q (ReplayFast.packedGroup 6 0x24dc31c80b1153e175407282130b2d1b363fe86cc940b33e44a1483d8e12118a2dec7150c7217bc4ca4291852220f2173c2e7065216f2501c3e70bb22806259849b140903ce0798936919b260c65946ff96961f82336c05f1199130637f88e91a11060e26081830cd927ae64688aa9373229441d8884934718e4447887c932b2224497887a854f017c02b82a6931318e46b445799a9e033223ac8e90af10f2e29583cb1b250f761ee847492fb091c287809c8f0b0ebc03788f08a2f346442c43b998c2145a01cc03908d50e1e3c2838683bb2504123832503ba0ee404e8b9e90d7336c43546a58a7a1a924b1c78b157d140e29883e70a05145e4388516928f227c443887c9247252429883f90a050c96123850f06490d364a4834d0aee1e84369422f9286097c1e7822e8c2f20ac30b47b983261ee2478c2470a1e0c7244ec6db0dae23c2448c937010603fc40548778c460e943f7487583be26ca439c01d003624dc2ea80af14e111ce42384730946255a1a5c781069521b63c588d890b3343c56a88ac90a321a462648359a7a22746658821143e33841d88be11121021e04384c28fbf204c53147bd8a56148c4a947af82c624ea3c4c3d1078e274a3a4cc3118a50e2e03c838a806f24dc05680368e2712cc3a7436f8aee0dbc29f87b48d9f22944a346c187ce22f231fc63f10f518de25e893a8bff31844364361929233ac271435b86b626e41b042e188d2133c6074053829a014c23542b990a221543a1428785e60fbc31b87bc816714443d7893b12860a1c0068a610166066415c40b38f5e0a1c4a182e10bfe0fe449d84b3153e0c141d28ac1001a298449d8001016600345288a608167066469d84f1016633aa2ffc935049a250449c888f12c50b8618289d70bfd0ae64a087f51282000469d86ef07f212cc2988713001a0ae4170879104c62d5c0a08801092624e4529874905aa24fa059c0b3007117fe3d78001001a2984528893507f224ec2598a9f0d8218ac1b6800d14c224e42ff8199127224ec25983f91a761b3c05880388d9f065449d853108c61cb40a0821313951b0618289730d8224fa2ffc6cf127d0a1e24d828707f20034000893b0f122ab40b085110bfd1f56631897c8f5f00b449f47898516058c3c445ff99d6174c2ff473f875e1cfa043ca27010d1df617a8c4a8ef3053c6b84757897a01241e48d8e8db3059449d40538faa014c07c42b7856e27bc16942e38efa1de44a082d1128502f605e82e3134502d649d8683032a17ac49b80b48b4f097c29e83cf189d15763e18cd88a2f343c4568af518ed013e02c804e87870f441e187ee89ab135428b893e89ab24f426a893e8a2f123428b855d050e09fc4a188750bd624dc439893b113e22a43f885e3126a169c36c8a7f09e2175a36cc9490b16237461589388b4f09fc4a1828710ea1fc44398877113e22a42d385e3126a17ac49b893b14fe13c42eb45a79292162c34188dd11c6255436b85968abb1e2c17b87de8a2f0a1c13f894310ea21cc44f88a9050a0a2c0ca8ceb129221843c588dd11c61fc469c893889ab0a14145892b04fe250c452853d1276121c53b85eb126e12440a2820b1396023c0f28a48890725240c984a4871324dc08087ae86970f94214432b8eaa1d4c3a142c5927a023c05a899515ad07462d38b7916ba1aca0e5c6391271044603c8858808307441c4855f0aba155c241848f13d6044410982ef127e32544a183c300f20e940e5893d00821e9a0e8c93f0bc624d2020c0411275072e109893b128624fc247848312121b641a5893f0c72157c4a4868303a20a4c15c85e7126e072c49d41d183a220dc26a8989126e25ec195839c83a3120c4a18255090a0b14221851712460744241894304aa12141628443029224fc2af89490d0618e44168835071e1d5c4c4893706d21b645458bf6924711e44b745178042008c00e80cc869702c449b804912e9044649f8837069624fc64a8111126a24ec4a18923165d0d2e49e87eb0c8d044649d8943127e18e41a58517127a24dc4cf811093d70e2449f8c951286001c49d4389871218e449f49e190d631342c489db90d222ea4ebc3a5145d26865a580ea80830db41b4804093172d2c427497788d6060c22c4389906e1cd2195c93515a20e9419542c592860954241848d0442087c10d82c5071225da4c4c1cb12750fee53b84b71101096e1fd825b159525964a189f50eb103ee07d894092c314c412f8cd2922f0bcc2988ceb142920264a48531101123d6621893891e72ddc4f0420f87a6083a46bc94909e223462e986568afb01242be48c98da215aa314c93b02f618a409d803d0c5522ee5d18cd8916b17ac49f48b38856268421348b1805a24fa457cc7f08ca2a92429c1450e211ce642988570e7107de3c589490a2207da075c0eb16f22d74689429f8e461e6c56d829f15891cde2d98736915b324c5c448ab99262e2a453cc93143522766488b8a8ee72d043b94871968231f236ac6d50ee521b636a8c7c8b2b2f142ca4589978a162231ac63517350cb61968b9a90cb0cb45ce400b865a002a2dac5b51165213e2da89168fc316d45cc45a78b4e22c23cdc5a7141103ae07588b0887309fc4f543e382ca165a1efc3e307be10e44a087510e2a0462268c01509a104d609a89488a5f14bc4a4478987ca23421c3c839070d) (q (ReplayFast.packedGroup 6 0x1b2c28f87b48cd314fc2988b4286df19a449b83c7044e02bc3c78939013e0a1c47586cb127a19ec28f878b06dd19a604f8937078e089c057878f12720a1c365893d0a6200b428f87b486c71c9c5f442f18c560bc212bc46b04ae0d8a314c08b13690b7e33d890911d621b441f82df16a50fae484867b168631a2143c5eb126e0a1c04f894905460fe4307428792920bcc04f8287129214c41fc854e850f2524179809f044e226c49b8287199e252432b84f114fe33ac2eb8234850f24f444d8671050e24e449e86711292027c5a789410d96226c49b862907d6250a143c09f129214c414389370fb60fe425989390d96089c0d18467019600f43fe46478a162462314c5530ab214c42598961112e0fc43588d3b0c52084c31c85968abb28941f58d3c8a8b2d3c1f5450b926e041c56d898a8a071e1469d44f98aba2462267cba71109103663089a487d71c542f783ea87db318426189a50acd0b166bd82c487d718e444789b8844f178c49a41718afa24da04fc171044e0fac04f86a512790fae27c8934813f24e40b8809f129219c429884bd0d96332449b804914e10de63318669144d089e49c8829044e17ac4a08937045d0cde41788f8865f25242aa850b0a0505c62f1832f02e2027c4a485350d820afc49a85eb126e05c4105809f12920cdc0588389011e14d427687a8865f250c113893886532524194832e866f05c404f894907ce1caa14fc937011e0f1c653429d8c722234128417182e224e44a182278c72099203fc5110d8e01fa0b8c5eb127a089c4a081711272223c31c86cb0ce2027c27c8937078e25241f385310d82250c4a08717126a02c43c78597097e084c54f829c82e331b45e78ba3127a26f414f800b141a089c62b8769128625044b38a191272027c6c48d5d197e33a42f584f9064e24dc56d8935158a34ac0838a430f3a219437f860113862ddc68c8c6102e10cbe365867101620f9c29886c10c72250c39485eb0b2e1ae4109838908d62a7c25f84a30d8d089e197809f12920f9c49e89390c721b2c33885eb09f2165c058893504260e241d782470a1e01e41138c70865f24e419389428653250c193cb4f1a2e1efa174c949060a25646758656853b0e2423541719a5a133a0aacc6d12863464524409f866e027c49c815509f224d20aac67b0c721b2c1ce8b2e813f250c04f829d1271027e04f89390c72151208fc3eb14f5027e4a189390c72055428c809f12861ca449c80b10c720cdc1748935023e29dc0b883ed0819047e4a18935066e02c439482e9023e211c1f3862f18d105564a0888f123a285c4228b52823f24d41d789370416023c09183890a7a05142558445153e10343c0862b00860c9c5fa846700ea0f4c3238154813f146449c89430dd60cdc3948639013e326c422884316a5027e49a83af126e082c047867b0d9602c409186390a7a05142b88043013e191c08f884707ce26fc1f5862f087e01bc551411f87a624d41d784ab087a272c197832708ce01d40aa409f926e082c0a2817b0a7a0ca4047843117ea17544e5811f0c32211c23983e7013e0de4467415582aa23da323c2f50efa0d041f589f686f31a641bc46098e521fc2206c93704160e24206808f0a7a250c448881b08d604f454f82630e410cde49e860912720cdc2f589fd127224dc4bc8609127a24d44308b4f0bde1bd46348940866f22c441b85eb126e012419b802d0c8d22c64fe893490c31b2c28f88b1126e01241e78cb1010a12f405883890f021f3c43048b193fa24d2430c8eb0cf62d3c43085ef0a8d1f3e1f388de8e4b0bdc3e746099286182441b88a512721ca44414051807a0144072460993fa17ac3044309860a0c242c54609927218244a189410c72223c48e887f108a2d4a175cc6318ee0baa304c93518d224d449b8609015e0f1c3c78943127a24e4365851f07121c9241ac5110d191c9631c88eb0cf61ca43c58b4f0bde2a246788547117a326c54f846a8d8f14446184609926a31a44a18729127a19ec475878b0fe224e45a785ef0a8e1824436468f8d8e3562304c6cb0c72256c4a383790dae1a1a2a8c2ef078e3112267ccef10690ba617489390c721512194c257089e10fa174c04b05d20ca449c83370bc624d219bc639106e0bdc49b867b0f161e843928829128625041e78b2f127a133c484862d19622fcc4418c07048e154419b8972899f24f4484879f0f42133c41b867b042622c4586868f0c110ca633d82e90bc624e43658329108e24dc49a804b0f16268c53b87fd0a3a2c1a4d1c979134631a44a0432985d21e7c3d085e3126a24dc49c89790f162994634894085d3178c53041e9977607a45dc40bd8046008405e42e385d20ca41714a738032006c05e428385de0a0a28fc21306f10a0e1b4851f050529c61f386c10ff929862f589390c72298439a884510862d4a530c93514c229c4634894094e319ec47588610c62210c5a94a618cf624d402589390d9629c431c8a530e4a258c5304a7185e6143c118802d0c7224dc4bc83e70ffa326c422884316a529864a18b2f1279294e33d86cb0c7224dc02589790a6233c436087fd193621144218b5294972a443a74a499a1e349c1dc4249929219ec1244a4799ea0392521cb4b03a1289e6148648898333fc2604a1b995620846394a0b8e3e18e42f78994941314c4179854e8ffb) (ReplayFast.packedGroup 6 0x19c405880891132186c19d84590e3e09e436682130dae1b6c69b817b127a19c4020824908ea0fe42478a0882f71e8c2e48b910cd6174461a81b90dba25542fd87f30fdd03a649c893d0d9618e43388597127218e449e867100820224365861b04f2250c38f85ef03d630d40a48611093e09242de8bb707f212cc1358927102617ac49b88990676116410980e9127a24e4338804101121b2c30d8279128609242de83f908ea123c50440e98ae205ec14d8913008606340c386670b9612844bb8b830a56148c56380e9063107ae36e8a3b08d106ee0248541016212dc30b814911aa0e74158846a837324f447f86ae836f01240b182951a49060e151899f03c628c45038462811302243948943036e24f42f58b2e82530e3401a8049127a082c4a0835d0dbe1b842b485650b02060c16d85d50b8e04a2044c0891272327c417883116a506de04489390c72222c0db867315e209420dbc08913fa24e4365888b0c3618e419d88f50fba19c41938b4f0b2e16042f786db0b5a24bc2cc83dd110102260208089049106a63de8b82811302244a08708811302244a081eb044e178c2a9855907f2333c0588ceb0352050418381b70372164446189a8835329fc2314089811224f402083f90ce211d4504408983d612cc1fc8533028a2e0c3e98227050e01040f583f9096617a43e98941044e05842f581bb0ab2154c24580b1035202241a789c0835334ec0d4815b14710a1e1368193041614cc0a281df136509b65888d6508d506ee1fc8ccf112a174c3c981bb032225fa113c5eb126d07ae4a081eb1272186c365827f111618e4535849c83d707ac49c420d8e0a24da0f5cbb7128506763c0860a80131b6c0044115822a24f20bfc941048e273204fc9371286027c4b24165849a109a07ec5e3126902e61e7804901f9027e045857c81032b6c5ae8d128083027c1f2809f096609b4020853d0bd624dc107817f028a2e0c60d8419044e2a7c25585d503d6089c2f5893702fe01040a2809f096614f45c18a9f0baa27c44a18729050e306c131867b12721b2c20c889511d61e2c106816102ca34ec5b08a4701721ed402583d1068202043b1819d12bd083604f80411272083414382270bd624dc0bf8145096614f45c18a9f0baa1e2c1918941093627c44a1826d0e52306c1318aad01620d8c26a843114a613ea0f5c0b1024724dc04787b5024610c41b68075068207ac3d3426d813e0f942f580410a7a05140bf84ab013e12cc54f8b83044e24dc2ea826d044e027c259817f153e01040a2853d170624dc2ea8c1b068202c4218426d869a010420c817f0a7a027c11380b1126e023c3da812304da2a441b6807503d70ecc0f5434d850e027c006878b06c50c8e09383d1016210c2106c939050e089c020820d0e8e101c49b420d813e121404f82870aae089c02084b30a7a083449c817f1af2101c49b820b011e02bc1e388c301ed0b7e56281d0841b08341e241a3926e082c380417f844e05fc63485eb050e24e40208941044e2cbc64a894282ff0a1c33d802d13f101061438939080e0a1c49e89390cf62d3c0bf88e905be0a1c49e8939044e24dc0208b4f02fe1304365809f0a621c7405881a308ce147c3da42df86de0d320bfc93d1272089c49b82df00820a1c04f84b307ca05fc667870909360c8c01683ea86472a7c1918c470e3a0bcc3c280bf08c505fe3ce8d2b179e2b6c3918227126e0b7c4d088650c022ddc0bf8107104232ac65f894118ae1b544018a1d07aa34f426185311b0e15741e783c70d4a33a42f18ccb07622b1467086ff17c2270c1f6455d8986027c25983e507aa2a7c1438227127a24e433d8b4f0d9602c42f7878f0aba148428f854707122954583846a87db0fb4512455d8a8e30e2261c2df104232fc6558227126e24e40bf8bcf15b61c8c4d088650c022ddc62b86d5100628744a0879d1a562d3c08384c31b0e159c1e783c712861a9467485e319960ec45628ce10dfe2f844e183ed0ab9159e1ea809f050e089c49e89390d9602c43c7851f0f69130e1138939126e010404f83d50e3a0a1c49e86cb0162147c3da81a308cd0f5649c8287169e24f433a802d050d0106143804111d224e404f893d001a19ec5a7836f069901061138041013e24f449c8287001a12cc1f2849b07d62a7c191c247169e0ebc36580b10a3e17bc1c485470c5608ec191873f0b15010649e8939013e0a1c006867b169e0104474834d06df1b2c33d872d105a0f5434a870280830dbc69e804119d20b7c4108cbf195624e40bf8bcf15b61c8c4d088650c022ddc62b86d51006287469583b10f3a027c1f28941050e00346c38227126e041c36584b30cf611e44fe8ac50dfe270c63083b9199633845f08a250986159c4d2804912de1ff2352cc571282250c63689671a210dbe49e8939050e2d3c04f800d0ce9010611382df013e24f449c8941050e1b2c259867b07ca0102141c0790ff1010649b80af078e1e3c1d280410a3e1fac54f8389050611aa16fc939050e101c49c809f000e250c143867b044e24dc16f878b0e520dbc3f88669169e23ac365893d0c721cb4058851f12c617bc34786db0f6a151c3c7886d07a223f44e487ef110a227c2f2436f850e089c04f878b0c9e0d8a16fc2870cf619a4113893d12720a1c1b7809f000e25044a1878b13a60f44058878f05be))) (q (q (ReplayFast.packedGroup 6 0x2c40c5801d12e9048e1e8893d0ce224dc02f8049006e1b2c0b181610db202c46b7808b1679018649e80410ce2252436580610246084c2cb8b4f0c6617bc45086dd10ee0bcc548412380c2017c49b80b1017101864a482f3127a19c43658061042618e42cb406180c202c414a4061806e252449b805f009212dc28781db1292143c01b805f126e01240208123006e02c40b0816300be2cf403081708247048c27f41db82e608c4235418b82e611ac12289811506088423d842c824724dc1e783571961017e4a482f3126e2524044803707de143c0c5805f12861514091405f92820ebc24d824719020c943c2897d125222bc23f85d7091600f401980a5135a017c0bc418b8082250c40981231292022401b850f009a1ca40ed8941075e091c04e818a83b7048c2a289428317143c64080bf031506b60d6842483170fbc28783af0936091c19287850bae22bc3b682ed18e9057603a81df063504fe1b08582824718e40914129851e2aaa091c94905e625240948937006e0fbc28786ab016212cc2f48533028a12ac10587d308a22e0c2ea8559024504a64a482f3006e04a44a4893d126e1b2c25986710092066a094c93d0ce21b2c05889371292143c02089430e52204c09484a100ea062c4a0888f0bc606ec31188770f2a2d4c09f824d0e862574302861d0f96076a09fc949003e00642878506825301044a188130e5224dc01b86cb02520ebc311887712821e544478b530c2607cc12682450e761d0c01a8777027e1754235803d02ba018a0f9c04101622524287811712e5076e3e486a08377250407f8075094203740f9803506f5062e1d788f082bb062c22c413f896625241f78a9e82531b2c4a48037096624f43388410806f17ac31c89490a1e1b2c49b8037105225041d78247025201d407f831b04ca025c4a1804903f219c449e80b1103d04a601b882912820ebc49b8639129202240dd893d03c609944a1813f0e66076c5e6815d055604a42e341f98c7202c4205880a83b71ccc41480891282091c1d786390a1e1b2c59584a30252171c1578a6b0c262bc2094c4a30d961cc43978679016220a449b86390046165c2f78ba715e2161c55a81f90c26228c32981290cb104fe49b80490416078c4148941075e18e4287825109460574595858d0cfa04fc0538ba711c906ee01b88290c72252431681bb060209944a181db09462bc412841db811225041d7850f02ba2cac2c6812d0cf906ee4148345128105764a08247108e0fdc5e68259055104ce1f387810cca1f4c25184be806f25241798037128225241d7897d064a0104058811787ce24dc2988339067e0ccc45c8bcb02021e0201bc94907ce24dc31c850f111e1c7c2f184bf02ba0fa40a2874b022e082c35581db0fa606ec51b80b106ba1e0455c8037026609a41eb83c116990fa649b8639111e1c7c0ae8049097e2524365893d0ce2066a0f7cb4b01d5066e2988a7082bb18e438f888f097e25241f389370336010449b89431026223c31c871f10f612fc4a483e70a1e1b2c54f82310a6234a40ca8a71169e1044021803d14c6141c23587c90dba1f2c0ae846706a628dc0f7869e8337104c0a285330e96078c0cd820b0fa62e0c22885d507d22a6a209c94300822524409888f0c721c7c43d84bf0d9624f43388531082229c45a78a6300961f2436e87c70f961dac1a9895d0d3d10461f38937153e14c4460803d14e110361f382fb0a062802205c2130b2d07ce03a80ff03e60b321ffc3e10f390f7e69783de87db31b44a18a191a4e1b521f5c5b71a8d0f865ad8a2a87bf2d6c6a343dd99962882005c00b0b750f562d985ba8797361c2e243c59b0e197a1b9cd870a4d0dbe6c485c486db362432f43619b12149a1a6c01114d104561f0811485c321bc23442b790760b8215ac2b5056d09664fa8258868319c4347429f80220a7a19dc7c112910b9e36582e6864f156c1e5427d84fa1d5a191c30b09a10c6620983de86231ee44a441d383a624f2107c53b041d08ee11d85b4860f145c0aa423b83a21f820eac9490cf60754485830683ab091c4a4867b11960c1c18889d10a7e1e0411d81d506350c464a4867b08de2744477430798120a620d1c3e5126e02bc02087870a7e068c6bc42db88e6108a14cc2471196274404e8664850f0c4429983e71af217642058286852f0d3c45c4295926e040401e80e480db01b4492428788222ab4519880084f312f42bc426b8bde2fca127c803143d06ee1ff8a06811306ec49c8089169e1fb42f7892f193d09264a08c57081906ee0dd8249008106ee0448b330375089e36789428377022402081bb0abe09220ddc1bb0bd624da0ddc1bb127a01040fa808905f60e9452741bb81120a5c14c893d008219c423a8360830700d439e417b8a56084425c40e995de3362044c9390d96186c04486390e3e09e4113826b12721b2c07480890c3609e40208183027219e420c863908b205ec3ee80350492078c4cf81b7080a27d423185cb049e06ec5a9426b8bd624da113c5ef1329060e49c80890d96186c13c863908b203a40bd80410492060c2f5893682f718e4020871f0d96250c2f781eb04d619dc61a88a90b2e0dcc4a18bb70d2e0e3430685eb0c4e1b8a074c9390d96186c0448279141624e449e86cb0c7219c42cb80e9097a24e449e85eb126e012402086cb0c72) (ReplayFast.packedGroup 6 0x20c02b8009000e250c02080750bde17c449e8bd3102624dc3c181271282333c46b4089869e10c2041c0570012001c0208943102602243c18cf100ea049c4a085ef0be233cc24d8083047a14440d6408380ae24dc4a08ccf19d501d600480410f0633c402b8093126e010402b80090f0618e436584b319e2020c03a893d0346051429985e904c6027402b855f127a280c301409d928202743c88398813b2d4c309845911aa064c2d74093832a19ec3388949127a157c29985f5050e245203ac009008217bc2f88bd30082002402b8ab30abe14c419d40578bd6015c03a809301620ac2049c07512721b2c49b805701fe24f43388049010a07e2041c6cb0c72017a03ac943127218e41328943127218e43948947126e0024058805701fe024c03a809f0106082c0a2853301ee02740e9409f8012250c02080570e521e0c40980b1127201d44c387f70c72251c304893d0d8a19c467886cb0b2e0d0436d889d03b217e447f84c708a61e3c3348296813b024c0a280410f06261c3fb87290c1218e436588130d8a19c429987830b2e0d0436d8699113a0d3c0ec85f912a2131a049c0410f060d8c4a440758d72015a038c50f11ed015e00480410f06015c3178949108618c45a9406f89522d4a02fc2130b2d015e02b8b2f00bd0186398872f0bde2f4202fc05f126e015c02489390c721b2c0048041127a19c42f7890f0c5a02c4135829d100e221c030806f07a2203c40a8d6f0d52024434f86a3022a22742fd85f9098e217442d888280df02c4487893700921e0c3f785f1174e2d4c17087070f4a1f341e780911add018649c805f008218b413586390d9619c4058893700ae01241e48d6f105225041aa8945174e220a02fc057008200243c18cf113e2015c25e8937009224e4365893d0ce2066a02bc9390c72250c1328009011201043c18cf1126e250c39480b1127218e44a386cb0a1e018402080090f06250c4098a630112143c49b8729016224e431c806f0416051402b8941048e04cc01e81010066024c1ca88930cda017a037c9390082002449e85ef0be22f4c1944061924e18244c389410fee1ec43d9824700c2204c33886c50d2201e434681310be62be2030c93d026600f4080808f103d017e25f817480af14cc0a2800900821e0c6788729127218e449b888f097e11143c0808f10e500de4a4867b0b1d002649c8037080e00dc33d8041001200b42c74009806e19ec365872d00de084c02f8b2f028a010401b8797011219ec52086390012250412383af126e250c39489d11936015c01b80091282250c31c87291936051402087970cf6290412383e7137e30dc29f843f069226da02bc42d00ae113c14d826d03aa0a6429984f702b9017e49b80370cf618e40208797011201bc52086cb00122504123893d15c20f9c02f872913a2326c232819b007a141a02fc009128208bc49b4057806e18e43948c9b0012250404489d1028a01043cb867b148202c412383af126e109421680a700ae010c01e81d50b960a6202bc89102ea0a9c3c04009806e00240208b4f0f2e17bc038400980c22cbc0048037127a0184365851f126e02c405c4009806e24f4365851f006e017c03089370092002403a83e514be1e8c04e8057036e1df204ec93d0082242c33d827909ca01bc61b407582c605843be4009927a00dc020890b00be19ec004800d00de30da004c037127a1b2c28f805f126e018400483e50252012452f8b61013d0026020803700be24dc0308291127a1d6c3f9800880e300b409a4061808200dc3cb8b4f00c200b42f7813480c301c44a1803700c2017c179809d028a12cc20c893701620f9417c839305fa34ec5fa807480e300dc5a780410f2e01c405185ef0269028e01b80411286017c03081450966204c3cb8a63149610640588294813b01043ad87f30f2e19ec26486cb0c72223c396806f164e30dc454889f11f625541c688130d96195422c83150c260a8203ac85316221e02038c943006e0104030841910261e5c0588a6300be0f9401684b30fa6114414a88c080c324f401b804100c219ec4858c3700df2d3c2f7854680c300dc4a1804100c21d6c3f9893d001318e4004834100e10186030805f126e00dc0598b530d9601043cb893d0f6e250c40987150162223c2f18a6305f617bc52683e5140206ec25980370cf61b2c2cb86db04260d042f785f112861c5402088130a8e0b54038865d0ee2052414d89130339018601b893d005a01044a1805f0f2e1edc40980b114c6058c0b085cb00c208fc03a4061808200dc4a1893d00be204c3cb80b100c21d6c0b181610b9600b43db8a631a7601bc5a881170b962a4203ac973013a045a038c5ef0be219ec2a382d51692227c31e4061806e250c05987e716a627b449e80370cf61b2c1f186db02c605842e586d9068201043cb87b712161c542068d3b062e093408c831913761dc431e88d906a6066403880910371017e01b8639111e1cd443f884516a500de2f58949011200dc1f7850f0d9624dc02f804900c225041d7849b048e32040e18ccf04fe0d640ee8b2b0baa0c0417f85cb00ea0a3405280bf0636136c051809703f219c40eb406180be2cbc03083d1024602c43c7412392920bcc49e86710d96048c10986390b2d048e0448041126e017c0248037096e0184091881307a225241f7850f126e)) (q (ReplayFast.packedGroup 6 0x8d605d80191282048c32789370bd624fa05dc0bb0bd624fa05dc93b0176048c00c893714fe2504667810b89e208d423140bb85e6048c00c8941009e250c46288c7120a23f44f489391106227c49f863912ae0d143f889c90133356c49f407b93a201fa00cc0b100310196667870919d5006649f804f118a231c4848123120a23f44f4853f00320bcc5208231127624e40e78a15041a09a449b85d500f6250c09181cf0c4621dc1d2881100c901ee1c588c1047e33ac01785e301b1006649f804f1286231400c891d1271006649f8909001a0264091853f12162a14528819703320b2445f88c506120f9c2f58937078e293c1d1807b003224ec05d8041021501ee542819707ce24ec45e807b0195042e0858a6e8133242449f804f12862314463890511fa27a429f87f10fea026403289388133250c48e893880cb048c59386391276227c1808c2b00bd013e49c89090246019412f88c5127e09a449b8a7f079e026449d89af0092096416382bb066a24fc484812313d209a449b8a7f118a24ec4d78259079e026412f8049058e019429f84b107f2309431c821f08d601e40278349042602c41c44335923a25041678334869324fc2cb82051625026625e893a80cb24e4032812313d2081445a872d016224dc49d821301710196091800900e6242c12f88c70a7e02c41a684f709ae0d2c04c8bad00ca0d24226835b12821c7c1e1434d98760f3c13489368697135c5d6806515ee0d6a1a4cbbd184e135c4b4418983122462138c9490d7906264348b5d016d06060c48180844708cc13882228073359401c42a199160a82107c4af041d0bd65eb82f486830c1c57a8d0e85eb27ac6608286855317bc2f88b53125e1bc458b42a185422a3415442e785420aa61738340853b34f43ce82f4852f331c57e83df07fe263c2dc829d05520a5c2c1434186c2160a004c00912750cee5eb829519822da2111c22312a507666558b6903b1024e69e879d01250be668782f885eb2a3415082e705e90cd63c087ce8667040401982cf1a050a1649b8adb020e190a11ac28504690ca62cf874481d303a448c42f985d62da40cd82f8864f204c38a87f50f061fba192c7ff17a90c8e65f88210c4906060c0846a860314043f787b507a22c12153c7f50eb50a5e1b08297054d02ee50780ba85c731b468c8300817b02f4171831509f10c665b4831512310aae14f8a2d0556160c1b982a71aa21e72002cc4d000a0c5e43588511176162218ac0bd14e62aba0ecc99d03360762176ca6703361f5c17642b797c2170415b430198da250c146828f05ff349c54b42fd98da250c5eb82e085f30ec45f0809285eb0d842c142958faa233213dc3f5061609ea144c289150e0a5214bcd510f39024e64583e101250276636809c81270a5c037809285c327ac693828684db09b4693827e827f27ac5b482e1033604fa176ccab16d10bae410828885cf354415342e19042093a09fc3b117c204fa15bc77b145a0a642c183610f3a01ba09fcc8b07c20a84037813e85630bcc4914235861608d2157c01f001e0d32020c2110a6e0102155cd5707890aa66ab836c854f355c2e142a19aaa0db2037cd5500dd0a7e6988d40853b34bc4d8429b98c621c214ccd5d06dd0a5e6ae83ca852b229c1ee429190060f72147cd2d14390a364538a1c8513229c50f4287930622aa13fc983196909b66468cb482cb148442a816484d71a0415b42698bd624fa131c00f053d094e25d832684a30044191424996ee1cdc1f6423d887e088418d42278bc624d2106c01f003604ec38941f9927604ec6b2871080a324dc028893a83e732fc4108a6683bf056c51a41dd92f62b6a0edccbf143507564a481d50b49076641085be81fb03f449f41d593fe15da07bcadb126e06bc07b41d38c9a25220ddc2f50ad906e612f84bd087d06de418863e835b32fc41085128347211c4168808833b267438c419b90423332093cae5024d062e5a5893918ae25042c28cbd034e198c69040b7971e2d2c5d1884f127a24e4508890c80f724dc1e3807b1876097405b41718ea61cf20b0c9410b4229620aec25f0a62112209ac49b069504ce471891a82532e3c5a581d1172e24e411d854d189a2b945c789e1189a049e3458378824727f449a411f91a2252208bcd0f10b202f45398aaf1899045621a8437085504365e189db0b29027604e8cb281ef043412940f392821bec44c8832814b355405240bf9a620faa059c84b1091029e08f8462814b0f841b34009801224fa051c0eb0bba074204fc937078e1e3a04ec2eb0491024e1b98582811304ec2288448810703645de8b1c80eb2d2c0e8406f9aba2612030c9410e2e296a02bc3a705120e82025c347117101061e98a6c806f0dfc1c28952801317ac02b8009010624e402b89370012012c02087e91282333c03a8ba700de00dc0308089041a2fe2044c041126e082c01b8b53000228dc047850c8107250c00389388097015c0378041001201d449c8007044e012c079406f80ae01d4004893d00de24e4030c041121e1e0c00380610c5a250c502822716a6204c3858987066a0e1c41c86ed0b9a1eac3d682e708d901be49c893700ea010449e8057006e0024316806f0c9e250203ac93900ae12cc00480410f0633c449b80b10bde17c46798075028a1f4c29985e9170611442ea808880eb) (ReplayFast.packedGroup 6 0x11aa107c937011e0f1c5f283650a5e0f9409e835f041e081c57440958362025208dc9490a7e1ebc23183f3031e046c48081b1043615bc22042738bde24fa0c7c18f05b9096e0808b3483b325044a1846112ce076212cca97017909260808b3884731ba43f5893f0bde17c411c824904b60964007855f0bd624dc1d2857a84b7157c2f58937061e0e9452742598fd624fc2f785f10472151c46c8521060a33ac298850484931fac49f85ef0be208e41cd848714a224ca11ccbd91291081e13b8275040d0596473801902c908d656d81ee843325044a1896718da315c65f8c5f051e20820fdc6f7127107c603c83af18e107a62e587d883bb08641c541d382ea0e2a0dcc3af179221da0dac0b1184d069e46d894882d705a40b58442830b128c44785ab128105f60d381af0505021649b8b6f16da061c5da81a7035e19242ea878f07a60212054c51505e60c82042c073126e1e3c1b88085077e02a40fd895282f71fd438a87ee817b2e3c05e417586422a4c5d6899282cb1a0c55b40bd96d202f419d41538a4a1afa0a7c5db158905364358038828f054c11c827312a505064a48019071d04ce68788ad15ea0bfa08ec685049103be36987a103a9038e00d893a8053048408e81bc803712f4011801b0a3a09a449b8123009224e401482050a3e04ec0ba814d024a00b40a080e2805309a449b80490046006c49c86390a3a048c03c813701da00a40ba81b501de04ca0a0c4f509ce269a092c6390bde17c42a387351282048c3418019024904ce31c812300f21cd44a083810c721cd44a081230d0600640928ceb103900a608e8028824b30244a7834481df210c4228b528053008c090851d0379008e0048122803703bc25b8269126e012434180790036145400680b11272178c016813b07f205ec09282050406080401484e701c6008a014c3f90276145425b825b16aa051c0a7845b08ae230c6b288ed158e03640148cea824b1de409989a681df178c49a40e3824a052c4764023966205f431d805e803709a449b84b700921a0c00f801b0bde17c40a0851d0a5e074c3af86071602127c31087e3079e24e467f80ef087204c409d825f07ca11440b280230e9211246b38495093214dc4fa80e30375050609d84b7003e006c3a7413389a6139c09b40ed824a03b200cc93b026600643ac8269126d04ce4858909003204cc49f853f04d224ec4a1836b0282097c49b818504b224e20c2c3cf0c510556102872d127104ce49f8843108a2d4a023c32d0d0a26ac02389de8047008c00f818503e1049e1d7824101e22634392410d8baa02ea076c14b037902ee54d838905e1024e4a0802f111e18ac076873a80ef1be4091405783d21a2c37b404f91321dd41944039971e2f0c093810c803324e449f805704d224dc49d8979003232ac3c587f10126227c4f28988803324ec49f805704d224dc4bc80190f161fc4049889f13ca262200cc0bb1212048c0048b8f179e2d7431a805703ba1cdc3428b7704d224dc08389fd158a2b6c0948773121632fc1488ce9003234f40f98be10b8204cc0aa894112ce0b1c48489e91216006402b8ce9127e09a44fe80bb03e62f84091893b00122e3c5e78b5d0c6a077439b868516ee24dc0838ac515b604a43b98cbf052217040aa894112ce04cc4bc8d3d007224dc083800915b604a45c78ae501fe021403b8ba30a16246414a83230ef60aac0ed846101622eaa01cc04f1216242449d893f04d224dc4bc882d147e1bac31c888f097e14fc12f83cf00921d744da85ef0be20ff40458469093e19bc12c8149181a219c0dc859b016212245fd8038809f31b454b8b6906461dec15581db197a08d439682050d921b44058804f0de22d4c337869b016d0b1e695879d191602945468323052a2da454b8c6d0b4e02da0aacc69024504ce0918c6918ad03d62f9893e8177048c1348937020e27f45628009179e2b6c5ae8129171e18d40ee868516ee242c05d893f00ae09a449b893b12f21e2c3f88093113e27944c440bb99560d040aa829b0b4e02da049c93f0c72241447e89e90125015e4fe8056812730ac04c868713921794099405786122424091893b00122e3c5e78635127e03d40ee87370d0a2ddc1348937020e2b1456d81290ee60b2431c80b11216027c3758d2b003232fc29f882100f20e94177851d0e522aec0f980bb08d61e0409d812f058e0dac3ea82e30b52024c0d6826d08c2091c16d805686132f3c4848123127600245c7863501ea07743428b7704d224dc0838ac515b604a416485ff0162242c04f853f00f20e941778729157602ec235813b058e0dac17e42c998b2315c38b890902460e9c49f80f5016224ec29f8767039e29dc423884510862a7c45e85df0bce24dc04f85d508d600cc3a042c7927e27a428c8ac504d2048c0048b5d179e08d439685f10bde151c3228b6f1696019a11ac009171e1a643498ba31776191a0eec0751342077456240f581ea09a449b40f59212048c49d890b015e09a429f83a500f227f405d820d0aa102ee09183891526081428f407b80e603fc06d40578a3a091c34689d4809f250407a88990df9006600c804f0e52250a00cc123003202ec49d893f016208d44a083a7117e2314184804f128609a449b809f14fe0f1c02b89390c721efc03d810100660e240da80d880af048c275840100ad)))) (q (q (q (ReplayFast.packedGroup 6 0x10443e429f921e173a13ac29f04ea1e720f4c9e7127904ce4f58133152e32ac0038c6c825704ac18e4099887610cc04c40178022005c0f4418b840a17dc06d406596c2019209fc18b08c1000e17c8003027d006e00d8934830b222c0c242bf87de000c307425b84b624d203dc07b12690ade415884c82ef00640bb42b185da07ca157c30500060cba155c52502450a9e296800310090a8617a82fc813b0cec04e414d971e053214ec6850e6e23ca148cbcf025105c63aa817084c7322c037ca2904c601bc14885828533008c328429780462e3c31a40098012048a148c37300060d82071c0e312910496092894881df03bc4a4428f80060a8200cc01912910a0e001829684ef000c14e427580060b9a138c00304e1049e093894884e7000c15b426380060a6212ec0030561095e0018998823f000c08f41fd83fa2522125c00305d1092600183108473000c40442378006120a10dc0031445083e0018656840f000c15f41fb8a3625220fcc2d5129107760018d2883a7000c2f041c98006138a0d8c00309bd05ee001839882eb000c266416f8006295a0b3cc95129105960018c8882b7000c4cd4155961a2522026c0030099050e001854e827b000c411411b800613f2086c66f12910416421894881c31e7c4a440dd8f422522067c78b129102ee4138948816b23844a4409580061b0a049c8451291020e28e8af880db14c4360406588c601ac036405196c20382001c003127d006e03c81d28007006c02880030bde17c437a89388037048c00d8c691281014600d81230e3e31a44a0402d80420abc284894a803701444a18637003624fc01683e7016202d4028894300ca24dc1e78123020200fc59f80950aea24f4048821300321a740a486371261019649b83cf02461f3c3c0878f127501460168531003624dc0018123127e17bc2f885470bc602d405883e70f161444394893b058a22f400c816510da2374471806500a21ca449b8123013e1e3c304815700f624e40aa8639128e1b6c4c8405188d60e24109815500a218e449c4051824617542a3887b10f2017c1ec88a912721bd4615894100a21822032ca9f1862128c55e4051874e020a020ca770fa624ea01dc65b0d6d00b6016893e803717ac49f4003800609a449b400d83ba0c82001c93b0006012425b811b127a0f3c006893901fa24fc53f800704d234ec28a801b0076000c49d893f005a26ba01dcb6108c627d43c7803b08d6187c283400d87e2000e091893b05e629fc0018d3b02c6101412e84911469000e091893b000614541798093046e046c49e8943001a004c1fc8531096624cc03289410e2a014409e85d5032e27f453f893f0176048c49d80030a2a0bcc0498237023624f400683f90a6212cc4998051027a27f403c820901620a941d9811b127a24ec0018123001a0fe429884b3008224cc049851505e608dc028813d13fa01e449f80b1005a0a9453783ab0f1902ee05880790bd6113438780ba80a30974000893f0d0608140cf88b51272119c028813b1aca1122028c46b016217bc0288a4d00bd024e091893b001a0fe4499819714fe24fc06e85eb012604f4067810504262a6a049c00313fa048c49d800d07f224cc03289431282004c38a80dd076a1c3c49f85eb032e2d843ed89170a6201e453f82f30a2a04342ea8213020a27ec01a8093127104f649d813b0966048c01180790a2a03b45984105823624f4341815481bb24ec0018917001a0fe4499819702462d8425989fd00f20bcc28a893f049602a41b4802d03f21754235802f01b9000e49f813d1276000c18284e509e61e2c08d893d127e1a0c4a18019020a1ca44a085eb005a1fd43c4820d0d8202c425985d506022f2c1098091068e1c3421e413d8bc624d2001c10512760fbc09e87fb0f16046c49e893f0d06250c00c89410f12004c38a817b0bd602c4153802d10321e3c2f7820d095a14c4109896b0d82032c4f989390006024422e86a306ea1c342b581fb1352046435d86b508a61bbc45b888f149a1a2402f864b113e131209ec943127e24ec08d893d0026178c53f878b0d0600641f785eb020a25041938789005a02c4106878f0a6212cc27884ad04ae084c4b5810113e60364048802f0e1a029a082c93b14fe333c085410391860414081851515b21ef42228447027617540d88840825704dc0ba411b801a0fe40c9893281f300240914095849224da046c3f9093601fa009c013032a023449e893f0d0625242af84a4811b02342f5893e811b24fc2f880131276098c3e88b3300021d944a44013927e023449e8013016217ac1ed893a811b08e429f80191292157c18283ef0a9d004e058801307260c0c49f85eb01f224ea009c0950026023451c80b1127e17ac49b83c701f224ea046c08d07e624fc2f582631275025604a85eb127d025604a815b02ce05bc11c853f126e0f1c047851d17ca0d9452289070a72046c2ab820706be04f4574411b847214fc04a893702ce056c49f85f104e6004c37986030752083a04ac51d001202c404a8393127e17ac07c893a812b08e4046853f02360e5c49f85eb126e023c04a8901031e118c131893a82372ccc0468239016224fc2f58937078e023c08d812b04c624ea095c53f08c624ac1f9812d031e04ac6578143039217b207cc937011e27643e840c7926e27bc69280f9018e) (ReplayFast.packedGroup 6 0x48c49f81cb0406080404a806904be0f9c05885eb126e0f3c01f8123127e17ac597893a807f0324540803f04b60ccc2ba83ad04de1e342b08563042e0854117826502d5028649d8213126e08bc25e808901720e2405040c980d2048c49f81cb0bd624dc1e780b10a62097c1f3893b045e12f4044878f0143099406640958bc624fa039c937045e24ea034c06912861ca449f81cb00e6222419b81b716a501ce49c80f91a5624fc0918b8f1286000c2f58adb0e460cb449b810700d2249c6368ce90f3a20a402d8d3d16ba064c5e789a10a320a7416d8685158a277468c80b717ae0b8414481f304c501a649f89430e5201a449c8c2f193e20bc5a94069812a01a44a083e7106a250c00185eb024624dc0e585310a22284c2f182650162188c12d893b117a11ac039824718e101a649c893b179e03e45c789430bd62b6c391832d024618e428c8ac503de1a145bb8193174631b416d850b04ca01a204ac3e70471012e10785e306160bdc2f58937024629fc29881cb0e520f9c08f8b61153600c4108820901b2188c1d683b7011a1e34132804a80d332fc4a083e7106a34ac5e7853102461e7469e88bd00d201e407a406998b219846748377155e246436a85ff152e0a1c1468068811f12f42e9825f0502247a046c5010fde02c41e6406f92861184136832280b70f9c11c4041805a250c09180f9008202341f7851105b207dc02d8943064e01bc4a0405b811e17ac02d89410f1202c41388a81179624ea046cbb7128501be02d8bb71285016e0208123005a016c07c851103ca063c1f7819303a60a8a02dc02d008202c407c83ef0bc6126c2888193024614d40ad805b0ab2003c0c7808d02ca07840f3825b08962d7a02dc51107de064c53f81d30bae1ebc356808c8083250c5d381c0805b17ac49b401b93d60ac200bc01901de05da004ccab1042093a001c123000631a44a040038006016c49c4003927224fc5e7801b18da250c0d18d2b169615240918cab00122e3c03c832d07aa000c1d282ad0556075c1268c5712ce20a4120876907ce2d7416e8d3d158a28643598b770f3a05d40e886a518be24f45d18a5d000a2a5c1758b69033616a40378c8b03b205f41348066800724e449f8123000620a463489408007048c05081a307ce2f3c5a58549127200245c7832d012a2b6c075868516ee006c08e8123126e041c67489430e5224fc31c850f18da34ac4b385e316ba2b140948d1900062a5c5eb8c57016e03dc1d78247002e064c0f1802d008102866348940805b00b457140958bd624fa00dc123003631a44a0401b9272006c02dc93f0e3e024c0e7401b92761c7c49c888f024601e402d83a5127e0bec1568255055602c43d386391a3e201c0e7824d14ee211c12080c90fce17ac39d8937006a04441e4804904a61d04101801b014217544618103034a067c09d818102bd016e49d871f1272223c49f880700da24e40048ce900b61c7c447893f100e34f40e788471696178c56281d116ba1acc5e78095155e2d2c2a4893900122e3c196893f0bc62b140e88685179e2ddc39b81a30e3e223c403879d1a7a33a45ae8d2b024632ac08482f3068a081c62b8ba30daa29742f58c4d15b60ee42ff80b7059103263f3832a812b2abc5a58549171e0cb43428b770e6e068c3ce851d1a56048c655864908d60c5c16c88350ee62e8c62b8cd9077217fc48c82c880d30ec4082405b80b6178c49f405b80b624e431c893e80b724e45ae888f0e3e33a402d887b108e08e202dcb4b0a9224e40048b8f065a06bc4ef868507aa2b14359814d0b6229cc00e812300f2068c6958cab032624fc5e78ba3100e0b6c66482851a7a1dcc034879d01ea0a6c62b8d0f0591006e091800900f2068c17d8add01620e9428e81c9036204ac1cd855504021b9c00d822d0452217a00dc023127224fc31c8123068a250444780790a3a0e9419089d7026204bc20d8409082a006c0a981228037025400d8233040a0804329803501b206cc115805b0192254a0ebc2ab1281068e0d181d7127207f449f41d78e3e2504634812283472f3c0eb8ba30346008c5c7829916ba24e449f86391696048c65589fd05ba2b145bb81d10d6616c452e80050ee608f4394871f0e621cbc4a18c6f1282316466486811a320c1c1688a97126e2b6c1758b69020e02dc0cd8cbd16a61fb415b8ce91a7a09ca11ec939127e18e4445887b036e20bc5a941b38a2a01e4190800d06f902a628a82f30a620a9405483390365075e49c893f127602c416f8943199215fa0d1c93b127224fc31c82c7127624e449f893d05be250c25e81450a66064c28a812300f2075c49e81930345075e64f871f12820ebc11e81d7127224fc49d893d05be1c7c4a0873309dd075e48081d7161d0b7e3df819303450b760118b8f052e2d2c34289fd05bd0a7639b829d12ce2862001ccab1a7a1e7400142db979e03e409182690a3224dc56d8ac5020e04a216ac3cf161d01ae49b8515079e08c4283846b047e27bc022806a84e7067413942c999560a543ea819b05d6098e5f08262820b2dd40374093820a024c5a942c782462094445877f128621ec49f82c7127a17ac59742c7927e33fc57842638b52098a12ac0790a2a0bec1d2800c84831c7c192423d8482095411e405180a224da0bfc639127101fe0bf85ca8083023403f87810946)) (q (ReplayFast.packedGroup 6 0x1dc5f08282805334ac02a8ce90016208465f8cab01f22e3c2f18ac50f36048c2f5823510ca000c5e787370d0a2ddc6348c570daa0b2c1d88249174624dc0838adb1a7a1e745148b4b0252213c1dc81f317c20a3c19181890529002e00582f30a220772005c2f30bc617ac09189370162065c03f807900b614440058b7b089a00a42ea400b8bd624dc01480a10a22000c1f7800b17720684212847904ad002e02a80f9032e01fc44786390246178c56285eb126e2b6c1a28c571a5633a411a8b8f0f36219434289dd12762f3c00585730daa064c5d18a5d16ba142c2c4800907622d2c6558107016e0a541dc819b17c200a4050838b07560ecc03c8511063e027c49e85ef0be202c400183ef00b602bc11085d501be00d41dd87c30b46021c1ef83ff04ee02445d3894307f60254212813104d61e5419f808c815f048c03c8511063e000c1f7842d08f20cf409e4095926e24ec02482610442048c07c807900b6144424a847908fa103c25a813d12ea1e8c0de8159044500a649d80f90332048c00183ef00f2016c288812f005203b43bc809505ae1d344b58d3b08e205e2050c5e3024617ac1a28937013e065c03f80b100f2016c12682450baa037c01a888f0e75027e0cb871f00fd02761da8b1b16f608fc2ea8b610315025649d83ef024603e403c805b0a2204bc3bc815105ae010c675407f8006048c4a0849b00fe0d1202dc05b04ad02465d38d8a811f315c3ea829504fe32ac00384608013315c2ff808119560d040044081928200ec0038943124e086202dcd2b00aa33a40918bcf01f22e3c5a58549065a016c0cf8bb903262e8c4d58b77001616c449e8939127e09a40408adb01d629740028773012a2d7449b8107011e2b1405b893b0076001c6368bd705360bf414483b1012206941f785fd1282315c2308715124e09fc03781f3035a027204ac09102462f3c02a80f9171e2d2c2a4832d00b6067c5dc8193174626ac5bb893d127224fc134808115b603ac52e800516ba24dc083808f158a02dc14d800b0b621dcc2768d2b19d232ac1a283411282315c0048715052a0ec40cd8be1013e048c02d8269126e24ec27681a5032e066449f803b07de144453c809508ee34ec0ef8424812b02540618b6103be28ba04ac93f00b624e40ca8205012a18e402f40958246016c13489371276012449f803b096e13b42ac81a512e20804101851108f20d4404a8974813f11840ce809d87be0ffc13b817f111e2294267409587820cc2048c123179e015407c8b8f16961524196805b033e2ee40c98ba313562ddc49e8939032a24fc102826901022b6c0758a5d000a2d7449b8107011e2b1405b829b001616c43b9893b09da00ec0d285111a5633a44a18c6f096e001c0248bd7054232ac1a280bd001204fc0cd819d07622f841ef83ff04ee05fc23c848f00be15c408a408f8bc624fa03bcba3016e01da044cb8f14ba001412c407798ae2e3c65e8315027d01d62f1893e80e72e3c4c58129152e0c6404e4055927e015401d40698c7224e2031ca2d04e901560098122807724e401d81250bd624dc162893a809706f44cb81c6808b268403a814f15b500fe48c806e807724e401d8511127e048c1f3863913fa00fc1d3804512861ca449d804b126e02bc12d82530a620abc125809f0236120401887810e82015431c81a50bde2034459405581ae06ac4598bb713c62a7c03b404b8bd624fa022c93f0bd600fc01d89fd127e048c1f38937008a24ec13e804b106a04ec5db84030f7d012e1d38937015e096c04f846a808b01cc01fc03b127e18e44a0888f1a3e29dc41480030fea1c7c0bd893d13fa144409183e70a6205bc15382af023633241cd8397073e0e440ca8199032e24dc01f8a7707ce237c12f810f01b200d439d8171049a24b4274403f928622a449d809f117a2a7c03b8bcb08d60364048802f00aa00d4053821300be1cf40a488c90d4d00ee49d893f007618e449c403b927e01a401d80490bd624da01dc0030076250403482d5097a1fd438f825f007e0af402282f70fde24e43b08766808b000c01d894100d2097c16a84bd007e0af419383e70a6233240448c3b127224dc00189410fea1c7c091888f0ece20a44e38171117a09e401a85d50162018c0b4845e807f332449b80450a620f9c01d89410e3e000c3fa8cc9024601a412f84bd011224e444780b1056a060c1f38531199201a412f84bd0112048c15a803e808b000c01d894100d20b541f3825f0a6212f404487f50e3e048c15d85eb064e1ddc49b830d127204644478829049a271c39e89af117a094401a846316c21754692816d08bd00fe0918069000600ec4a082d50f1e0f9c12f8531097a022438f8161105222f445c852904f21754225838901b208441048ac6807714c4034825f01f20f9c13d8095007e012c0cc819719d619f46648937079e00ec022893b097a02244a6404b9272012c31c893e809701a4025811f127626bc49f8265045e17ac49b404b927601a400780a1059e083c047893f1502012a050c0f90a22025401f83e7014201a43c080b9025e0714090815d097a24ea05cc0b90a22025401f83e7014211ac3c08939030a01a4298893b04f224fc4bc8806817324dc2f5893e814303e40da403f87ce00fc091893f03960814298806904be0f9c0ca80b1073a02842cb403f82b6) (ReplayFast.packedGroup 6 0x33ac49e8ba30b9608fc1c58001197e208411882cb008e2ddc35281f317c21704134893715b6001408380c500e601dc19181db00350006006801119d6000449f8b53000e000c49d800b127e24e40088193127a33fc2598615052600244a1800d19d6065c2e5823f07161f7c3cc851112e606640ca892f18aa052419e80a68023001c00183ef0471003e0038c68801324fc2f58937001229fc0068007167a000a004c007000624ec278400580aa24e449d89431282259c636829918ae1da450c80f9171e2d745a58adb1a26268452e8005052e1a145bb800919d2001c65586a5152e2da40cd8be10b82002c44c80fd0006144419182310036086c0ed808508c23364033859d12310036003893f01fa0034001893b02c614442f5893700863494246825c801b00340188122801b0094017802b004e001c001893b02c6003c49c80f90a2203f403c8035127e007c003800307de03e407e893f006a01e449c800b12822264012802f1276058c2408511001a250c38a802d0c460ecc1d580d30fbe125c05987390f2a1e6436e84e1149a00440038003127612ca008c015127a19fc0088225029218740bc860501da061c0c684a1035211aa016c007000624ec25980070006250407e802707de24fc0068943001600d403c89391132120431c85e3176e17bc0f586150ca60814054401f85e608c4557801f096e01040ca8269126e01ac1e7861902e600fc063804b01ce081431c83bc803f001c4108cab197e0a6462b8003179e1da45ae8b4b0a92015407c8b8f04922e8c17980fd0a2208c40238b770daa0b2c03c89390016250444c8ce9128631b435289670e2a07cc1668be10b821dbc3e189df14ba313454b8b690646006c0ed846104d203a200ac00700060922006c00700060fbc07c80fd127e01e44a08025005e00ac49d84811272144400584b70066154c2ac800d05ee13b426d85eb126e007c00a841f083a12544768c03063600dc4a58267018209e4481822d00220e0c40b82c1053d00560038003127600ac1f7802701f203f449f84b70066003400f89410bd624dc26d84ed006a01e401789390a22002c31c85e3005a001c07c80791272002c44c800307de14441028653026213642a18015082e2d4c58f82a8805b06fc09b807b01b6108413c846b03fe0c6c5db896c802b005418d401f89da0bdc49d8007000612dc07e803501f201e44a085110016188c06981370e3e06e424b881709960b4a006c007000600cc49d816301fa24fc01a8025005e00ac02081950326137449e800d0c4624ec003800301fa01e449c800b128222641f785110e3e18e43e2871b059a02cc1dd885716a6138460782e50686273c13c400d9272001c00180331276058c015802f004a009c07e893f001e01040ca8269126e137401a807912821444005831d0642003431c824d005a1f1400f80ff012e027402f8bbe808324ec0038003096e03e407e80790a22002c020893b000e000c07e803501f201e449c800b12822264288862301a606fc68681370842026c4b9871f0c7211ac05981cd043a24440b887ba80830c74190800d0842252c476846b007f052c0908178806724ec0038003096e0fbc07c80fd127e01e4012802b02c6120449c85110016124c31c84a7083e126420e803305ee1e6436e831d028601344978615075603440ca8225028e2482019c00b1276001c00184b707de058c0158493083a250438f802701fa24fc03c80250a2217ac49b82f312e60c740a1823307561f7c0ab84b5150625d2016c193127a065449c800700060fbc49d800b019604e415b8b52805331a40914007824624e449f803b07de00a449b893b007e00cc4a087f5000e07dc11b82bf19ce02b422a400780aa24fc01d893b000e250c6748bcf16ba00a4005803301e624dc0838adb01f22b140948b8f052e26843428b7718da315c4a0892712ce317c09981f317c2047404085c1152e00fc3fa804f00ae2e8c285891900de006c44c86fb0e861dbc65f80fb005a01b43e18b4b00f900ce49f803b005224dc019402d927600ec0038943001628f4016403f927624fc01d80070e52250a019c93b199e29fc085402d9276015401d8007001617bc02081e8805317ac49f401b801602fc0318bb71a7900565c0842e8023002c67f87e4801724e402a893f007603e400580111282048c00a8943124e09245d18cbf12ce1c5463687f518ae2f3c6958b8f19d224ec5ae82990ed228640168b7718be08641d8801b002a0044014893e803734f4036820d0f3a28a408985eb15b626840198a97003627f40308be1158a015c147898b007d00ce49f803b01f209245d18b8f14ba24f45e780051696344a016c297171e01143424029928602444a04015927e00ec00580071275004649f803b07de17f40968247093610a428881c302460ebc03c805b002a00441458031056617ac10f8050802b24fc01d83ef0bfa04b4123849b085214440e18123075e01e402d85cb00e20884014801500ca00b2014c123075e01e449f803b07de17f409682470a22070c24d805b0bae07c40198c7500ba01d406a400b927e00a4695805519d2002c4108cbf195603e45c785e3158a1e6c09185eb046a21940018bcf0e6e1a145bb8c6918ae1b5416583b104922e8c52e893d128224dc0838adb01222d744a18c6f0b26317c04481170336))) (q (q (ReplayFast.packedGroup 4 0x524126808b02f2110c0168052800b24e40068019007e003c00189410be21f8c00b802b113e22a40018941127200140048715001a006401f800f0022293404c87510571001e5e781288007000c49e800d003200a4000801a8007000c2f589368007000c00682c48007011c01d85eb126e333c00380030e1224aa003c0470bd624dc01d82f7004a064424f883c8007011c29e81450bd624dc10588750076000c1f282c50bd624dc2f785f1016200ec00f80cb150200f40724003804200ec2598145003a001c023853d00060eba010c047075e012a003c0470062001c0204003808e2e0c4698847006a000c2908079063608840e6843e803b008400e82430269012e17b800b01e1011e113893e8003000404940178002005a022c00102cd010e00080e28033000400c40418002049a01fc00103a900de00080a4806b00040f64033800207d2018c001062500be0008140805b00040fd402b800207e2013c001186d00960008154803f00043af401b8002253a00ac0010219004600080e0801f000406e400d80021b92005c001019d002600081a6800f000405d4005800202d2001c54b000324fc00085e3126900060068b4b0a9224e40038cab00aa03e4288829916ba2e3c674893f179e00244a18c6d001e250462b89670ed228640088193032e) (ReplayFast.packedGroup 3 0x250449c8045008e1e740118b8f0bd62b6c391832d126e041c49c8b4b01461a1428c8ac518ce000411d80388003011c0028d2b0076004c6748009197e000400588211956000c62b8023171e17ac56d8723065a0f5411a868510c61b5416583b1126e34f44a08967020e24e400781f317c2322c5ae8037000e2a341918b69011e2a5c6368b2f179e02da007c047126e041c56d8c5700460a441dc4001800200ba004c019001a00040134005800a17ac49b4005808e00144a18033001a006401f82f7079e3144021803b04be012416182d30eb21ccc2598939000617ac28e8491090e02c401287e3093e33fc00a811912ca)) (q (ReplayFast.packedGroup 1 0x12dc02483cf138a01e412f82c30006040402c80ab12ca34ec32080690691000e02383e51286010c49b83cf0c5606ec4b2812d010602c43c740018006) (ReplayFast.packedGroup 0 0x24fc49d85eb00020b1449b4001808e00ec00680050bd624dc00480011286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080000000000400008000000000000a000a000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080000000000400008000000000000a000a000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080000000000400008000000000000a000a000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 85, 87, 101, 103, 155, 174, 219, 235, 250] 0x4000800080000000000400008000000000000a000a000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
