import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842c821) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13625449883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c631c61883)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4748d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0x1021c437831) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c53867)) (.fork (leaf 0x2022043f879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de39c678c7)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf61cc2d853)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc5588b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbbd702de)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a25449815) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10d1d3)) (.fork (leaf 0x10116f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a452825) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac578ab)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xea19422825) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1be27c4d897) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045c8b1)) (.fork (leaf 0xea1b432863) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61ec39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x112a23)) (.fork (leaf 0x1101a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde19c31847) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639471863)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5702e)) (.fork (leaf 0x1121ab) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xbfd782ee)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d45683d)) (.fork (leaf 0xe619c32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635469853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45688d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea39462865)) (.fork (leaf 0xf61ac2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a324628c3)) (.fork (leaf 0xd219422825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14227c4d88f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20230440841)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19626c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4d62234)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc558a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239434865)) (.fork (leaf 0x16e2d459893) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x10716d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10914b) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b846))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbdd742e6)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac33863) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba35469895)) (.fork (leaf 0x10a16f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b44682d) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b454831) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb8d6a236)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22644a889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722a453889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb0d5a2b2)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62d459893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x73066)) (.fork (leaf 0x17a2b4558a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45288d) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11a804)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043e841) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1da3ac668cb)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639c728e3)) (.fork (leaf 0xee19c2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbcd722e2)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619431843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235469895)) (.fork (leaf 0x10716f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x19222424809)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc5a8b3)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c457831) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb7d68236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432863) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c678af)) (.fork (leaf 0x1422644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee19c1b827)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1101c7)) (.fork (leaf 0xee19c31827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6d05a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc0d7a2f2)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x10f1bd)) (.fork (leaf 0xce19431823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e635c69893)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x18620c21803)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622bc568ab)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023045e8b1)) (.fork (leaf 0x10a163) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda19416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1d239c728e3)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459833) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x4f01e)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d638c658ab)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11d88a)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846c8d1)) (.fork (leaf 0xee1cc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21b43282d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22844c889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622a452889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10218428821) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x123816))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1722c454889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c54869)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe61ac31843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x20238440861)) (.fork (leaf 0x10e1b1) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126645488))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xbc5712e0)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10f1d3)) (.fork (leaf 0x10416f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x15222414809)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43d875) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762b4558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11b806)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x202304588a1)) (.fork (leaf 0xda19431845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61ec39853) (leaf 0x131832))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1111a7) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac738e3)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10d1c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x5a034)) (.fork (leaf 0x1622b4558a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc05792f0)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xce19431843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c698c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14620c11803)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ca31452865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1be2844f89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5563234)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045e8b9)) (.fork (leaf 0x103163) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61d439833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21e434865) (leaf 0x129822))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11d80a)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd619c31843) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba35469855)) (.fork (leaf 0x10c16f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21c434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3a473867)) (.fork (leaf 0x1021fc3783f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ba354668c5)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c456831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb956b236)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a631461883)) (.fork (leaf 0xca18c22825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722844c889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc33827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d2394628a5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1a432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22e454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15623c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4561234)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x121812))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c638a7)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1de3ac678cb)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c31827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344678c9)) (.fork (leaf 0x10216d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x19e27c4780f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xbd5732e4)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x10e195) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235469855)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3d86f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc5a8b3)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622bc48831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e2444788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb8569236)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0xea19431825) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc758e3)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc51833) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x72064)) (.fork (leaf 0x1622b45582d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc157b2f4)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac32863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac568ab)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ea1b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045e8a1)) (.fork (leaf 0x10c163) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x17e2bc5588f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3344684d)) (.fork (leaf 0x1d21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ce33c63847)) (.fork (leaf 0xee1bc33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5602c)) (.fork (leaf 0x10f1ab) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xbf57723a)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1be35c678c7)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e22c456831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba56d236)) (leaf 0x17e2f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb255d2b8)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2b45588d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x237c4708b04864321bc57c431f878e2bd218dcaef0e3e2e3438e431388ba2d2c22f431191a62e8c468430f86560f2a185c85b1512263a184c48716a21222183c5890b1a0c1650a86cf145e0c0e44589fc860306b42b842ff8efe0bda17dc18d051e218c46c42f995e204bc27c819e85ef2aac3d742f583261dd43438680859b04bc24042cb8eea2a3453b42c98d4e061a163caf10d4a1cea162c1930d0e1b5434042c384862d0c11e42c187460e7c0c541a383462bc215fc7d50eb620d215ec7d3051d0ace57986870f260aae402880716090a6646a8ba111b10a565468a8f06d10a464be897f030d0a3e47188dd03190a362c181e302ca08e2145c899144a2342144c5d111c622da143c4090a790a164a0894303190a0e06e80df03150a0619c8335030909fe57583dd04f701ec058420d95ea0b5c106427986320c6c0c542779ef63e2a0f7c1ef1ba109d60f78dce84e707bc6e6427183de372a134c1ef1b9106c60d88ce284c706c4670425d8362337a12dc1b119b9095e0d88cda8393072466a42558392334a129c1c919a109460e48cce8497072466641cd839a32da123c1cd196909060e68cb2846b07346584233839a32ba0ebc1d718b508be0eb8c58845b075c62b422b83ae3152065c0cb187907460e88c2c8453074461541d383a6307a0e3c1d3183906d660781b5038e3002113c1b517f9087e5748870842b2b9430a411995c6046201fcae3007d084643689ac841f242457a83f1078508361e883c4840f2bc43a28b790e8508161a2818484031d24346872483ff19c43398b0480d301a40c241fd81a62bb20f9cde910de37aa0f7cdc50002371a0f6ccb90d2a32ea0f3c7bd0f7e1f043e1818d11f623f4582419f833e2bc20eacaed01a200bc06a41cf9302260c0c341cd9956064c65641c99992332c098c6ab15e204c43568af8838b339467381b382be2bbc3688af08363335c0cb8cd88017317c00581cb03ae324c0d88c4d18b631ac0058c9518e231f20d8cc851906310c5938c448017079c0f681d718ba072c62781d51882074461981cf036607140e481cd0362002c7c48f871785002e0058bd0836306c45ef41cd839a2fa20e4c1c917ed07160e28c06836706cc60b41cf839e30920f6cc5f18dd079e6388c80836b06d45f5818f17d906d60da8bee83af31440ca8c528397032c0ea8c3e8197075c0f381cb038e06d46088c1318162ffc6008bfb17de032c5f641e783a630820ebc1d1185d07560ea81d3039e308a0eac1d11861074e60c80031835074661381911851073e0d981cb182906ce0e281b3180907160e481c517e907260e681c917cd07360e681cf1f0e3e145e041cf80162f3a0e6c1b117b9072e0d981c7180506ce0e281b317e507160e481c517c907260e481cb1f0a3e0c5df41cb80162f320e4c1b117b5071e0d981b517e106ce0e281b317c507160e281c71f063e045de41c780162f2a0e2c1b117b106d60d98be1036a07147bf8f7d177107160058bc6836b06c45ea41b3836606d47c08f7f177506d60058bc883672f5c0d8cae717a5002e5718bc4801300245b8800a835f00245b7800a835b00245b6800a835700245b5800a833b00245b1800a800f00245a4800a800b001458a8006832f00145898006832b00145888006800700145878006800300045868002832700045858002832300045848002831f00045838002831b2ba45728b0083172b9c5718afe830f2b945748afc830b2b8c5738afa8303002c56f800882ff2b4c005417d9572002a0bdcab7001505e6559800a82ef29040054175947a002a0b9c95d001505c64ad800a82df2214003416d9106001a0b5c881000d05a643e800682ab21e4003415390ee001a0a8c8430005053e41d8002829b20e4001414b9062002a0a4c82b0015051e3638006828b1b1400341438d86001a0a0c6c1000d04f635f800682771aec00341398d72001a09bc6b7000d04d635a8006826719fc00141278cf6000a091c63f000d047e31d8006822f18e400341158c6e001a089c635000d04463188006821b18b400341098c12000a083c607000504163018002820717f400341018bf2001a07fc5f7000d03f62fa800681cf17cc00340e38be2001a070c5ef000d033e2f68006819b17ac00340cb8b7e000a064c0070b7a0012063c0070b760012062c0070b720012061c0070b6e0012060c0070b6a001205fc0070b66001205ec0030b620002057c0030b5e0002056c0030b5a0002055c0030b560002054c0030b520002053c0030b4e0002052c59d0011028e2b68008814315ac004409f8a42002204ec51f0011026e166800481330b24002409785220002041c28f00010206146800080f30a2c000407385060022038c13d000901be09d800480db04dc002406b82120002034c1070001019e082800080cb040c000406382020002030c0ff0001017e07e800080bb0294002405b81460012029c09d0009011e04c8004808701bc000403d80da000201dc067000900e60328004806b018c002403380be0012017c05d000900a602d8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x28e44aa8adc826704cc57740d381a6035a20ec41d15d90c4e1898af68bd31cfc578448189022be22f3c79715e5178e3ca8af28bbf1e6c57945d9800e20d22eac74115e1174e3938aee8b9b000442345cb835629122e4c99115ed171e4da8af8835b06b455d45c5800a221a2e1c9ad15f116560d78594816b02d457543cb87962bd22e0c3c915e90a4e00082928b7f000c2ff45bd833a258222cc45915ed16ee0c9810a880b067420245b9832e1b222dbc19100e902e605c8aea816302c457540b381662baa05bc0b715d500ae0c7802a834b069457842cf800a0b3a2dac46115ed117622e8af688b7116c57b448389062be2245c48b15f112262448af8890f121c57c413f832e04fa291c1ab0a4506860d08af08b67064c34045b193262bda2d7c72315dd16b638e8aee8b571c9457745a98e3e2bba2d3c99515ed16960d78ad88b471e4c57945a1931a2bda068c0d115d9167e3318aec8b3b0644305459b8cba2bb22ccc66515d9165e32f8aec8b2700242cf458f95de1b3c50a87228483064c3bb86a30d0108b62e98aee83a709041168ca11946326464b8c7115d603946418c8918ea317c0e9422d845a31c463a8c5f03a515ee554877f08ed15d657c856515f204bc23743c3959a0f0a2b9cd1d0e9a347a185c30b15ed035606a8aec8ae3289c5008ba513f1141e2838c0c86ff0dfc7a7456f86fe3d32116c22d191d13be2778c3889d313a462342db85ae0b6c51789f88adb2bcc30985608ad71cf4578456195e61f043cb455f9e5628a4796431d9c760c7471e455b9ade1f146b8455595e61efc346879a8aa736ac1358da88a8b35f46b78b451ae1150671d88e51c7914ee1e18af48a6f04bc244405980b2179c5764535941e12f2299c2c10a5f0cac1e883708a4b0a3c271818c834f069c5784521950e2a0c582451f8c222bac1e980b08a3b0cac1e4451b95ee2a3c15284588a330f245a983c285ef18a417b45179126173c45945158daa1b6c0c3426b84d6209c576451183ca078c0c2450d8c521972285caf10d521152284c6e90dd6061a242c48515f111be281846e839b063c2e541cb8dca1b7c0c341c980d6020c0c241b18d421efc3d940d995da07f459280d881970e841ce8b028017142428581b10392074466381cd0016317c0658c6718e231e2005cc71039631f4648800b1951142e0e28cf08a13340c6794247838a33ba0e8c2470a1208b464881d1039631fa284cca7045a32346418c85194a32645958c96845b074463d8c5f03a706d463141d1836a032c63441b5845a142428581d103a6141c0da450b89de30ea284c4e91891141e2838aed1812179c60545079812016460544ff9b6e001c6dc44fb9bee00146fc44f79c0a223c70344f589ea2bb475e83fb1d7513d675d89571d7913ce7908a171e450dfe1bf8f4b08d63d221bfc37f15ed08be7b581af1ed9075e7b980091ee9072e0658c6d03ae13a40e58c4c819708bc27984ef019513ce2748c4a89df30d461b807f15d507ce6f581f315f20aec6f444ed95e62a2c275c6930f2513a662180951889139e71a8e491c9638ec71e8e2f16b2389a272ca8b0ed629f2271c855117513864a58949160913763e087bf051d0a6e00082d5053513664788b0489af234446d85db096606344748b0489ab236c46a81690bb60632259c8e70965133e55e8a1313f513265118a0b13fd0a6e14d829289832bcc3498af3151620243cc44bd94022e9c4fd44bb8f322bca25ac6930f31129e78084a71e0512ce476818c8963283c4ff44af911628344ff44ad95da187432f811f0f6912ae44c83ac894b2bcc5468794893b2bcc09c81350f291266578873f026e040c0c6447f88f61f54191447d8f222bca09bcaf108aa04dc39f447b8fae1f6c147447794ea2ea453e42058682081223ac9fb1722280a238caa712ee29d2237c2b9090111b63908aee88d72a5c5794469912a225c0c340598bd201645784467892612540c54423884a108c0c2446392ae2bb222fc547081e14f222bc98f15ed115639d8af088a72be4158849308a3122c5998484889f1d6c3af8b0488933d442b38f52888f1f3c5824351944a0d42220c33f14e910ee4bd8979030d10de6918d38886b18743da443396ee199a06bc0d715d900b60168aea86af2a741ab443189562c0a210caf103522ccc0d14349935e2e844d9413382660d2220fc6890d01107608681130cc5104e79a81ab1e6d10465a0823a869f097c1a744039d120e94745440181b22bb21ffca9d154a0c8a069caed1646034a1e3caf5078e2d741e14095812a18ac57643f59cbe39c21f5c6cf145e222c1cd43e99d8e067476443e5945e28121dfcf55077d0f16576826501a50f0657a834307850d861b08f5e877f0d847ae43bd95422a6458243bb93622be21dac2a707690ee65628aa1103e2b721dac85f15ed0ece36a833e875b0f1457a43ab86da2d2c1b743a7831a0a3c4448849116d0e6e4ff8bb713f90e2e78084971e050dfe7a4854d1e950d9646d8b7911b10d8e4598ba311610d867ac81ad1eb50d7e35489ac86bb24340e74351942a222c1a8433f921a0cfa1adc6a715f10d665618adc86af2a94582435396be0f121a8cacb12ee280a1a7c1dd04710d363678a048693049c38f433f9216061a0d4c1a915e10cf63dc8b990f610ca639d8b8d0e790c9e1e18af48647)) (q (ReplayFast.packedGroup 6 0x22da387caf507a61702386c4570282169a383ca1103fd1c0e34f87bf0f6d1c060a3813b0f6d1bf6506885b116603fc45d46f795ee28344b186e48de318942ce46ef8d9e2bba376c24904b20b0a08ac5a3022a12ea372caf70d321ae235ec2990d7907d60fa81f7033d1b8608085ac83bf07840ef86648dbf1edc3da869f0c3a0a3a36ec5570ace29d2368caa90d5a137414786cd8d421eda364ca231412280a363c7fd0d9a1fe2348c5470d211b16151839f06e1181e0b28167040903de14787cb0c0d03d607b80f516051b0e37086dd030d126642688610b990d261a48af882ab234446a815509311b0636b86d3030d07362e781cc8d7f103420581848d7b2be409785650aea236446a82bb0a0a120235dc18d051e219446d46b995ee169c2d888570d1e063235bc5b102d6115a35ac4dd051e1a3c2f142158a660852359c96712d2061a358c8510b991abe3fe86d90ff11ab630e87c10d571ee45c587b48d3b00e401d80b6837b06dc0de82c0821707640854699937a26fc0c64697951629da299c07f15d501be57b82a508b216d403785328d2311ac53b46858db2283c5024681856e0a4a33fc29d052519f609485ba8cf71b6450a84bc8a9b151c29e445188a22be2235c46b0a9a2bda29ac6d90a6919a6544896b14ed199e321859c8ccb0b8c17281848cc725cc4ba81868c2f1dac579460786461f1c147460590ce1732301c4031d2d180657c84910aa2122a05ccaeb01722c84059412d95f2159409684808bff01f405a44e39e0a138a2fecee31de909ce76b8eb304e517ee7478ea084a7094c73f45f99cca39fa2fbce651cf116467208e5683e707cc71545139c2e38aa27fce171c6113de27f84f68a0f35d46c444f39aea363a12bc2571abd13be6a58d5e8827352c6b2424b849634e21feccf91a250afe67c8d0c84d3094c3038e7a84a7094c3028e6684a7094c3018e5884a708ac3008e42845707cc2ff8e2c83e707cc115825304d2376a0f9c1f31c3108ae15f822b0bfa368215fc2bf0bf6362a15fc2bf0bf235da15fc2570bee358212bc2570a0e353212bc24b09e634ea125c1c504ae34920e2c1c50496343a0e2c233038a33ea03ac19100f6076c03a4007900a001c15f41af900e06bc4a58a1f15262b62174cad110e909f6567861683d709f40f540fb87fa03ea020c3fd008109de1fe82e8844f164428941b5836a322411384ef193d08ce0da823304ee322a1bfc41306fd182e305837e8c2b104c30a46618c16185232fcefd1e21197677e8f0e8cb73b7477746599dba3bb232bceab09b1194e7428e9c8ca33a1c74d464b9d0a3a6a324ce5f1ce5191e71b8e4c8c8338e4726463f9c72393a31ec2711c45154e2a98e228c77154c71241ef9b2a07ba31ccd9703dd18de6b68d808c6b35ac6c046339ada360a318cd411aad18be6a18d58845308a4698462d845234ba005cd2f001634620dac62d036a3192316cc6118ed075e7b181d68c573d840eb42639ec63d9a12acf611ecd07460e88d16848f074468a422983a2002c68d41d3845233f20e8c62b048e098c12a81d303a23312315c2291a01189e1148cfe83af3d940eb43619eae0d821bfcf4706fd18567a2837e8adf3d0c2b746119e8215ba209cf1f0825182e78e841289d33c6c27446099e3213a2271cf1709c513d678a84e289b33ae426c42759d6e09d21f4ceb507d213d476043e987d23b32303ce630c0b3954301ce3f0c0338a42ffc1f31c2909c66f282708aa7379c138425d9bc6097227dcde104b9096e6ee825a89ef376412941f384d213dc27d8dd703e637b227dc4fb1bf513de27b8e0883df369c0f742519b4a094211acda3046913fe6cf822a84d317f413484ff1b3a154c6d644ff89fe36ea2fecd870bf735cc2fccd5d0bef3524283cd3709e7348412bcd0b0497071467b4233993a089a0e2c4ef038a095c1258cbd193608ca0e2c1c519d113be643827798c231ca0e3cbfb038d08be5fc81c683af09dc0eb822f1ee1075e0eb8f7884ef09dc277822f1edd13be0eb8f768827104c79984f31e51104e2098f3c89d313a479884f31e4d13a62098f3a89c7138c79784f31e49138e2098f3889b3136427a8ec489b30fa4768427584ea13d4761427587d23b3a139c27309ea3afa139c3e91d9509c6138827303e637d2139c4fb1c0509c627b8e1084bb097413881f31be509c627d8e0084bb13dc707425b84b609740f98df084bb13ec6ff425b89ee3832129c25304b607cc6f7425b89f637f2129c4f71c1507be0f782530aa636d2129c4ff1b85094613a82510aa636ca128c4ff1b8108d613982350aa636c211ac4ff1b7d08ae138822b0aa636ba115c4ff1b7908a6114825d03a633041294229838a33b2113c22704b6094411a8cbe844f071467541c7845613a42778229038e089c28343fb92ae0fec57644d78f7a1f043e187bf09ae21940c685db11aa12cc26c44638f7a1f043e187bf031a1384271410b83260564094810a88c32bd41a383f10a310c0e50a830287ef2a2c57b8a8f054a11821e4c3c907ee118a28dca8b0a35107e0c9841e8beb06440488074833b06744a3896086b3064403d833100e9002600483588be7255c1e043b980120ee2100c20115dd0e5e1ca8b51072d17c6023805d072517be1cc8b25072508fe11d8b3b047d17b6579879b16f61e622f5c8290012) (q (ReplayFast.packedGroup 6 0x1adc2d88457076a21443a7852b14ee1e443be84f90a0a2bcc5528a9d15da0e6c28a817f05e2228c28f874709a905fe5798aed0c4605fc0c687c10f1d20063d3852b0a5a2bcc3ca883d15e22bcc57b8a0d12d620045798af7141a25ac185869315dd2006400869315dd21162ed86bc90871b9c1cd483d87e22bb41fd87850da21e6a37cc6f9116d200635b85b108ae0ed43a74795945e1e52388c71b0df3238c14788df0c3a1ed43e087bf0f861ef40c6871116091bce11680b0893b1bcc37c86fb093a22da3e6cd09048e34b46888cf303a51e465798003031a1f0442185e28f1f18342f1477d95f21e3425184a105821df23c6caf908a212241588375024a1df60c5807d06dd1d3e5798af906d20dc429983750bc611443e084a3031a000c160470d95ee25ac506830b0d711bde5528a9d07e22bb41fd8a2f0bca1e4c01a828f14ee187455e85970cd60c8a35cc78d15e515ae57688c31001127614783230cd61f242ec422f8bca066c0cc884511a103ce57b8a0d12d620e42e080c1018a08bc0ee8b4115e61f3454586b90dee1e9c0a3813b028a15a4079883d047a2bc43738206845f2bdc1178a8b15e508be57b8af5107217041f88aed12d61c841d680230e1a28bc34f85e50f261e3c3d38a77154a2a7455e83230e9e211c2b541c7845e08b40e3403583c6079452d86651405008e5788af5107217041f88aed075a1f1c3ec802315522be42b387d9032e2bc441c885d08a600d441c8a9d154a0eb43ec8aef15e61efc50a877d0d1a1fbc178822d109212ea01ac83f031600d457740238f4e14ac2968af30f7e1edc24e807f0162008c288807906d21e44386403595e61df43df868d006a178c03f80b48eb334743ac8d1e90bb17044238af08efb2bcc3df868d0efa178a426c71306c9212640383230e35211e3868aa915f2159c57987bf1079211615d8480908701fc420c0b5006a02c241fc07d07460eaa41ecaf3018a030457b896b141a1a3c35c84570bc6273c1da807f08a20dd41b743b19d120ec4745483b95de2bdc507883a8e33238c38c483b95de2bcc57b896b09821a4c3e086b701fa063241cc3d315e920de57c8485169e122241acaf315de093c079868d028616aa419caef0d1a1d642d548319dca3bda417c729090920b6576809301a120ae04087ce904f294c52789fa90470954315473786c215bc39b481f8ace155c3d3481d9a8e353a3d6c7ad13f91c5e5238a49140a1c5a40cc8e30e39204e5548af90e520aec2b38450901f099411e46838a2a1a0a406c98105ed107e358841f030d202e3da81390f5d0026515800890030a3c191866b0c3a165a3ffca1513f51fce33c85bc8fdf2bcc346880509751c3657b896b10b62834386436595f21ca4581848506ea0c0217bc84f0b9905b65558af50e1e0fec1f88387070a2bb417b87c70c5204c43da8af30f820634431893f02da1e143a9836515f212043f5c50515e11cb657c872d0fcf2be42a88491090908061278aef142a0802170c2e105ba06123f2c1d903b606123f1c51b151a11ac03083690fc3010c0c247df91aa2e7c46b47dd8bb623523edc687030d19c647188d5019a176c576826515de285414483b50ce11f6657987bf01e506765798613022a129408f814908fe2c14270819c87d728541f5473d95f23bcc1c5865d1df23c2c39e47d79ba60ed46ea47d39d5e0f84758472989221ca2040ca25010204bc57c408195f228bc2828481010206140138025033d1f4642d89968f9f05740af8aef0606285452b89fe8f9b2bdc4b58a0d0d1e0c2a3e5c24d04922c0a341c6830b651f1e555862905ee04e43da47bb82ba057c5778303142a1eb652589fe8f4f29ec5db8a788f370fec1f882990bb62bb23abc7bd0ead1d8e3b18af88f33063429288550f2f2dcc45c479587e21e4c57686df89ba1b7a3c9c3fb07e223542f28aec8d9b1efc366479183ba2bcc0cb87bf01e61edc24e86a108a61e1a3c7caf3032e1efc34784b50bc601fc05a80b1006a008c160851100f20dba3c6c69315dd1e1e03f8783016a008c01a87868f13288c5158462896b2bbc12784b515e51e1e288818b010217c23c2ca250d5a1aea3c1c07f01611df603f80b081e72bcc12784bb0d1a2bba076cc99192e03b4079818a8eef16cc0c34763856e11420a0c14109751d6e3ad8aec850b0634142876190c624fa3afc187031e14423adc26501a11d5e3e18b048eab3a0474b407780ee16da38fc15d0471039e07380cd0b2d1c1e57a83d5075a0b6416a85108ce32bbc00188d511b60384436871f15f21a4c34a8af70a8e0da422d807d08cd05fe4718aed0bb6165c46a87070ce219cc511817f1609027604e8b028ea70a3c0c6886311b51d461e983ac8e8f1f042f140fd8b5203f42d547458a2a27ea2c7c58f170611b23a1cef91e151d064368a2511b51cfe79585051e591cf633086090e770d84308873784aa0efc315472d890e1ca62478b028e0f2bb42cb80e7116a2824383472790ce21444b685cc8e4b1f040c647138e262be2133c26716051c8e17082dd0a211c8657a85c116aa0eb238fc5ad0b5e093c0d982c28e331c645cf871e8e3b174438e471f8bba28bc46b471d942a1c6e45a8b9b116d1c662ee8a2f11a91c5e50a8aee8e2b1f043da4135826a17b2389c48f09e21222310c7c10c421ed2388c85711f2) (ReplayFast.packedGroup 6 0x10d46c28d991ab62bcc2ad8d451a6a2bbc0f681c715ea20e42e083f11906317c0da862703a208a4318863503de1c84011883d15f215047098aed01e6389c1fd83ad1d3e394c5558aa5153a159c3e78e75047a00d479f819b1a1205fc3e68d11045a34fc6a98d671afa364412885530c8e062438d822f051e238455e856d170606720c4ce61107e1f5c1fa818909f6349c70f8d3d1c66353c7248d631cba35e46c682350dce0afc679417f95ea20e439085c107f60fc45768af3004620f457c85670f9e08f40cd8d09075a00d479f8aab1cea2a946c28d991ab6156c6a28d3515de07b40e38c8318be06d431381d1045218c431a81ef0a82384c0798e271d3e394c67983fd1a5a34fc6a98d671afa364412885530c8e0afc6948d3d1a9e358c6bc8d8d046a097470f8e331c92397432486e70f06110c55e817e88872a945798aed0f0606bc0bf44358f4e1e540f181e50a5614b468487cd0cca114c6888d3f0736354c0d98d67047a1bb46be8d9104a2154c323841f11aa236c2ed82bb02da114424a87290b2a110c6798dd3057e13ec6948e1f1a7a38cc6a78e491ac639746bc86491b1a08d4338871b0df61bfc3c385a2845f2bcc38d81af051e0c8c402856c833708bc57c417f82fe2e0c2b685e7051e135438d871d0e0a172c231417f95e61e0c54e8aa515da05fc0cd85a30bc6030c06388dd0e12118c26a85ca883f0a3c26e8434806b297c01a419995ea20e42e0872115e6008c41e8af907e22bb4079896b15de1bdc5158505083e2bd441c87210dee28ac5798aef0d2625ac2e08023107a0fc407983fb153a1c3442d8199045a066c4a58362883f1e9c540852d157a279c20f885b107e2bcc3498af910ae0a9c3c8851e883f1a4c57c86f9132e173c5b4845109120aec098841f0c461eba386caab1cea2be42b38af50e4215047138e131b0a36646ad8af30ab6351469a81ed038e17041f88c8318be06d431381d1045218c431a81ef145e1f3469f8d531ace35f46c882510aa6191c6848d1107161cfc2248ef3075a3abc7698e9f1ca6398441f84030fae0fd432584fb0cae387c7198e491cba39b47408e971d4e09d476d865b0cba33cc15f8d291a7a353c6b18d791b1a08d412d8e1b1c5e391472d8e691cfa3a4c75283e91db23bac77c870d1e1629dc0f181e50cca3c4c25e86090366182c11e83610312095421b862b09de0efc283856f09ee13d42898f070b223bdc2fb8ee70bf609ca386c9e914b61c0e7898f3f0e791bde6c28d991ab62bcc2ad8d451a6a2bbc0f681c715ea20e42e083f11906317c0da862703a208a4318863503de25ac3908023107a15047098aed1c4e0fec1d68e530e06071c57a88390b820fc46418c5f15e62bbc0f681b50d2625ac3908023107a2be42ad8d450a82384c6ad8d9901e6389c1fd83ad1a6a3a7c7298d8515562a9401a8a9d0dee159c3e78e751e7e29dc68487cd047a2af41238d3f045218bc6a986351ace07bc6be8d9104a2154c3238cf303a6344415f8d291a7a353c6b18d791b1a08d412e8e1f1c66392472e86490dce066c11681988e071e9c0048a810f2a078c0f28abd1a121f343328d111a7e0e6c6a981b31ace08f46be8d9104a2154c3238cf3057e34a469e8d4f1ac635e46c6823504ba387c7198e491cba19243388711045a2bcc38887830dfe13b2338caf510720eb40f181e50cca3c4c29680f315f20e2c39f84491de6156c39085411c26356c71385c107f63abc7698d351d3e394c6c28e61107e100c3eb8e6d0312096c32884371c36195c2778e2f0a0e391427b8e5b0a2639a42c88e830bf23a5c7498ea71d4a09d41f48edb1db2196c775865d1df23c2c304860b06c2095431583bf0ade13d47838ef71dce09cc2fd85f71cea19c40b646e795f20e2c39f84491de63abc7698e61107e100c3eb8e6d0312192c12d8e81086e195c70d8e9709de38bc75385071c8a09d427b8e5b1db6144c734865b0b2239f432e85f71d2617ec752827307d23b647758ee71df23bdc7858f070c2a13a439d41b598e206d20c4caf91a3a347c0c181890382119c2444199954a2bcc349885b0f0605fc4cb82890bc623744e284628047008c3818199145e1f3c11e451f88ce1e320cdc71b051e23840ce419995ea20e42e083f115da1c841fd80230e0628bc2f2819b03322aa44688af90576159c24040f395ea20e439085c115ee25ac079851f049e1ae45798aef1516283c26084ed022a1adc2d8807f028e063407e86ef03662bc411c825f04ca2bb457b896b15161adc2d88147031a000c22b83fb061620f426e885f15f213541b7850506ee1df228fc0f315ee25ac41c83ad047e08ec57884cb0dce28bc25744a595162bca0bfcaf315da1e0c25287c10f4606342ed80b38b2e19d405940f395ea20e42e083f115da2bdc4b5872107f60eb450680f302fe07745a081d903b62bcc3328a8b0f4e15a428f882b15e228bc421451f847a093c35c8aef0d6e04541f5828f031a2114578417f95ee05fc5458af282ff03cc57a88390b821c8440080f315ee283457a88390b820fc4576896b0e420fec1d68aa915f2159c37b8af10e1a05fc12784b50d72045457984dd0d6e16c422b84d5031a0ed428280030ef905fe3868af5107217041d6872115ee25ac50680f30dee2bc45778aa915f2159c57b8a0d07e225ac1fd8af30d26)))) (q (q (ReplayFast.packedGroup 6 0x12b457c81310ace02ca305c187109617322e5c1bf0f9515b63e284628ad72bcc46184dd051e019c2f34533951a11ac16c82d5054a1f8c1b884db0195001e003842089bf008c1278aef15ea20e42e08249049a03cc39087d907e22bb41f783e315e60fec41e8af90e5204dc46d841f051e159c0c4423b8886158429983aa8313110c2b084510a660dd41d5413795f21ca440982bb0f4e14b4228402390720eb4011823f04762bc426586ef145e0e6c50a8aee822704c42b489a715f202ce15d882e80cf044c086859680472bd441c83ad00462d040ec81db047a1994033815f15de2854040839a80cf2bc41f58aee80472bd441c87210b820fc4576806715e21794517879300460fec47088df01662bc409b86cf15dd02ce14784ad0c3a2a942cb866b0a422bca040ca250102159457c406780462bd441c85c107de03cc1d680b305b20b54579846b151a0a9426f87e306d20dc426d80430196061412c8067047902ce0118d5b15ea20e42e083f11906366407987211c4e0eb475781c718be3b4c69a8e531c2615040598a2f144a2be477984490e7e0e2c282824715de06240118a8d15e50626730883f08061f5c23586c50316000c0b68e75086a002a059c02315ea20e42e08d9901e60eb43dd823d04b2062457a88390e42008c3dd823d04b23cb42e08d9901e60eb475781c718be3b4c7298aef142a02cc1ab418995de2854059818900462a3457941899cc2100c3eb80ba801734240058e9f15ea36145798d451516156c0f686311dc206d43e686350c4e34fc0f78d111aa618f46938d670c8e34f46be83f51a9e36443258d6304a2195c6bc84fb0cb2363470f865d046a38cc12d8e491c3639747178e6d1c8a3a0472d8e970311154e77b8f06886b34740e08d1e848f2be40928495061102ee7a98f2d15ea20e439085411c26356c2e083f119062bb40798e2707f60eb475781c718be3b4c69a8e9f1ca636145798d451516156c41e81ed083e1e547708af91de606d446a8d090f9a0e2c31385db048e344469f816d045218bc6a98e750c6a359c0f78d7d0c7a3644323825107ea13ec3258e1f0cae38cc32c8e490cba39747368e811d2e3a9c13a8edb1dd23be4785843501750d5e7a9875915ea0fc457687c71cea15047098d5b1906389c69a8e9f1b0a2bcc6a28a8b0ab61e5454686cd03da3b846848e6115f23bcc0da862d0f9a100c3eb838b0c4e18c469f8d110c6a354c69381ef1ace34f431e8d7d1a9e191c6c88d6307ea09446bc864b09f6363432b8e1f046a1964719825b0cba392470d8e5d1c5e39b47228e811cb6180c0c4ce691d4e39f413a8e931db63a9477483e91df23b647858ee51dee3c1c05dc4e906fe0d8412a862b077e18442b78f3f09ea078c0f286651e2502ce1f783e3148e29245548a0315f213e425c82e305ca159c579846b151a1654394819880472bd441c85c107e22bb439083fb075a008c5788a2f0f2617944688aed15e2179451783fb01662bc409b86cf15dd02ce14784ad0c3a2aa42cb8af9023e159c15d833d0262120425f83eb15dd00d62b98d09057d008e01a87070f4e2aa457c856715ea20e41d68af305aa0b642e083f107de0f8c079872107f60bbc178802315de154c511850501762a745528af30f0605fc3e087bd0f461384059818d10aa24a44a2818906ad02ee41f819908ce066c05d455395de1f3c11e82590aa601fc058455395e605fc26e88db1026152c2ca44df89be066a09fc125027d147e065872908c71524180444395e61f04309817e845f2bcc40287bd0bd902ee394825901de08f405d81570fc1066e2a5859483331144244837500c61f841d54189957a06ba059caed0bb602ca01ac035142a2bba0a9c2bb0e52114201acaf510721c842a08e131ab617041f88c8315da36640798e2707f60eb475781c718be3b4c69a8e9f1ca636145798d450ab6008c41e8af91de6112439f838b03323b8457781ed036a189c0e882290c6218d40f78035145e141468487cd1a2234fc6a98d671afa364412885530c8e054c57a88390e4215047138e131b0a36646ad8af30ab6351469a8aef03da071c2e083f11906317c0da862703a208a4318863503de00d451787cd1a7e354c6b38d7d1b2209442a9864703323b840798023107a2be439f844907f63abc7698e9f1ca62aac54e8e750336398420187d707ea192c27d86571c3e19647198e491cba39b47408e971d4e09d476d8ee90e1a297c4f2870282a71e9c20f81e303ca14ac29686651e26054c579819b0e361f0c0c441539cc220fc20187d707ea13ec70f8e331c92397473686510cae196432e81530ba205b473a8e811d2e3a9c13a8edb1dd23be478586090c160d8412a862b077e15bc21a84f482a72bcc20f8af907f622dc1da837106d20dd42998451090205fc23381310f82000c3d7818d074e188c0a988d90bc2073c11744359e0e3bdc7728ed907d23a947498e7d1cd2396c7228e2f1c36096c11a8d8d1af2358c6a78d3d1a5233cc15f422f858a061a0cece691cfa3a4a0cdcaf3033617440c484dd0f11066e515871b045e2af42b54189845a1e0c0bfcaf30bc62e0c2f340359b0a36646ad8af30ab6351469a8aef03da071c57a88390b820fc46418c5f036a189c0e882290c6218d40f78721004620f457c85411c262bb41f783e301e6389c1fd83ad1ca6) (q (ReplayFast.packedGroup 6 0x1e4a10cca2f15e1081e0fd8af1025e236446d80590a0a067a0ccc29d033107ee51785e511a104f62d1813d0bcd066615a829283130ca4578408590d2061a03bc08500ed05562a7815482db1f140bf41558a7e14f20a9c66d0cd62c1209bcaf505be044e1f6853a81e717742ed8af104ca2bb2038c48109120ac4038818a81772bc43a4869f040d02ce147879881471e5c45d40678ab214f202fc08d00e9008e03380a302fd002e12f871e800f2bd441c85c1075a1c841fd80f30046093c126824915e62bbc003800b07e20f8c1f78aed00be0fbc1f1825f0472055c0ae8027036602cc4bb8a25142a27fa059caf90aca04bc39484850ec60e0c1ac818480bf2bc43778a2f0f261794468815508aa17a408980670e96002405185e7150e2a0c191400b8046092412680f315ea20e439085c107f602cc6c28023049e366c6ad8d451a6a2bbc57981ed19e6074c0e882290c62156c31a81ef049209340798af510721c8471385c11d5e071c62f8ed31d3e394c1f883e307de320c0da83fd1a5a34fc6a98d671afa3644128800b145e28946848af91de60afc224873f071614143948d29048e020469e8e891a9e358c6bc8d8d046a097431d805f151611ac5468ee10d8a0dc4730883f01da0a9c152818b1baa384c21a8c7104b6150470f8e1b0456191c1348e2f09ce0fd42fd8e471cba09cc72d8e6d0bfa39a43288e8304a6195c74b8e930cb23a9c752865d04ea0fa476d8ed91dd23b9477c8ef71e163c1c27484e306fe1cda02fc023049e366c6c28af30ab6356c6a28d3515de07b467981d303a2071c57a8c5f107217041f88c83036a0ff46968d3f1aa6359c6be8d9104a208a4318863503de1c840058a2f1a120afc6948d3d1a9e358c6bc8d8d046a097431d80f3144a2be428283e307de09241268729000e0fec1d68e9f0fb2207c3b18153091211440958385070639d402f82d906b2061202fca2515f2207c5768af30ab6356c6a28d9b1c4e34d47298d851c2615042b58e1f0c8e236471985db0bc2392472e8649017628545798789101a179c02f84ba81770d640c280270472153479f86e681672bc43778a2f07e20f8c1f7862d15d9028e088811f0b2d01be57c85650165017e30787da80172bd441c85c107e22bb41f7802315de2bcc124824d049e03cc1fd8721075a028c16c82d500162a2c2358a8d054a0a541b8807f00f60ddc0658555030a136c28d806f00be000c3c287128017008c57a88390b821c8400580f281472bcc00580a315521b3441e40a395e62a34541846b150e2bbc50a83f115da0fbc1f18249049a093c1fd8af90e5202041d5837100fe01ec15385550512028c30e87c10bbe1ed438b8aa50939028e57c8aef142a092412686f7051e06342a88b510ace236c43087cb09e21cb4098812b0f5e199431185150f5902061bb837508a1002e1f88aed07de0f8c5778af30492093412783fb0fb220f457c8729103e062437b400780462bbc0798af510721c841d685c107e20f8c1f7800703b2076c33283eb15e2076c0ec82190102093c57783eb04320874124824d00162bcc541846b150e2bb41fd81f103ee07e40fd80a303ee2bcc546883f08d61b140cb8555031601fc14a83ab00f2032c3f281bf004a06a2051c6f70c3a213455480090c5e1d0446a88db00b221bc0fa81a90726027c065400b83ba1e9c2b48aef0492093412783fb03e207dc3ec881315521c4c46d87cb06ca0a3c051823a800f2bd441c85c107e22bb41f783e300462bbc124824d01e61c841fd86f90046093c6cd8d3515de2bcc0e38af518be20e42e083f11906356c1f78249049a03cc3908e27075a3abc7698e53000e28bc5128af91de6112439f838b0a0a091c05d846b151a14cc3628e61107e384c20187d703161504001843502da39d400540bb95ea1c845128af90a0a17041f783e30492093439483f115da2bbc57983fb075a1f6409b80bb0e0e0b6416a87a70ace12240cc813100c6110c0c28191051e23642ed85e1031a073c162860a817709341248a25026e1f6457c8505145e2bb410c821d15e6093c1fd856b11b201640cf8131017618743e0833c817708745178a2515f2141410c8059033e04c421085db15de28543ec8247049209343948af3031a001405d85db0fb206340028a2515f214141238249049a1ca45778af3049e2a742b3845106ea0c042ed8a15144628ac29287891296252427087b9089e19342ec4301907e0eac0c5807f037e179c2b687ca81771e9c3db852b0a5a1f143c48451107e0dd40c583010b95001e57a88390b820fbc0118aef15e6092412680f3075a137c2998a1500462bcc26f8a83150e2bd441c85c107e22bb41f783e304320874577824f1b36092412680f30e420fec1d68eaf038e317c7698e530176204c5528aa9148e292446d88d106462be41a6835700b219ac003435795e62a343eb85411c26100c7308f2d1ab62bd41f88c8315da389c69a86d1051e2be477987c706ae1d64224838b1cea291c524834d001502ee0118af309be2a343eb84031cc23cb4577824f1b3603cc41c8721075a170475781c718be3b4c729835701751be65788a2f0d9e18b2317caed11be18bc191844f0cd606a402c85968def0a3c46a88db0bb61aec0a9467185b20b543f2462f864611fc33585d882a7054c57c462d8bca23440aa850b08aa) (ReplayFast.packedGroup 6 0xcdc129480d95ee1a4c42d86758b422eb422b466f8cde19d40c6427b95d609ec0c245c995ee17245ce85b09013190c32281869003223c1d647eb94062e3c4fc47e395e62a343b5817e83ab2bb41f881d48fc32be4237850305722d9424147db805e00ec0d044158a2210542dd47d79e163a0477c8e970f1e1cda208c411047904f609e818c88ab2aa43b586cd0e4a1eda0e5caf103961152285caf10bca142a115c7c10f7e08aa3e9c26b04be1ed21a6ca2f06991f3e1a38af48a172bc4410850a8e8b3c1c27441bf837206fc1604637941e1d12319c6370c6635bc6b88d67168a356a3e6caf71516115a3e3caf3151604523deca77173229fa35ac6430c8a073a32cc627107518ee35a8af289b3136431d425b89b2196211ac23504b5196e0e88d2c8c7718ec32d44fb8c763baa138c4fb0fae09c471247bb89f638823d8c4fb1c3d09d675482748d7328ec3f5462795de2024579407180e22be219ac0bd1302139a16ec0af0c4d066616e8335033108461088af8894b11ac252424f849e1ae42d542f791120bda3d6caf507da0b441e547a3849e1ae42d4479b91222032393c3ed0f351c1e5a187068cff224439346678ee2183c333453788160adc33f434595f2156429b4269817a09a21a0c1db068a17d214dc40b06820adc14d46d38ede1a1c36985b287fb07b41fe45ff8bfe2baa3ccc01d002e0b023cbc3fb0b811e565468a7a8f272aac53d47918ee629da3c7cea704e90b2e4c182ca8f1b179422a478980aa00aa3c3c901151a1e163b5823a8d171a2c2d9406783ba019a20bc269030d105620a8417030911f6579847d0b451df657988090d2611f425647478e8e2bda134c0ad01521d9c13440d595da035458d80d689c7138c32c440195da035458e84008d0b258c51286848c9b3a4c1f4c64d1d4a0fa20e1cd1d0386347a1e2caed00ae0f123b6c8170ff11d460a2818c803f007c00e80ed15d517ee71d8b591c7909ce2fd82728e9f179446a45878b0e2bd23a5c6e912f627e2130caed04c20352108ca2504211d1e3498a0f08ad11f65ca847c81d71ca407580f108cd1d066ad855b1ac635e2243caf909f2121c5a8872a84672bac63882328e7f2bcc3df817e894f00c425345459afe15146ad8d628e7b0cbc2ae845e894f00ac0c244319e023c0c25384308d2b1a54577473b811e16da252ca8d09491cde31d8ee88e5b2be427c84808e572be427c8488894312844e08af88e3f1dfc5558a808e2f0e545a6839286d70dc4590836a8e2b0a8c0c544a58e2a0a942528af68e2b0f741b84711902e1eba069c0930729012e02580d280ff01fc5754485890a000c0c546f78dee2bc2386ca8d0b451c2643585cc8e0b04542424703942a2812180caf7030e198c18046f984d61eda377c6ef15e51bde024826d033d1bbe3b984ec808f07f402380d08dcf150472246d795ea0f4c19d87208da32aa453a46c795da037404480d4867b0cac1f6833c852b2a2c14a82a515ed048609085ba8137026c0c5468f95de1a4c50785a88cdb206c36344df81220d6210ccef30cba19841b082191df23c2c3048611077e2b2c26f4233836a08cc0728c828cd72bd414082528caf191436b85e103990d9e1b38b5b06d118f657a830f16ae1472313c6630d61139e1da855f0b99086610c873c89c7138c32b427389ce138c13944f5843213d21f4c4e307d107b60f6862689ef1f5c27b425b8fae096a27dc7d709f507ce3eb863c83a707b40e941d183da07420e3c1c703da1f5c0f9425783da071c12b424b83da071c125423383da071c11941b583da071c0da4631845218c2330c2190cc10dfe10c837e8c2b086430a44e9843213a2304c2190c11196e273865a8cb3139c32c427589c609d226cc4e31d5a1362326c4e71db118ee2738eda8c5f055c0ad818482cf0a941e8832b06d105960b28167030918b61f6832686432be40c6869910ca0eea15dc2bb06410bde43482f68c17241448381868bdf0cac16083aa875f179451a88d087530ea41d78b028bd31634564823e8bcf0b5416c81848bb31dfc5558a748a3b2bd41e9851c8b970f4c1d545198a322bd20cece6108060672106caf50b1208320e2c1c703da071421b824b0ae634222cdcaf104be163e09781a6863b0c747178e131c350c3e57a83d3061d15b61b08611077e137a2b5c7b1172a1eba2b4c50913f1157e444888d030d15563b68af28a9f28543a2453f8f8218743d94533911627fa296c9c109462be21a9caf505ae0f5418fc353063d146e5068a028a0b1ff457944db90a6115a114c1ed19e6136c11444e79da6261476a41ed95de07b457942198abe2be4796873f0431138e3e98aea89bf3da40eb44db83a60742256c24f0d72168a24ec109020e166a237c46f15f112164e789cd0319113e57987c1089e05fa0e0c50509f227f2027c72b0382013c210444f821a1ed2224c15d02be27ea164caed0c3a12b43d785e1059110ee41f86c503150e7e554897715010d9628284f914050d5e158839f0bdd039664c80e5192d0cf61e983cc86532bdc347830190a2115a15ac2b907da0e62153c6cf0b1d09a60c3843b0d4e0b1212ecaef030e145434380fc82030384080859684a71d4457a40cf8b3e033c2cd423b95561e9a022c61d0e2900b60168045005508ae1f683fb051e1e6c35d4009954a002210ec3ed145e))) (q (ReplayFast.packedGroup 6 0x1052391caf516861c8a351c0bd0f021a8a31ccaf50b120d4a138c63904e107be0f7827083e718e40f9436183de07ca131c36104c509561b082548c93226432448ff913239ba44ec8991cd907460e8889c84a3364c128489b9a52226a460c567155e2be20e5ca25039521ce4398af4827304e457a481390262bd245cc8b915e9146e28d8aec90372894460460591fe1812200c40115f11e6e40d8af4866b02bc19a44e7815e02f427342dd81560b72173c88f05cd07a62aa81e888532614214468b92d21a2a0ccc40b03310c261848af88caf223432b4537920a1e6a196c32d0a6d046634a81188ff71fec1914873866e21ca025caed01be012a476c6a70e2103b664c8c9711da03b209cc33707a61c8209ac13902691c4631487109107220c2f647f98eca1fe24a1caf5068622e2279cd7909e525063ea818c927f2bdc506885b08ad24ee1e982810e4124de21b84129047182427a882292631c943d948a38b0a228a47dc1cf11f524ae4c2840911f524862ad8d788247048c494421f8576087a1e8caf506560f441e549099042001a47ec3e31605199e311866691f72b2438148f58d5a1b340c648f18b1a16145468a768e470fb439183c091df2df40d848ed800a19ba475c3f1079523a613680d08643024c13680d08187032406180c7064122e61f885c089f713ec77c48a387da0b4445c456f8ade2bd23b3ce3b11de38f2345c7670d15211e71d8e3d108e228a44fc869075d09d677c82750e6d1b9e373889e91cb38bc46543998656032c1cc40ef81de03aa469cd9104a1233e57a858d07e2081428c48cd9a4e226a340c5e70d01232e722889e91932a343bc8a7686332bd41a1811382262bd2167c319059d12be44584ae918f10dc6a846a5886e13ba285c3f10a162bb22b7c3f10a310efe2b783be8397225457884690d4a072a2d3c85b0b4d230e77b8e691dca39f432642359b1a08d204dc39900a6026a28dc08f01a112be4b184af144a2e4c28d44af944a12ba18fc31f15e91a2e353868a81ab022406a48c192ee2b2423dc6d90b450af623d82bc88b31a342f6406180c211621cfca8d073d22e61a183d5079922de3128666916b2bdc2c8c85b141a2a5422b45138a261642458c6950bd922be3cf817e8f231d9c3b481868e072a343c844eb95e62a54275466d959219b22d1c88b0e0511762da845d08d6168a456c26b047111f65798a950d2611f23a2cb8b0e8908461088af88c0b214c302456d8cba1cdc2b6482386fe15bc4114865941a222c50247458186031c1a4456d9df23b947858ef70e8a15b21a4caf90d32171c1a488650d420632108caad042122a60ca818c8c5b1f3c31648a78ed62aa43d3459f8b3e06320e3c1c70b21229646b8b7711b51be631386f8914723ac0c6488584b208f2441c69508b920e63e087bf0eae23a40c6482386c20efc41146118c220efa050c0a115e908664428218838b220c62f81c48b2320e42c84649907219221fac83907e9071e62f8883038d095e62f888304ad06d662f81b4886f220c21b4631910618c2114c883045235046ac4361910a0d821dfc885077d227e41c8e5a913b220c69f489b910634f244cc8391cb90f963718a0d159225ac44583e48b3f219435d8b7711ad10ce219859e88ff2be4556896310da171a15ec47f057a0c8a392c7bf0e49168e34a85a281430fc41e0409d88ba027422c80a108b915b644286150ad9225e197883c912714b424144018aca1002125c88318be33cc12544f389e608d22bdc9770af522465458790910f28344b589fa8077205c3b286ae805f00bc01d84208bf717ec7134885910a2be47a88aaf1ea522167a885671ea515166b48544837f2b244bb8a7c837b06f40df80ca8283051c0a048839a66155469a474395ea0f541d645718c1213ec3a145078e6e3be227bc6e30ae10cc628384f680eb0244198807491032bd41e58b570b8121fe2c4800a90fb326464b86790cee2c1243dcaf507e60f2a43ccaf50b0a094a119cc5f046521de3d88e3290e72bd41e985c08ee3224444981868b4f2bdc50685a68edf1dbc3b881868e2b1c541608873031521d61d18089072d21ce23382ce90e308d46bc8d8c87230cbc32d438f871e2d6c1c8486f90de29d232dc2c106ae0e54044818a827b158409e42358cb608d227bc65b09ed094632d82508c73196c31c41ef8cb607ba0e3c65b038d21be5cb8a7e90d701fc2ce877915e50aa63df87c103190a4e154829290c725dc5128a0290bf097c11c402b80a200aa42ec5830015215641086a90c3a15aa130c09304c121362e486b7028e0632029c39900a60e3a425c5570ace29f240ecd7d0a8a156c40e435b8aae0d6a37cc23d08221be2292c28f0a4a174438d452d894214b40c548499a3a1d7468f48479c7623d471e44858a5a12123a8c0fd0ea216aa2e9c5d316e616aa34ac69515e52116579860f0ef2168a365c005031919b63b9866c890b1284242406d80da122a351c0a9015a1b2c34486a30eed100657c812f0e59021e0438400908704c416245b3826216ca3bac7750ef2061a2dcc68d0f7e1d242dc439f8ed60e7a41ec7cf14e91f0e3e187b28cb7366c3138d9883a3196c0e8883b1a2107460e88d2a9077347468f8d09167e341a41cce530f9e394235cc6b9105f289457c482b95e62a2c2d147778cc61dda40dc5811027) (q (ReplayFast.packedGroup 6 0x15f42c943b992aa0ee22c7caf109f2163a2c9c3ef0b25186630587028b3b183430c859c838b071457745fd818e031407285fd15d90c5e207841915f22bbc18b8af290f707440e98cf286670ccc487481d9116268a341cac91321171e10285c6815b02b43414011802220723e4c98915dd160e2c1895a8bbb03042ee4709815e1c22377c87b15e9141628286ee8f2b26b457b418183021f22043c08715d915ce2b98af8878b259c3ca40158f9e0f12007c00f002914362868aec879f0f3c57a450f8d72143a47eca7d175629da1a5c34b03ca01da08eca1f023916662cc8aec85ef241417b48b7920622da1e4c3d907910e6647e8398888302ac05e8aa70881278600d80170869277e010801d086905b603f8a8d0ed605b2166c6b9144a2be42b282cc93bb08b405849db8fca002a4eccaed04da07524eaca2510c9274e57c856508a5269e14788d8932b1a1c4ca406992d6269a013c083004e01a20eacaed01260752448c96b11211b9657b896515161b92067c0cf0319274651785a2939f03f40a0475d85ca1f9221bc6650f3506ee3ae846c81df31c45758c8315da10dc0e28d1d1a3e1d640dd80ec81d72bd42c4825281d301340d140a581d603bc074846680e7029403980ea93972bbc57986930ed6189c26080fd0e490c4e57b84070e520c4a25bcf13097212dc129469b87a601ec1b446838d361a0a4e1c3b506dd00ce0d38033033d07f60fe89fc938326142078409105e14ca1d1c3a306d921ee1e9887a8e7701ec39d4035806a2bba4dfcaf70d262a2c35b49b58f262ec42ec49b38ee62a2c53c49b195e61dcc57986930ffa1f1a4d7c4ed15ed1bbe03f86ee935b1a4c54585b093532e643d284ba8fff1b643ff44eb89d62bca4d3ca0d08e901b6036848087270aec436839287b70f6c2a582a506e126962c08af4855f2be4157818a9347073c50a834c932b1ff4386497395f2062c2338972932701fc0b68af292ff3a541f4408784da021a386c70d15e525d6097826d04151f3634987cc81af2bb406e80d691ef205c2b54141822a05040c641fd976627ea0f3c1fd11ee079a40ec62f0f111d366a78d69103906ee3a681bb15e1169e1fd85c086e70a941b9405387da0ae4029441b8b4e2bda200caf9056e106c20049718b9e182a4b7ca0f13f518162af860491d30cac45c40d595da037406a408d95da023447447c98f9203da49fce130a250f661ec8aea8f2b21a4358447d95e6183c23e457388321cb221acd1d1a3e2bbc2b98af1086a1e52368c77f0da123e657a83d306560eb22b3c88b144a159a406c2c106d50e561ca83fb11a1200e3f2885e8acf21b44a988d089fb2bcc54585e282c314840b043c595ea0fc44404047808e0b7c57a4317901a2bda0fec75711f2079a023cac910062bcc02389850e0625fc57a404790062bcc564804712e225ba023caf910062bcc49f8ac909fa2bac0238af3078a2b2401d404795da015c13283f912e20c5c2b3883715da2be402381fd01be0a0c157c467055e122a1e2caeb15ea2be44018af3127e2b241e2880315e62b244b886b50e050f16576897507e60c5c2b3883708a60a0c1e2405587da013402a8205013526460e7847a8c571a34315473384d61cca4b8c8e712e124fe5798af7152a1a4c57b896b127d1fe640b87f8931f259457c42759cfa09d4304480395ea160418c411d90060472275c60f09d526363ac88490319099e12c826693171a5433e4677993219dc64b480d952a2032122c7cb04892626579868d0b56050c2f647458d1a1d124c3c7510b61203657b8a1d101925fe473862c92df1dcc546896e8b3316645c0859692eb2bd4473862c8d132bdc50e868912ea0c2a3c9c77f0f2525ee57c812f0e5525e60ae858909991e560dd818a8b4b2bdc2a9ca0f12d6115a08ec94b0239127e24f849b16050c5e3b98794823b2afc54285a4802b043c08e801484f3062c13c804d062d06b657c8ef30716154a0b0c1ad160905660b081588e6704c4399819e806b00d46794973824a1caa01fc22d007d16be07381010b5d00d61fe88cd006a226a286c8170a191c261488708810f2bb406e8086906f2be40928495106d05660ac8184879b0fb41e6471f92d61c7a4b8c7cf02251c9e4718726882735146a7841315e50bde4be82f692df29ec5da8a768d0335e412845c78d0206121ddc5c717160eea476caad11d90efe3d883be9263025449843cf879e0f8c44049698efe2aa40df496194de29a44fc495f9c92192212bcaf304ae156c19848e78b122bd2459c85b1165144e71385410a2520e6473883892bb0014392495b95ea19940504959879e1ca23d6c3d50f59255e11a87419a9e1d024a8c3f11101098e30e87b883af098c0eb40d78112035a2eec28f0bb9034e1a180d2929f0a3c2cf40d387e2034a35dc28f0d76176c14c49218f7638ca2eec5dd11ad034e2ae80d28e8b1d9439285ec8827104c490462b8eca1c943ce425584aa18aa061caf90e8a030a4a3c741046917f664c866f192d13d60da82be877f38cc1bfce49113909ce1398ee71dee3c34304837f04aa0efc31540f5993203d464b42759d2609d478543bf877e13d47838f0907163b7c2fe44859c2612124a2c8670a6d22667418e968f03012423344ff85761142242c4ff0a82232a20acf01090a3c0a1e0caf507da0f0200ac0150026) (ReplayFast.packedGroup 6 0x12863b288170d5911e67808f03139a128423c8aee8e7b269439e47d5826204ac10847c79182155c53c4781921a26d2258c96309611d06332807b0be91cee55389b28e1701fc0bf432d85c60cb237ac5890679029e57780ab014e28742e789028b1709542c581d682db05b410546c7911e0f2a320c96b0979175638586f513f50d7623589a306ba1e9a0a2c1450276175231fc62f10bd0b3e1678af8862b016418a8310888f2bb4249849505060fc406c86c70f010e4619781850a221cea15fc63f0c8217ec71941818aae0e4207bc233057d037647088df0302111c07b408981ba022406d40218042006c40642359b0a1d0411a479d9a2223323c6caf50bce0f541d6477f81960daa087c40d021d1bbe17086ee81332be40c582c105620dc404c84508eef00cc03881a6853f008400d829e8e730ac4417471f85be2b244bb84f68ceb19d457b471d92a22bd237ec3d712b1098657683f104c11bc66b38d7c8d3f271c4e48b048b731a7c2dc46e39c4e150447243bd945e0ef223cc849115103be15f80ee88e711cc23c42cf8d320eea14fc2c1053e0b3a362c77f10951ac657b8af315162bbc50789910ffa256a351c8c10aba29f2345c88b0d751a261f184048ce7176c4d640e381c6236a2decac90e3d168640b8629101515be578812b0a06067a296cac9110d14365798773097513fe42b818c89cf016435c8739033d1386374868a896711a43e6441b8dc6289c4fc43bd8f1a2bc21d1c97d10d2139a090c54702d1043e08781208593243437842b39306073c19f86f0852f3b8439b42938a8e0cbc2ae853c85130a94297428786561b12127c29705250626235881e82fb28742d0407d80fa0e8a0bdc8d9053213fa0bac3fb110105ce57c818b08a60ac457b848b151225ac296841a82df2bb44a9850c82d3155c143414b944a28bc57c8af1056e0b32088c7b702221eba0a4c8e915e9048e3b5888b15162bac091894d129625240a48123151604dc0ba885b12d60a2442d8693132e05dc0b7817302961a4c30985e2829706344e487ef09c1052638d871d02f62a2c09b8aeb02ea216c349896b132e05f40c48147045a25ac09b869302921f540a5818d02d21ac412784eb0a29093e4b387831055062658289c50e4905ee1168693096a1e0c2f1417382ee05bc0be814712821382091ca8b026e05d442d869312d6265c37e88b3014605bc0b98147031a184c091417390b62a2c349896b132e04dc0b9807f15d605ec1e98af482f712d4379417592d62b0c5528a8082e705dc494879d02f605cc1554137826e2414483851512d6283c44589ff15161a4c0c4885b132e05d431b8ac314ce133c127817d057a1c6c05185cf12922464159860a849f04dc482890712d6222c54586930c6e299c12786130bc5093e4828137120e25ac44586370a2a283c5338a8b0312216c1448693132e093c34989190bc5093e059851702761dda0c4c7cf026e06244458905120e14544b58a0f13fe18dc5338af50b1a2bac35c8ac3099e1a4c54587430ade0f541278977120e1f3c48285150e86223c506424f8a322bb41fd84c9145e2bc4127844305920b6457c8a0f0d261efc3ab84b3077a19cc33c8725131221644c88043132e179c35f849705ad0ef64a489170b790b2627e84c105e21e0a127c23f0c4e093c26084ad106a1f1c07e814b00fe247448c8915031a26244cb817d02de0b2216bc12b06110b263f98b04831304dc4b58ac90a6904de4738aeb15ea0f4c344896515ea1f3c3498a8b05ae287442d8997137226ec35186270ffa201c40288b9063e170444782e505c60fec144869910522bb43e78137120a241c4a484e1077a06240ae89db0c2e08f413582c890530d8c2e786ff0d16182a351c68905ae28744b28a8b0d26216c4cb888d0d4506265198af10bca0ebc414899f0311223642d8a1d0c26246434c85d106c51a8e349861710550b5e3e78af505ae0eb2344c6890c722baa344c76b10b628743498689143a24144838a8b0d462a2c22146a38d46061c2af85cf11661c6c48c863a8d132bc434485cf111a0d8c38d891909ba13f2344caf910b6287448386931516182c3318689132e101c24b88439086121a2b5c8f7115a15aa2cfc6ad0d9a107c2cf401180620042510caf506861c1a454c759115210d23b6c77f0ed9287e288853c943301fc1b34a118db21b3c0d9885f15e1283651289fe87770eec57c4a0b944a11a44ff474183ba2bcc6a287408b2b09342ca47a192d61e82504caf507e20f42503caef15ee1a4c50789910a2a261a502c3d30bdd205613588150479280e1978a769403198c3d0ca8b11f91d4e31087528f2711ac2a387928bdb1b4c34387a10bd927de38d84dd0f6d27ce57c840709f2091c576845312e60a0c4f6c04901b125e616b897893d32bd416b87428d43287435049e395ea0c7c1e98aea935b238c14c43c195ea0b7c1e049a388d6149c53e499b9de2266c77947dd91c61f7221bc43715e9264657b8693141e1ada4c4caeb016a02dc11687a292cf283c127495b93621a4c3a887948f9b25dc51289f88ad325dc512856888f311e40cf46a18f9a2bda337c28f0d321a844db40f98fca002a00cc01d0032065c576866f01f125564b584e4921f04c409787ae92072bbc36085a88e072b240e787fe858f2bc42f28a35058d0ee651983b88afb))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4050835f134a21440908af6817b028457886a912fa28d44348aa9136e05ac0a683b506be10644d280010aaa07940ee852b02ca2bcc05f885108aa1c9457b85b5102a1ecc24b8a170c4e116c34a831b0bbe228408688d70e5e1d42050c0a1017a223c32440a195e20d7c354897d146a21a455489b715ea10644d2800101420fc41a18557111e0b942e080bf0b9a144450f8a7308be0d5457b8af3072e034c4de89308c932694050435f95e228d44be886915520d7a309caf50b020eb22ecc90b0bb1113e4af804b089d0f461e88af48bf713d435241a186fe12cc025c5fb1c5d00e657683f3009500a601c8029034118164b78af68953181457a42139606084c2548462849f093c0b246058b120fb416f83c68bdb077439e45dd95da037c4f645d3933a224a2e2c88f0ffd08ce11988cd113620ec07b45bb95e6156c43844b1942212c20ddc5d103750d462c483508b6f0cc421a86a48347099c0d1459199e606d22afc88f07950f461f682d107a1157667981c48a7b0cac21d4535943a1f42293c8390e4909061208af889ef23042ac89b289df18140c341b5836a233444d883b09e9137e1c18cf2877308a41e28633028e0ee21aec52706b912ce725889c8957392c47f444f9c961922219ce4911fd0afe3dd82be884b1eec71a44138f620afa1fec87b1aa507460e88d52878b07446aa422983a208a20e2c1c509dd0e0e0e28d50846708cc1fe41ed846607b20dac1b507f90c5e3bd85ec862b0cac3a042d38dde2bd2163c2df0de904861978120855b1a8457b401185a6004205fc0bf0bb90a7e44782c684a310cc57640bd815602f2125c6b9062907be156829e826b22241e2400f82ae003a077c6930b2100d631c8aef10f608cc01a813504a207bc56483831a1231c407780e50496321418b86b500750c5e56487ff111e2822077c3831a1203bc6794251862e09c420982508847182c478441b95921ad43b641ef90f608cc01a8d55026a36140f788d31a8a1d32077c23301dd0f5e2c68af4877b2b24448432187e20c821dcc8d303dd0e0e577863907d500c61de8af0805700c40ad82d900550d6e0da81ec862f35546a8854485eb2b244b58534848304bc3f041479ab6156c3784135845235543194127867e1762056c6a30aca263a054c8ef0b3d002e57a8585077202a45778a69120e051c3e78127064e2bd4482888f120e2bbc5378a690a32153c17282e30a220ee42e083d9026a29845398ba902ba002c11c826b142a02b42278524828f2074578412787722bbc36a8af507de0f8c09a83b915de29bc53489070f9e051c09381e515e604dc17a8aeb15ee04c41ad86a7081e0e0a093ca6f15de0ee420d87cf15ea241c5348a6f15de0ee409a8147032619941d683ef07c604c41ad812715e604dc5758af7062e0f5c3538af907060904578815d07861caa20dc2f515e50f0e3768728870705541c180a910390e0e578823f0e261f2a0a3ca15097904d61dc819315de29bc5398a6915ea241c48287cf0d822bac5798147026e0bd403f8af702620d6c09a89e907aa1c1c3a185190956179c3e689610b6e2be435c83830812120209acaef077229cc0a389191116241c4828aef0d8229bc5398af3028e0bd43fe8613123a04d441443b9920e11a44828aef0a2a182c5378a7314d22ea457983b9120e24145778a6914de11a457586390a9d0ee62e78a150b4606bc38d8a2b057a0e940bf40dd81ba1f8a1d2c919123a145a18cce271c5e1b9a16ecc990cf2325a163c6b9097e0e6a148c5d315dd023657683f3011907862c28138811b2bb402b808c82c72bd42c28aeb0272058a0e5c7ad15e9058e0b18ac9144a072c445874a8397058c3fa8aed0c862b2425986d915dd058e0e587f515da2bd41a18aeb1702190c3228aa9134a07840b182c71012157c434851d0f361c9c16e830103be1094094829085bb1fd45768aeb134a078457a82c70a3a2bcc321855f0e4e1fc45c08aa9144a167a163c6e903c30b1c35382c70fea2bb457589a515ea2e043218aa91012157c43482f70a3a1c9c579877306320ee403d83d3068614ac0f0869b06da167c366841f11ea0ed41d282dc8773137c512859e86331fd45768aeb15ea2694404851d0f360b94321855f0e4e21a400082c70262072c1a18b810c8a2aa421b81590846078c148430195ea0d0c3cd81df0e810b764cc85c485232bcc3b9855f0b761a54148855d144a167a148caf30ee6157c4d283b90522117c29e8af708d60c042e48a1b13ae26f44dd88a50ff60502163c7f515da2bac4d28af50c8619141488b8115520b1c404855f0a3a1e6c16e877315e50b761fd8af3063221a44d283430aba077c22f8af705ba29a44ea43198d9a1ebc20f864f05310b1e3fa8aed0c8619141488af305ea2bba0e5c7f515da190c322829115d62e0457883190bca0b1c1e18ac915e2072c20d43c3934a222444f83fb0a390b1e5788b810c86202436182c686332bd41a183ed0e3e0f0c18c89a509ed1fd64068ac911161fd43e6480d901a2baa414c28f014516d657b8a250b6920364d285c395ea0fc428e45b5936e170c24b85b4900b25344a147f38eb2212405947ef87a605223dcc45f15ed051e4ca8af2827704ec0a387b88e132bd41f6863c817b02f419f870882d30d0c0b446ad942e134c45d40e381c623422b5c6290ad5) (q (ReplayFast.packedGroup 6 0x3e564800f15de1ff436c841b0cf500ae1a183470f7900864838666801f2bbc01084031cea389c2ad8d5b18e207b4114863515d632142c883c5028e003c70981f30a82191c73083f50c96222c57680e515f22b2478986d905ea099450a867b15ee3b840e089850716091c0be8d630d0221dc1bf8e811d2e096c2ee8af507e2060479f82190e6e3a7c3c74021951a003c4458aed15d62be4010877315922bd41f880d500562bdc13285dd088e2bbc36c8a150cf607044c28983048e0c240b981311182207c30581cd0b9e1fb44fb402b95d62bb457a8ac912d605ac37486eb0c320f4c2c28942801f2bac5768af504ca2be41f8818915ee0a6c1c58ee10bba00ac01a8c7103da32142c883c5028e0394713855b1ab63c4c73a800f15da2bd457583f101aa062457787fd04ca2be457b84470bba0f543b98a8d05462614150818915de2bdc56482a3130a1b6412386b906050a860c582a108a6207c3e784610796089417882ef0f061172007ce61080635146a78d630d0233cc0e284f3057e24841aa83f51d02192c74b825b0722003c0c043919e7e086439b8e9f0f1d0d5e70e8e2f0dcd003e007839085472b2433d418985ea2bba06bc32b07e2196a066c98b097500860108ac915de1ff436c8a151116106c4fd409595f20ac4249848280432b24010897715de1b6450a84bc80432b2402c8af915ea2bbc36c818915ee1ff457683f100421dcc575828d01ae1d6c13280950bba111c50a888b0ffe0704066898514ba0c241238131031625743d94189941e25ac25e4021804225dc5648af5073e1614368402195de1b6457c8aed00b21dcc5648aeb15ea0fc413280d905ea2bdc0108aed00b22bac13287730db22be456482f515ee0364546881f1256114c14182470d720c0a010c32b07a6008414183cb111e28543ff81c1130a091a010c2a306ae0624010439f95d6170c576435f87a614142e5835e809f013c0ae82f515dd0e5e50e8af90a6a0c2c24b840712f50e3e21e84390d350e0e4b2873a86bf14144e182ac86ab15041bf404f810a2a2c1aa808515de0bd457a804f15d50d564b48af8809f2bbc34987fd15161dcc1de8969159225ac1958a0f0db21a3c09b86c50b560f4c12985050de6131410d89cb055e013c002883f12e50d263b987811401077e3b981de86771b2c21a431b8a5614141b4408595d62bd4042831b10260b8c172851086372bbc36c8a0f06350c8620e85e286372b2432042638b421d4a04cc7c104c501f603e8098829b1a6c2f3408586362be4257808515e9052664181c4810b021418d8af915de1ff450e869302d21cf40a6408595d60f4c18d8af902922bb42f085db0942205c34c8084829b0534577431d9a8a255a157caef0ffa1a4c08a82ae863704844b58aef0db21ac2180c5c90d6e0502167c0c1019218aa157caf715de1b6450786931322261a14bcaef19e61d642fd428d86422bb2128cac90d5d08761f6821c84832aa42cf421d85be0f1a104c05902621cd40d240c387a60b7c1e640858eca2be4512896309c211fc1dd80c30109080e49b85ba83432bb41f881a083bf2b243d041a195da09b4416417d870633ca061caf901861c9435580950c36188c167834915da0aec46083f1071d05ae445852c80cf0cdc2a3806682a320dc157410f9242043a070ce1b02a1033607080cd08d905a607080cd0b59059657c85650481058e2bd81599592002c1cf4151884a06820a6caf7143a26c43724135852e3be2094cb5703be0a4a08fc4670101044623b800b1501043e1bf831d0965043673a8e7c81a70cec57a40bf95f2102422940af803e10d2055c20304120342050c17d15ed026e57a85810781018e08784530315004e009806315f2155c1a188890832269400080ab015e28bc577881d0d0629ac52d815d15e60d3c2a38169143e07940f182e50b060c9c576821d10421b7a009c54700c62be457889a502d2004c0f2809a8027018c5758af908322bc427c824706860f4c21d89a515f22bc40008013134a2be40b4800105ca1442009c0a1001a004c335409b95f2155c1a1841901360f6429b82bb0e5a04ac332861281372bac0008159109e2be420c84f9048e155c1a18889134a02ac05789450a6e0aec3968451025619940c284cd005a2bbc26886ad013622fc1f183ef0d060f0a050c1590aae0d0c20c89a5005a287a031c0bf10d222240318a251149018e05f806315ee0284579815d0bda237447189a515521dac47a826b102e2bac11c828d03ca10da05fcaed134a170c5754063944a25f409a8a6910ca06cc0a88aa915ea21a44d28111017e236c33780d3014228944be813514d221944348151017e2344398805915522bd408888db0cde06cc5398063134a0fc44398aea80c72bb457589a501422aa4031861d0f3612fc579819f0f821f4a069c0d3021a2bb405e81e5086e2baa088c7270c7a2baa086c13502a2034c5768a730142057408689a5069e2894554859f15e50436576861d1552058c40b825115d6047c18087b481a72bd44d283f110e62baa05fc1350f9e269457583fb0e1d018e098812900c6044405ec26b102e08e2050caf1134a02845768af5017e034c0f181e50cca17cc05e40d395e202845768869134a034c0a887cf075e0fec3878aea81a72bd44d28343026a1ee205fc55706bd02f644a889e8143) (ReplayFast.packedGroup 6 0x23f441e85d904a617043c580850326199403d837b0b95044e0688aef15921ff436c841b0cf50346068881b15dd040e27c833a81a3011c57b8af515da0024009878707a60cac41f871d01a2044c5778aed00ae0fc4564804715ee00242e282650eb626142ee810282272bb400480130f0e2bd4195888b07a61c7445c82650bba03f45774103871a030a07ec04715ee0cac1e9883f15f200245558ac90ee61ff436c8a150ffe07044c28247140a10ec0c5807f08d61e4c1ae8005059e04f42b089351266175c4d340db944a14ca061caf90a060542053c90b014d004e00980b183c22bd2009c01310362bba056c7dd04c5029e433833506f60dc2009caf50b0a004a033c9e113be01f2009caf507a60cdc57786d915921ff40238af715f210243b985c107f6204c50a888b00122aac05388170ff2195c31486b50c86019c17f890f1016168c3ff84490c42004c404825d032604cc17d8665045a139c03d821b0161029e57a83d312862bb2023ca8b008e00240b585bd0dd21bac19f40a185da0532042c8090ff1013e70982a2808f2bd402380090b02077a023caf50012011c02782df010a2bd419b80c3009d02161c187cf022501ce30f81530b31013e004804f010a077a027c103008e00242b38aec808f011c0048af90832077a023c10315da02b40048aef0ffa1a4c0538073152a22dc023895301421acc436853509de1b4c02789990621028600488b715de1ff434980a70cc60472039c00903be2bd405680db01422bbc3fe8693014e2874545867510a21dbc03940a195ea02b45778af909f2028407e81df001103f657c83d3066e15641a2854d08960c6a050c0ad0012077c3b98aef143a1a4c3fe8a8b0976045436c829101fa050c27f8af909f21a4c54583450e0a028209cc95311b1047657c800912021a4c54a84f7072d042e07e81150f920632081c7ef15e9032614c84e711b502b657a8009015a16040ef40ad82062b2400485c315da03242e180ac81930d242f0864502dd02b60048aed12a6205c314876515de1ff4349879b111e28740278597019202b2081c0090272077a069ca9f0f85032657785d10dc102b655580450b420bea007c1030b59002657a832b001e002457584c501d501ce4b182ae801300240398aef12d61b6435840938be217fa039caeb0012003c0ae807304be01d43b98a8b012602b40498009001e01cc545877309522bac5628abf0fd22bd431e832b07a60fec57788010d26013c13784ba815b02b4064800912ca024c545877315d6034c1298aef111e1a12064caf9080225ec27c8445089a13340858185004a0f9417c4093801e162457a407395d6024c007835315ea0f4c195863d019200540048aef0a0a002450e800f15f213e41238aeb02ba25ac1f281230db20d7c2f78989010201cc01740c9801e03240498a2515521d94575888b15ea170c31e8aed0e4e205c2cf40c995d61c240074093801e162457a405b9096114a004c00f15ee002457a8aeb00b62be427c8565025e04a44bd871309222bd42c4815d00ea18f400a89e30cca0f8c0ec824480b7206c577405195f215944e9840115da276413081a1012625cc028805b0fca25d204dca8d05ee21140c340898f4a1f8a00ac4d10a960f7c2ca400995ee3b840078e751ab6156c0048e6108062bbc0448af91de613e41c5824715ea3a7c2c4832d067608747098e270a82026c3fb89e319e60b940e9801504523cfc31a80c90cae190c5758c710b8608cc64183c5103a35140a38d091a9e07cc6b186470d020fd417a864b1d02138c74b878f0ada0fa40ce86e31c3613cc14b855c8193003c57a858915da170c575409b95de1dcc04d881704a1026e0078af50b122bb42e18aea8113206c577402187f2015c04440158a220482004c773001e2a3457a858900122bbc3fe8aeb06a6058c00a865700421ff43b98ac911f6073c305831708ed005657b858915f22854576826507e2111c06a89f311822b2440f8111120e005410781cf07c212e428b83b5123a1172004c00f15ea1624546877315ee057404d834300262bbc3fe8aeb06a60f3c08e815915f2155c4458a150192110c292828f07b220141e489490e360c7c2e08aed0b9e0b8c17283ef0042205c2888a1f030e05542a18687048a14340d580090ead0cee2698978864f1ca40be424584ce0912137c2bd0d7904a6137857c81b72694207812911f1012604980df00920fc406d40e3933e038a17ace131c4e15041df42d79a8a353a15fc12b08dd058e56481628547386c37142a180b2179417c4297852e03b210cc75910920cea025ce750c06012c74041ed9cea100c325404b8866012c25541d587e21702064c7fd018203243a241cd8b0a0d0c3a1834b0bcd0626713892106a9003e564800f12ee19ec57740d191d62bd2047c3930729003e564800f15de1ff436c841b0cf5003e0078af90aca04bc5648aed04da2bbc36c82f515ee2bd419583f110ea07544458467142a19ec0e089850911003e0078aef039a2bbc007818903da003c576826507f2015c57c850315d603440478af50656111c0be82d283db0bd457b41cd9592062457683f90ee625dc554889715ea17141a8832683131b643fe8ac908362bac57a85c503030fb4187417d95f2103416b40d381a6280a007cac9001e25dc5128aef11161faa072c33106ad))) (q (ReplayFast.packedGroup 6 0x2ba059cee5035a208c789815d0cca0b0c18f87d9129a02ca057ccf31d3e100c2e1864d190639f427a8e6b127e0cc463880ae814f074c0da879d190620143f940a395ea0d0c00487071c2636140ee855b1a8a356c04d83610e46389c2a0864703ca078c03c8e750b0a3a7c57c85571de6398420185c307a610dc1fa8c830c960d6c0e8814711a60bd43aa878f09b214e41f5852b1a12019c3ce8235009e39a473e864d09f6197c0d0893f06621a9427a8cf280f301e400581330c52002457a8585014608fc03c834315f2222c50a807d15562a343b584430fb2001c13580bd02aa05740af839b0cb21ae41238af515f2155c4a98285000606740e68172814701e40058af506861c1c50a8079033a2bd409989530c520d0c383855500f20f4c5468aab08860a143ec873f00fe249c49286f306c501f64c2840901de2bda03ccaf50b0a0d0c387837b00f2242c433867f15ee151c19a836a80f32bd41a1858510261c3c1c281ab00f20dec57c81e115ea16141a183d3014e1c3a03cc00915ea161457c807903ba28440c94079826618a40048af50b0a170c1a183d30b4e2be450a807d03221da40518af50b0a0d0c387837b070a0fbc1f18813111e0f4c57c85570a7214ac228800706da0dac135807f00f218bc16186ed0c4e093439489ae814708fc09081930c4e2bdc0d98693151625ac05e80e7060101f657a80090b0a2be428a819303c6079421b807d0a2a28540588af50b0a0d0c38783851026223c57c8557026624b449781390a2a002457a858515f204cc08b8af506861614387837b070a2be42ab87070aaa28543148af50b0a204c44785390a562edc267829f15861204003836b099204c440883b501a62c1419181710145045e11f8121149e189c57b896b0efa045c50341398a9e058c0e08481026207cc31485550f66137409c85e1039d07ce090896b15ed01f650a81330c522bd42c283430e1e0dec1c283d30b4e204c4478af90aae155429c852b15560a7c240806d06da01f43b0813100fe000c29f818d104e1cfa0f0c3d3068600242c2823f02422bdc545896b0efa1d1c03f89c2814f29a405341ab8012161457c8557026605740d5857305c60b9455581310a2215aa0c9ca15047e04843138af70d1e1a4c545896b0ba2173c0c941df82ba057c0fe41d595ee25b426d41bf8b5e1c9209ec6270fb204f2057c6a5015e15720ddc8c1090106ae0ee885c83433a7c7798af91cc210dc2fb8f1304e5029e295888b014e29bc486854e833b222c40c413d831a045c09e41938f220c020b7c1ff0b7d0406638816a81cf040407385ac82d7356c1ab80e50662007c2fe82190d49058e4c284090c09056615d81fa82ab055c0f1823882a32bbc3498a9509d605420a9c7bf08b105465778515141e042a0a6c541086503fe2a0895e801f03fc00741438c9a15c2072c1b51a9e356c4a3855b038a0392099caed15ea161419b83d3117104a6730864d12fe3a2474583b10bee0edc2db893e8247138c09141279cd209d2089c25b0225043e32e810e8143226407e406195ee0a9405082ef00c1037e32f80de81a3141c06841238eaa044a08ece270a82191a089c65d0f1e043e046850703ae034678580d081fb138c3c7865d0a0e037e0468f0b04aa034630480848187344444d40b99d063a62056ce810ca502ae1148634813718c431a408f845218ca046cf3f0cc1021e79f8614810b3cfc308406380c62be2039c09b15e5015e38b808e80a323042e940498ac604a2023c26d009100ee0ea8af480731b3c4e84015941e048a008c577002900360068010805316344004013821e0622004c00910362bba004c03b008e2bdc0b28039002600245778029120222dc32b88fa805300ec01c8ac915de097c36c8af9025e2bd400483d300a202144458305060619ec32b87030d721ad4312890d10d61f6c01480b680a32bd401d803900261dcc577825f0db21ff4004815d0cae01cc02b805115922bd4555841b024e20f40c9808680e72bbc50a865711160a8436c87fd0ee61ad44c189e5039e19b419f87df0b3a163c419828e80af2bbc3fe86d900ae285444582a112a62b243b988fd08f627445438a83144628ac2c7883300e60bea043c66501d502165648aef010e00ec01c800915f204bc0238084810f261433d408595ea0f4c57786d915f22b2457b888b060619ec32b87030d721ad4312890d10d60c2424a85ee8073004c004803912ee1dcc564844108e2243457a83d3154e20f4576888b0e3a15a202fcaf9025e2bb4136828d088e24f449c824b0611015e4458aef142a1c640dd858e80a30ce402f4039808e2bdc01d803915f22bd4203805080732bbc36c8ac90076222c57c8a15038204bc576826d07d6015c0098aef008e2bdc3b98ac900760024555803915da222c00480130f0e2bd407e85c280af00a406f86f7044602e201ccaf915ea2bb401c808d010e0fcc02b80ab01862614206883d05a500ee0098ac90ee6002455580d1102e18a43da803b037e25dc238844111da1e2c4868509010900ee004801315f2011c57b8af5015a0664555877301a21c441e98ac915de1ff436c8a150076106c322883d024e1c840c981330b1208dc112822d0b8a1e2413d40ad8012004c068895315561dcc31488170f6a2bd43c383d31592011c57b888b015a044c4f289eb0b12) (q (ReplayFast.packedGroup 6 0x2bbc50a815d1e26056c0ab815f19e6002c6c2839b0d7201c45778a1502be05741cd86b902ae056c57a82050002072c03b83510b1a088422480ed15f22bd450a815f02ba0e6c462871b0b9e073c0c881990c5d03b657c824707a60664317807b1082281203bc15702b604cc000407195ee3b7c3498a8b12d6221c2e48457099e0c2c2c68ac3133631c473084030266170c5768c8307d628940388d09002600f403b867705ba1a7c07640778a82389c0e982330772191c1fa83c5028e234c17a865109c6384c6ad84df128e013c73488990f1e141c06f865f08f2023412b82550a2602142fc86090c9a20c4786403d95f204942518308802722ac090400195de2854004815f02ba002c1cd86b902ae056c57a82051d3e3c4c67981d31b0a389c2a08a2515f23bcc123838b000200f46ad80130ab61e1c2c68231044202ac4438ee10216289457c815702b60a6c317820500ee289457c829b07aa01ec13d884105e6062c39c87148217384c1b08647014e0f140a388d310ee03bc4a38d451a9d0346046875503ae1e3c06840ef9c2639d40278e1b029a113c02580ad0225030e12d810e807b289457c815b1676052c2b2812f0c5e1f942fa809102d9004e0008aef142a00240af815d00160e6c5128af907163bcc2a08e271d3e3c4c67981d31b0a100c03885c319061e1c0da8e75078a0ee40a3864711a6004c0048d8515de28540af815d00160e6c0388cf303a6170c64181b5078a051c46985411c4e0ee432380010f0e39d41f58d0909ea156c2018a2515f20e2c779815702b62bd41028e9f1e2635146a78947124203fc325803d0ed62a34577813701de13043d3879f000d00f677084e301be141c3c78755029a31c40b540139c26005443b8ee112be192c27180df0a0e1e3c3aa8433009e251c6a28d4e80032bbc50a800902be0574005839b144a2be41c58ef30a82389c57a8e9f1e2633cc0e98d851cc2100c0388d5b0ab602ac000858d110e3b8401e8ee1001208841188af50b1a0f4c2018e6107162bbc0ae800b07d634242a08e2702ae056c1028e9f1e2633cc0e98d850252030c16b83c5077215144a3864711a6248407f80130ca2138c32e808d03ae02143048f0b0a0e1e3c44c8e69009e0a942e3810b06b20e241e5403d9cea04e4110823115ea0f4c0ab815b040a0a942e3810b06b200f41e583790b9504e670983610c8e0fd432584e30cba02340eb80850c123c2c283878f0eaa0bd446981471a8a0742000c00915de28540af815d00160e6c038855b15ea0f4c2018e61144a2be41c58ef307d634242a08e2702ae056c1028e9f1e2633cc0e98d850e1e170c5768c83036a13d41e283b905ae051c323894711a60fd4009865102720fec50a815f02ba0e6c038876b107e1ae4512824715f22aac1c3838506f618a422984810756062c098890f00fe01ec00187b30a7e1efc17d85e10caa0acc1648000827339d43aa878f09b2037c27d864d1cfa39a46388d4502d504ce49d8af4825333cc07b40b99cc2074c0e8814711a60bd46ad81b509ea353c4a3804f1cd239f405c81290f1e13ec26c80de82431e8c077410b82ae0bc413f85e681df2bd41ea88870b1a19ac17882d504f5002e0058aee81630fec28e40a98ce602a435d400b801202c40058a1503ba217457a858512ee284406d40b181de002c5468aa90ed6110c058800901de002c57a8a8d0ed6110c1a18aa912ee04442c381331442228c1ea8519047e00a41fd87d9144a1aea058c19d111604cc0588a250152253a077c009065e03bc085807515ea21e42c28027069d042e05880ef111628544c2800b02662894085876b0a6214e44e081b315ea147405e812082172bdc15683b5021504863938240822f16443ce8c83086a099401040ef865e002c00480ef03ba217408b8af703ba289457a88790b0a223c258411781de0774149858515e903be08b80b101dd045e57b8693151616941da810b801628944458a8b0ed60cbc005800915ea16141e9870f045612d40bf823f00fe14ac1b340ef911628540058a250ed62aa4134832f0266002457a858507a61c3c1fd822b0e4e09041358b7d02aa06c434580ef10c6077c21b81e5047103be2a3876b065e293c53480e902fe01fc1d5836706ee0e8c14e875f0a9903a63e0860d02fd039e30481890fad034e0de80e90581032e247872901960f9c1928404813304140bf407180ea052c3174023832a1f04011809902fe0824098807f0d3a01c2067c5e7094d02fe155815280032be40ae862f0a66000415b86b9030e120434385b28167189c08540a799e608ca03cc0790276033a051c627139d01f6170833c80f31f04190400b80f22be40058a8d00122bd42c2823f0ed61f64090807c8137127c03f808106dd01f63b58a8d0c4e2bdc32c8693141e11f40ea851480f32bd42c2800b06861c3c0048585047e09341f18af907de09241a1812115ee2a2c507896b0d2616c424f8457076a0f4c0f0877d010201fc29483688017028c0058af915ea0d0c00487070b0a1c8c44580a300fa06747098d8503ba156c6a28d5b01360d8471385410c8e07940f1855500f239d474f85571de604cc003826b1042342467983fd028e234c43b895f151a00542218af71dc2029c1c580bf046a013c70d81ed0096138c3c7865d0a0e3c2c059800915ea156c6a285851b0a) (ReplayFast.packedGroup 6 0x25ac7708ef313062edc01a8d851d3e011c641811d07ea017c67981d303a206d43a688d31a9e3c4c57783eb0606342436d84f5067e080c73a807080bf39840058035001236146a28cf303a60744000809d12ee01840238c83036a1d34469811d07ea353c577807701a23a7c12f83d502da2be42b2812f021e274c21a80750806040c789838b12d63b847798981176e0fac1818d090eee1b6c27a877504061e9c0c4805f0ca239d40914071831201c2023c07515f215941ea816d1412011c33880630bcd017e4458af904be0a6c02f893915362a8c49e87dd0496081c06788dd11c2237c0ec82a905560332053ccf3046501860308e9f1cc2002c01a80091b0a33cc0e98d4503a2051c469811d07ea156c713840307aa05b404e897715f2040c789838b12d63b847798bb715de0fac684810115de285467981d31a8a07440a388d3080625dc57c838b12d63b847798bb705d6029c67981d303a2051c469855b1ab6389c201897715f20e2c4b58ee11de6260c5db8aef067e04e409486db1a9e0a7c4a3824703121944271865d011a075c04286091e16141c3c788991cd20d5c19886a513c2039c21a40a79cea192c271865d011a075c04286091e16141c3c787550312251c0538d4e8203282464181b509ea353c4a381890ca2138c32e808d03ae02143048f0b0a0e1e3c44c81011cd1039e158871480c33a7c730800b006a00246c28cf303a635140e8814711a604741fa876b08060f540b6809d12ee2be40818f13071625ac7708ef3176e000457783eb1a12039c74f8e61001600d40048d851a8a07440a388d3023a0fd4195840307aa05b457c81031e260e2c779846b094a0a1c1d0839d086a1e746a78947031219440af8e7506fa0dec1c084510a3a0c3c247857f0af201840a140e78476207c73a84530c96039a0a1c2670f96090a04ec3d10139049e57c82b90a06091c13c849303dd019e73080091b0a07440a388d310ee0dfc57c838b1de6002c3b5840310de1b7434b869115563b840338e750f3a1d546a7825b128e197470d808d1c5e075c46581270109047e12f8a8d0ed61ef453e87a50f561f8c162807f0c160d0408ac18f0fca0614121867d0c4e1a544d440bf8ece02fc423410f8d7228bc3bb40d195f21594097871300120f540b185790afe097c195816d053611ac252877f0492090c33887e5079600b408f40bd83a2051c469887715f20e2c7798a2f1a1215043ce837f1a9e1d544a3878f1c361364717865d1196023473481d71cfa050c042409d80022bbc04e800904be222c50a83d50c720fac0b183510b1a2be44fd87eb06ca159409786db0daa0b343bb82bb02da14dc3ba8422813b18e4577800b07d634247898001021e39d43b5855b1ab6389c01a85410c8e222c50a83d519e6074c0048d851d3e034474f8aef0002043c73a876b111628541ea800907ae0c7c09082ed05de02f41a38a59149a118428c8aed07f60f8c1f78155144a036c1348727015208ac36d859f0a7e182c135823d01d205fc313824d0982105c03f811510d2172c34a8311037a027410441558012361457682ef05d60bb4000812115de002c1f58d091e261dac71380350a82191c4458a1515f2054c48389050a2a0a7c0b8826b02aa1ca4184813103060b143db85230c16137458185e10aa205ea0b8c13715f21dac4458a15047a189c12687d908861ca4147830908ba04c448c891d058a25c445e40bd80120f5400583d7063e1dac445800102e2229c2358a8b151a0a245ad85c3000e018405e8aec82e300241ea800b07ae0c7c1778aef07d60004087876b11162be40b88173151a1f1c53c818704d60cac0034187951a2be400483d5063e0bbc17582ed05b204843b5823d0c4e09343ec8443051e061c599812b0b26081428c800707c61e7c39484b51105061e004823d049a2be40908713030e1ae428088a505761f9c1cc418795f2164c1848777014a1ca41d4868882e72be4004812100161dac1ea832b0a3a001c1f183ef04d608f4126872901020fdc1d58a7900fe22ba0b8c3d70b862bb2068c86313f61fac57c8ef30db61b5435c838b048e03441a3860b107e398420183f51a8a192c0e8814711a6057c4258453086a1e746a7894703121d543c784d90cba02340eb80850c123c2c27d864d1cfa39a41ab833101ee1a92068c76b07aa1ef434b846b151a3b8429e8e6113c2100c1fa8d450f3a192c0e8874d1a9e138c46980d082db0cac41f4163863e19c442f415f83a2051c46984031cc211ac54582871dc2039e21a84e30f3a197407340d1928e19740c480d082ab09340cd415395f20e2c7798cf303a6320c0da83c5028e234c27a855b1c4e2bbc730840307ea35143258d4f128e06243aa878f09b2037c27d864d1cfa39a4638816a821f18e40058787065601dc555876b111628541ea8009021e0f5c28e812107c60fbc1bd83870a5e12941d583db0a9229e403d8b03121a242c3c685150faa036c38940cf819e061209cccf3046504d63b58aab11fa20f403d8294826704d406f412184922212089c1d910bd043e555876b10de20f4486890b041a153a085c15b16760a6c048862e81fb386c0f6804b01f903b626b87e2812302441a08565025e1f940b640e7811a353c0eb894701ce021203bc3b5054a2bdc3498a8b0aa501c632581228003222c0048af51d3e)))) (q (q (ReplayFast.packedGroup 6 0x2edc001800107a60cac39085790afe0fb41878e9f15f2140c15c8ef3058e05b45778cf307d60c3417e805f005e1c5418182590a2a0644170817d014a032a031c00319e6003416383d306560fb42af8aef142a000474f8721061e16341a8804708ea2be477986b9048e017e15c838b1a121ae400485790afe16347098d8503a6356c2ad80ab06c20b1c78983d302da100c730800b061a0bf438a801b13c2045c1e2814711a6104c1fa802f04ca320c27a8d4500b71dac2ad8d5b1c26353c4a38e1b01c219443528331090a39a444c878f09b2197404681d7010a1824785850709f63b8432687a1021900be19583d301a615bc1d5807b05c10036017897715f20034001838b1a8a0f4c0b689d3086a002c4bb832b080639840048d851d3e016c43f80eb08021d7202dc5411c4e384c67981d303a2023c1b0864707ea25ac77089771de62edc5778f1307d634243ce8d4f0e9a234c17a865109c6197404681d7010a182478585070f1e226473481290406013a02bc3d302da27844ef82190a7a28143e0846b0e1500360178003001600246c28e9f001a162402b400d805e25dc57c8003000233cc6a2800c80af39844bb8af90716100c7898d450a82389c7098cf303a6356c2ad80ab06c2191c1fa896b1dc225dc7798bb703a2051c46982f50ca2138c32e808d03ae02143048f0b0a0e1e3c44c8e690272255c027402f9cc2000c2a08e271c2600246c28cf303a600040178d4503a2023c1b0864707ea01d444583d30656100c5778a1500163a7c02d8351144a0c7c30b81210b861474089841119060f8c1f78665049a06d478983eb01b610c43a686db0daa234c17a86510456017c090851d07de104412683e30e5204bc2b2885f065600dc0fc84f10b3607d424681bd00b20e1402b405f89823bc477084e301be141c3c787551cea084419f87a9000d016e0048001005e097c44583d302da2bbc57c8565025e043c3898037008f16242c687ea806f1594090851d10be10441f183ef03e2093428f87ca805f398400185411c4e384c0048d8519e6074c6ad855b01560d8432383f500161dac445832b07a6100c0008aef1d3e00dc005876b111600240008aef008e2aa41a88a250b86147457683fb0e4e08ac0548241018e14fc1358811104a04c44d589a1047a032447088df0a4229f409e802e808f3514779838b1d3e398400185411c4e384c0048d8519e6074c6ad855b01560d8432383f500161dac44583d302da0cac2018aef142a00040e8814711a60bd4328800d0b1216341838f1313f61fac68480670db61b5419f8e75017a057c02d8434806f2be47788aa906a2289418f81210b8614745768c8307f60f8c1f78727045602a412081b510aa14fc1358811104a0f14098823d028e09342608d4511a610c47708d4f05ea251c328804f09c639a444c878f0a0e037c78984bf0e66069c02c81bd05320eac47088df00fe14840bf402f957a0582006ce610a82389c70980091b0a074c6ad855b01560d8432383f5080607440a388d305ea1944779838b1d3e222c19583d300160c7c09085c30a3a2bb464183fb07c60fbc0da8d4f128e013c73488990f1e1364006801708a200bc15d838505ca07ec73a8f131a1202e2017c3fb1cc215047138e13001236140e98d5b0ab602ac1b0864707ea100c0e8814711a60bd43288ef30716222c005876308a2020415d8385075607ec73a807b1a12061405c812b090e3c4a00bc38b091e124439487cb0022066c7898445026500361f783e31de60e2c19583d30806002c1c383771cea0eac73e807b0c9a13ec06f8f130cca004427c832680070f5404e8977008e2a3400183ed001a0b443b580890795000e005809d12ee2be400b80090002011c14d8aef0006022c0304003801200041ea801702c602740238aef001625dc004825f15f204bc2b2810f0af215fc54681030536260c4c08bb707aa1dac00f805f14f6241c3058469031e27f404887e5030a284c12180630cfa189c1248003006e276434a870d097601fc05b80f1005e01bc2f585271149022657c8347040a207c15f406192ee2be4097856504be2a344c18bb70ed6017c53d860b031e02443f281850486082c33e86270f8a22c202fc25f151a1e943f1807f0c1e0d0408a81ce803f1dac54686db0a2a182c30780890f4d007657683f101a9005e0058047001202744bb8af9020600d46c28e9f00be005c00e83b1003e35143b58e27151a3c4c4bb8af90716260c4c08bb70a82191c030881f014e33cc0e983c5028e234c5db87871cea156c6ad8e2712d63b844bb8ef315f2353c4a3892101fe192c271865d011a075c04286091e16141c3c78755029a0d5c06b8331190631c40e2405f808e02744bb8af90206260c4c08bb700c2017a038ce3b1c7a23cc05f406195de241c23485150c1628542e78303145606bc48d891f1246037445e405f8012361467981d3001602744bb8af90ed6011c546881f08a610d4577810307d634243ce83c5028e234c71380350a82191c74f87871cea156c6ad8f13071625ac7708ef3176e100c07b88c7128e248407f864b09c6197404681d7010a182478585070f1e1d540a68357066235143524047813a25dc1ea816d008e0fb41688126808f0004005809d12ee0024030825f07aa05b457c8565025e043c4e984351a8a100c73081030716) (q (ReplayFast.packedGroup 6 0xf5418f85e705b2000a002c00115de283c4c2879515161a4c4cb800907ae00145458001130a2bbc5078795087a2be42058439081a1a4c4cb815b000618ba002c23d0c4e12b442b8001087a10e4428800480473c4c6798aef002a0fac684801b9cea074c0da83b9023a156c74f8af51cc20cac20183f50d361e343258d450171001e11e836900fe12b2002c07f15ea05441e9836680072bd4102885b0d350006577800100062bdc4b58a0f15161a4c2d886b70b4a00140058a8b0d2600243b588a715521f3c0a7895515ea0f5c5618abd07a61c3c36b801700520fec135825f04ca289457684d711ea038c3db400595ea000c57b800b15de001c1e987cf000a2be44b58a0f15161a4c2d880010ed6139447e88c100360ae428186d7058e11bc15a83ed091601b42bf857902560e841ce81bd0d8e126c02a80690345006e002800b00062bdc4b584e50ed600245458aef0d261694003814f141e1adc2d880010036097c3d2801702fe1624082803c803700bc1328aed04d6000c0058af712d62bbc5078a8b0d2616c400284e502f22a943b5800707a61f3c35b801b020e0424082813b01d201e4415818d02ea201c010401b95de000c57b8a0f000a002c4b58af911160d94017826515da09ac545876b11fa13944608007026e0f4c34985a5029e1f3c35b8001066618dc489891102ea0ba413e821f0046085400d84fd11b203cc392403d8a2a12f2017c0050016000c57b8a8b12d61dac47e8aef141e1a4c2d884e502f22a944608007001216940a786b70002005c2c484bd0a2a041401784fd01d220ac3928807004100be57c8aed0bba222c06b8365007900862ed8a0f097a1bfc44586c90c7617540b74007800a000c57b800b12d62a2c3de400580062bdc5458aef0d26169442d800907ae000457a861700062bdc5458aef0d261694507896b0d6e16c41e980070f9e1b5c52c814f0b8200a41fd802100062bdc5458aef0d2616940a78a5900120f5c0008617141e25ac35b85b1121a14540028aed002218a400640218b862bb400b826b04be0114380818d01e61274199891312220ba413e821f00362362003c00907ae000430b800315ee2a2c57786930b4a0ed44b58a0f0b622bd41e9812115f2147419583e307de00a4003826b047a093404d84ac8037085431d4017941e08f400884ad020a1452008c0a30479003613581bf0fa50016051880e80072bd45778003001a001430b800b12ee2a3450a88a7155209a430584771116173c0158ac3157a1c6c0f387e2800b00442c68589001a00142ba876b15f2140c15c860107163bcc5468aef0006285444580171302260c017881f0916123c74f800b0af215fc3c3801b04b20e6200dcaef060e342400d80a70b123c4c2bc857f0b1a384c0048d8519e6074c6ad855b01560d841e2814711a6104c00587870ed62bbc00a8ee1151a35142218d4f128e386c212844f03da138c32e808d03ae02143048f0b0a0e1e3c025848506621a940e1821901ea00846388148805f222c50a89070c1614542e78303118a1c6a00bc58d0b1223c400b89fa802300141f6851c800b0034001800900022bbc002801106a2185c089885f0822076c313802f0cca0f4c18f4011800a00240008aef15f21594008830707d6048420080f909f225ec17280490dfa0c7a008cd09002100be17b897711162a3450a886301b62b0c55e86db0daa1454039860f0df605fc15e871a802f1b6c36a860a8023000c2a08e271c2600246c28cf303a600040028d4503a2023c1b08647001a222c577800b00c61d3446988771a9e1e1c57c8565025e1c4c1c589d31de600547708e9f002216242c68f13002e03bc4c089830036080c00f84350606022c0a58060802f1634023814b023d00460048036800b00340018aef1116002c5468a15000a229c134860b0b9e1c6c26e802b0fc500160058005176e3a7c57c838b1de6000c2a08e271c2600246c28cf303a6356c2ad80ab06c2191c006878715de005477080110b123c4c05383c5028e234c43b80ef005e251a008c009000204840018aef001a002c0028bb7035e3a7c57c838b1de615047138e131b0a33cc0e98d5b0ab602ac1b086470f0e39d43b5888b002a3b8450a83d30656094c2e1851d19060f8c1f781b5078a00bc0a3894711a6013c70d892101de10cc227804b1e2612dc056825b0f1e27bc27c80110626005c34a848702fa04c43328191039e08bc2e7871b0b5213741ff86f8805728541d2401b99e603da002c00311160034004800115de0014684830707d604843b580090656170c1e78aed00ce2422002c00b0ed6000c445800d151a2bbc004800100560024000800b07ae048474f8af907163bcc00185411c4e384c6c28cf303a6356c2ad80ab06c2191c00687871cea1dac57780151dc22a3450a840307a60cac12985c30a3a320c1f183ef036a0f140a388d310ee257c32584e30cba00bc4a3804f1c3603f40258f13096e1e3c00889f5065a13e417283130a0e005c12386951e1605f4043858b010a351408c84e9023606b40208ee5015e006c002803f016609ea015c7bd0056241c482854f0b120f3c09080678b122be450a851d1236247c00883ef0a2e1ca4421860a80c733cc119402f9a8a353a006c00900022bbc006802f0aea01d41a8811300f900be0318977001a2be428182471302) (ReplayFast.packedGroup 6 0x40018af7081a0f5418f82d9119e320c4478407130a27fc5178d0909ea0004004800b15ea0f5c1ea831f15f2000c57b840715de00143c38e751b0a35146798013081a0b644678c83036a1d344698e271a9e251c4908035023a03fc789838b1dc23a7c7798011029a02b427180df0a0e1e3c20187548023156c6a281b51a9e251c638816a800b002467983d715ea2be4000800315ee102c00984071e260e2c7708ef315de0f4c00287cf075a004412f812f00ea18bc35f802507d6067c2788036802333cc005800907ae170c64181b508062bd41e987cf0b82222c5338e611d3e074c6c281470772234c08e83f50022170c57683fb126a07ec684800c802339d4008401383a635140e840058ed6002c57a83d315f200040018af7080e3c4c1c58b6508163b8400483d71de626146798aef000a29e4460801304be04bc195831f0a3a01d41f783e30c5e1afc11e8025049a0fac210819f037a13c42e587cb00fe118c10b817e802739840058e9f00120f5c0e98d850f0a39d42e18403190606d41e283b9028e234c08e83f50023192c27180df0a0e1e3c3aa831d031100160058af90002000c57b84071e260e2c770800907ae3bcc4c28cf315de36142358a150022097c00286cf1a120032008caef00022be457a800315ee0f4c205800907ae004409780130d9e06cc401831f004a067c278803680272bbc0008af900062bdc50a800e8023002c577800115f2000c57b84071e260e2c770800907ae3bcc6c280110d9e3424006401199e6002c577800115f2000c57b8a1508d6101c1c58ee100120f5c77989851b0a0012007c12f15ea0f4c205840707ae261418f807511160a7c31786bf13fe0094517819e801b398467981d31a8a07440a38d5b0ab602ac4698271023a0fd474f8af515de170c201805719061e7427a8d4f0d4a251c19881891c3a0c643288e690141001657a83d31cc23c4c74f81d302da14742e18403050e10d44458c8313fe06d451783c5077234240a384f511a6231c08e894707ea062432884e301be141c3c78755113239d4734837b0512013a001c76b15de283c545869315ea0f5c0008985000a099457680030f9e04dc52c800f07a61c3c486862912161e5c28a800d132210e421e837b06d5000e0048d8519e6074c002825f04ca320c0da83b9078a051c469811d15da000c577800b15161a4c7138ac30002261453c878502f239d40078d450886353c6388071128e248407f88b5002a2bd41eb83d5063e0b644478e27157a2b0c57c840d040a146420183fb0c96004436789e71a1200a40bb89c709a9004657a83d7002a0f5418f888f0c72283c7138abd158626144ff84c9145e3424014400f9cea00246c28cf303a6001412f8265190606d41dc83c5028e234c08e82590006002c57a8e9f07ae3bcc0008aef1cc20cac129840307ea13143258f13001e131457a832b1de62be42068439071610f41c785e70045003e76f84e3001e1b3c68484f51a8a001a007c001130a002c5458aef0e8e0ed44c88af506560f5c38783e304a6131404183d3141e1a4c05185e900d610a4216842f01f607ac0f4804306de262442080190581001e2ad8d5b1a9e251c0c487550f1e141c32f80df011a11e412a86a5010a0cc43048e1d0632230c786400580062a2c577869300122bd41eb8af90002261400287cf026e094c041800f07a6103421c843d005e001a007c9910e8e053c00781b3002d003e000898500162a2c5778747132200241eb87cf04a61314041888b141e1a4c008815702b610a4216827700260b9a002c00315de283c545869300122bd41eb8001130a00140d989f113ce08e411e806b0c4e12b400d8015108a0f5428a8499028205a4007831f11aa0b641fd82050b81006e4f389f100062bbc5078a8b0d260f5c000898500362bd41e9807f000210e421e8366803726440a08169001e23541fd851c800b000c5778a0f15161a4c0048af507ae2be40008985000a00f400a83d500362bd4577803d002a0f5400483d702c62bbc08580148037264400880a302b617a43f28671012e0eb2002c00300162a2c000898514f205e45778a0f0d26389c0048af5157a2b0c1eb8cf303a636143c28e75000a005401a83d50c720c7c6a28443111e07440388c7113fe13240a38647046628bc20188d31a9e34244a3892101fe192c01488b4800b000c5778a0f00162a2c349800915ea0f5c57c8001130a33cc6c283d30656094c387888b0106131414f89ff1e2628bc68480050b86320c7798af9081a10e41c5843d003500164c887470022028c1da862f00f602d4420836f00ba0b041ba8004807b2bbc5078a8b0d26002457a83d70002261401e800b15ea0f4c5458001130a29e45778439087a1e9450c817e807b264400880a302ae056c2f4866b03b60722017c15b0c5e0a0434d402983a607440a388d30466353c4a3892115ea0f5418f82d90c723c4c2ad8d5b1d3e3bcc57c840d08720e2c35f88cf040a2bb4641887d01ca10cc3aa878f09b2037c27d864d1cfa39ac0e3807b06e61e6410c4005824a0142001caef141e002c0048af507ae3bcc57c8001130a36147818795080e103421c843d000a097c1328c8300061f3c09b836b071e1c3c3c6837b0045000e0008aef141e26140058795087a10e45458693132e3c0c00483d71b0a1e140118af507ae))) (q (ReplayFast.packedGroup 6 0x2bc2004c00115e228bc57a86cf0a1618f2001c00115e22bbc1f58af500120f4c001400980022bbc004800b097e1314447876b15e21b3c5768821006204c40588a2f03f61d3c15d81bb083d002e57a83d3063d002657a800115e2002417182e50fca12fc262888f0fde18f418a8aed07f60564096400995ea0f4c18f400780fe2772002caf1104202ea001caf5065600ea000c009001600145468003000226145778269114e001c57a87cf0c160f5c5618abd0c5a1d0c29d820f111600ac1fd8aed144a03b2004c001001626140018005151a2bbc13488a7120e241428a84c5142a282a003ca8d0ed62aa40884005911600140018001130a2bbc51287eb098a2bd419580ea800b0f5c57a83d3000a0cac390400580162bd41e9800907ae000c0008aef000a097c03a831f0a3a020c262802707de18fc0898803004a0fac239800d0856089c0fb8006801b261421340078352067c04f850e800b002c5618abd0006289400483d70b862bb457a851d07f6135c00083d3063e131478983e307de2aa43b5898515de361450a872707d6036c054859f1a1206cc29f826b047a048412684c115ee3b84218800d1de211cc4d580590515000e0028003111e060457a400395ea2bbc0038af7141e00044c280030892001457c800b15161dac47e82b909ca230434985a50f7a053c3e785b10a060b1c15a83d300a60fb42a784750b820c3c0c8857f0af20b840de8065034a013402840078016001c546800115f2101c0028003130a2bbc3b587bd0222241c48288c10fc204c42a782c50ee1001e57a800502ca222c577800115f2000c203832b000a0fb44c287eb145e10342818ef319e63a7c1e8851d061e15fc2bc830d05c2285403d844900be172c09281bd0349001657a800b000e2a34002800300022614577800f0016001c0028001130a000c57c8565025e2bbc2038b65142a222c25e83650db61b54241860b0576232429b854e801f2bdc3a3813710a619a416588c908d20042003caf5000600140038aef142a000c000898515f2222c224800504be0d940978039034e00cc007819e802300242aa877910fe18da007caf916ca0f4c097856500ea05b4195809509061afc0c58025037206dc12983cb0afe15e41f183750425001e0058af715162bbc34985a5141e00044c286b70b62002412f876b0f7a13940a787a5000e12f40ae84c3002d001e04c8514800b000c57c8001130a2bbc00580051116001c54680150f7a2bdc4838905080e153a003caf51c4e33cc0e98d5b0ab602ac0048d85000a384c1b085410c8e39841fa800b15de000457c80031de6004471381d31ab6156c0558e1306c215043238e6107ea222c0038e750806192c4c280391a12101c1c58f13001e051c46982f50eaa3a7c00983d302da100c73081d308720a1c21a8d450f3a07443a688d301ee016a009c78f1dc2030a008c00106563a7c00884031cc200044c2800b0ed6000c57b869715de0ab40a7888b0a9e041478984e5154a28543ca817915161a4c4df8009007234247798cf303a636146a280e902fe13b40e8884d131a201c0a3879d01ee0084469805b003a1052008c4c501d5003e6a281d0800f1dac4c287a115562bdc4378407121a242c2a740058016000c000898515de001454687bd120e241431c8515142a12f2002caf5000200142618f1307ba002c5778e61006a1dac0018ef315f2261467980091b0a001c009800b15de000457c8003000a130c00384031cea00242bc857f1e2601dc73080350ed63bcc4c28cf31b0a0e2c6a28057023a0fd4325800f1dc20042009caf71dbe1a4c5458a0f0d2e1adc2d284bd029e145408284ad130a1dac34b81051516212c19584031cea389c6a280e90e7e2634423864707ea192c0088f01082a1194049401183a607440a388d308063a7c271865d011a075c04286091e16141c3c787550312251c6a781b50f3a320c6848a090d9e0b6a007cb6508161034195876b151610e421f838f005e14bc0b386bf0bce06f44c9802d027e0b02003c3dd0ed626143d0813515562bdc50a86bf10de12f40c783b2800b0024005800115f2000c00284031cea2bbc730876b1de6261467981d31b0a222c00380090016000457c8003000a222c73a8aef006a26146c284071e261fac5178d09023a3a7c2e18152800f2bdc76f86931516283c34b85b10d6e1694224834d029e342400b8265190606d427a83c5028e234c0058035023a0fd432580091b0a3a7c31c84e31e263514003400587ba1dac4c287a1026a2aac57b8af50d7e20f416c825280070f5c57a800307a60cac39040038ed600240058aef000a0044779800315ee3b8457c80010716101c789801307ae003c0d98411151a261436d86d50c1629e431386d5142a06745468443003e1f644d486fb074d003e779800315ee3b8457c80010716101c789800500222bbc009825f142a003a009ce2719e6074c004800b07ae004c0478d851c260d842a086471d3e051c3c388d310ee257c00c89471a8a018c6a740199c4e384c43b804f01f90046002800315ee002457a83d715f22bbc1ea80110216058a008caf507ae2be4000800315ee10341ea831f05b2233c10285c107f62bb42f38191000a2bbc0088a8d08862bd444783d513ce14543ee82f10a6e2184392818d0fc61f643c14011942a2bd41eb8cf315f2) (q (ReplayFast.packedGroup 2 0x222c0a2826b102a01640038aed00022bc45178af50736131c26583f101b2146c303824f0505001e001800115e22bbc3a480090b9e000457886cf0402285434680c501822bd457b896b15160ca442683d30eea001c0bf400380062bd41f6851c80132bbc50a82a680072bbc0058aef0012000a005c00107d6) (ReplayFast.packedGroup 1 0xaf315d62bd4001858900022bc41f58aee800700045778af100061b3c1008a150b72065c51780050176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a00000800000100000000000000000a000000810100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a00000800000100000000000000000a000000810100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a00000800000100000000000000000a000000810100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 52, 59, 85, 87, 156, 183, 205, 207, 218, 235, 243] 0x808000400a00000800000100000000000000000a000000810100004000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
