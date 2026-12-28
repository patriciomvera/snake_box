import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21642a849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820c416829) (leaf 0x6a054)) (.fork (leaf 0x13a2444688b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643274))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbcd722e2)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe619c31823) (leaf 0x133836))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4778d1)) (.fork (leaf 0xea1942a835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12589a)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1c234467891)) (.fork (leaf 0xba1542681d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2744a815) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc31833) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xd219c32829) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x128820)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11018f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x10116f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc4581300)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1a433847) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x106a0b) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdfdb836e)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635469893)) (.fork (leaf 0x1021842c821) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1722844c889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21d439865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x123816)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d61bc35863) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11a804)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14624c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1b617c2d853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x11620c05803)) (.fork (leaf 0x19e2444788b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ba2844e895) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0xc217c2b81f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xea1941a825)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x122814)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d21a432849) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3ac738e3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1742d84d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xea1541a815)) (.fork (leaf 0x16626c49883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc7d8830e)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ce1bc33847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1ec3985b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0xd619431843) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62744d893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124818)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb7d68236)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7)) (.fork (leaf 0x1922a444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d53a8)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a232462889)) (.fork (leaf 0x1b61742d853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43284d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d88a)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda19431825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xf21dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdc5b124a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcdd94242)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21c434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5388)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c678c7)) (.fork (leaf 0xc21742d84d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a224447889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c437851) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc658523e)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c31847) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c4e89b)) (.fork (leaf 0x1be2844f897) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e434839) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe0dba372)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635c69853)) (.fork (leaf 0xe619c32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17627c4e89b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10e1ed)) (.fork (leaf 0xfa1d439855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb5d64234)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15224444809) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xecdd2254)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1b616c2984b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc2d7e23c)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e440879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdedb624c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1422644b889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb1d5c2b6)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1298a2)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742a84d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc9d8c240)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462895)) (.fork (leaf 0xe61ac33863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x1b62744d81b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d42a835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb9d6c236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5602c)) (.fork (leaf 0x15623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf05d9256)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c63847)) (.fork (leaf 0x105159) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744688b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbdd742e6)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c4b857)) (.fork (leaf 0xe61ac31823) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc2b853)) (.fork (leaf 0x17627c4d81b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ea1d432835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdbdb024a)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e234467891)) (.fork (leaf 0xfa1742a81d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2644b893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61dc39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21a432849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x14224447889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c43786d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11f80e)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43b869) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe05b9370)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13e2744d893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb4d62234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f4768dd)) (.fork (leaf 0x18628c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a824)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239462865)) (.fork (leaf 0xe21bc3582f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e80c)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a859)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239434865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12681c)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xde19c17827)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd0d9a244)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe7dc838e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1742d81d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbe15c0f817)) (.fork (leaf 0x13a2644a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61d439853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120810)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea35469895)) (.fork (leaf 0xe619431843) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba15426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21d432855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd7da8248)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb8d6a236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x4e01c)) (.fork (leaf 0x13623445883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12b826)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e18d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xda1942682d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbfd782ee)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c64859)) (.fork (leaf 0x1ca19431825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc33857) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdcdb224a)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1101d1)) (.fork (leaf 0xc217c2d857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda19416825)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xced96242)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a432829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac728e3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x102a03) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xba16c2a84d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c434851) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758723e)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1bc33847) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1be2844f88f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x12789e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2744d81b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23bc758e7)) (.fork (leaf 0xea1cc32855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61ec35863) (leaf 0x139842))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb6d66234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5)) (.fork (leaf 0x15226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeddd4254)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1b616c2981b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x15222414809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39462865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc357f2fc)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c698cb)) (.fork (leaf 0xde1a433863) (leaf 0x110619268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdf5b736c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635469853)) (.fork (leaf 0x1021842e821) (leaf 0x131832))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x140850))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd259d338)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb2d5e2ba)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10ea1b)) (.fork (leaf 0x14622c41803) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e2344678c9)) (.fork (leaf 0xc21742681d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2744c895) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61dc39853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1141f5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe45c124e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd619c31823) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba16c2684b)) (.fork (leaf 0x1b627c4d893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c6786f)) (.fork (leaf 0xfa1d432835) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1b435865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5b036)) (.fork (leaf 0x15626c45883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf15db256)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12c828))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x79072)) (.fork (leaf 0x15a2444688b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639c71863)) (.fork (leaf 0xfa1b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbd5732e4)) (leaf 0x1ce2dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe16c2b853)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ea1d432855) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c234467851)) (.fork (leaf 0x1ba1742a84d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61dc39863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1151dd)) (.fork (leaf 0x1d21a433865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14585a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1288a0)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be3446788f)) (.fork (leaf 0x1b616c2581b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xba1340e80d)) (.fork (leaf 0x12223c46889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39452865)) (.fork (leaf 0x10616f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc4d82302)) (leaf 0x1da2f4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e43b875) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe05b924c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c698c3)) (.fork (leaf 0x10218428821) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x720dc1a833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x123896)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf61bc3584b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb4561234)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023f47a8dd)) (.fork (leaf 0x18624c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeb5cf252)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b617c2d84b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x760d419813) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4888f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3a472865)) (.fork (leaf 0x1da1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc157b2f4)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xf61cc35863)) (.fork (leaf 0x1ba2744a81d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x122894)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432829) (leaf 0x1378be))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xba16c2681d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235469895)) (.fork (leaf 0xd619431823) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1762744d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xea1cc2a835) (leaf 0x141852))) (.fork (.fork (leaf 0xc214426849) (leaf 0x124898)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb8569236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x87)) (.fork (leaf 0x11e23445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeedd63aa)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0x1b61742d84b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b846))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbf57723a)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd219c32863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdc5b1360)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x10c15d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc29833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xce595242)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239c728e3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be33c6388f)) (.fork (leaf 0xc21742d81d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224446889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c437831) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xce18c23827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17e2844f88f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0xce19431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1161ed)) (.fork (leaf 0xfa1d439835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac3184b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb6565234)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19224444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xed5d3254)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc357f23c)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdf5b724c)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635469893)) (.fork (leaf 0x1021842e851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722644b889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda13425845) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb255d2b8)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x12622c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe95cb252)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xc21742a81d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc39863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xca58d240)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21a433865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c678c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea35462895)) (.fork (leaf 0xd619c31843) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xee19c2b847)) (.fork (leaf 0x17627c4d893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d432855) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd95ab248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21b43584d) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba56d236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5702e)) (.fork (leaf 0x19623c45883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232463889)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x11d80a)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda19431845) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c4688b1)) (.fork (leaf 0xf21dc39867) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdbdb035e)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e234467851)) (.fork (leaf 0xfa1742681d) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc31853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21a432829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6b8d3)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5250)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1341680d)) (.fork (leaf 0x16224447889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de39c53867)) (.fork (leaf 0x1021c437869) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11f88e)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ce1a433827) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4b88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e434859) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe0dba24c)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b635c69893)) (.fork (leaf 0xd619c32863) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e2744d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1d439865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb5563234)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4780f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11e88c)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x134838))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12689c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x620bc1682b)) (.fork (leaf 0x13225c4a889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd159b244)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x102169) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb155b2b4)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1021fc3783f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ba1742d81d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2744a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x120890)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce19c23827) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe619431823) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d432835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd85a9248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb956b236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4f01e)) (.fork (leaf 0x13623c45883) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b8a6)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f18d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1da3a472865)) (.fork (leaf 0x1da1b43284d) (leaf 0x128649276))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc05792f0)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdcdb2362)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x15a29416825)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcf597242)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1d21e434865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc728e3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c434831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da394568a5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1722d41c835)) (.fork (leaf 0x1762744d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xea1cc32835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd65a5348)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11b806)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x85)) (.fork (leaf 0x19226444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee5d5254)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xf616c2581b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x19222424809)) (.fork (leaf 0x10d18f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39452865)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc3d802fe)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1bc34867) (leaf 0x110619430))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdfdb824c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021842c851) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1408d0))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xd2d9e33a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x116a2b)) (.fork (leaf 0xde1ac3184b) (leaf 0x138840))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb355f2bc)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x18622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea5cd252)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1742a84d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be36c678cb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xe45c1380)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe619c31843) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1ac2684b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x114a27)) (.fork (leaf 0xfa1d42a835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbc5712e0)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x6704e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174e44485d28bab22dc4598a0e87470e8c1d283428ba7222c1ae45cf8d4227d22e1c34d068516fe321863f13ea04042dbc11d023e0d1a2dac9fd0b2e025c13345ab8b2e154a2d4c85110aa0d122d3c5530b4b0e841cf83428b4720d44ff408593ea110404280f88b0f0e541c9834288c7213c23145839d6a3b12225c44b19f115f62258cf68af3112c67a4577889633ca2a8c44b19e10f061e08c0e8a9f0f0460645438782302a29cc3c1181114de1e08c06880b1014600452f880a2ffa296c40517f914ae2028bfa8a5310145fc440988122f8a293c40917c114962048bde8a3b10245ee44fd88122f6a27dc00b17a513de2128b7a89df10945bc44ed884a2dda275c42516e913762018b58881b10345a444d9881a2d1a20ac415167510ee20a8b38879f2cac21d83cf1639131e21d8b18897327bc3f544b593e61872259c9f30c3512b64f7860a895727bc30444a9914e2afc455449d93961226401892888f72194231c8cb114911861cd834288bf0d8c31d885b0c65117608a89f688b7342c6868453900a27fa225cced000233ba0ecc1d913f505e64f8817702f100fe4fb8111007e045a224c97513fd013e1b3804f06dd10de4ba893288372d445a980878c82021c500409d8caa02744fe440997ae0dd45ec440597ea2fdc0bbc9fb02ee1c1c4fe43d597ca293c5f343c99822304c1e2c1af13f50f06601838d180908ee5e18bc1172a291c5cb410b9756042c5d6400b80162ef45d58bad075a002c20f8425177a08ec5b58b7b171a002c2128403177a08ec5df8ba3174a2e545cb8b8916f211245b443ad96fe290c5c0423b975a2eac5b08a3716c5002e225823b084a2df420f8b6f08362d7c2068b4f078a0f041e483d5080a0eb40058ec31d822b7a005c00b15d90eb61d68afa880b101458243d587aa2c4a1e4c3c916450f061e08b32878b10245a0423b884a107c201840d082a2e445c98b7f17022dec5b58b6d16c22d8c5ad8b49167610dc1e783c516362c7458b8b0b04762c2221bcb2b164a2c9c08684368897109420f8403174e2ea45ca8b97088a2e345bd8b6d08932d645a88a2f16a511165cb8b9516fe28fc5c0443b88762c1c1b08b0888770f1458544378d6227da212cb7106f22dca20fc40308362d72201c41f084a100c1e783c5165a2cbc5938b1b163a2c5c58582371611109620a8b3c883f10345a5441b883610542048b3e883710345a64415966a000c59b440d96860d8c5a244098782100c59843c187920f0459043c987aa0f2458843d5880a0f545814405880a10247608ebf15b910260058aea880b0eb457c440387820f3c58f43c187920f0458743c987aa0f2458043d587aa100c75f8ebd15b5100e0058ae887ab0eb457b43cf87820f1458643c187920f0457f43c987920f3c75e8ebb15b10f3e0058ae687930eb457a43c587822bf41e283c91d723adc56a43c980162b8a1e2c3ad15e10f061e083c51d763ae456b43c580162b921e0caf3075b27c4577400b93da2b82004c009153a002a1d5c0091536002a1d4c0091532002a1d3c009152e002a1cec0091512002a003c00914e6002a002c005143e001a1c6c005143a001a1bcc0051436001a001c0051432001a000c001142e000a1bac001142a000a1b1c0011426000a1b0c0011422000a1aec9f313de282a1a3c9f113da28221a2c9ef13e6281a1a1c9ed13e228121a0c9e900150cfe4f2800a867b278c005433b930a002a19cc98300150cde4c0800a866b238c005432d91c2002a195c80d000d0c5e4058006862720240034311900e001a187c7df00050c363ee800286171f6c00143098faa002a183c70d000d0c16385800686071c2400343018dce000a17ec661000d0bae32f800685d3197400342d58cb6001a14bc659000d0a1632b800684ff18bc003427b8c5a001a13ac62b000d0996314800684af189c00342558c4a001a129c623000d09362fd8002849317e400142418bee000a11dc5f5000508de2f980028463001c2f88004845f001c2f78004845b001c2f680048447001c2f5800483cb001c2f4800483af001c2f3800483a3000c2f28000839f000c2f180008393000c2f08000831f000c2ef8000831b000c2ee80008317000c2ed80008313174c00441878b5600220c2c5a50011060e2d18008830314ac004417f8a4e00220bec5250011052e1a3800482930d140024147868600120a2c33f0009050e19e800482830cec002413f8672001207ac337000903be19a800481d70c4400040e9861e0002070c30b0001037e184800081bb063c00240cd831a0012058c18b000902be0c48004815b061c00240ab830a0012054c1830009029e0c08004814b05fc00240a382fa0012050c1450001027e0a18000811702c40024073815e0012036c0ad000901ae055800480d302a40024067814e0012032c0a50009018e051800480bf0284002405d813e001202dc06900010166032800080af018c000405580be0012029c05d0009014602d8004809f0164002404d80ae0012022c055000901060288004807f013c0024027809a0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ecc31f85d6930327ec0b581e703c525f64fb82fb009204424bcc473068525de00485c10bb1045e08b89f69217242c59444ed89da2ed22b8c5711d1125c62b88e8692ab13b45db441b88362d52450c8a116c9253601b805506d1252e4fe809905f6099a130c25d14a209824a4ce6312ee3992493c15f01ba097a491c36307222262490cc970f1a32623c7cc970f1e326235ec2f108b21af4089491b807e0d1a0a1c36702860da248cccd305e2334248bcca5194e325c64c8c8b14e2320a489c891141d1dde3bb89fc921b27d407c8a3b01ed1f4e4be89fe8d4b0dbc511836a8c2f0c941d8404b8096185c4fb468f92c621f2306ca010bca28041c1842d077117fe06985c9057d07860f089fa8be30c942c08490820327d40808a2301f913ee192856d092113be4fe86530be11376389871906890be64ee860c85e30bc417c89fd0fa627da222c22b04520d0a212c6530d7d107e0d182b488131c6c38e8344880b11bc27f849088070d842ff43d593fa1c0c3c3877a8783216c42b8344823727dc22e8a350235042e1f483e51419036e4548ac31149002e1ea890d078210142068bf3081213bc26e800b0806107c2128bd317822f545bf844502162e045bf8bc317822d445a980db0d1e27d2085cb5916da042c5c08b7f17862f045b08b63020a1a944fb410b96f62da45bc8b8f1746042c5dc44dd89ba2e2427d823b173d13be27d823b09de2e8c5dd800b17a924361e48c1c87ab30c4617890d183e0f54610490d881a2fbc297854f0a4f0f2460d440d8a4e24342768bbb081a13bc5d2490d97a213b45da8bab175a2f3c5e18a49178113b62068ba1173e111420ac3cf170910361e784dd17150f3e276890d1226103420a890b079d244e20d8b56921b22845b3490b93fe242c4fb8b250c2e2c9a485cb2500962c9a481ccdf000e3382480cd19000a346a479cd27103e34a2471c8e313ee379c22c8de491c737943508de691c339642878e5a8ae33a142b88e8291bb3a941d58ea689ef3ab40048eae89df13745c784f71142107c5b544dd89de237420d84dc91bb22845b4441b96a2106c4fa808316a5236e03f807b140222e44fa426784ce27f2464c5f9068a203c45248b393f607ac02381dc8527325c1498c9891432d8404d8b62913b2f045e186df0db20d7244cc07900dd2256500838506320ee2447c6050d3122361ae888986f20d1a43fc8150c452116000834b10fd21064228a0e907b27fc41788390c2620ec1ae883d141d20ee41d884090ff0c6c18a487d92ae2b044a8487b8c7a1daa435c9451265211e71c84c91c752106420835c8d83258c4aa46678cce18142ff42fd93fa27dc32386c105fa1df2421c87d140120d61c08377068d20c64fe87af01220d1a230cdad1b5e1c8444a8a00872f0e5c230427184e227f2412c05d00c6096a40cc08b00d6096a09fc3d9027e0f7a406c97513fd202e47788f1068920264fb86c3052e201e366835c900b0dbc02784990922052405783468d3f1a7c4fa47f393f206643f5c9f902b6079c0e141038b6e0d1c01a81028fbf083403747dd9022205c1a2404b809627ea3edc50108e212423ecc4bf09820d1a3ebc0bf01860d0a3eac48509060d0a14bc9f70d860a5c35f47c18ada11bc2af47b784ee09ba3d7c26704da029c36ec279068d1b6e04080f88daf1b6c36e8a0e8dab24f449c893712760d7436a86d7141d1e9e71c893f1c751e8e449889706b91e6647e894e8f2f096c515825e8c170574305478185e606542f3465b870e196a371c8c5119e283a320c5970c811b8637086e3141d17e643885f88eeb3a2c2cf8e8c8ee719c443888a68ee3223c446835c8ed316041d8476791f623e41a24765989a318a3b1cc9704fa3262349c6cf0da21a4a3aec8d111611cc638287308e772a843644119823227da31ac6350bf9133e2678a0c8e6f27ec0f18a5503b91cc64e685df0e5f24b455d89308e5b1bd4376472b9cda0e9c737462585da1892391c46f0ab91c866d683ed1b5d1c3671c8e3b128a251c1ae470b93ee0bec08d4709823627da383c3870aad1bfe1c38558813b19ac4fb409b813602744fb46ef9b023652375cdf3073a37d2358ce8f0d611ba62b78556822b27dc17981148dcf1e044fe46e588de1552359c7ff061624ba318c6311d311ac63188e968cab195450046af927224dc50746a191ba27fa349c9c7137e283a346c56d0ab90ade15b8a65056519964e68703125119864e387cf13d5197e38b89568cbb1994319465b8ada155a32cc573041e156232bc5730ab119561da8a79076d190e71c84c31c751906107855e8c633a4c1d48e948c5b18b44fb462f8eba1d6c1a2462d8d7e2aa4360462b8eb21d5c1a2461b8c3627d2314c71712ad189e47b8929139a02644fe462584420aca0f1c1e313f5188e33588d11151187610a82b48c371a6455486968c17125453c84968c13177c24e45fd90e21d6433886328bf7219446588ae8bf321bc1a245ad875216b22fbc2f3057917d62488499015e12fc1a345f393f605d428c81d88b870d4c2e145f193fa273c3bb45ef8e0a0d122f6c2c9042a0ae22f5c3750de61c4c37645e984120af22f3c2bd14da0ada2f2c3eb07ce0d1a0eec1dd13f5178e004897b138e27aa2f0c833157620da2efc8ff12020d122eec9ff103225d441745db88d2157a2ebc69d13e9) (ReplayFast.packedGroup 6 0x136448c8d6489b3116c4808d4e88b7116c26c852b0aa2340a22dc45b1a75136644684d913623322446c86d135232ca436c84d134e327a426c73112163222398c73111ea31ca398c53711c2319229bc5290a6e313a294c3c90a5230ea1e4c4fd0792309a1bbc381107e21241bb888c8cbb21b431b83630e9e193c32e464583920634398463586c6191431a47f191be1fc23f7c8df11851cae4bf87ee8c43277c31045cd93be21322d0c9dd12d105ee2d0817a89af173426b43cf879e271a21dc3cf176210ec46e8bc889fb0f3c27e88a1176515c6395857091c7238c2b849c18e56270250bc8e31381285671a8e48942738dc7234a119c6a391a505ce0f1c4528267078e20940f37442be4a059b523702501cdab1b7d27c66d48dbe93df36046cb49ed9ab235ba4f5cd591ae127a66ad8d7093cf150c6a2444b997a112a4f2ccbf0895278e64a8ca893c3324c65449db992a32aa4eccc6b18f9002e0058c5a9393002c62c49c7976213f21e7c9c7079e2e1a4e3cb83173913de74e84f68a9f3a6c27b452f9d3a3a82293ce9b1d4102f605e8c42898f02f4620400b817a002c622440d898e30a205ec9c70a4e153c29780bd081a2fc24e3c4c71859270e2638c2a89ef3a7c27b46319d2218c22b8ce810ae1270673f857092e339f44b849b39cf625c2395ce570e55238e72a872a90833944420483d9c9a20f22becde30af915e66f085788dd7377c37588e31bd91bae3758dfa9233352c480c45b1a6d150e68485428a73341c29c452d9a0a14b2479cd010a55116e2a888f3120233fc22d8d0e9203240468e48f391e634aa225cccf08951476666851c89d7332c2754903998e13622a8c9b10aa2240c662891919a9240e4818ce2936332bc4d4cc9b134f3214485cc6f11eb3184470cc4b0a6f30dc294c3c9184513f65e3843a879323741e485370a522fa45e284fc87930f2460a48dd975e22865c18b9888372c5c20d4583962a106a27bc58309ee237475544f789ee3aca2c1c5831142237475448a189ee3ac2395c72b1cd62384730472b8e5639d2420c8411cd2238472f48418e5639ca41ec83d1cce238472e483d8e5639c22bec57d11c637c22bec6eb1bfd15e62bc88e31bdd15e63758dfc8aef15dc4718dea8aef1bac6fc45438a8615dc22d8d168aef2404692454391e634ca29cc5390a86116c68a45439202348a29cc8f31a6114b6296853908b6344a29cc9011a4114b64798d2e8a5714ac296845b1a2114b64808d1e8a5723cc696444b889614ac48c8cdc8a57240c675451d8afa147448c8cda8a3b240c67444eb8af213ac48c8cd889d7240c67344d98aee136448c8cd689b3240c67244c7898e150c05e8bed0a59131e1e48c18887710ec29c852b0a3a2faa21dc3c9182d106e27588a10836136421d84c71215181e303803b13e920ce47a86f70e9a1bb2350cdd71baa1a846ea84431bad1a8645d8a0088b31a8422c89f68fbf1e144ff87890f161e1c41e87f906ba184c419883b10811a76022811f00a604b44fa836911761a723d7c7af13f9169e2c985a681270d8c04987de829b0dd40d4816f0299244e163816104bd21ae6d68daf08c2244a3f0c7f910d51dbe000880f0ffe1f823b6c76f0eda24a2037c36300ea01ba4d2c37508da055c0a6493986c602d4049806e8e4715b43914937870e15b432d8a6d0ab9199e1b086668e5b0dd439647b786c6025c037460b8982182a36bc9fd02d61eda36ac93712721b5c36a438986c601dc1c4806e8cc30dd40d38171029917f61b1865c886f0d8c2fe400980121982199c331066610dc4ff4355869e0d5423d89fe93470b242f449a187be29ec1f0489981920d8c04a8389042622624cfc6890e8e117a4cdc3e3146a0f724ccc8a7155a22ba0e0c2b514b60ae20dfc9f9037e292c0e049978ab62a1c2ab49958aba29b42ab40b386f202ca3bfc77f13f91dee3bd89fc8efb1df44fe47798ef227f21d8c3b11401264e00087e0905f0ea44ed45d1905e27fa1d5c3ab0ba103f607e89f48d331a644fa46978d2e27d234dc69b13e9198e1bc86629107220c5004881910228022f1c8cf0bc50c5600083148bc317844ff4839907227fa41bc83713fd11961ba814c875f0ebc50043b3876628021dac3b514010ee61dc8a00873b0e7423243b7876e2802387c38d0e1d26461b1806e81ef03dc4fa40f981f227d207dc0fb13e903fe07f89f480530d8401441df83be27ea1a4c005069106461c681908a630e9c29841db83b627ea0e2c1c513f125560df89f880c3000c03041bb837627e2394c1c113f1070e0e189f88ddb0dd4376426b84d627f2136c26d13f909a613489fc84df09bc4fe46c98e5227e2363c3ab13cd1b1600489ea8227044c4fb4111822227da361c6c513ed18ce1b186328d7f1b244fb45d98d7e27da292c6c713ed13b636189f6882b00242ec40bd8a4a02f45e58bcd17862f0411d84ed017a2f2c11d8bc117862f3436989f7175a2ec45cd841516fe03545c044ed93ea04944fb8bab17622e6c20a83ad96fe1a1c5c040bd92aa13b45d68bab075a13b45d5899112aa02f420a8b9d170613ac450841b09b210ec48584c7162a289458b499189da2eac4aa89f5172e2e6c05e8414875b2e545cd83ad082902f65bf80bd1701262617782be837b06f44fc4987917219dc254498581a2032c1a1498393ea))) (q (q (ReplayFast.packedGroup 6 0x27064a489c0908325244204a0b96ba282a504cb5d141115e635085788afb1a846e9857c97432d747054b9f96ba3832337c66f0ce60d125cec2ef13452e6e33e887111492e6619883d8809b06f402681c29727069c0d5834297232804192842d07060ec25c7c17504dd2e3615d8a45057906ce0d981b506852e2e4fc850d037a00e401e861a97131d8c6524b8792ba258450740ff86ba2a5c3fc892e81fb03fc51080fc90c3217c4308344970b14640b881d8970705141a34b7d83b629740f14b7b93f200e416c8a3696f335741bb8d5e87f3325c1488c9887e30fc41fc8a0c96ef0d2c1a8834296eb28040408581075d2dce16481c096e32f0c3698bc0879f28046c28721079d09a64fe859d02ea09a25b7ca9711ce1cba5b6c1ad16d70bb415d4b6985de02e415c4b678836160c61a853696cb232c4584a2b93ea03ec51580fe96c705845b146db93ea00e422086da96c700e428681c696b718c44d986b116b52d86204894e96b3031c16485c9038127263da808113e9002e2c189c916c230cc5af8b5900152d86263800a96bf2c7c60f4b5d9c0223f4701458397ca058c5f3441b96ba106c303858296bb27e42c1803d08352d6e75184f696b3103405e4b578cfa19343194b5582c206f24c6c98f131a24a2534c1e714d11136226842685fb27dc4fe864705fa1ddc30a85ee95ef02e457b4b5396422b3c1a34b51939a23dc4ce4b4f865e2d361f3899a96972f0c0928bc096732ce44984b49885e109a5a3c67d0d020d122f5c3450ece1c142f54aeb95d627f25a2c8ed13392a8e36182550bb11b46551869a8d9f1b3c3688a0e968727fc47b8975139a1fe4499832b1071021e043863f0ca920264fb835d0c2620225a0c9f70d96191c3614b3f8a3213e22fec64d0bf92cf64018934917f06b417982b68887110c45f8a00967727dc309862c8d2f00c4014427b84fe09ec34b462d93ee194c3164b39862224a259bc589166b15842af4b3385e627da598c9fd139a2b5a3c1c6530f052cbe2ca855e96030bb45804b2d9c8639143218e251c591f8e3f1899292d70e041b247ef8fde25aa0fecc4703fa3122595cc970f2232622bdcc350a5510ee284857b07550f3e6c68da11b6d08ee1e7823b08752ca603e8a34964f34f46a84b25988e1cd46244b2381fa011407c4b21940201f41f58654963f311c0f78c4887fb36b41fe8dae963b27e41a38a3500662b4a57dcafb13fd2c6e70c8e2c963327dc04c8110850f01ec1438260962f31b463a4b1582c20962589c56f0abd2c4608f89f6961f325c3c98c988f4736b43d18dae860704e41a3421f8efa0c0c3bb421d843a087c1a142138422084c1a14b0d8de60d1257cccfb065233f225ec4bd15f12c2e16882c514192c262db80fa8f17273c32984ef06061df23c2c7850f152b5e4fe878715ad04f65e18bc1026e04f41a34b07960e27da298c1fb0a611fde1ae85d30fee221a583c2f302211e2e3c58a0e960b36946dd4b0385e62c060d682b295ff257c4b28a0e95fb38747188e4295f7200c4ba883895f312ec5064af7859a1e0257ac78906b92bce3c4866295e30bd45064aef98ea322a576c63b0c652bae3c4864b0ef929661598a5905710c1e18383050efd19264fb86cb0c921b0a574c21515cf15cc2aa4ae593ea18fc3de869895c70b1417285e695c327f42ce817512952a6654c89fc81830304062834295bf1ec455a87aa95bb22d445e86ae8fa71f4c2e84adb92de25744ac47e98fd21dba56cc50500720d9a135c26b14a609b256bc7030efd2b5611081f6866f0cdc19d895295a727e44aa8a4d03892b3e500832307ce0ee2564c9f9028628d44aa46598b2e1962138c9fd04ee05ac1384ac5833e0d0a560c09b0132176255dc4550176109a55cc2ed057d2ad638a871106892abe236846b068500b601686da955b05540b8846494ab27d40608a5495530da453b836c954b27f413c809104d51cb6388872c953b23a4475834495371ec438b87aa9533191c3c486e78dce2ac43be4a7b91d229ea0fbc0c7143907c60f881f70bc92a5e49d893d06b92a5604389f4951b28041928491093202bc3064a8b93f207ac544c037037d2a0e51883b684e327f41378a3904e129f638b896312b529ee3f3876e92f311c44bc46db93ea0b6436d4a79939a27f23f8c1610a1a0c942f88a8b091d0c9e500832712ce12e43f8896a94e70c6418a4a6f805a03140cb802894d305740e14a67940215cc03c83b094cb1eac1108a5f8f9627f252dc227044a0d0a52ac9f505b201d407c4a4f863a0c52524c1e703d61792523c31b0686055c23b8225148705bc2324a3f890211fc1a14a3793f214340b081bb8376295c0de4a3583ce07ac1a34a3381020ec2517c0d308aa109a512c3250a1a0d9a511c477143f15b42af4a1d85da0b340ca82be943727e401b81eb0e511a3e38b868e943327e416c81550379277e01781b10051277633d8632938f0d5c1ac834293631ff44c949a99176110c50049a7917622e44fa850500720da24bfcdbb1b7a1c846d08d831b1925a603e80fc9233385471445779c0e376c2bb490b9b66371a481cd891b3924066b18d7891eb34e46a648f3920623ca470cc9d1961237e64e8cb691bb1cc464348c398e2321a450cc71191914de29b8c6287930f2461f488d984a30fa2a8c3c9187114ae6128c3889b3) (ReplayFast.packedGroup 6 0x64c55649df86a6277a346c8f711fa1a32235c46b0662293a4ddc585137517ae0e885ea99cf20fc41a88490b052516269894496fb2df44fd443b887e10ea672c7450de61c443764a7b90ae29ea25cc32909712236479888c99c7194421b4ce1917219ac455496992d227d266fc9f7011a045a65bc741196d337635786d50f72175a66dc81d10360d1208cc9f7023229040894cd98b8e155266bc7d5062933566e6857899a723f447b855499a314441d54ccf81b20d0a666c9f90c0a2eea37bc6f70dd9332e0c78851100231f2664c555132232f2663c4930932058c28786c8965f08845974cc58b9230b265fc5eb068932f623a84770685288e50f8a2308ea0d0a300c601080532de31d87948bd707240c6873f0bd532ce06480cf068528a64fb811714520462658c6a11411242e21c8a0c86ff242c1bf8a0c995f05542c34cab91722802654c8b91155329e02e806304b9327e4fa807b0201327640788151911326e472897514f92e866db86eb9742372c3754c95988e07fc6244c9382521b4c4fb426b84d627f2615c06b0116097254fc06700da0972543c9f50bae2a7c34f454b8e2e1ed464487aa852b2a1c6388295095227fa1d7c7cb0f550a5654385350a960ebc14a82c913ea323463743af91b601cc03683af18560972646c81313fd0a562a58535052a056446d825d01160ebc4fa8101018616921d7c9a91172280419283ae99131d4c3a88344990f008400f8bc3178204f409489f516e227da637cc71114e22e46374c6590262344452467980ce319214ac679150e31c414a88db095227fa14ac54b190e116429a882504b2096c036829d052a045c46889fe990f19e45438c711156236c2a5853504b22a1c63888ab059227d445c8387140119e629a854b104a2a1c63886790a6a152c4128a8718e201b4034825905920a7414a89f50cd6321a33cc25f0f2e096c4fa80670cf219ac14a8c87822e11644ff8c85902630b21bfcd5d06fe357a3f2ca9d0fca264a63ec80b0fce264a485cd5f06f635722bbc90b0aed31c642e8c7098e7036c638c387140131be1c38a0098cb01b412d455b8aaa2a142ad4c638d161a243b34c6193ee23442ec4c5b8e3623ec4a74c5991a2313e45c88b08bbb27fc40185dc838b27e40e28a270385313609286d913e9312e4fb82ef022d12264ba8488988b19c431b87410f29310e0ce81a1068503f607e89f498830e1c500885d130d12f625e813502761f6261fc147068d30ee12c806904bd30e64fe8c81124230de6458ca0975f27d45cb8bae95fb21045cf8afc9557390c42045fb935227d401c8a8288f711ec55585fa986300cc617c1eb038d30b64578aab11491b7613b86dc818b15cc2af402d93ea10bc4fa80c5005930ae16489f49853218c43383448f2b219c32886328f1f325c64c878f0f2a283a60dc1b5001a0d4c0178c1a984f00bc1b34917994e245c6408c8a984b0e1c2cb87c098470aec51e82b2983b033c0144c1b86861f5c0144c198c0a100a60bc45911a200fa60acb2b161e0d72609c859182322e44534c0f81923022606c2b11959133e71c8e3b108e133a605c9f9059a25521b4c36b14ea0da230bc3fb0b59081e4d488b90c2e2802102c205040e2832604c09513212f7605a80b7068525162688347128a2f72603c43d141925360a1894d068d30165cf8e1c98070c7c1a34c0194ea0ed25ffcbf713192ff6345868906892fee5008323145928ee0888a3b02252fe63aa89cf13392fde229899a945b28041dc8a2d07652fd63e5877697e726a44534bf193ee2fbe04c83de97db02644fb4a958f6618fc34c408381062a525f5c749135e26725f4c755139a26725f3c00307ee0d1a5f2c03903792f8e194840497c300d45154bdf82b209625eec00306b92f6e192880497b320044c94bd788f6232c40a88c883bf27ec0ef8a2903c12f5616c825897a705642484bd186521f9c1d84bcf806a0d1a5e6c8e713962672588c6770d062c444fa419f8132044a0b4c169033e11925e5c3b5077201e418c83429033280440c807f0769117622e805f02212f1e5e3803f027e0d1a5e4cd491ad234d447a4bc793ee04740478116950703e403380fa900f0e1418c8a83112914963658806815706f4055895489db27dc2768aa70a492f1612c80ad04b92efe18f836e824304840918a0c977b052c1a34bbb93f21bf44b186c89773204c4a44389812e0e22372c56d0dc9012e02589fe976f13fc2f84bb58642123a5d9c9f902c22ec601881a103792ebe11d84fd16962eaa5d4c56f165d2e9e1b28a7f06d92d765008b5d075d2dd6500808116ea16045aeca810761281e5008387138715cc1d8494991a21a0c45244079352116420388ae8b070e341ae440d8b0630d44fd89f918422c7c2068c3d18a1238e4a488e28d431a84503457796ba1a842bb483d929220f2375c6a10dd523ce2c189c288b72be4479441b8b062be420d845b1aa514b657c852c90db160c20d886d196d14e657c853893cf2be44f344c78b06131a5d2c58308190f2620d8583079102f62c180bc91bb160c20d88dc909b160c20d884c89b3106c2c18af909b235e22a8c41b0b0615425d1c41b0b0621b465845378b06106c29b45298b06106c29444fd8b06106c27e423b8b06106c11d47318b06106c3988c8c93b3002c4ec4a179292285a2b8c9490ae1)) (q (ReplayFast.packedGroup 6 0x31c34285a7135227fc557c8d10b33204c4544289851228322c6c58d0b32342a2d3c5a7017e030c55782a706361f5c33089fa8b4f37d406382a701860ac405f8aaf0b4e02e44fb89ff17720e2c42c8a3291bf237c2754df5817e030c55782a70cc227ea6f9c9f9007237ba6f8c04b03b137be4fc81571bdb14340de4d3982b234e26f5c96312ad37a60a580dd068d379e3e58a9b8e7a2a6a029c07300a630fa6f2c86f15bd378e3268dca922f14341b2477582c234e2148c2911d16275c74642918eea27f20f9cc91122d07c60f881f302150a36148828d068d378610a89e29bbf066c4fd4b0d8c0a2c3262fc1571485317662e821718bd2e264fe8c83191e2e226eec56d071e15526edc3991bb3165c6d14dd78b8a0e3c3724da39b46154a528c49914a212526eac12d0225014602883469ba711dc23a86869ba3165c6d44dcf8706172432c4dcd980a38c26e5c80f102a0d126e4c46f0cb7165c32d437188820dc26e3c32508092b160d28ac49b8b238422d4607864a371201ec607007a27e26e2c56d09311ede1a187d70b4a1eda6e0c03d0d310dc601a83708aef240c2bb4a3987c228e41f14dbf8bca0e1c1dd4b7588822dd25d7c15d0e512e0606a89f7175a2d2c2944993868a30a44c94b7f8b2e252a27ec15902990eb606a84fd175d03565bf8b81075a03544fb4d3798ee322c69b46ff8b2e1bfa6dac3c11331348e04c8d229b671f0c6aa4db18ada11bc3728a6b0ab92bf666a8afc9b570d0c04b83d89b5311bc2e283991625368e5478558910311bc4f148439402210c561888089fb13f411d8b711759367e32988869b3b06b455c481994020e1c2b9807f10320fac53a83b28ddb1c6c3764abd925e2af4498441f858e085420f4045808a014c1b54b7594020c945ba4c578d3e175c543803d05ba06f2449c42918ad160e1fb88930b0510de04d8099086e27f26cdcd5d106a357a6cbc4eb194232d26cacd5d19ce357a6c5c9f9006e255402880410225103e17089a9081e12a26c4c0b1068d361e1c38d769b03055c5bb429d93f20a742d985bd040a25526bdc6eb1c3135e65a38c6495030f6454083da8bd30b1c2f44d778bca2d3c1ef808f068d35d61048b8c976b27e41638161122601340e18c3b01621f645da83469ae7055c2484d71876201ac1dc417382e62692275ccc109d5116e660845a8a3b330428e49e599822792225ccc10895136666084d89adf15b42348498961327d40558b0898b319ac62c432786760c4c19345838b060d1a6b2c9a91026188c4cc89f510b211045004d6391ee35864ba8958814b029405181c29ab70bb41594d5981a201240144b2987720ed418f8b288ad3158c2b48d0a9aa715a41d54d4f8b8e28f26a6c5a50aad352e4fb809918950e2e1c5885d1401351e1f1806507b1109e2168383084d35161638ab884b30584163821300f209626a1c6690f661eaa037c21b074202540374d4182be130424b4b17994a245c4908b169a7723c43474183830a060c24b4d398b020962484c50f121223f42484a3d96da28f45804739988e1ce462448499aba21246af4d378ec632822b5c56b07552b2e4948acb1255251671c8e3b128e2512699c9ab179934c64d48ad89a5f00141ae4d2d953e327a695c9fd05de09b405382669a53101427f8d249a4f020c34c4d25815e1262691c2ef04cd34861638c3a9a2f06bc312474f903a345a3a6c74d0e9e0d1268fc9f5059234764fa811d193d301e2238c069a371c143764d1989ba10244fc89fb058e07025a8c74316a1345e3408b9e9987204c2314cc199860b7466040bd817a30d461e4d159aea35cc1c5885d1401251671c89451c75344e4ba89fe9a2319c422f4a5f85e20afc15b820914bd343e3298aa2977727e43d88bba9a1b13fc18d83668cff27d42208039121919ee33d867f0689342e0f681e91419342631c86329a0f2a7c6158ca7016534164ac8ab3129d340e2e581ad057d34064fb8455007d33fe2168325009d33f62228cbd08c930461e08c1099f70e1c6388c111401274e4e986c499f3275c2c9892899ef0e1c08583e099eb0b842fc88a49573082455c4cf38f9619a43614cf188121f2c677c6690f5533b616487d70569027604e89f4999f00f42014c7d871621645004667831e199a62bc4311419315616480c7056918b64fb88d70c5907ee06988be83e707cc0fd85e4973f219446688a48ccf13743334a31992e0a3464c43b794020edc51883b894e30ad452082ba93c715bc2ad49db93c6276c64b8c99191e320c5388c8095f332f42b6899485d31a6c174869894170b24504c215057d19860ac8660923727dc1cb8455027e246a350c6a1141515f62be8a0a8a5b15f450444eb89d614b2263c4c718a902f605e8c5694172e7c5054543973e387a29cc53915f2150c6a34a658a72350a3e1c5391a8115e66e785788d0f035c667466d81aa19b44fb42e181aa1a1c4fb42dd85ba27e417087c313e91a1606a868513ed1d2e3a587170f6229923f2c7f50fc924160e78c7c8d67074448287dd0652264a185c30b0ffe1acc558893299d721645f54ccb839e332a620c399188128ce500858114652f8e3f38be282d3053c0b44a6994d227e25b1c2d916c52e160d48b848f171e2c4fe47e991d21fa2674c4ff0a1a143c4fc871710f92b562e48ad493bb1d1c31d89dc955b) (ReplayFast.packedGroup 6 0x39663fc8e589d7f24ec3fc893298bf064c62f4ebd844217246d14a3b81320bec51d40ff8462088c11780fe9d77134424c4eb990263aba16bc1e905ad150e2a18e309d6f132c24c4eb5807a1a6225ac04b0969377665e8ddc9ccb1cfc7324495892a2a3c2474845997a2112660cd5d1abe21246604eb38c2613b213ac2750d312a062298a809d6316242ab4ea393f630d458f8ea297932f246be4ead98721d8c6504ded946a2b4a1f9cdad1b5e0fcc1fd8a0c865727e401c8dec86230cac188447f842a120423f8eac827304e425e44a18a1e29421c6c38d068d127e250849f09823a1a173c2e7057932e665c851c951327e41028a891c5115ae2d884310ad5351e23487d91c1530fe01c8e529733164c1a185a5173101566a38055187d31466288c669d5f254c566894e9b570e5c6d547078ae61c1a756c68705693aae2868e0a9d5318ec74e4d679ace35f2753c039181539b67368b7b13f53a9610785970dd12fce7298bf306cd3a8e29587649d43086410d83429d3f19c46084e9d8e822d5a5cec0b9173930263a0845e840b36b46d78e2907f60fcc102494b82de252a387ce711c751bee381893d0df61e1c3874a4b930a302212dc25b1496097274dc76518ed3a66484895292e309ac09f86dc928f1d9446145839b5a36bc1fe8582907b1c0c4a3872e8d7f191c35f46b1907a25c4358490191ea36544804e979a7e35422c1c8970b053a566d081819ace35f46c6417d82fa06040e14e93806206fa747c9f9058e06540e24e6d93ea39b4747898713fd3a46710800518293a3e4fa89f91cda27ec16389ff11721efc25489f70cda1e02746cbb3197930e663b8c38976727e41638bb29d17001444e4e83980a39e47414bb1976227e26fac031037930e66408c39191637d2744c9ab133932d665a84ea93231d9463b8c8a80e301c44c84e8787c6351c5de4d2b813234aa742cb9513ea27dc5d58b7111b93a0e7188e4310822d6a098c13114193a0604c897c8dd323f447b86e89cff16242b285588ad70b6c2b54a278d0e0afa1b6c36f144e0db25c3c961170e1abc4e289309cfb15bc0b0850d197a124273dc8fd11ca39de2868df89ceb083c5bf4e73819602540884e6d9cda39cc4fc819513f539ce4fc89fb1c570b1c10a8e2a9ce3134426983469cdf114c1ec4e6d93fe27d43df89f69cd732f44f14e6997fa330a733cd0b05af0b5c4aa4e658e0a1bda4efc08f14511c0602480b713bd1bc633d83450c2a100a181c13306051bb637887010dd9317e1128c5e9cc718843074e61935e2d425e9c8cb102622ba16fc2df088e15aa4dbc56f17a526d64db89b5141d27761a2864f8c9e27725f5c8f713962faa72fc8f51201397606380b905c231944fb4e5b84821d9a72cc83f1c1d395e129835c9cab1cfc3a083449ca710cc1b34e51947627da702c7dd1c09393e1c78db089d313a433b84e90cda1394727866b09d1393e4fb88bf13f513a645c84e8906309c44184e4982b21192691cd2313f91fd63fa87e295770e642198aba89d339244ff8e4f042a392442c84e89c9f216425444e989c227ec27384e909ca146c28a8e5105e60e6459b85ff1c9e28ba728c9f70f7e27fa71ec6391c79393e16088928b570e642d54e4d85ca0b0415d4e49842a138427289e299f70e6467d4a7d91ca29f2713cab11c4d391e46888ac9c7b389c404427584ea175a71bc1d502211ebe09f87ae9c6b11142a94e2f91721a62684c6511a1138ae17985fe93631f9c4d84e2987fa0d1c1fbcdad07ee36ba699c8531a65236646c86c496cb213c5b24e27844608bc70f4809968220225f3cdad1b5e0ff45f387a28c7307941168e1e8bfb18e42fe43118622383a711c2dd0f6a02c235fc22f045a149435f8aa11681388664b828d1931180630884090c020d1270fca9712661cbc3fc8e1d8e060d726ffc9d509112cd6381872e95cf0e3c573437986f20d723dfc81318b11ee66ff85d68b171efc3dc8a0e8087162c59a402b8056010a70bccb313ed38566d683f31b5d384e4a08943141d382670483449c1f27fc2d18aa1107134563a085fc998320fc1ae4c7f909e232c4564c6b808a0d1a62ec453125e2ac419949b393661ac25d1c8b9109e2e8a2b0c5610ace28325d1c66b119a22b25b3c84f119a338206acc5d01aa2d9a480cd151201106e62e80d51982106a436c0d518ba21b24f7cd1513dd1bbe68a86ee879303541e448dd81aa317446e484d81aa3174426455181aa15424ecc0d518ba2e8a29bc0d518ba14da294c0d50a5108ee06a823a8ecb31743b2473198ba0354398463198ba2762005cc5d001631ac63f4291852218c2358c2910d6135f668a8d7c98d331746344c6798ba319a6bfcd151afd383601e872703790b4e16981e9038537066e0836e96cb204c5b24e0b82c215bc24d473b8e761b0a704c7671c0f1c144944e0593fe235c441c6150ba10c4e2b085890ab909ee13d85d306ba0c4c4414043808600a2535c55d14d615526e0c4431b812bd63c38af49c0722e4700c677114d37fe22183669bfb055c2324dfb806235626fcc1610ade12420b3c16708c92d9645c867716c937de33b87aa8c9327dc33488d70c92202226ccc5d1a2a03546a484d896b70a444e08b5a84bf1d8c64040b193f2056c0e280b104bd37d66518c6d11852f96287896317ca27e22d3c0b913ee)))) (q (q (ReplayFast.packedGroup 6 0x2b0c6fc4e8591fa253a2b2c5651d612ac64998ab1125d399e4fe89d51de535ae73184b489b7136c28689f8991b10242b583448f371e6c4a74c1b91ca378a5c0c9f705e6342258ec7a9129d2b0e42b885b08121e6226dcd13020a39b442b84db10b610244fc89ff14ba204c3cc8df894bb215c42d8a5988123ae24c7c039086603ea373c6e713f91e3604d878d0ef9136e26d846f0ade39b442e89fb10b215742c4851b0a2a29744fc84e909ce27d456c8039087a111c7338a0c8ff727d45cb8b808fd7263c4a745218036148235fccd50d41148600c801d1639135e6b589ee89ab1fec4fb449f91961742198cb9513ea27dc5d58e8516e2073218ac66d0d7d07366e289210525072e23485930aad05f614988dd1d4d04164fd8a591cda213c42e8ac310b232344fc85c914da16cc16384e5031206544fe850d02c22ecc5bd8a370fd6070c545817d05a627d40e581cd1836179c4ff82e10ade204c06d862308b227dc65984751d56155c24f851f0b1214845068e7b127e135c19884d5062a0fbc0a4835f07c204141ce4c8d8b9227e416381951cee14345d98b7b197a070c4fa81cd0bce03244fb89ff191a188a773c23b075a2eb43118b969d4f24846e24e9983ce2de252cc9fb1dcd070e4fc82c703851dfe75389f88eef3a644a742d58eee0b543bf43078456032452c42d585aa0c1a0e1c1610385242605089089e1f0d3c55d4f0d83ae1e8a186c30d0ba12d562e482c708fd01c60388342967336341bf8d6689ef0b645aa430792622ce4183835c85230a4427b4f0b8f6637da784c5970b4a157a3e9c04b0fa53c1e2228ea89e0b177c5f4435786ae108c2228d029e0722e47234f018c7e27d2215c42b08991fee46b87fa9dfb0e6477e4eff8c9a176277ec45514811d76341875c9df70854754c0b91d513be61c38ae89aeb0bb46ba4b2b9656227277bca651aa915e66dc85789273089c49c4ef591a6274a769c9ab19f92fbe2b983870c8129062cb8bee883f068c20f8a411db9391e3358e469d5b085432b4e65888a0b3415f494b93fa165c112894a9c4f02ac1a34a9d8d161a245fe8a9d0fcf1f9c5ec454f8e7a2bd43b545278a4e153a6f1ce2701fd318617d809908aa1eba573c9f71bc6318221ac215058e32cc21a4657870e195a548cae7152239924d8c8ef13613aa6166819508693a7e11d852a9ce735ac3db4dd187323742732c38f0cad2dae0ca8b6a9cb300e421980f89c5711142ff425d8ae6020412e4e0d8e7a350a6e8c5930aa5364e0ca8edc9b2306547154d7f9da6266a67ec8e717d1331e4ea8803159532ee6368c7511423ab2634cda71b75319e04c8a28852731b44268dc504be2762144cc9719320a4c1444c53939e2d12300c67303161802594ca0108822ca260dc017002633f235fc6bf13ed096600a800d04b11f960c58e9e8ddb23ec3a286ec8cc3063c0e787e488db11b4108866093cb00440078c1a8a73279429c444b889614e24f3c9e513cd14be22589e685230a4429745278522149a4f7cd7f13dd275e6bf8d928f6f35fc6c844c7898e31a205ec0bd18d1147665d851c8b3f314c63342ab93ae167c4fe429d85560a7213dc27b1401087610e87b698bb142c66347f98ff227fa198c33118b9345672c89fe9a1339cc4fb4cf390aa342262fc8590f7d26c642889b096ff2dfc4fe42d385a627e2289c5131c1930e61078dd0970b33cc4fb46678316199a482c18f12091ace0e786b2900f201c50049f390b63aa22d8c47718bd0b8e2d882e28ad723ac732447d8a2215aa05ac6371a2901be05a806e82d311f40b4472d970a27ea235c75111d61c143964385870a11aa259c04b0965186602589f30c3121b64368c389bd3022c6f448e18066047c0f5804700c1116e470845a899b132c26685b69de71c145fa4ef180ea24e2777c2d91629384e7098e3a97eb27f43298bf49ddb15bc2aa4dfb86a237ea049c079012538de3828dfe943327e40c98a1895db1944576496b93fa27dc17d80991c6e2dfa044c03712d501c604480709a8b06546a24eeb832e064c1a149d993b2116a763c9fd0b2e09b26fdc1971bf50dae1b589f48e1f1c3c71c4dc19026253a137c26700c609ba1b5cdc106d534de65088de90db3b1c69b462f8c5e34ca275c86d09d53ba611082ef0bfd2a5654a89f48e7f27f4382873f0ef538162b78cbd0aa935d61638d749683232c57d4aa393fe200c70247fb93ee194c4ea8b410d862a8c54b8abd12661c0c3fd85249dcf27e40ca8edd02c207347474ee58b2e20c2771c6710cea0d12770c24906893b7e2b6855a990b232c6424edd858e085415d4b158ade2c526f9ccbd1bf135f63b288a091c323743b188e099bb33744fa4ccb824a046a510c81b19951ca60e18a210e5110362068c669ad335a46be4d819b02286a0cec9f9059a06746f94edb8d12336a763cec71941015602a83e29db32ddc34b4ed7865e266a76ac9f90a1a0b3461f8df316ed3b4e19783469da32f0c0968bc09d9f23dc4a74e9f83923a7a285c499149a124a171c50b0ace0b8a21ac2f3057d0b8e21a82e3075539be737892e826304bc0984ad795322b5c1ae4ecd954e0f52765c9d7139a3b261cc8da29d8f2484641488991ca255a269ce391c761c3426984d111113b1606480cf1966055c67e4ec3947627da760c09716ed1fe63fc83111265) (q (ReplayFast.packedGroup 6 0xf4255403b93ea00ec2564b878f662efa566cc6113f925c64b889fc953b2b345c34359909e2a721abc35906ad10d60ca84348f731ee44fa4cf18eaa33c25d4c20f17511cc62048f168a6f14dc39846f9831a1be268bc5371e75314e4328c528c03063c3004aa383162a8a675cf5514012fae77989fa931f263c4fa4425884a27da576ce5913e9215642a8aec96af1f2c7064a5590a62faa28fcd130a3d24e61ca8938944721c45ab47939e3227e235bc2f10d6d082e239820a851b1e4c146420d841a3bc2327c8550c9d286603f8c009247007400c813a8833008c00f813a812f108404b82091bb5102e68b8dc0812f165c675834b06a2082421084190846102c4ff8c5f1402025c62f80131402288a04bc343012e248a205c34f13fe207c4fd8f5d13f2358c287834b06a2102c4fa803913ea27e450c8a5506853dc6500831f07ce0eda675c42308261064104859713f627dc17d80990222012c6338ceb101a3c7402f813f156e0d1a004c8d312e600227b7c50f1e413a0674089f698cf319c4fb4d01946a1ca2675c9f705f634022c7c59b0b1e342a51cc5e5147126fe4df8c2519d62802680c9f7013234027b5c1611ed53db640989fe9ed714342f841bb837627e209cc139140136260f080411b113cae50083250ed13b8640989fe85730b743da82b88fb7160418e87da86030c047704e238646142a0c8c27703ce06425dfc7b51c463caa0a3ca01063e2efc0a383b69ed328041928a32897b30ac081413986320ec2099c4bd027204cc3ec4969823a25a27b3ca01085e01dc1d84aa393fe25d455143698a0a0da27b2c31d09253d8e5008573071e0ec2032c08b00ca09ca7b0c97511ca34127afc03506c93d7647b8f488083078402081d89eb71a0c7acc8d101b53d5e4ba8c631b813c86790895294af02dc0edca5703b53d5603f83eb07693d4e0bb81d89ea3258c01c89f89e7301dc6074ef5888a32cc5814cd799ae0d0a49cc077127125ee3e5897b1de923263348f390c0a232279ccf391b9621bc3784ebd87323af27a7c81f1c8e27fa7a6c9fd0f0a1cf43734f4b90ce32127a4c9751e8f204c6824f458412069c0ac8a429e87116422a88a897a311045e84f41842a15cc5e24b2b82fa2cac6e24b578eb22d5a79fc45310060f7279ec9f70246114408b45f5868e0c842fa4f3b8e6232d26dcc45911960f7a375cdb90dd53ce66e58948956f09dc55b4f37935212a2648c3251a51300e4fb8bdd0686012408d436b8d4a0daa053c9fb068e28d405381de84b701fc648825a91b726a450085e518020ee446d8c029e6b27ec51a834702da077a799c17505f609ca798c04b0ba13cbe5dc871b0e3a17e2796c0a50bc91dbe2ef83450bf21dba795ca8b068d3ca642c898680d301a46484f2780fa03f2594ca4916513c660cc8f189e4b01dc07e4eb587620d9c0418eb49e4735c44024bcd935a21945e645e38f9a178a3edc1610fb53c8656889509e3f164c51f899480d70b74166869880bb01ac02e83de80bf01cc02f83de9b6b336c6da4c01940230041d94c919402022c6008f1a8ef723cc4fd8c35187a1dea08ccc751712324458b40679e3e0464039806707653c7e02e80650765175e4fa863f1172175a78ec9ff1196204c40185d09e37022c03483b29bd70f146f54f198a0229a21ddc32507753c5e3ee86f09e2b27e44fa803915062b22436c9f7011e268403981128e630eb44798c3d18a231dc398886d04bd0b5e16b89f896b721045ad4e1392c625424efc9f7023a277a4eccc8313b12f567098e388e531ca44fc407580ea2f52789c3231469379e4fb8bad169615420fecde7032a27e209dcc47189227ec0fe813a8d6f026c35b811080a32b4c05580509c5717945164cbb89ba256a5d7c3df08b2174227bc4f713f1091e4fc85e514922eba119c247046629c25b4c5c715d11d96164820916d119fe4fa808105b219fa275c4a9115e203c5fe425f875a23cc61e8c510a561d9465d8c6d109a13ac12f88de982b16542ab44c182be130424944fd982a13f25eac16117a902a642e88591bf1028e05480a30929349669284909a37083c4fe46f98bbe346a2a7c6f90a9d0a3e1798e2a816f0bc41474029816e00a2788c6831bcd3b4e3e5875519dd341e42c8ed295e31bbc4f845af841e09aa16fc5af05bd23a61728af08fcf23a43f34bf593fa32245fa4b0b8ca627f236ecb0b057d13f636e8d07068d082e10584fc99df1ed46774e9585f627f20fac1ad0b9613e209dc1f5068d04d609a813b068d36de3758e951b6d34ce3a48d329de70bec2f94cb78d1232da772cdcb08c527762d489dc994306c465040cd815203340ef428f82ee0762145c28f05160d1a55bc16b04e52ab610c8aac8ef715ec5af8c50873b048c1ce47798ef21dec55b89fc9a0f01ec6834eb19026326a753c591141937e610785970aad35764fe859502ea099a5c7c9fd0b2a2e3a61bcee513f9140e61b8cb485bf140c16f457b911a15ec2cf4d4d841e15bc27e8cde884b1f2c2124cdf8b2e35324f5c5c7017227aa60ac277182932860d48342982b057c3cb49eb835a0bcc505484993ee047466f4105820a204c4ff483f9a9227fc4f689eb1aba357c4248d55107e1f0c60a84db99421472146c7911a5e0a32082ce6d09b6344c08289ff09ca29744fc850d1a26041473684db09ca) (ReplayFast.packedGroup 6 0x3b7c0138325017227d40648025055a0a8c14f80a5054e0ac4004815313ee3b7c0648f5d0b860ab40048f5d14fe207c15381bd1c92027c27d40a593f214344ba80e913f21434192881f1bde37f401b835f014a17941d740e98686170c00080e90822316c1a289fb19ea17e42b68637086e29a422c8b011b1617921d7c56d19f60ee20f8c9fb0bca0104023851b03e22df20dec97514f9009e0a989f701a602e44fa80c90012207c15882ad054e1a141b38a01064a16044f18027037a27fc7ae8a7f0b8639240ac81770be2126c473893f12ea24c453c89fa837b009c14f8685054e0ab4158800902a627dc069881f017227d41b38a0113c6160419289f90a1a3dac0b089130936013447381bd127e37a41af83b701d232cc72489fb02ee29e439789fe804f0a7c34282a7055a0ac4004815313ee034c40f80b913ea0d9c50089e301920a8c1d789ff0b863d744fc80270ee90ebe23689fa86cf22e460988a710ba3bb20a9c9ff06ce002440f8685084623447ad8949115231f44d4815306de170c02c8f2a86df3cbc5eb416394d229242f2803715a5054e4ff88d10d0a002440f842306ce22a44d4894910de0ab4153829f06ea17e44ff8615173610442f0855f1eb628040b183751eb62804192894918fa2e6c55a83af11921bc44fe89f5007a054c590836e8abf0dd46f7803d0e610dbe41a8ba686cf0a9c15889e2866727dc0238dd482c71ec44e48d38826f31cc06d86e51401009e4fd81eb15a6009c39b40878ada176a004c5ff14021604004404f89fe2cfa004c5ff140200244fb80d3017227d44ff838705620a9c40985550bb6334c4ba8f9113fa157c15580c9019e1a141928ce9009e110c20788a90ee621bc2048bd7010e204c437840912b62f5c46285e30eaa1ed4758896512be1eac20286070f8a058c50786f9128617e449986051056100a043c9f9010e05dc4c6893108a63aec0ab8cd6810f0a9c15885ff140200244fb89ff070e334c67482ad0abe0aac7628a730666058475d404f93fe00244fb85ff14020e1c15882a719a633a4192855f055a0a7c1dc8d71159e0f1c5278805009e3ac41a389f9014a3b12004c5ff14020ac415380090ada156a004c9ff102627ec14f82a7055a0ac42ff81370012280419289ff11ee33a467f808719d2280464d8a8d0ad9021e53485810c1900264fa89ff14022ee47978d6511a221c44378009120e23247cb873080131a144ff8bb910e221bc50083251aca33a41b3803d0e62013c1b78c7d13ea2abc45a8f2f12ea2f5c4ad8d151f3200243ad89f50f662d5c6a186ed13f627f43e38525137e1ee457f80870f2617927ccc58119d6236c402896301613e5e4fc803d144904de2ff8b7481ef04dc03e80f69f27110401c8a249f2315b41c385970abd1ee670687b88eeb143419287750b02058403f87d9093517fe15382ad05460a7c7c989f70bfe0ac47c889f513fe3ca44f14f9589fe13a427c4f93854e15bc7ca82b11f2210742aa8f9313fd3e560b389fe985f00dc6174f9390b227d445c8f6d0eb93e4606380b913ee27fc0b3c8131eb5054e0a981669d7715b427d8325127e126a201c81d0805302e1918eba80670d1c51a803318153e3e59489549f1b0bcc0d680b905a30b4415f4f8b93fe207c1a789489beb27e4282897902c237d27c4c60b1eee39660108e589f0f02ec34288a496eb2dd45004f0193ee235c21245db8b26176a1b5c6a51e020daa20fc5c7083d06960d283530d2d3e164fb868311a20a5a7c1c9f9058e06ea445c64b1116221a7c0c7171e41255e7bf84dd12ae20747904f7f91f2206c4ac495789ba1d9c4ab46c393ee194c46687cb0d061b0a1bccb2506f204ea53ccf4514f12d6610a8b58875f1d541d744cd899a04827bec2d107551ff61a287fd13251dfe4fc81950efd3dee4ba8ebe82db36240b683469eab3d544fd4f4181023d025a7c593070e2d3a7bcc42f1cb13dde3058e229eeb011c08d41f5869e07d24c5c585131615724bbc45712ed0e9e28285c3177d0a2614483a70f1d3dce28a851b14193d5634185c70d0a068c4fb82f314112d2628a8e0086af0bcc1c385c708aa0d5c5a44b0b868625e46fe41c783ce05740e349bd93ee300c1a185b713f6065c17d8049130120562b68469182918465c986248c07143c27f8f2087a7180c308840284832194465881504820f4c45845d993ee0bc41768b0b0bb10f4e40a89bd17ae26a440188cb12ea0f4c2e84bd791ee2d864ba894e937b200c4658249102a25d42e849bb94020e0c6754411831e062c47b897516c10f4e120818d03162f5c1aa85cb009618544fd89f7145e27dc069841107a62c1a120c24112ea3c72395c4b913761cac4de4e89939e3a224d8c81113613a2642988ed1d113cee2348e23868e1f647114f2793f2377c5698a4913f53c664ba89fe9e2f11bc2e38de09ceb05dc38289fd1cea27ea779c9f70b2e026417d813f0226017c1a34d1b8556164c5654a09858e282261bcd1b186d3bc60a2814b091d3a9e280860a9cb327d42db8f27068d383601e85ce9c0316247534c6193f205740f38728977f066459f44c19a8229dc2604b0f8ec62c3c4fe4b01877228b44d4842d1c0227d2530c5c70f81259e22a842688172c0420544c7898e311c05e8ba51842307c5308c48918328044fa8441118112b628789668957))) (q (q (ReplayFast.packedGroup 6 0x8ec3bd46bb93fa320c3b18a7c8c43069c55c427993fa32044908a7c84bb085411d8bad0f960eb45cb8ac7059218843a8875319b631bc35d827904b931be1d68b9704762eb416486bb18de280422080811ab615cc388c31f07611bce39e81c90e221bcc37c4f4f841a31c445388b91132280279dcc8313fa002c3b189e08d77036c60886bb0ccd3ce60058c7b13b52c5e28681c6934b31ec6478b16934732b429780b907e60bbc4d143f3990227f400589e113b624846368c78840b27fc55187dd12ea1d9c4a7420399b6256a100c2050402080c1f9405f93ee023c02f81128c3b0b1c30e417182e22692576c2cd15d921360378b768b6b05dc38289fb13fa0bb42da41cd909a0732795c835122d3c964088bd894af27ec178817714ad3c4e3448bfd19b62f625fdca01064a0e3c79149d988ee26da0e6c1cd13b12c2e00a800d1d4201d2175c2eb0d0627da175c2eb13fd1ca64fc8157032635cc789872890bf23dc2c2856d17d2217c500479782ae1ca206ec0dd0f2d264e5fd8a0085d72c2c47b897513f6264c40882eb0cee27d24c9cb0b11ee25d4344881313250bae6828b7a850b0a14175877c9e3f31842db4b0b961619dc4fa44c392ea130a5fdc3e717f52c2e4f589fa898724d449484c30931105628d8414958b2b145854c27874216942e18c2697a315bc53d8a01070e02045e84b13841e2c4a77fca0107063dc26f7c1951aea00246f74165903e0d3c456415182a2059424284649c5728041c38e2a9c4f27e418f85051c4d26fe4fa80c11e491eb639e87ad137d3b4e4d88e688d0b1a142e84a9993fa1cf43e58a98872f171c6124071872e01c2748c9f7011e017c5144e8f93f6342c0cc81de9957204c6388387195622c26b4c2e10cee0aca47acd691a9223d2746ca0108823da2724c56f0395289e00a80130b92289a717c015063639f2360c8e50d81367e4ea8d9e8ed3280403c87689c2710041ff8d0a8fa70d3c2e284f883c3078c3e981e09bfb11e42e386d0949700540098a4a9bef0664011801f0036146479a4a9593ea19dc54a46d1842a031234fc6d10d3d313649c87d481270324049479197862f046438c4d1b2909f63c8827d13f922466d688911b5d03161c380c49bdf17246a24d8b9d5e362c4a74de9888610b455741db83b607626eac321068d35864098d609b1723f47b54d87832a17da0fdc5cb03f5356e1d68b950882020411d8bab01723d040814d55823232e26a9c9f50cee2a3a695cb931ab5348e04b8aba99ff156454985568937063c0c5849a99e30d3c7a74b9b91a22e6a556c45911a2394250cc5e514320d1a136c9fd0122018c13647338e6627e24c9c409129d14464008992859f0b3c2d985111aa5299e500839514cd12062408aac99c3155447e846f16c1335e4f988b91b6927a61c38343088a3ce23adc9e91a92355233dc5931b0d0c364fb868313fe23443ad8949061a19ea668c9ff11a21ffc6e585d08a570eb429540f381e6046a627c84f189d32a6077814507c50e366438ed1071a22725c7cc3d18a119ee4fb867b1dfe0d12573ca01021628b256ccd2b13f92b1e11d83ad175a19ac5cb4ab591fa23dc6f045ab8b8a16aa3c2c7cd0f0900760108023003a15b479d4a8f9c5e27d2496c0fb15060142495c92d15a224aa546c59308d224da53fc8b918fd29f66478ca494f3164c1c3899494e73b447484a399016384a507c3671156219c66d49c9870e3c7a045cf2913fd018e031808b07bd26fe3e287aa92772ad476943798e720de2489c3831471241e50083870ae6300246fc31915b1236645c86a38c7e1a8a464c5730ad60ebc46d4869902627fa404c7b319e218dc5114805888228044d488591155029661a89fb13f2308405247cf90b232a23e3c0db117220741e088aa8eeb27f42cb8d2287170e2c1c387748f732a5c558479392ea29743df478392ea204c4ac477599c22802314c9630c5103162c980c48eb727dc3e58ae68bfb216c2fe4735927624f440446f7909e1bdc500404193fa05d40208b8f1aba018c0b64733806e07ac4aa47318096344c2f98eae8def21944348ae88de31ed4310468584ca20e2310c7171bed186e381893d11ca24b212ec25d140117fe3e587828aff15fc66845f183de1cd44fc45e38f96152a2b5c023003e27e40ad8a351d1d157e74781eb13f1126e204816280d32804615807f00d202ca21bc62109650ebe287896315150dbe50080810ae604e21b3c8a9158e229a1afc6fd0e650cae6148c84855b23743b188de854f1c6c2b542a393a21f3c4b988d8853f26041a341bd9ea61bda052cb1f04bd002605287a5001223f4237816313fd01360b0804c82c725d46e040a5814a036400480d71979029600480a513ee033c0648cbc82a7204c5eb40a580120ac415682a7053e029423a8a8f08ee1f5c4fa815302ce27fa0a9ca010dfe0e1c192843b13fa15643e585890b2203ac4fc81530f6627ec04f8c010772020c22184390c36342c01e8ad282a727e42868a8f04b23a32075c71719dd00960758025068503a64fc81610655027e4fc850d013d0296004846f13fe204c1b7409f82c627e2013ca010bca3002004c685054e0ac4004881f02a627dc05c80d3013e009c500409f86ce27d2013c9ff02a627dc05c89f501a60ac41538edf1e52002440f815313ee034c34282a70562) (ReplayFast.packedGroup 6 0x12c17a846f09fe171c4f28445136e33b217acf0313e901764fb8bd113ea3e541a989d91de900ae207846f0b8e27ec0d881ad140215bc4fe89cd13fe063c0e781d10ede0ca440785f911fe1ffc64884ff0932130c4ba883d0fc205dc5588941099200ac3bd805d0096146c17a81d880bb28041c3832913fe2344707868506ee12e43f685cd10960cd472388ad13ea0b842208ae31efa2b9a015ca0113fe1ffc207846f13f613fc4ba89fd03a2063c0d888ff039e1dbc194856f1562302c4fb80010b8e2f444fa84ff13fe203c0e8818f0bf22c0c500838709fe11bc6488545045608a422285c300563c8c1a3802708f6101c02e4b03960627646594bd185e606b438084451845103e0d8821503a2063c2fc89ff13fa1ffc2e389fb035a28044e681cf0ede0ca447f800117a227dc45f82f314e232cc165815112ea0e1c2078929076e05dc0f84be3848a241a5e8c1d1031e17e40e7876f101e23445e88c2d13e906c62b789ff031e073c0e8876f13f6171c0008dfd14022f8c0d88159198106c61a981b1009d330675085a50bb531564fb88cd0d062bb63e58d0e93a725cc4e9409d8b8e085462a81fb0139166e57689f485ef166c17b4cb593f206642828a8a994b14143e94ca3998227fa647c379128d1ede3db8c7b9a92354263cc683173d01364fc82c7009931de4fb8099007d068e0d182c7057d31be2cb8ebc872f08841cb4bbd80fa2d723bec5c708de13e205bc77d016e1de2531c9f7023e3dd2134c9fd01322b84531826897531c3c09384ce8b3f1f7468243ad875a167c61a852a9713034c17982b283b7076c4fd4b519c2628d2580c32906c92b1e155859512652ae638b8b7b13f52ab66e2813b128d2a8e6be8d97111a29de3b189be94cb2e944d18805183e2eac5ca82d91b0d15464fb8bab16e21542525cc5116be08ea0cfc9f705f6067a521c1951ae91f062cb87c0947726ac42c8be8911f28d476b83f5946a0fbc1fa8d0a91070c7c70983488317062c4ff8dcb110519be33787b5111d1c1e2c98706944f22245c44a198782261a4f7c5a51c9105b6032816c93af232c43388a4937f32044a34493892e29dc24946318c0e34945de45039d36140a054c56f015108ee11d859f186a3a7a0fbc63103ed0836005888913b609e410649bd801622244ed8b89041923261c388c8837b23ac0de49a5937a27ea4bbcb0114010f264d183c88f6f35b43db49699ada275a479cd6d13dd1d6e532875a918729946ab47c38f861d6a450c7c31aad1476651851c911b328c65a44c7898e31e205ec0bd18f1222605e8c7a801702f400540d581aa228242ac0d51185205e06a8c76875b0eb44464805875a23ca11dc23b111901c64c280708a6f28645004041808227ea019c19500650ab629b82ac8ffb1c5c793416d82da27ea3f3c015137d1dee0e88cd0809f119c02747659b961ff22dac22b0b6906a647c8f2482a306a40a847418456289a39dc8591cc11c464ba8888810f0e1c04346f9886620121c5c39907151aee4b489f485ef0bdc4bb45d985e6176234fc469175118063ab86f8832706343004171832605c20dac73b13ed00ae0678353036a00aa1cdc39b1495199e6fb89fa8c431a7c4fa457b802238ba167c43f059d14f60c68aa2889721443f3440d8e8221521b7c3c10eb909762e28f0e847f115451d41f793b607da106ccb9089507de6aa844a8207040c0fb852f13ce08346108ba5017a27e44fd840d1df608fc5d5823b1d45083665689f9059a0abc07441f7820630845d280bd081a3ce2081c103186a131a081c9ff0016040c4ff81f718da0dbc29789e7195a09741b7852f195a08344fd83f284bb320429e89a483ef27f479d852f13ce32b435d8c7b03ee1dec11d83ad175a1d945cb41f783ee188411d877a820731e44ed852f13ce32b408c810304b90a3e40b866684bb1c442e4825d0d7608542bd8717175a19a43e58cef0ea21d4c3ee86670a9627ec00082c90d2a0a3c0378b928af708ec2bd89fb1d52307a388cbab04761dea34ac02f03560d446ac425d972e0eb43bd4103995a1aec08188130a7a1dec11d83ad1dce2eac5cb869504b9040e6408c8f194a040c11d877a820728c41fc8813195a0b245d68bab02ce1a0c4688aaf0172280463989a9010215cc3888102934708ec479462190262eb40b3868311a231cc74641f7841217240fb823b175618844fd476598be2dd229ec7170ef608ec1d68bad16ae2e5a1f9c1ad0592171c0048ab8847f31ec3b2420d98da0dbc2978cad13460dbc2978cad0e2e279c63689ff041a0fcc4fd420d93f618847888bad148608344ff852f195a08fc0248c7110260bbc04c8aad1eae229211fc53d0a8e14d415782ef0412026411f8cde841b0834563862110260bbc38b804901322ab45ba8f5701b52b1e2b78cbd1bf1290e11d80b9169608241648ab91a8a06ac60f857b18f607cc63b80d5172e31041068e0493473c444fb423f82de290c11f82728c4302e410482c90b923ba431081ab07460834702476598ee07ca1f9c0b9059231b41f989af10b22d421f9ce8d140215341cf839517262ae21b7cc6d13fe3ce41f98c6f1ab6268c4fd87650b92204c57b8c1f0af608ec1d68ac71dce2eb45cb8f4f135222e44688cab06de2e4a6adcbab04761dea333c6150ccd07de2bd89fb03ee307a637cf11175a)) (q (ReplayFast.packedGroup 6 0x19dc2388443004a280421c843f008a204c0f481ed1c0228040f381eb05e222a422c80e30b722a4c2b48027046a155a071c1e903da380450081e703d610542b48027046a1562022c86901c627f43e584711402110421f8a75004a29240f684430cee0bc4453804501fe17e42b686f30ac604c6129881081ff27dc50086770f66012c11b82b10d36158c2e0811b0aea04c2079c1e703d616346bb404593fe11c422187730cee229c4548a01087e29d421c8025149207a4416882b008a14647b980ff046e15d42b140458096295c33b8443115220b43e589f71e860d9c17880450e5a119c07989a081ff27342fc85df1c0d03ce04a83a681c719dc23884431402009421c843f13fe2804524858f10260d9c45484590d722fc2033c0e301e50096238844314020bc4025842d088200940ca873703c6344c0bb80ff00960bc4033819509ca077207fc9ff11ca19dc3d9859901fe35841a0882b118a258449786d5127a337434d863d1cad04ae41088231151019e01284711402110421684430cee0bc43d9804b02560094178804b03322df40ee873713fe05dc033412b832a1cdc0f18d1302ee2394314812b11ca280421684430cee16646b0882b121e24ba095c12b02f21964500417993fa1f2c3e287cd054e05e41268cdb0c3218dc30f827510961a620bcc8e51d5e22a44ac8249153a1864196861f0d360be412984aa8257239433b87b309ce093440d84b30d3218dc4198cda80cf11c4500842d088619dc2cc8d130cee11c42218a01085a10fc0cc851b0a2a019c4fe87cd0f8a12a43d9882b118a346c2708a9d11ca262c36386af125d019e50082f1009626042cb88130c4622a44fb80990d7a36e42f2812b021500962388a0105e2012c012819503ba1cdc0f1806705e2012c012819509ca0772033c9ff14ea062468984430cee012c6f4881300ce19dc4fb88131e860bc404c80090221019e03387a10f31028e23b8d7280cf1434051856d0c0e35cc0bf817b02f1011621686770886012c6f488130b3227dc7a1882b0c4e1f02012c9ff0cee11c42218a01085a29d4286806700960bc40ca873703ba344c0f181770146183c6f488130b320d9c22c851f13ee15b428686ff14d616c404c8ef3033e089c08880250089147e28f87a10f31147e28680a30ada181c6b9855d02fe05e42c8817b82f6148c28f460f93fe204c30744b384a6197c2598e630955139e47b88a7129e316c12485f880cf28042b6850d05e2012c0cc8b7d080a11bc0ee873713fe05dc0ae86071dc2344c033860f1b61019e4fe87cb13ee183c39182ab09ce16647a1882b12561344004806718d60452307c8a9114e20ac4c645cf84a6173a21bc4370c1d20ce20488329143170c27c485f94020c942b683b890970be4255465f8e4e197a408cd6b0955203e05c811a8fd31ccc79644718f421fa447e880f00962804192800908e611c40d287690685203e0b189fe8fd31fa40ca881111ca212c40743b194020c942b683b09097344c31448119ed62802407c50d0fd91fa63f4819509fe1fb65008a8b1ee215ac2b985368fd327fc5008eb11ed512de25884b703b51f8604d8b068f830024583477b91aa231c7a6476d903e3c644a747098f9a1f144da408d93ee023408e87088ec732f424c40ef81de051417a405380a603d417a472b9a26341473646c588b211543e744f191fa377c278894e8cdf06340c7866e8d67239c51d46a390b22672332c5c51c9d049609288d889fb15bc27e4663991618963b18d968b9b27fc3ff86848b1302044e14563877228b41d989f50106110c3d986988a8b27e42808c60899325d478e44c388b223444658bed027d12e65dc89f6881f1a0c21789a9155d101e2c4856313290f8613c8c6d02310f6e69e88a086f71ecc351433d8ada29aa17ac3db150a0f82168c38714c107464b989d10d8906c62d982d080bb17245c4402b93fe1ffc4fd802b00ba06c440889751c1e0bd43ff846f069e13fc0e788590d6623fc4ba85c7000206b47ca87d3167e27d428a851b0cca394c352802f06ee0dec7508d2910be07442b042f5987227f20e8c2e51845073e500856d085a2fea0d8c9f70056171c1a781cf005627ec23785c713ee06c41a781ad1f2a259c50041cf957627d20d8c9f701a600aa04ec2f10f960aca02ec02b13f627fc000818f03a217e453d87e9140210b402e89ff031e073c0e8876f036227f42fc87ff11fe27ec015880f0cc229ec50089cd0fd20e3c21683b71ec6020c04089f5013a3c14488897513fe37f4185409d93fe07ec04e89f711a237f41f689750d0a18e471e8e1f0a4a1db45538662836327fc53d8a010056083c1c785c70f8100ae4ff85c713f606c40d6800103a2063c2fc880f005618941768221184627d41058cb313ee234461641b1805627fc0c781cf03a21dbc19485f913f6171c17584a91352165c23784ff1626082c6208c2713e900ae4ff818f039e07443b785f913fa06c40158f0505ea24444ba830a85eb27fc0c781cf03a21dbc19489fd0bf200ac78282eb095221dc2c289a916ba06c44e688ff0ffe11bc43b833d0b0a0ca427f840512ea126455887e112860944395405d94ce3282015c9ff031e073c0e8876f065227ec2e38001035a00ac53d84ff08de01744ff802b14f627ec0d681d1031e17e40e789750ede0ca440780010ef6) (ReplayFast.packedGroup 6 0x2d41c7842d09be1cf47858249081227fc3b389750ffe2ac466d8c6f01da00040ca804b01e60d4420984450b923b2c6ee8b8106222b5a079c5c90e7a012c51789f70622002456b8697088a3b2a076c0b50e7a12cc37889f8816b27f40738c6f00cf039c25987b30e9219dc3d5824913fe03cc1cc89cd01da137c47b897502f617e45f4858500ce184c05a8ad710121dbc18b830a81e712cc07389fd01db1d243d9867705da17243d581af00121c5c50489f881cf039c25989ff01da209c079873d033f3c2c12484f481e7039c4ff80ed11a227dc41384590966012c4fe819f01e608dc27ac67709be3042076c0e713fe19dc45c859881cf03b407389fe89c717e44d68cfc81db03b41cb8a0085ab1c0462641e385da002415f41158e922f32076c4b309be19dc02589ff102603b43e3837b182211644fb823701e6002408a40ed93fe039c4ff86771402165c11084e313f206541768c41102612cc26f804b0ada0c9400484e7049213a44fb81311632158c022809f0bf20a846d140e792ea204c33b84b313fa2a6c4fc850d0e7a3c2c0d78a0118821ecc2b6806715422abc6f4897b117a081c42f87df0106292437381bf0d4e039a033c00914020c9425989fd0e7a3c2c0d78677153627e43d9804b13ee04c417985630236027c524812500ce0a8414c81e301da334c2ac8177139a0b52274c9f9032a280433b8c411bd23cbc42f8da30542027a273c81312ea054c3cc865a89c7204c4ba87171eba1e6449b437b8cee1f1c45c86ad0d6a0dec4cf82371b69137e3a2871b1e1512ce3ce802483cf280421681e689570e3c2b68b2e88e321ec1ae44319ace25a2214cd711eed01ce0398654882b13d42f943e3869e1db21e5c4a71add0e9e6428f4b10c629621b6c8dd1a6d0d064d68c52865f0c942b68d70865b28042208077076103b612a80ed0d36020c10343139a7a03fa17cc9750b3d0aa641d8afa849b18544ee41cf88de13fc0e7423590a206a20e7c34f039d079e50083250ada217c6b88b5083bb3a6c33140f19d3635f2076c2550b9d039e01c8e0c80cf280403380f101da039c3fe83b4831327dc22a89fd1296261458c417f833606645eb417b90b23982098c237026103fe46187b6804b009440989fe809f25bc4af8952808b116422a8c2c804b03fc500802513f2012c38b80450b8e0ac4154804f0f961ae44fe8cc51a261e643f5865a809f1c5c0bd89ff14020c942b6838705e225d43cc8777126e04941288c00808b009407f817f004a27e433b80ff140201143e5874b184a27f2022c04b05e200944fc80ff14020e5c4fe87c5035a0e1c2b689ff0312013c2ed822b0089062675884ff14020c942b6846f070e27dc0bc89f91b8e126478b89750e2e19dc47b895b12ca257c0c48251040d0626454882b0dc6250c558417f93f205ec4ff89f90e2e28042b68387042a33820bdcf5d13fd05e61a7842d145d04961e183cb022103fe33b88b901fe1f2c35c89fd01b622c442c8c6e81ff0bc401289f901fe19dc45c89f71e86012c004811b0d6e344407982370e2e1d9c0b189fe81ff1ecc33b85c7035a33ec45c89f71e86012c23784ff0012046c58c80f313fa08dc07f84ff08de304c27487d281ff0c4c2f58c1104ba0d3c51787d30bae10a4218812f1ee5017e4fe80990b2e16ba02ac97518b5009609280250cee33ea012c025117219dc02a805f0d561ae44c180ff102627fa07fc433117219dc454405f824a1ecc012863f00960bc402a80671aa608dc33b88b900be12d430f82f9095603fc7c081990b8e0bc40048a0880ab009433b88b900aa1aac3e586b9130627f40bc881313fd015609289f700aa19dc01288b900be0bc40258f4302f605fc1a8834b1a12108c4ff834302360dd4079823701fe12d41e0861f11620be441684ab0e3e254a0bfc9f700aa19dc01288b900be0bc402587e51c06215c2048f2101fe2a54079880e82f705ec2e48a2f13ed05ee01288b913ee19dc02a87b305e2012c6898c5b182208dc0048a95199623620bcc8b90cee2b544544125902627fa07fc2370e4e2042079c8b90cee1ecc0928a9480ab009445c867700aa1aac3e586b9130627f477088b90cee2b54454405f84aa094c1bd405580aa204c4ff405593ee01541a785c5145d015601288b913ee19dc7a187b30c7e038c02580db00aa03cc51a850508de0c845d381491c150156012867718260664178804b03ba01541a6835309be138c222856f0ab5015633b802501b6012c17889ff105606640ee8d131172229c42b87e506ce304c02a89f71e8614143d9863f01c6017c4fe8c1d09c2171c0718d0d0012399471a8d53055608dc70440f393ee0bc40478e510d7a324c2eb4055804a22e44fb86771e8614140cc87b30c7e038c178804b0e6e27fc3338055069e25345b2886c80ab22e44fb86771e86036c453836713ee0bc402587370b2621b44ff81eb03ce28d4416813f065e32a404a8e8700aa0db40228a5d1586143452840e3807200f46a9405f93ee2604779869d033d011639685c2804b28041c38a0108e210b4012881313fd00960228471140210fc53a8439004a29240f481ed03ce07ac221867705e2012c1b388a908b21ae41a089f701e6380477983e300be2fdc4fe8a351a261f140a0850d13fe231407188e5156225644b086ae81c7058424a404593fe))))) (q (q (q (ReplayFast.packedGroup 6 0x944289430d951a0c940338d8b0af62ecc4ec871d0f420d0c44c830c83d327e40ca82cd04a503d64fc850d059e0e1c0ca89f508820b343bf803903da29240f48009064a094c07d892d02ce27dc0918e01133603d448b436b93f227d40ca850d08820e1c18b87ec86a328044fc850d06d61ecc31f80e306a10dae5bd89f486a305847c14317902625d40b389f7032a239453d8a5d0f061e6c58e8a59130e12a431d89f513520b2407180b901f209445f243119e2227da182c7cd0f6236645008d830a461bbc6d28a05196228445ad8e431c62301466a8dbb08c222444358aff0baa1c24363424b8f962d5c38e830482af011c39b40e18072143418d8e52811727fc7ae89f9032a27fc409808a81bf0d444ff408b93fe2f5c0ab8f2f01be0bac045856d01c237a45c8824b0b09081e2e4831082af27fc045858f13ee037c2b680e102ae3bf45c8824b013d055e192856d18820bac208897518b60dec2c68977040e092c04f40e193fe204c47b89ff12ea316c20888610e55022e4ff881311ee1d2450089af0d46163c2cb80df13f205844ff8f290c7e05ec286808b0f660bac62082ed01c2055c6b189f902c2143447b8adb12c21a4c7068f8282af27e42d88a1b186e0c8424a814b029205041b58ec107b903862c780df13fe28041768c410b2e3ca40bd89f70132115409f8a1b186d022e4ff88130b1e022c070831713fe25d40ab40e181be27fc79480e113f10d4679f8bae81bf27d44fc89ff01be28041a8817f13fe022c2c7897513ea037c0ab831686a3207c7c9415793f214346308a01070610bc590854f1f260934299834b06a217842d1845908a6244c6d5815714350c5e50089ff13f214344ba81531026066c79785970ada27dc04c8317049a11041928bbc849b27e4220824c862f17842d184591501037e4fc89f501be03862c78ad481bf163c2cb89ff13f214340b38153102621644fb819b05d616c4452831705f602640248c6108b216945e383d900722f7406f80e117e5163e4ff88f712ea163c4098d048b1f27f40bd8a0113fe167c2c78c4113f20654286842d0fd9167e4fe817b11ee27fc4fc850d0b1e3104175819502a6204c24d871b06f6110c3f6458f93fa27d44fc82cd032a05ec12989f88b1b23dc0a9849b0e3617e22c2c9f9032a16122bbcd3f1aa22f22260c56f098115662b78d4081d70b3401c8b168117022c2ac89ff18be15dc3a480251a8606bc0758067140210b42c282a10532021a2c2ca01064a0e0c04f83b68aef1d240128d431e5e27fa2baca0113f200e47c7454f93f214346308a01064a3e4c217838316a63d9c6c0408b8e92022c4378871081211744fa885916e911760128f0a8117022c38b815313fd022e04585590b92085a045c08b00ce156218bce6113fa0bac2a7408b93f215640cf808b062d0ac64fc850d0926286c3ec408b832a27dc025886905e60ac4045804508ba280439b8a35169d0f3e1e78d7a84fb326413e8c968ad3008c0108d9a83af075c0f28ca2846308bc1188ca28abb006400d8d9a8ab3156438b815313fd15665bd89f48a9f3b0c22c89ff10262292291cd3506250d7e697813a84af28046c287210aed094e5008387088200e4286885f0a42091a126c03918c20c9479540f781ee27d201dc215007508de3818b3c807700ec11b861313fd08de01d825704a608dc1af89f8846f27d475489f6807708dc4fc8eb1007508de4fa82371d5227da11bc9f5007208dc025824d13fe059c30a897514f63ac421983990a1a148c4fe8597012e29bc61f854f14b2066416682ed1e2a2b2420b826c8a9f0d8c0ca8a468a4727cc646424d846e34cc4ff81671362376c126403b93f21c5c01d8bba89eb2bb44fb4237846e095c1298a0106be27e44ff86130cfe27da1afc96306bd10de5a089fe846f13d44fc86fd0f6227e44b18eb10e2e1b2401dc237086e00ea27aca0109ea19fc4fb44f589ea23944fa8039140211044ff8523184a2802291c1630a463cbc04b8a248a4728041c3865889eb28042a789fd09ea23944fa80390d062a6478881fd059a27fc4ba8de30a1a0d7429189548a9f19fc4fb45238be21bea28fc5a7143913d60438a0089bf03cc645424d93fa1cf4733824c816f27f439e864b0f1202da0dac09b036912ae34489d686bf1ec438b835e89130664652447183ca08c42a7430589be0f043df4217842e0c5c0338593060a05ec10a8ec8860b27f41cc869e842f0c5c0cfc06709660c144fb819f042e1cf4570419f8966067c40989fe86f717e445343179402019c10a8086862311a4255423f847e27da182c4df06f5095601e8ad2831327f40c489f683bb08840f1418985f606220e8cc8303ba27f20aac8d503a104c6401897512660c1424440f3902e2d7c74d40ed82aa0532073c46f1f2902d657a847080cf039c0258677016a019c50080ed181227cc4fb845501e503b60338a01016a03b407340f393ee034c3f040ed93fe18fc39e867709661ecc78586f1081217244fc800110ae1efc4fb81311bf63c1c547406781ce019c07985c906c603b41a58351088a3772076c4b301ce02d439e842d01da03cc1c785c90a1a06543788a2f13ee17f43f640f381ce02d433b84b30b921cf478584df01da1ecc66d8409000227fc4ba80f304aa094c30985cd13ee226c6fd8f070d3503ce25980e700ce) (q (ReplayFast.packedGroup 6 0xe640fa8221089a010c28a851b0362092a0bdc02d0b8d045e4ff80e5025227d41218117140200940168396822f216462c40e5805a0a0c121802504f228044fb826305da026400481171e7a06b411089891f1a0b1469184ff0e02036c22c8c6701ca05ec28a8561099a3c240ac849682f700b438084ff004a04a40d684f902f60d344a5821c8507171c0164279805a00941cb42638a360bda08bc02513ee026409489ff05da00244fa87b304c6280479488590bae165c36282091e8a2adc12181171d02246a131c025005a0e5a012c12905d609e409489fd005a090c012826314021d2414184ff064a27fc182800913ee0bcc5318a010ada349471543058f9625245cd8de485070a0c13c8263140227f4016838302f20c42141c02d0b8d00964fe89f504f204a43798263140200b433b8243004a15b4141802d04c6073a141c4ff114e26a4192849104a22d72012c6770e9221c443785f915be0094140411793ee011408b42818e2a306213cc9f904c63dac50042738872217a135c445010d09a627f81f484c727f40bd8128849723a436e4243902627fa094cf170059045e4fb808f0252045a0ffcdf90486017a0f4cc8f1b890716228839c833f085c01d4187927211042e188df0685053e2e18f92829b3a5413440f58f22116a079c3430faa053c0a64091964a1ce41af408b9b32022a031c09100c609aa075c48b090e340206fc6a90dcd022e4bf808b1b4902b66cc8a0513e236943908d830625022e63d896880db008400f801913ea02ec7bc405197861b7c5e0402d811627fc016805100da01444ff802d011602b44fb80b9005a0264028871713fe25d404582210b2e3af440987991b823d5c2738a0101b611644be8f450b4a1ba2056c9f50e2e08842cb81ff0b92204c7ab84e700aa0f74500406d8e2e08842cb8ebd02ce139c5004051805a022c110859713fe01b475e8051011600b42cb8ebd13fe02b40b381e8815b022c01689f90b62002411082ed01be00b44fb809913f2065405680090116088450e82ed0362165c75e89ff0b6225d40048f3d13ee16f440989f9032a143407580390efe0b5c0f68d0b0ac203d44fc850d01e6151c1908eb681eb2f1c4ca845911fa2c7406d40df94020e1c32d856d0712264c23a89a480a327d4033805102ce280427484e680a3165c1108ebd13fe31046d182a1102601544fc819512ea27dc04c80df01ea27dc33b8813001227e40ca88b918221f1c7a1871d199e130c6a58e910a1a014207ac09f140102b6036802d13fe061c07a80670cd2067c50081c513fe05cc4fc819512ea088417685970542204c75c88d10a1a1e842e88ac1015a3cfa0e2c19f1402022c01685971d59067e0c389ff005a1e4c07ac17313f206544fa8ad5059a059c500850d01e9061e4ff806d13f206544ba802d01160884176859713ee0264409850d030e019c62080df033e27fc4fb88e512ea204c58e805509363644608419f940202b41508a010b2e3ab20c3c9ff13f200b44fa8ad504c502b64fc8a490e661fa40e285e5015a09ca036c9f9032a00b404582210b2e27fc0368ebd001211a432d8a01102619dc0b3819f1172036c6208055182227dc1258f4309861c7466782a11d2237b20b9c399070e059c500406d805a27e40ca808b04420bb42cb89ff13ea169c28f8ad5059a06c42de806d13fe00b44fc89f515aa098a036c4690cb61484500816713ee02647998f3d030e08842cb89f701323ccc0ca817308d2147c176839f074214d4601806d0a1a03ac2fa4187830e342c01c8ad284c727e41b583171401061e0c38281050635fa125c02d011608842cb89ff03ff31046d141438ece252c1b085a481e731c45dc89f918820e7c1d089f51dd63c7c601402d805a1c5c4ff80f30b922ad40b140538e2e2594790402d81e6014c01689f9032a0e64216850d0fd900b6079802d13f227fc4fe8d91049627da016c9f913ea0b3407980c7032a022c2e48053073227f439e856d042a05840168081141233241318ecb05e21e3207ac5730ae9014e4ff805301e628044fe89f9049636444fb40ab8f2205f2029c0f313ea031c4fc82cd0a1a065401c80ab08662a0c019898f0b360c844fc82cd0156050c1b28ed50826015c02940e186960382079c9ff12ea27f439e808b1026015407a87b10e2e326c7888f811eae1e643d5850f05e200240798387126e15b419284fb1a4a07fc2208a63010236fa0ffc3dd024a094460040f393fe204c4ba80f51a0a23e47c089650f621c5c7ab89fd0e7a1eac02780551402036c46287090f0a03cc22e863f0fca30443b58b0d080503ce4ff80f50e2e3d5c4fe87ad1026013c7c089651402036c37183a90f621cf43d587cd118a2f543c2870908b232044908f11175a268c00589e11a6a25d46828c35187a292c444827913ce326c00482f10a1e27dc70887991b86022c73c8e4b13ea2e5c6f38b4b13be298c0798c8b09b620fc0ff8725032a0b3401c876b01d60c342df41ff983e2ad42de85b306a238941828d3711ba311c624813b03f207fc50683ef06e610f41ce412593ee1794023812487bb27d431f88b90cde30421a8c56f0ab217d2186c3211cf503d61a889f913fe204c02a897513fa022c28680f5061a27fc1a880f50cee27e42868387032a239418b87830ad615cc1638a8b0fda17940138a750ac6) (ReplayFast.packedGroup 6 0x78418b89fe86331c5c14c802506320c5c4ff43199402110438b8017004a217c19284410ada27fc40189751026232c41c8e850c06349431888351ebd0c5e40988cb1eae31ca188cedb0f2a336a0ebcda103ae0602042c23b16be0212182ca111ce60c12186c9f11ce632c45828a1119aa3a0a14cca0105320c343328f1113f90c36500838f085e005c2b68717064a0784196830d062227fa14cc9f70176280418b8dd705320d5a18bc71714020e3c21780170ada0c940f0832d061a27fc188c9751026180c7428bda861b207c21083e316ee3c844848cd285ef386417b430584962c141488afd04490bde7088279165a2104112852705ab15c4162ca150502190c71242a99c3209e2151cd350f850a0e48c8e40850330145094279980a38ca139cda71b7909ae6d28a0484c736946de400b8016276a125ce79142d08de73c89c0844b39e44d9421d810618ca10cc9631191080e2148a0083eb14441a2406380c627f20f7c00d1db100ce01989f880d3329c54f806883c30cbc50041c98f6211c20dec743068106961c38406833f1624500418b831a062a0c9c673050105be33789f482a308640a840d582de03520c3c1c90c0105be1d68816811b212404684591e6105a6233851904d1055656a89f8829f27f44ea873d1cce1f2c32789ff0a7a235c4ba88030fba1d9c2d489dd0d0a1fd456b412193fe25d46828e5b0ba103b62b780bb05e61a5410a8a0b19c2069c1d140eb898a048201dc3250ada3e4c286803a816b0c8c07540a38a0210bc03685b70e521f9c4e3403b81462dda00bc03b002e17240128217016900ee00b80ed15aa00ea042c3c918a100ee04289fd054e00940aa80850076053c0124155996e336a0a7c8e513fe25d44ac896102de112c4fe89d50e7a3abc204840d0ca21e7c1ea815515d63d343bd82a8810b27f415380ed002e28040a781691146336c1668e9d0072031c0424169829e009401d89fd0e7a194c3e581690dcd05be472895d12da25620b4c2a311ca27fc4ba88d712b225843ef414f81da005c50089f701761b6a07bc6ef140503ce500838f1f26143419681e706962ddc775879681db27e401d89ff12c61c5c388403b802e30e401d40b7899227fa01dc0170b8a27f401289ff0076232c094801704b900ee10b803a802f005c38b89f90e3a009438d8c2913fe32145dc8ed313ee19fc5004017802e204c4ff4017802e3abc4ba89fe80831a2c6148f12802f00944ff88cb029e27e401c80ed1402005c47280b7102603cc02089d50cce25d42798afb06d20ddc49e823680831c044ff8813088200e40cc8803119627f449c8187044a05a44fe859502ea0bec1378beb0082012c5d38835106d03ce01289ff102627dc4a480f3004a27dc0a789f90332005c4ff88130e8a399c4ff871b09920bb439840f38a7a30a205bc02508f214144ff88cb177e067c2ee401781da28040a789f9033200944ff88031196064c0de89d501ee069400b881313fd005e05b89f90e0200e40cc89ff10060bec49c818702de08940f0801701e607bc37d84f303ea2bea05bc97511ca1394264861b1ef61a1402580b706b907d61bb836881ef11044fc85050072066401288cb13ee04a4361861500ce30a47c582cd01ee2b220dec0ed1402053c4fc89fd037a1c044a58186837b064c01289ff13ee204c4a4853d1851069601289ff1006232c0cf8ee112ea17420c9c0ed1402053c4fc802513fe0dd447581930e02061c71b89fc8327053c4fc8745004a27dc73389ff0332064c38d84e509920bb402581bc832700944ff819f099103b601289ff14f639a44ff8025029e27e40cc80ed02ce27dc15389ff13fa2fac02584c881db00944ff80ed196e064c3828975198d03b64ff8a7b004a213c4dc814f13f2232c4fe80ed034a053c4ff8025109e27e40cc88cb03ea1514279881315f62f4c3768377134d07d64ff8025033e13220d2c19309d62ff43a3863b13ae117c40f8d310652221442140ed804a213c0a789f901da27dc7c58f9281db1c0416a80ed030d010628c8319063e328402041939b960d64772417b9cea27da076c22501d9053e75889fe825327dc341842481cb27fc0128067099102d64ff89751006204c24f402d871e0cf2012c025005a11ba04bc125120d010e02481a4804b00b4012804307e500960168025012e28044fe86b31e2d025e0168397004a025c4fe80431a0e0e1c22080b4812f009404b89f91d6227fa04bc02d0086025c76f82290456053a05ac0810761025e01685c6808700b44fa804313fe02d40168097072d02d65008f291e2d025e4fa80430cee00b40bd89fd005a27d427f8025035a03941218129167e344c4ff88e51bc6025c4e68639016905ee500824318263c5a094c02d01ca090c4fa80250252239c4e6834d06a627fc13589750c723afc05a41299e2e00b208bc10b04e502d64d68cfd10de21c4473873d0f660a9c20484e30406064c48f80b481cb00b42e34043805a172c4fa81ad01ca010c016839681cb28041a78f94808727d433b80e5008627f40128399005a27d43d98097135a341c67e856d113e13fc21683251d690396500802513fa00b46838f16812f3c5c0164043869e00b2012c02502520baa012c02d02f6090c08b802513fe0394468812905da00240d684ff0df2010c0168025072d010e5008f5b012e))) (q (q (ReplayFast.packedGroup 6 0x5c07e82211a9e0bb461181ab01423d744ff40a18b2e088417680a10b4a368a090ccbd1e8903f65ba89fd0e763c5c4ff897513fa17ac5ba80731026234407e8017042a04840008b7313c611dc3eb4121842a2dd44fe807313e6005c65f836116e602fc73540fd8b92036c68280f391f22d1a076c7d111a6274a075ca2b193e2f3a072c0b90bed03061a083ac8177392c42040b590262d82051c1ad035e3c82050c1a70452308a039c9ff002e02842e3881313ee2bdc4fc807313fa20344a58d051eba23f45ce81ff03561692039c01713ee0bcc05c80730592179a039c01713ee0bcc05c8a6313fe02842e385c9102616cc2de8a6d00e62bdc4fc81af034e06ac14d85a500de2e4c00089751eba3d843018e850aca15bc18d87770ec6349412880b50f7a1f9465f8675014502d668e810101d60d1a051c9f70c0a100c46c804b1995028600b89f705e602e42f6408d9006232c445407393ee27ac039407d8ba20c045654073802e27dc57b89f900e63d744ff4073802e27dc17980b900e60b242f3407394020e1c4fb82f30172298c2b68af713f206bc0d381ab13d2005423a831d15f228b471583c7101a293c40f86c11a4a143c790401f87fe1004506401d9c220bda00bc9ff002e0074039801f002e1a0c00e802502aa330a039c14f0049007e00e801702ce005c012801f08de0074039868314aa1d2c2d540739e2227f2020cd95128a0c1201dce1104f1005e4ff807d13ee01cc17d801f004a007442788cb1026200c4ba8cc317a63e1c0468c63117633a4050801f13ee007403e80250e02213c6618c631196204c7c3807305f6200c4ba808d002e11bc01d80b7009601040bd8ce4808300946618c6319d225d440189f705f639a402080010652296c2cb80991aba099c3858177162224bc7388a50814327e40cc803918c210dc41a88e11baa245a03ec073004a02dc025823e80e701cc00e89fd16f600ee01289d5109e00ec2f589ff086e02dc73488cb10062f4c132823511f21f8c445887710f207241ae4073803e09744fb401f803a007c039816713fd01ce03e807315a901f64fc8717003a009400f864f13fe204c4ff8055040901ce00e8025029e007e00e89ff004a27dc00f8813109e232c7c38b651a3d01b62b683ba803f009400e8017003e213c4ff80b71196204c401897500aa012c21b8685047e330c5e984ab1cd21a2c09088b71efe12d419d861f0b4212b200fc01f13ee00944fe89d5003a213c4ff88cb1026200c02a84371116143401c8ce700da00e40708dfb08662aa42108f0680db2f4c73488bb160208d201dc81d103632dc65f40338e2e058c7ab83d30ecd007e4fc871713fe3d5c00e802510261c5c4fb846314aa1724076401d803a11bc00f803b002e007423b847508d202844fc8a0113fe0394019840f071e0304039401f804a280400e80a111fa27e44ff801f12ea1e0c21b84f10a1e093201dc0170142007401d846913ee27e450080e500da00ca01dc03b0142005c00e84690067009407280328077007400b8a010ada02844fc838f00fa028c7b3803a814702d44fc407d814206544fc4077871e31ca00fc81f1f25007601289ff014227e44098077003a31e456a801e803b009403b8683003a03944ff8813119602844fc8a01002e007c03e80a113f2280401684211f2501f60198c731b6213cc7c9407781420074072802513fe200c40988cb12ea20e44fc8a01002e01f44fb8077014227e45008017032a0b343a0803a80fb00cc0cc8501049a11041c38b20806727fc4018813119625d441c80b701e601f200ec02513fe204c500801d006631e4103801e8067009400e853d13fe204c34180b7009625d44658a010ada007c01980a113f2007400f85b10b2a28042b68025016e012c01689970842089c5378385068500ce5dc8c73185229ac62d82ed0829007e34180a113f227f416681fd04a5007601289ff1026232c05b804b014227e4500801713ee007c432850d1f0e0a64305801d0b6e01dc08d401f93ee009405b801f0176009405b80a31402005c05089f91d4e140400e89ff1006204c4658975107200241668f55006617ec095401f804a27fc0508a01002e007c07e8a01040e007a07ec0f3062e088440a40bb814227e4500821709e63e4a051c0a11402005c05185c5042d007e01289ff1006204c4658975107202dc050801713fa1cf407e8017140215b44fb80a113f210bc1c780bb032a0b342e489950a42085c257801e81fb03cc03e84b31e1503ce4ff8813095625d462d8803119620e438e840918523dfc0d488af0a1e0cfc193407d9eae3c8419b812b067e0cd446087ef095901de05089f905c60bfc0794073940201f403980fc803f01dc16a801f1cb101de7c48a4d036e06e435d890d0fb201dc7b28eea85ab388c0118f34814727e47538501033200742b685c501462cfa050c0a1004a005c4ff8a010ada0c942208f5d08de13fc175835517b601f45ae4299914a0baa13cc279165a210411282d505210286500838701420a642e340a1804a27fc4658017053228042b686e5102611041928d7101410d065af8b8e865b08944a28aaa814328042b68dc701420cb219ec64b0f121cfa196c46f140215b422084ff064a217c19685c30c622bec1c08370865f089414843198b863c8a14cc7170532280401284410632) (ReplayFast.packedGroup 6 0x204c01889f5003a320401d8f170fca341475287670cea33ea01dc01d190227fc4ba881313ee00c44fd8a01070e03442e38ea51a09007665689ff12ea204c6e18e25006227ec7088b95100a31b413389f502aa32e429c803b117200742e3823f0fca392c68289570ece25944af8ab3186a19d430283d3080634d406088a902561f0c63a88c5119e357c645878f1a92365c77b8d3d09ae35440568d671962022c66a8dcd142a092c14882251082390c3868bd50f760ba200ec03b13f605545ca880518da099c6568cb90a7227dc17989ff0062364c60f81210eb627d445c89f705e6204c6e18e251e2e010c6f08e4b1b06352447e847708ea1bbc65981c1056e0ae416082cb03562e4c2d28da3181e39fc155859101060dfc69a8d3d1aa2359c00e8d99109e023421b813104f500ee0188a0113ea27fc4fd89f7070e0c9465689751026370c2b78f1700fe010c7258d050b6616f447e8e7b11f61ba40d28c1f003e025c6cc8c351c2236144fd815519722e544028c6d04ce14e4090875b0dde280439089f1196200c4192856f00fe2eb44fb8e2513fe27d40a78d3f118603fc0208b05045a08bc5878cd5113a106c01d8327079d025e409832b11960f3433a88a908860eda021c2f31bc2226423b81cc806327fc4fa803118be025c02189ff13f6280419285811eba27e42b5830d0c19025e0e7804393ea010c0188c5f13fd01e665988be8087010c47e89f5006219ac4ff89fb1402160403c8f5d1ac2054c5578c6513f2143c0cd8c7d0ad6058450d88da80f311bc021c03113fe27d462f89f5006219ac4ff8a010b020c947b589f91eba13fc5db81591aca31945ae8c7d00f20c62018c9fb012e27dc6c8804313ea27fc0fd8269012e14347948a010b020584192848f0cee23f44fb89fb061a0e1c018830d14020e1c2c0819909c2033415d825c8063054c24d881303361c6c1bd85f9088625dc3b48247006239f215dc079004d010e4fa89ff03f63ca4500809713ee27ec0218f5c84d327fc4fb89f503f6025c7b58a011e5227ec6c8409793fe27e404b846f1eb9025e4fa89ff03f6025c4fd89f91e5227dc17980091eba172c1a782690a2a146c10a8d0305820e6459b8893145d025e4fc809684b328042f283b311b6349a122c8db1e85025e4fd89ff03f600247ae821514020c942c089f705e606b42e38dc708de34a415f8245012e0b420fdc9f513f627fc4fb81fb058e14340b082f31b261e042a484fb03fa28020fdc9f504b227fc0fd81fd13f227ec4fb8f5d05c507ee12c89f913f627dc4ff89f5057607ec7ae42bb90263d741968c1284b327ec4ff89f91eba27dc50082f3113206b427f8a01064a160423782150b8e27646e382d111420aec19d82450b221454160810b120d061e389818682f72804192817a808716047b582590fb611cc4bc8cb300850cb633688be862b172419642b1832a364c30e82f106290a563668eb284bf2e542958c6d075a31d4645825e84fb20f41ae4155975a27dc5ca880518da02f44fa811914fa0554042827d1d15065e4fc848102c211a42b781cb0ab627bc14a8197056109be4fe817505da165413743358976141c29840d598da307c1d68c7513f20354294833486770b2c21d4337807a28da00fca01188e312464a801f03f2242c42f40d18ade29ac049847501a2184219acd9707f231b45518d9701232c3c048432d80123512193cd67179215a4118837905250c8e6d0855d030101fe500838700fe0fac1d94155900a31b405e811914fa0554042425f928e097a18bc0311be50c3601b82c7146d08ee0ca82c702c21434617829a83ff28046c28721061906e66368bad047631d46408c8b13fa2e5440280bd023227dc4fa84db0a3a07fc42a412198da2eb411d8c75191627dc5ca81b91b2e22340028e211da22152068c0cf0241032e06580d11d423812182c2c71b0d0bfe1e883d713290bde65e8994824303240908cb2837308ec63a8b9513ea322c6cb888d04fa06e2175ce6b019e0ada171c5c7117d073623a8b9303990b361668a0085ab299c1a142cd9de20c8c1dc4113904a19e4089429b858e05842b78215197a39f461d82999baa09e60af89270925097e5d689f7172a27d469b81ff04bd099e05e800a84cb0854548417b885a05ea12ec9f9058e37d2129cb950aa227d2128c5810fe1093663683fd07ee0934556401d9c2228046c185231b1a09ac6d08cb104e6335400e8dcd174228546d68daf07fa092c44b832d0a4d053e6368b950a56251c0a789f4849b09f45188be6847f213c64242359a9227fc65c8db30a4639cc6cb827d16f1089e2cb820f0ade310467f422389b629dc28e412f825e2ea210bc5771b19081e3d38e3e840b2ec41098bb483ff014453941fd8cda29143e78abf1825053e5958223029d06ce1c98395036505e61c185cb02f1073665982b6839334d426c41b9913a21520dbca01064a13fc4ec846f0b020d9c63984431e46299c2e141a997421bac1fe8901120505ee50083910ed1055e4328c84824f02642678451189631dc093870e82ab3b44710414f98da371453981cc81fb258c65d40f383d60bcc0ab401f988e312464a813b03f2007a050c5410a76070200bc01716f501ce2b38f7c802f005c40989fe802f01cc5ba801701fa08846a780a10b9227fc4ba88d11a0a036c47d80f28143)) (q (ReplayFast.packedGroup 6 0x322c73985230f220db2049c573182a024c51f41b7913227220cdc3950125065e33a8c1882731c7438d89f50cee04e440583450eca000419482d482730d8c32888670ea60d0c10e813882b7056c4fa41938c563a220c8c81312c617242e387e50322137442b88ef185a241441489588323204c3f28a390c0a204c3f2896312a621f451c88f10cea100c41687c68313216447689ab17f1061e28b837d066906165c480e30951060e069866d102629fa0bdc5c9047d05ce1908d4682df3bfc29b411b93f6065416389f711ae2cec08d80d0828727e43de814282b71814572415582aa070a042c08513f505561008ba0829f2804163819505e637ec5c6842d100e084a0a1c719199904fe19282c7013e0eda09bc9d5008104c61208608825b1c0c4ea893d12ea239459e40cb8c8e032a095c66d0cee1e02093cd990e422c12092cd9904ad04862248ab0823719b452f405b82d6016a089c0990b3a3cca088c63f151d041e4fb82ef024d03fe5e08c871da2041c14f40f38b962e22071c66b166635a2068c29513ed033658f89f8819718f43658af2815b1cf43c387030bfd028620f89f6812f0654179805d1ad231fa04ac9fd0e8627347668b30812319b404e408d832a03ca045c40916ad01c63908c6880b7056c0c84059858e06540ee405791ca25d426a404380123672020c93d166900ee1588e1e80630fe40484019803200c2019c6f5030d007610a801c806327f40108aa514a620c200ec01d13ea27ec4ff8033008600c44fc803b02e616ec186805912ea171402b804080b30b1c056403193ea27ec4ff8031003a00cc01d897502e6010c2b788810ab63b242c8804100af204c56187be808327e423e857b0a1a05ec04b81e70081010e01d866913f215ec28681610ade059c55788d11402110c1c583251032299c1668a351be601067758e92807727e42bd850d02c215bc10a8bb30ad60b1c0ca855f053630ec58a8205015a016402b834700b623f405082bd06423bc44ba82ed092a3cfc4fe84d1156100ce10a89f7003a27e42bd89fb13fe27d4021808b019a11f46fd839908aa025c01985c50b76010447e84770a7632f4038839b012a020c1ef813f07ea00ec0cd80b4808300744fc89fb061a0b1c056403b93f214342b781bf170e038a019c03113f603344ff808b13ee00744fc8dfb12ea0e64020809708aa010c2bd850d02c215bc4fa808d0cee3b240658cd31cd600cc24d83630736025438d819b11720f042048083145200ec3ff8c570db21b7c70e8cf8819b022c4fd8031003a27dc02189f90a1a15bc4ff89f50cee065c409897519f6033406880430cee204c67d897513f20c3407f89870fca215c20482c7015a11bc74240ff92ea010c4fc850d02c215bc5008819064a3dac6e384951cf61ddc29d84f11ce22ac43ff8bf70812091c1b1831681a327f402f82fb044e165c6fc8ea5013209dc02a84f109362a2c60882450f5d03364fd8031003a27dc4fc857b0ade156c23b8434815b05842b78c3b053239da045c9f513f600744fb89ff13f2010c6c8808a812f1434500817b064a37ca046c9f713f237ec23e857b0a1a05842b78cb508de10140cc8489132e155419082d30a2a146c0c183a5074628345628151089e074c0ea8113068d022e0b0856f190a232c33b881316ca218c4338a01036e102419289750eed010e4fc850d060a2ecc064823a803b0854018856f13fe27d400e84690086164c0e58707132e280442e88b9095219d43388766808700c42b7801d08d227fc2ad85c7102625d4682404193ee27f42b785971bf22b3423a8047031100ee1a287dd0fe900ce4ba856f0aaa334c2378dc0803b27fc018801d12ea15bc2e48f170732334c4098d04803b00c44ff89fb13ea00740198f1712ea204c45c89fd0c4634143f289f702863a92019c01d13fa00c44ff89f5102625d40198c4100763724500403b9d4a3412019c9ff12ea204c500801d13fa00c44fa803311a219ac1c3803b0b8e04da01dcea51a0900ce00e89ff12ea204c50089fd006227ec4fb838701a2171c7528d04803b00c42b789ff13ea007401987cb0cd6204c147871718821bc44a485e319c21d443a9830f0b8e0be2019c9f5003a19ac4ff803311722aba019ca01064a27fc4fa801d11a200c43358cab1bd20edc55788bd116a03b44ba828f102636145ca880518da099c6568d350a5e370c712856f1c2202f478b872107ca392c68288fb19a639ec752832b0b6616f460f8c811b320eb463a8119191632e43e186ef13e232c40038a1104960a4411288411c86373466a8b0506260a246cb4007899e001c5ea401d806215bc4ff89fb13ea27dc4098975003a19dc3da87171882338417980090b8e0a8462d80531a0a013c74286e9055600ec45c8e0301b61f9450c80a908b2233c0198605032605bc34d804b010621cc43a811b0222098409686e101360a3441789250ef100ee4fa89ff00620074620881312ea15bc38b8ce10b8e341437488f91a6a3a14150827900a6316c72585bd0b66180c4fd8a0100d23dac3038d9b183e061400f8b95100a31b413380bd075a04644f38a01064a36144fa8677001227ec4fb82f313fe00c46208dc31c4a38442cb8097024a32040dc8d99120e0edc3e1808308861bbc0b78a870b32152c18488c5119e30d45ea825f07b607fa00ec9ff12ea) (ReplayFast.packedGroup 6 0x201461083ad144e32e46a48db313fe370c4de87c313f627e458f87211b320bb464189f5186a14ac0e88b2704321a840928ae101322b647128ec7014e27fc4fa866b1bd2317c08840a7975a029c6c280f51b422e842a183250ada3c6c6cd81131cbe116c5e08ed1060a04243d74125803627ec4ff89f513ee19ac6f48c5f0221044e3908ba1024a09ac12b8e11040e08fa053c9fd0442204c0ca82ed10b222e460988af030a0114336896b014d04461c389f9032a04fa07fc9f913fa290c4fd40ab885a02aa06fc8fd11ee088432d40ab9352283a046ccd51b4215f4032cba100c709dc70880ba803727d400d806313fa17ac03286710cea1d9c035c2f913fd0196500801b00c627f42f589f5117201940ad83c1114e006c03189fd14021cec2e489ff12ea204c68288fd1bc1018e00d806b13ea280445c806502b6018c63787e518221d9c389828880d727d43388675101a1d9c7a389fe80cb204c4ff40639eba27fa00dc0df14da27e44fd89f5003619b4335830513ed006e0d4826d01be17246e185b30b7a29b46568c35172a308429580c113f627e458f89f5140222e431f8d8313fe204c0bd8aaf19f607347a18d99175a02ac7088063124201ac06f8a6d13fe27d44098cfb0b2e1ba45ca89f91842037c53681a913ea280445c85c913fe2abc5d689fb0b7a16cc0bd881319f607347a180630b2e130c07f8a4101320f640468e2501563844467897505e614340ca8d6100ca0ce400d406b990226446cb811113f214340ca8201037e00f401b806b14d238a2088c03f1c92389201fc80501822224005852b03e632e40e98523045e32c45828cd5017637345d08a151b42091410b829102fa08945e18bc11da204bc12e401b822209d400d803e822327fc13680df1402204c0e688cf118a27d42e4817b1b322e544028c35018222240058c210a5627ec4fc8b1f03e632b465c81d31b86360c291822f19622c1466a8dcd142a0914148822504ba38e44a1858b02220b1c19b40ff93f60bcc61a8195163e32b468b80ff060902364fd82f3032a02340ba8113096205b2031c2f313f206544fe87750b2e0264520816b0986018c1fa834706660952055c9ff04da037c5008813039a27d445c85c9155e2eb40bd8d9903523d0c67d8975172a201461a80c11112002c610852b13f627e458f81f3195a32e40e98d4905e6370c2d985bd14da06546c188e51ac234d44878db302ba24840328c81132206e46cb822f164e02ac6d0827319aa15f47248e2502a906a606f85c913ea280445c89f7155e27fa055c9ff172a085c055818080cb27ec2cb80991482130c1ec8453156205d479984b100ca36220aec9fd029a1dd42cb809902ee39ba06fc26d01be23f46f040df93f227ec0ca80df13ee0bcc76e40df842a09b450080df10ba368c61a8b95184214ac0608805111227ec4fc8b1f03e6002c6568cb90a720a0c10489fd124232044c88d970eb606540ae833105e6364a0aec9f514022d9c2c982ab1b32370c6c189ff1a92148c10b8975102608bc6d087f904e633542be81a90b26389415589f50cd627e445c863f00820574292824b1d3209520d4cd35035108261048dd881bf0a0c4fa8a010cd627ec45c863f115627e428681951b260b1c0b082f105da2e2c62b875f0ec2037a141c9fb13f209b40ca8399052909b650089fb13f227d4141873b13fa0bb40ca89ff03fa17a2053c459116627f404c854d0a7e3b1c261826d014d0a0e39d89fd04120b1c5b541a99b06085c6d0826319aa06a414142958b9208547768dd30c390576286815d00362f9a146c5eb13ea22e4771815b197d03d64ff8b95042e03d40c04289816a27fa13ac9f50c7e118444885830b1609d201fcdaf13f236b470a8e2907f600fc01b829c82ab27e46d0826319aa14340aa8276845b360c10b8da104c6335405d81a9851208b40d440bb85520b1412280bb052100564a28014842f352410b42839c220a0a0aec9f50b0638a4366815d18ad0a266c18a0117423c340d4cd49035227fa12ac9f51172175c31082dd04a90a0e15482c5048a149c05dc22504ba02ec3218e2516350a061e08f0284f70e642e48b550aa509e62948c8313fa02140e882ad195a0094619426b8e422e8458d8d991b0a049429189030506049c2bc8dcd047f285405d823e840b34d41024237886206041358071046d091e04284de847f091c11f8290822304444fa426b8e4203da125c24b1ce62c1466a857d1d2e06046d08ba10a862854122826b0a4d08de6588cd5046d09a64fd8c3504d109de2a18a15048a0a44135c2250f4e0972134cb1f052508de6e68281046e097419742678b92335c45c887e84c317240ca8215058e11fc6e8401584ba0892008c011002a211212fc43f05b615fa060c805018227ea05dce45017508de721823684bb390c05d42579c3638b2125cd3f1185091e72586b0848b392c125423f9c96238a11dc4d704d508be377826a844f135c4f8421991e627c20f9ce9b03e5081647a896883ff23d46c741fb861a27e20f7c315148502b64ea80ac801f003c0f741e7841e059c33588d1102607341638b6a83bb21642e489f70ca6235c4e7811b1b260ac452187f705e21e2c31686150c55075610c8a0083a714e415141cf997207dc15141cd8b92036a046c08d13f5072e16182e683732e541d6852b1d36)))) (q (q (ReplayFast.packedGroup 6 0x19600d83251cf6002c00889f5003231144ff80b7102637fc180894e80230044003800b13ea0064622801b00ca27e42f58cdb011a23e4682408d93ea00640058c450036001c008806513f217ac66d87bd08d215b419289fb05e6137465f83610c0a065c62e804b094a129c25181d9034e161c767899480cb11a42b6832513f60bcc0ca850d0a160f2c05b84a31be1004622489f50032002c622801113f2050c65f89631efd0046008897513fd0046005801b0032001c0de806513f6085418280cf002101964728863103620045ec8915151a048201fc181160a023200fc57d00c500460058215003206f447289f5188a2754003801b13fe02dc40988cb10060e1c05a83010d0a24d403e8249152e024c19e83448017006c1c3801100162eb43908d99000e00644908cad172a27fc4098f5d13f630d40608573042a027c47e88e511f21ba47528cd3034a3dac3838e110b2232042e485b3183e389403283251b8614ac6c2807f003e140c01f409f80223d244ff406593ea1f9414640118022001c00c801b13fe27e44fd819505e62a34286832512ea0b3c1c38899042a39ec5d981611b260c140e18cbd15f20b4c2de81ed0cb63aec1558e0115621cbc21c845108a605dc09f8cf7020a04340ed4051978627d45e086d900a225d44728c1b0f72387c1c6845305562d3202ecd49043234d4593404d9a923a5c10240118036006439d89f913fe27ec00381531bbe204c6b1850f0022152429f856d064a0e1c4fc856b00fe3aac02685e5068e05044cd401193fe001c4fc81531bbe27ec1798edc8017006402e8c35172a029c60f852b100a0304444800b13fe3d7400d8a8d1c4a15b4192838713ea0a3c4098d490cd636644908cad1ec23d2404f8de91c2223f43b38c8107c224dc4f98cb90556361442f8acf1ae234d40e983ed027636cc06589911b2a365c59380651b86172400840a78036017419289ff1cf63d2202ec9ff13ea19ac00d8de911a2204c4fc8007070e27ec0ca805d01b604fa02ec2f30b92034c4b3805d060e08a45bb4007814e03fc07a801b151a389400c85eb0b92370c2d985bd070e2e544028bab13ea27dc5b88085111203b43358921195a27fc6a489fb10263d847a4828f013e37a431182671c2223f447c8767190208341f0885f1a6a22d445e8d85126e39543268cb907ca0fb415583d50f8636cc00380cb186a328c11b8253164e091c6cb40f5814e172407a40ff803627d44fb89f9014e0e1c33589ff13f6204c4688de9032a073409f40f593ee03d44fd40a780360e1c4fb89fb014e03d407f88fd15d103fe4ff80ff1e9227e207fc01b064a39ec08380ff0a1a006c4fb89f5003227ec05380f5151a0c9433589ff11a2034440989750ff20584158827d0929041e07f89f5003227ec4fb801b014e03d433589ff11a203444ba88e501ad03fe4fb801b13f6029c07a82ab1d5903d64ff801b070e006439d8f5d02a635944fc8ddf027d035e75682b10b26387a053c9f713fe029c00d89fb070e065407a8294814f27e407f8011803615b44fa89ff051e3d742168975070e00640538f49045208ac3b3868d020e2a3421689ff11a20e1c06b80d90d0e2be4000801108a60f1c0c5885f13e63822083cb7713e6109c1e1885e81ff006c1c382ab0d1a3d2207ac01b085a27fc00c873b1eba044201dc5c904ca00ea038cb550da10196739823b1962060411b80711b42251466a83fd00c9037e5088cd501e9029e40980a6803327f400d89ff013e0062053c975070e334c6824019803227fc4098437016e012c40188cb12ea352469a89fd13f60bb400d8cad172a20144fa89f918422c7c0ca83ad144e26f465c87c31b66037c2e485bd02f633141c38f4b1b86055c4318c35130214ac0e88b27014e0c9428680ff0a1a0c947128d8513ea27fc1c388cb12ea200c4098685086e02dc335853d1bd21d9c04481e1129e25642698d9b060208dc55e890f1c2103fe4fb8e7b1766066c4a78e7d15f20aac03e40df93fa27ec17689f91b25029e4fe82ed032a2604167822102ea09bc25b873703b620d451a84a3110500660538018813f204c04f40a793fa006c4ff8813013f25d406f8d04803332b45ca880518420eb45138cb91a6a35246d980ff1b8627ec4fe801b0442165c04f8cd5024e006461a852a803335244fc8b1f195a074459384310ad6006204fc9fd0b2e08846568b95100a30841d68a27197234d46a48db313fe03fc6e189bd0f8627ec4fc8b1f00361c846cc80a7013e2b844a58b7f15b205dc0838d3501fe027c05389ff13ea27e4468866b13f627f4110859715b2252c00d82cf070e204c07f819501b60c946d1865b0b7a11d46f48cb310be072c2f2810b006e0df448b4107975a041c3508219044e2c9c3c88278803300646cd41079c4a02644fc82cf0b2e0e1c1108975032a037c6d1850d0cb616f423a8d611966072c0838a11048a0a44112825d1b9a3844487848d125e286c2f28f3e81eb3734122825d044a0a4204fc0a71b8627e44fb809f13fe27d44fe81e713f5027e6568b95100a30841d68a27197235246d9801b0e4236644de87c313f627e458f89f513ee2dc45d58279164e0864350866b059e27f42cb8387044227fc0ca8d851b462a342de8e251bd2018c42f8ba107d2027c6d082c31671029e4fe859700360e1c1108cad172a) (q (ReplayFast.packedGroup 6 0x16c0318eb113fd018e0028a0100b601844ff403b81e200ea030c001003a27ec4fa82f3042a23944ba8f5d032237ac04682ea80b700fc00240418002007447289f51026126c02a8a18807f27e44fa8a01000200744ff89fb12ea204c53d803f14b236443f2403f93f200044fd8b1f003a28044ff88131a922e544028c6d017a30841d6811913ea22e40038d8311ca32b410a8d9105e6065416381cf060a370c6c9812b019e03240c185b30b7a07f40e684a91ac22b6c6cc8459119e23146388d350a1e258461a878f151214ac57880f1046a365c593803f0b26010201fc03f055615bc17b403b8c4a00ea02bcd991b42015c13986be80af36646d0827319aa01c4031404189022e64047810f021a223c39b403f9b3238940208be716f200fa01dc9bf111900de2b4855d1c41006e4ff881311a200044fd89f50cd6007447281cd155e07546b04005800a27fc000801d11ca3d22007c85311161fda002c01b000a27e400789fe8023000400e89f512ea0e9a007c9f513ee19ac5b38001003a23945578d61016a016c4fd400593fe006c04f838f000215cc4fa89f713f2001c32989d5003a23944ba812d11ae27ec053800f00221f2c3348f010c922e1402586d3000a25d421689bb02de28d401b806110263452008c9fb0076172408d400f885a029c4fa800713f60e3c000857313ee007400887cb0cd23c0402b819500960024240800f102604e45eb401193ea001c4fd897513aa000400e88e50b92046c00840a793ea001c4fd880312ea000400e88e50b9202ac5b280a6815726c44fd818903b9029e158826102361ee204fc9f9140227d44fb8b67000e2754000801d11ca27fc4fd853d12ea04b440188d71362064c2e48def042a065408d85d31b3e16a43828e3717ea33e413d409398660a4a045c00113ea001c4fb866b11a203444098975003a239462f81cd1d5a0aac06b89fa811308546904071974207ec714401b8002007447289ff0036258c6b0406b800200744b188e51ac100460ca801080cb0aac4e68656803727e400089fb13fe00744728d61016a143c6ef8a8b003501162b98de9005b3dc429b401b8002007447289ff016a377c6b0896113ea001c4fb866b11a203444098adb19f603b44ba89fb042a006c62f87bf14f6073406d885b1a32296420b8d9304c20ac417887b91c3e114c15589c507b21b3c0da401b93ea19ac4ff881319f6000400e88e51ac227ec50081d50ae637a40b7862280230ac40388e1e800f000400e800711ca3d244ff400b91ca3d22003c9ff001627d433b800113f227f40088573008a27ec01682fb003a23944ba8813119602d46b08803070e006c24d80551bbe0ebc003832b015605ba005c9ff000227f410789f9005a27ec17d8d93148627d418280450cda065400e88e51026358400581d506cd0116000801d11ca01147a489fe808b27fc022800113fa00441c3857313f600b417d820f04e227e45bf81770b2e155c0a6801d11ca25d44098d6109e20ebc2f28bf7121e24ba022c9ff000227e44fd802d0022007447289f512ea204c6b0817f075e27f404c814d05f6083c2cb838716fe30dc4b8817707ce2ffc022402d93fe27dc032800113f627f4008838713fe204c4ba801d11ca10b40168eb10036256475c89f91ee2143c6ef8a8b05da30da032c8d110260044000857313fa083c4fa866b13f60074472806b102625d44fd8001003a23944fa8c5f1eba188c4a780651ac501ae37f81cd1e9202d46b08aaf00cb27e402dcddf03a900b65218dcf1eba27e2003c9fd041e001a008ca010022006c4ff401f99aa007a00dc9f50cee27f4000820f117227ec00e88e512ea204c7588c4116ca3ae43c1849b00aa27e46ef83af18220f042cb8acd0eba27da008c01113f2006c50089ff000200744fe89fb05da083c4fa88e512ea3d740c88deb081602340678e6a803700444fc8a0113ee27fc4fa8001003a258c4fe820f13f623944ba881314f63d743888191051e102c26e871306c60a0420e80d91c0900464fe89fb05da083c4fa8a011486364c1638195057a19b4008800b13fd00464fe89fb13ea290c50089f703ce27fa005c9fd0002083c4fa88b913f600744728813198612a46b081cd18e20ebc22c8597013225c2003c6d700b624fc563400193ea0004003800b0e7a31144fd801100361c5c2f586f10966065c3b3806a803727e400d850d0002001c00889f513f619dc4ff80b7086e232c6208b6500aa019c5008469064a15b405580890405004640989fe801727f40088001005a27e438b89fd13fe1724005402d93fa00b4008c001000e27d44ff8157002227ea016c9fd03de27ea005c001000e27d44ba881316ca002c500401b8002001c4fa88e5003631141538cdb005a1c740fa891d1ac227fa016c8e502c627fa00dc9fd0002001c08a89fb002327d44ff80b718822d940338011140100664fa8c45054e336c4fb86c3015a022c29288630cc10046110881480173a145eb802c800f000401289fa800300044ba89fe8003006c40d88f9000234144fc4001800e27ec005801b0002065400c89d511f20044400892902ee3b1416387808037002c00d89f50032311403289f9012623f447b85eb1dc60a344ff88cb0ada0c941c380ab132a0f341dc409393ea00640058c4500ca27e42f58cdb1a09023611580c90565) (ReplayFast.packedGroup 6 0xc00e401b800211bc7764019800e21944e58a0113ea338c3288083110e0fb41da40058cee27d2001c003003627ea001c9ff000e232c0018a01109e27d445c88131161000e001801b13f5000e00085c7000600044fd89ff000e27d4012802b048200141638019042a364c20f8b6d05e227dc4fe84ef0cba17ba012cf170001006610a800313fe001c4658001001201640d189fd05e6009400c82508007000c4fd801b93ea19dc33589f70cda00041714003800600042e3400380ce00044fd81ad13f227fc00388cb13ea11bc37b80031172059400d400393fe000c4fd40678002171c00089fb13fe001c465880313ea11bc12186f712ea17440338169190901a60a082f4808b049c022406581ee31a46588cd514223734122825d044a0a42022cb271b320112031c8bb086612a200bc01713f5018601c8e26809723343358c4e808b01140f2804a80b73d5c6614057888e14242d9807280a3204c01e404d9b8627b4291822f160a013200fc50d023e05cc2db40159b42360c5008dc3045e09cc6588cd5003e37345d08a151b5a36bc1fe8245112e0054148404d9962037a025cd991b06280458282630646160a022cd8306262c9c6c18a01160a098c0eb87a28083213c457403f8b8e0b245b4821503660ad201ec0b905c23d644fb403393fe001c000802b048217bc0984025800e27d40338424803700044fa80e6801709340058db68023085c0c0800b8ad208c401b81e8800f00042e389ff002227ec4098215000e00044fd88131102002c000888110b211bc2b789f5187219041058f291e060e841cf8e171a55002e4fe800b004a00fa005c85913ea00040d68032800f000c0128c9b0039000e10a8a01070e00042378a1f0b222cdc0438bef102613fc2b781ad007a393400584f9000e28045f789fd070e000c00d4007803a2edc1198006807f341c00e40339172317c0c289f6802308544fd89f902c2000427f819905a611bc4ba856f110200fc5008f6b070e0c9412f8ebb010e287c4738b3700fe0aac2c880111262002c0bb8032807f27e400089fb033211bc4fa88b91f2a216400089f5069e33c479480a08007207c000834f06a60d3450085730ab600ac7588002807b10fc16583aa800728042b9855b018a01940008ef5035a0bcc0a88a7112ea0b2c01e88e714020e1c2b989f501fa18d43b98b6f0006236a01eca01000205dc23281f117c500ce00081991402077c7478a3508723dc2016c813119e036a00dc9f513ee19ac46880d1051e25d440980ed11ca2ba44e680331c7a387c2fc87c90c6a22c407e876f15ba0c2a008c9ff13ee3b8400089f90a0a32d44fa866b18be33ec1638a010fe60112005c0010a2a045c7b9400793fe27dc468800108de27f476f809516860e1c4fa89f70cd623446f480d110be0d741f680ca800b0004015874c8003000400e8007000a207c7b089fe800f006c4fc82cf00020b1c01e82150ae6001c00589d5005a001440f801d11ca27d44ff89fb016e25d4465880305e615ac0ca8d910256012c00883051b26033c2de8cc5070e0d9c6b080b51e96015c43189a9075e01f41a384810e6e384c5e5403d8002007401e8005103e258c7c0802d00c227fa01ec9f913ea22e410a800b005a001440f89ff13f62d940bd8096803700fc4fd400b8016016c4fc400b80020b1c020821500c615cc016801d13fe27ec0ca800b016200f400d4041805a010403489f88083018c0168001003a27fc4fd8d910082002c028804c80d3001440f8001003a258c7c0806113fd018e4fd803f805a000400e89ff001615ac01f402d805a27e403589fe805b27fc038806913ee27ec1c3857300c606544fa866b000200744728d611bd20ebc016406993ee001440f8001003a23944fa88b900d2022a038c9ff13ea280445c89f7000a207c000801d11ca0b1c03489f5140227ec4fb866b11a2001440f81cd042a070421189f513ee19ac50088b9155d01a602a849b06dd0146028856a80c700042b5801d11ca3d244ff4005800a27fc4fd806b0ad5001602d800480bb22e442788aa80b7000400e88e51e9227fa028c001003a23947a489fe800b001402d805113f627fc01ec001003a27e447281631bbe25d4409850d15160e1c2b989f50cee0b1c6c8879b008214dc18f8259007a28da02bc2150ae6096c657808880a327fc00089f9058e016c002801d11ca27d4409805700a227ec0ca8d610a1e0ebc2b982151b2204ac1c3825b06ce0d1c4d4814680a3015c02d800513f6006e4fc82c713ea04ac000801d13f206544728d611026006c7a181d4803727e4000801d032a23946b083af0bca053c6e18b95100a31b405e8c21075a04646568cb91a9234d46d9896110262b6c3908d851b32073c57882f3058e001c2b98215070e364c00d81d50cf629040348bad115238940288c811b36029442a88cf118a39cc593878f024e06046e28cd51b42397c2be8ba10a86044a02bc9f9000a27d410a805703060c144fd405780b60014026c7210002007400383871b3215cc4fa88b910262e544028c6d017a30841d68119195a32e44fc82c711ca35244fd81cf163e0bcc6c881950f0204ac6c98dc30036033c0fe81cd1ac22b6c7a18bad036e233c4628961075e30d469a8e2500a21e3c2f28db3014a09a4520805d164e01346408057039207fa02dc001003a))) (q (q (ReplayFast.packedGroup 6 0x171c4fd8215001e001c03189f70122019412188a4801f023403189f713f6012c5008dfd0122018c4ff800f102600ca046c09113f6085403189f70b8e00741218065173d010602083b480c727ec4f582f3003a018c00c88991401018e4ff801b0b8e27d400e89fb1e5200640d6808c8057027400e801900c6027400e88e7000e0d8c4ff802b04820d142da8975093902762e3809d059236744fd409d801208546a789fa80c7171c23c820f00c603145004077802e000a031c063102627fa031c9fb00c627dc00d82150b8e06b44f582f313ea001c6b488b906cd018e00d82150b8e018c03b89fb00ca036a03bc8d113fd018e4fa8ba3000d012e00d82150e9e28840c9804b0c5e353c4fe4037806e0bcc4fd403793fe00dc03189f711a21a0c5008e8d048601da031c063003900de00d89ff1e5227d442c85c7006e27ea025c9f51eda012a04dc84f13aa200c46589f709ea04a430a8d9f0ca61f2c2e98c89043d025e25f813301d5025608f8be0801731b4005408b93ee02e45314073810211046df4021804227ea035c05913f215ec0394041828a067a010c04100022dd4045801b008200046238c49163e27e40fc8c95004204ec19082150ade015c03589ff1eba3d2447e88f911f6156c2de808f13ee01e43018a510296132c5068c0706e60712047c8d1168e036a035c81313fd008603f8041000201ec010801b05922c7c4fc82150ade015c54f89ff00a23d24035810111f6234433587c68117010458f89f911ca3d244ff4083842a11b44f740798e2e0f14021406b93ee312462381f9192a1064491813b0b6e277c22b805e80d328042b983870769017e03d89f713be0fc4047845101660a2c506404385920392020c0410086216478b4043808231c4500804308de2da2021c04110ca2dd400340418036010400389f5190a27fa020c9ff0b8e006c01bce5d042a27ac25c8b72806727d423d80068033006c4ff80270b8e010402189f5000e27ec4658803042a06b4071803713aa006424184850faa10d403c836113f211ac614805f114900664ff881313fe171c4fd81ad12ea006c00386f713ea08540718803119629fc4568a01135215cc77c8dfd070e0064019405f919632746e58cf30f2a19445008083110e0fb4483403780d2010401385c713fa27ec10a803700be08e4237855a80d3010c003801b13ea055c4ff4043804e01044f589fa808327ec034804113fe006c4fb8027008606340c78dfd140221646bc4043804e171c4ff801b13ee23440318215008627f4020806900d61d643aa87571b9633d45b9406b8b8e085402189fd139a37f4500885913562d12034c0630592085402089ff13ee234401385c7005627ec0d6804313fa2734045806900d61854315809480d3009c2e38063042a27ec4ff804313fa010447389cd00d225d470f409585fa0a14511408b85e21f2c611406b93ee23447c2829705c20ad2034c9fb00c608544fb80270b8e010c4fe806513fe27dc30988d109da09fc4ff89f711a2204c2f0406585c21a0c5b940438592010c51e400f859208544ff89f711a2171c007861313f606b401b89fd18aa2dcc61182e10bb1003e4fb89fb1396200c43288e70592085446885c7006e27f432981371b3e003c3b88a010102241a031c04113fe006c4fa8157000d010678b8026806f06b40f18b6c802335245938db3006e0044032403d91960102013c02700c601a4000801b13fe204c01e8215059201ac034801b13fe204c46880db0cfa1a044058d6080d727dc4fd80a30bed01a600089631ea227e428784f7032a27ea031c0011d1a0e1c5004055876a2c8c6158b82804f27fc013808b003627fc4fd816713ee0bcc0008813007a085416488e502c63ac424d805514f61e0c0d787a50f5227e450c83c1068a14347a8806b141606c445280631a3a0b5c3bf85bd08b2243407d8b0903da0fd4127823d043a048c5068e01013601a42d64027804e0004500857313f6204c47283870d1e25444fc850f1ea2065459481be804f000400b82c914023d044fd8813035e25d40008a01010215cc472838712b20ebc013408b8002006c4ff89fb136239a469d8b7a806f0c4c01b8e72806331b40184037806e34da00dc01b042a022c2b780948117024438b85c9011627fc1cc82150ade334c0b1409180362d644fd4075802e01d4621408b93f6172400d80c707320d3c21582df0592085468182e5035a36a427f8b490ef9006e4fd83990b92085400d89ff013a280442c808b13ee001c04b8653139600040d6821513ea172440188d7110e027c2e98b3b0122034204fc007025a007204ec08b13ee001c04b86531396172400081ad003a23b410a89f5071e15cc216809f13fe00ac40188d701a2090443288871bfa0fb409b85d3003222541a283750c8a1a1c04e8734813f00040d6821501c627d204bc001187227f2045c08b000227d404b8007042a27fc4fd81ad16ca03ca04bc08b000205e4500408b811627ac4fd4095802e0b244fc819d01d201d40d080e10685022e4fd83990b9227fc069856f042a334c1798a0b078a058a012c02502be124a043c119039d01fe00b800280fb084c5ef8342806300c4066822280e70b244fc8c4301d101c61088d38806331b426d8031044501ae4fc82d90a1e3d440dd406799d20d4202cc56f1615009605780dc803b) (ReplayFast.packedGroup 6 0x179c7a481a70356169475240038006018c0004003870e0074220808100da27fc001801b001a01dc00e821500260c942208081001615bc40989751e9223ec47c808f13ee003c019814b014d004e00e800d00a227fa001c01d0102000c2b7846f00fe00fc1c987d6801b15bc034846f070e01fa005c2c900390006005801f001a000403b805905b205844fd8b7b007215ec2868eeb038e30c41a383211cf63d244ff400b93f215bc4ff8f4911fa002c4fc80a118da307c5d280bd186a004c4918b8f023227fc40980530e2e3d5c027801f000a38944fd800d0046366c0008d35020638440348019064a360c00d8167005a330c06d89f7175a366422c88c5008e3a7c761878f01e200c464080ad0f860c4c00a81811a922c9a00cc9f90002004c01a89ff10261c5c301801f13b200640138e52803327fc009800113f601a40b3805d13ed002e4fe820f00160104034401393fe204c4fc871712ea180c0298f57009e007c0028e25014215bc61a89fb001a008c6cd80011a6a040c6368c1f174a02f47088069068e1c3c00c83f7064202ac4fe8c81014e004c577814902321a940398d83005227f47a488f90e2e3d5c03480011986213404d40299b32009c0b3802d01b62eb44628e9f0f1e00c4056804c804f204c2b78b770732108410d8078804727e4050801f0ade27fc7a488fd042a009200fc9ff003e00045bd89fa803f204c7b04019801a000401183468027307c5d28021171d0036006801313ee27e438b8069000227ec4ff88131eae006c06d84590172277a009c01b00d2059c4ff400d800201dc10a807b1ddd002e2cb804a800b006c006801f183e002c000806913fe204c00288b90c4627dc00c89fa800b002c10a800100d227fc2348051014601dc03e8c710ade01ac6c1800d0012130470882c9004232b469a88131a9231b46e18b971a5a0eb46cd8119010e32e46d98e73000a36641178cb1002636b471483bd004e26a44578999182e27dc17989fa804f000403b84690016003426080691a6a32b40108e11001215bc0358d83014a085416489ff00a234b46cd8d49014631b45cb83ad023232e46d98e73010e00146cc8dc3045e32c400983f7027a38a470a8daf0b7a164c02b809709260564048802f145603e411e86170b6e0c0c5d58a0d01aa061c049809e803f0004234821500fa0e7c2b7816100ea022401b89fa8033085404181ab0085004e5cb83ad13fe204c6a4807718da370c0348b0519aa02745d08da103022c9c01d8f4911f623e404787fa800b085400082c900d227fc23480a500a201dc2b78d2d00fa16f42c9800d0982015c40988cb0026001417f4013877e00f44d4809709260564048802f145603e411e85ad00260c841a4883515f5004e234800d098202942de800100ae0d1c09a8303141a061c4fd400d842a006400680130121002e013821513fe01a40008ab900b627ec4ff807d18820e7c234808d00aa01a40b389f7000201bc2608e111572204c2b78b7b001601a40b389f7000205c400f80988017002c60682a50b7a0abc2d98d1f010601145318067005e0124015813315a200a41ad80a6808b0a942368c02801701dc63689ff00d2059c5d689a3017a00044fb8b4b172e021408c8cb9010e360c6cc8d351a92370c60f80d50ff62c9c2918045045e3354296809d013e002c0388c80813301f4620839f18e201a40b389f700022ae40488bdd005e28ac7ab8f36812b2e4c021407180c601064ff8007012a3d2447e8c63015201044c38f3700a201c204ac9ff02ce27da034cb7500010176179808a80070b24001404180ba008e4ff802300360102011c01b0b2e008c4fd89ff1026036c0b38459098627dc76183a10132012407785a5012a00644ec8ab91edd008e0118a01010217942208068815b34dc010894681573e04287896306422762053c9531d5e3a1425040419026232c661859918e628044d485730102010202ec0770592083c27e400780ba001a026cd490099017610a89f50036232c00085c713f606b4071805c803f047400f402b8056007201fc005007d025623780051a990096012801c80e302544fa4051818e0142001c00300e102260018088814b00146f0407f842a001466c403180fe00c2051c00318da02f42638a651865005e61a807f18da131a001c0170005028600b8002810700140414011800a004200ac00500290136002804c813f0014116409d800a02ea048c00513dd0236002870680fb00147244079800a3382035c00514f1018e0028f1680c300147354055800a278a025c005132d00de16c8039162e2d8c28681eb0be900ce5e284bc8057047408f85f4801f00044fd807916f50016002800113fe27ec7ae8b7a801301ac4fc40058b8e27ec0078005035a002401b8a0a800b0014500800f005627f4683801c800b018c4fb802b13fa003c3aa8005006627fa002c9f5000e006c0028e6718f2219446686c311561a44188403393f601fc04080330ae6018c4fb802b13fa003c0d682c908820e1c6758a07009621c44378061042a24ec5e2800900a901864fc8cb500c1012e031800f00362ee44fb403380c627dc00789ff0036059a007c06313ee003c01988d113fd003e4fd807f001e001c0258387042a15cc2e38b73018602fc04082c900fa0c742208a328097018c4fb8a01006623444ff403390b2)) (q (ReplayFast.packedGroup 3 0x43c089f911ca3d244ff400593f6000c002867d0d02085403285c7101627fc4fd8f4916f5001600289ff11a2204c0e6400580c6000410a89fb16e602fc06180608007000c03b80090039000e005801b00ee15bc00e8e1118da370c0018a011b06018c0008005195a3894010821500ae27ec61a8017001a32040098b7314ca16f45c7811903ee2bbc69a8cb90f8627fc4098f4911fa23e447d8025011e27dc5d68af705e6003c00a8c1f0116180c18d8e9f1c52126401d8947002238ec423870f09a21334143805e802b085403780948027000c500801d00a227fa006c06300062804005801d13fe014400089fb05da) (ReplayFast.packedGroup 0 0x806300d10006000800713fd000600289f713f6000c16489eb0172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008001000000040000000000000080020008060000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008001000000040000000000000080020008060000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008001000000040000000000000080020008060000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 77, 78, 87, 101, 115, 174, 204, 219, 231, 235, 250] 0x400088008001000000040000000000000080020008060000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
