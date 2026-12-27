import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac3184b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x6704e)) (.fork (leaf 0x1c22844e891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb8569236)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x124898)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc8589310)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43a86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233448851)) (.fork (leaf 0x10216d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x122894)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdb5af24a)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61d439863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a2644a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123896)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4561234)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x5)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x12a824)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61bc35863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x16629451883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba56d236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc588af) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1762744d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22c454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xca58d240)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2022043f841) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe45c124e)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x10d18f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b736c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c336)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe9dcc252)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbf57723a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e638c698b3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c728e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe6dc638a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1111d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd5da4246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6565234)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x72064)) (.fork (leaf 0x14e29451883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x114a27)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd85a9248)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x120890)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe3dc024e)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239454869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdedb624c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb155b2b4)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1298a2)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11620c05803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11d80a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17a2744d895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3986b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd4da2246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5563234)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xecdd2254)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x15629c51883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1762744d81b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12581a)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d639c718a3)) (.fork (leaf 0x20220438841) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x128820)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3ac658ab)) (.fork (leaf 0x11318f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744a88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdfdb836e)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd2d9e33a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xeadce252)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e27c4780f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc05792f0)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe75c738c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd65a5348)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11b806)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5702e)) (.fork (leaf 0x1422744c821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b435863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd7da8248)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x120810)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239464869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee19c2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12681c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd0d9a244)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x129822)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xdbdb024a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x121892)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1b235c6a8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b454831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x106605262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd45a1246)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12a8a4)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1c629451883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e27c4888f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x2022043c871) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe45c1380)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11218f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdfdb824c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd259d338)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c718c7)) (.fork (leaf 0x15623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xea5cd252)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbfd782ee)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e638c69873)) (.fork (leaf 0x13a26c4681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61dc39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xced96242)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac728e3)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee15c1b817)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc758723e)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2b45282d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd5da4346)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6d66234)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x1c22844e899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x79072)) (.fork (leaf 0x15629451883) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb9d6c236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c4578a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c436869) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe3dc037e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdf5b724c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2644b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd1d9c244)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe95cb252)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12620c09803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d88a)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61d439853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b45588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe6dc6250)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc658523e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd55a3246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5d64234)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xed5d3254)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xd618c2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62ac51883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbcd722e2)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12589a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1288a0)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x12223c46889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e22c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123816)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11a804)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x101163) (leaf 0xeb5cf252)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e234466851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744a88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x122814)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac738e3)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe7dc8250)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea35469895)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba16c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021f43d86d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xe2dbe37a)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d439855) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124818)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5d03a)) (.fork (leaf 0x1822844e891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xeedd63aa)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149a84dc9f70a4942664fb8522a12f27c40a2509593aa424e3c88900a12327e405083cb0201423e4ea89a0a11b20bc1de8394a1170be48125089940210b4843c291058142162fa85f71425420e502877d1226238a840c77d12261eaa79ccf39204941fe08289f8a0fb345c68c907b8f260a4c500507999f240cc67d5077903220745095075835227f277ec9f902023bf4083507392e225bc4fe8053140141c646a88d7204d413e5af8b612093158c0478a02a0972f8c8188be4a0b3300460190558c72056c4fe505197e229345f9504d981e40e4608505b8b1a27fa836cbcf179a291c5d15067976e03bc5dc506fa0de2f245db8bb920c241bc83290571792419c5bc8b89173641bc82b90631792419c5e58baf17622e8c5cb8b8720da2dda830cb8d148a2e3a833cbb9176e2dbc51c8b70a0df41bc8339057171641945be906116da41745ae905b209a414482a9059209641247678ecd15d941268248afaa097412c5845059a0b22c4a82ad055164141468288b30a09b41345a0505ba0b62d3a833d05720ca418c82e905f173e2e845c68b8f17122de45bd8b6f16e22da45ab8b4920ce414c8278b2916562c9458c8fa5162d419e59c8b33166a03c4833506fa0ae41948318bb3176a2e8c8358b9b17122dec836cb6716be28c45b0506b97462e345208b8ea0d341a458a902d162d41a68278b18a0cf173c4fc505796fe40dc5c05065a0c641845b55063a0c6419482b9053209e2cec59e8b3516522cac5928b191f462c5a832d05f1695418e82e8b58a0c3418482f905b1699418682e8b5aa0bf2d0c81a8b44a0bb2d448178b52a0b7413482b8b3ea09b41448268b2ea0a341548288b1ea0ab416482a8b10a0b3416482d8ecd1d962baa82dd04915f141668258b06a0af41348298b2ca09b41448268b1ca0a341548288b0ea0ab415482b8ecb1d922ba282bd04915ed41568258b04a0a741348278b1aa09b41448268b0ca0a341448298ec91d8e2b9a829d04915e941468258b02a09f4134585904f20a23b147618ae2a0a34124578504fa0962bfa826d04d209e3b1c7628ae4a09f4124579504d9602412e4fa8afca09327c4577504780122a44005504580122a3c005504380122a34005504180122a2c005503f80122a14005503d8012299c005503b800a288c0035039800a28840035037800a287c0035035800a287400350338002286c001503180022864001502f8002285c001502d80022854001502b93ee27cc507502993ea27c4506502793e627dc505502593e227d4504502393da002a810c9eb0015407e4f2800aa03b278c005501b93c2002a80cc9890015405e4c3800aa02b22cc00550139162002a808c8af0015403e3d48006a01b1e9c003500b8f4a001a804c7a3000d401e3d08006a00b1e7c00350038f3a001a800c79b000d3ffe3cc80069ffb1dbc0014ffb8eda000a7fcc76b00053fde3b480029feb1d9c0014ff38ec6002a7f8c76100153fbe32480069fdb191c0034feb8c8a001a7f4c643000d3f9e32080069fcb18fc0034fe38c22000a7f0c60f00053f7e30680029fbb182c0014fdb8c12000a7ecc60700053f5e30280029fab16040034fd38afe001a7e8c57d000d3f3e2bd80069f9b15e40034fcb8aee001a7e4c575000d3f1e2a680029f8b152c0014fc38a92000a7e0c54700053efe2a280029f7b150c0014fbb8a7e001a7dcc53d000d3ede29d80069f6b14e40034fb38a6e001a7d8c535000d3ebe29980069f5b14c40034fab8a5e001a7d4c4ed00053e9e27580029f4b13a40014fa389ce000a7d0c00709ca00127cfc00709c600127cec00709c200127cdc00709be00127ccc00709ba00127cbc00709b600127cac00309b200027c9c00309ae00027c8c00309aa00027c7c00309a600027c6c00309a200027c5c003099e00027c4c009099a002a7c3c0090996002a7c2c0090992002a7c1c4c500113e0626080089eff12fc0044f7d895a00227bdc4ab00113de622480089eef111c0044f75888a00227b9c3d900113dc61eb80089edf0f540044f6d854e00127b5c2a500093da615180049ecf0a840024f65853e00127b1c29d00093d8614d80049ebf0a640024f5d852e00127adc29500093d6613a80009eaf09cc0004f5584e200027a9c26f00013d4613680009e9f09ac0004f4d82da00127a5c16b00093d260b480049e8f059c0024f4582ca00127a1c16300093d060b080049e7f057c0024f3d82ba001279dc13500013ce609980009e6f04c40004f35825e0002799c12d00013cc609580009e5f04a40004f2d824e0002795c0b700093ca605a80049e4f02cc0024f2581620012791c0af00093c8605680049e3f02ac0024f1d8152001278dc0a700093c6605280049e2f01e40004f1580ee0002789c07500013c4603980009e1f01c40004f0d80da0012785c06b00093c2603480049e0f019c0024f0580ca0012781c06300093c0603080049dff017c0024efd80ba001277dc05b00093be601980009def00c40004ef5805e0002779c02d00013bc601580009ddf00a40004eed804e0002775c02500013ba60028023000d3b9e0028021000d3b96002801f000d3b8e002801d000d3b86002801b000d3b7e0028019000d3b76000801700053b6e000801500053b66000801300053b5e000801100053b56000800f00053b4e000800d0005) (ReplayFast.packedGroup 6 0x401e50389fb12aa0ccc80391b3205646a44ff515ba2e20ee450051a993f61cdc8d451b38abe280c24191a30651469687e897b119225128d5c33f069246ac50391a507ba11b452f8476a34b40d48b48333067e46ac01d8eeb1de23c1c1a389fd231a3bb48c4803913f625548b8900722b20d248d2902b230a03f405191b322b627fa8d9d03522d20ccc19f91ab00763bac7788f07068e27f48c68eed23123bbc01c89fb12aa45c48039159069246948158f05205a44e487f91b313fd456e4fd87370eb63f948c8915b22ea420448391b58fd61f8c3ea51b3a0aa281c4fd873723223fac3299081120e1e3481385571406120c10a8472a103281c1f5846d14be11da8d2ca070abe280c24191a4a00f1df450251ab807227ec4aa91ab1dd63bc4783834713fa4634776803722b2461401c8f0500763bbc4ff833f231227f407e80a313f61cdc2c3875b0b76456c803842f043e06ba803c33f231245d44fd873713fa401c7f29191233e087c84051b18e6e161c8b185bb1f9e17ac2f6902b14261e1c4e6891b121546be2ca85a10bbd46b687b87af0fa9420621c81aea00f46248ba8fcf206a3b8c87b902b200e420450251ab9dd63bc4783834713fa463419f8f0500723bbc01b8eed007646148ac913921fa10bc21c89ff231227ec39b85870b763f3c4aa89fb0e6e41548c4903522e2468481591a98cb23faa8b1c9d10eb227ba8d3d1a71426458c48e8908a34f467c480891d13a2284a8d2c32923471e145024feb93f61a047f5867ea32346444fd51a18f0e40248cfc90315c2241a8cec6591285466e2cb85a30bbd466639b85870eb6196449e87290db241c27f2cfe513f545668c2803913f645348ac5197877228028cac8ad0a32456a8c9c5830a9d45668c2803913f600dc782803b1dde3bac4aa89ff0e6e161c8ac86592226170487e86810e420ee41df85e71fd6172450090f70f5e25ec3fe51919fde3fb433e518f8c4240aa8c6ca01086a0b1a8c5d1710eee28128c4c8a1072d461e8a988a1072d461651b89f8a307120c8c0c1e108e545fe3608612a2fb120c239517ba05643dc3d687730fad45e64fe843521f945de35286a7142545d63ee87e70fa945ce0f08478a2e31f4c56687d0a2df3a7c8218ea0a2db44a48a9516b93fe3bb47788037007600e44fd912922a5459e8a988a114fe0e728b4c0a113f200e48b4915913fd456e8ad89f8a2b327ec39b85870eb619643904fe59fca3f9c33e5169a2d227fa8aad0fd12f6451e4aa87af228d45a68b4803913f6455405089f901463c147778eeb115a45648b380a113f222b401b803913f61cdc824803b0b0e17042f59153113e3c147778eeb205a27f489c90fd20aa294415f90ff22c21724895878d22ca196438f5167940e12ec87f9166a2d30ee4500516792aa1ebc32c893ea2b327e428c9158a2cb1b6436b9026a2c72734479913714262574358898aa2c31c8439186530db2409c87c87ad0f1a240440189d1139a44da89dc8332275457e4fe81af086a110c4aa9071229545560508037007227ec01d8ef11dda45528aec80912ba1f528adc5d91546176a8acc9f90ea6161c2ec51578daa1b4c813515593f241244ff915122a71cdc2c385b8a2a322848a7ca7b072d453632889ff0e6e1d4c2c38720a28727ec4aa91450f6a27fc8a1914b8cb2250a7fbc7af13f625544fe914904ce27fc39b91130cb21c8449e858920e23f74503902714fe3fdc1ce88a10fa545263d7895521fa25ec8a25147919225127e2cfc5204d451649f865913fd450e4fd8737222616e47ee8589204d45064649094a24327fc39b864f224144fe3288946a27b3f5c33f510f93fe1cdc887513b9062409a89cc1b313f944de4038809142544d62dc8aa30b6d44ce4508398a26327ec33f8ab10cf9401e7e990f72056401c3e8512f9132228450182eb072d44b6807902aa25728043fd8acd0ff144a644c88a11406449e16f839ca24b1e044dc88dea24727fc32c8724a1af435c50151218da21c9288fca01223a29ac162511d8592280288dc6d1140d446682184aea22f0f0c50051158c4e2812889c9fb0e6e1964884511188e2281a887d07f0732161c45085b8a21b1eb4885c7750fa544264fd850112aa19fa883c9fd02b210bc83a5105a0621b2430d8612a20727f4319869aa2030d8c1af9028a1ff25fc4c090fd835a27f287dc7fd1592200287cc8d111a6409a87bc80b100a40aa87ac9d5140d43ce27f880b0fad43c61ee90ef893211b2875c87321d543b618183052049435e86b884b21d721dc81550e98c66234c30950e7821e044481450e594c61bca871c49b08d943864118827204d437e23690dd85fe0bf481250db846a294c11850d98ffe280286bca03108e401c42550d585da0ba481250d385e60bc481250d19d823b4283cd0791a09433e83c8d02a19b41e468050cba0f233fa864d07919f941368268c1aa18f413460c50c5a09a305a861d04d182943068268c12a0b3416460650bfa0b2302a85ed059181142ee82c8c06a1734164602504ba0962fba85bd04b17d942d68258beaa167412c5f450b1a0962f9a857d06f17bd42b682b8b88a157415c5c350a9a0ae2e12853d057170542968318b66a0bb41745ab50a3a0ba2d5282fd05f1691414e82f8b46a0d32ce48349053165542868348b26a13f27dc3ca509d93ee)) (q (ReplayFast.packedGroup 6 0x3f964fe91dd13f6474c8e68fe52322479489989fb23a644d48b591bd14054796500911d058a110c83d919ea2d745ac4ff51df9dda3bac781910f23aa47747788037007227ec782803b206a3bbc8ef51e38b4216548d791e19536178a8efd1d323be28048aa89fea3bf44cc89a9171237a4564501877b2055477608489f8a3b727fc32787269fff213c5014fdd8c663f744b88ffea3b33ef47ed9026a3433fd47fd87d2a2a327f489c8a5121f9472e4828ac9121146b689b87d4a27b3f7c89e51898ca63fae30e8612a3ab47541dc8a00a3af18cc48051c993aa43e44824fc99f923f3c2ef512d9cf2410473d51d59dda00e44fd91d323aa00ec778912d239227fc4fd895513f646dc28c87530b0e475c3278feb14f646248d651c9877a27e2896d12d13fd474e39b89fea3af3f247e785e4a30f1874813512d807227ec01b803b1de23bb48968a7b230d44b61de89f89f9b3f3489651d5a21e00e401b8f031e0a00ec7778ef11dd63bb481691d523ae27ec81a91d313fe27ec4fe91c9239640d42c3915104c21964390515193f627f48e491cb239a44e487f905522a2401c7e7895522e246848d4902aa3a7281c4aa912f140e27fc8b58a0305d6126c8e951d7877228028eaceed006e00e44fd89fd23963bac781910f239200ec778913514f646228aac9fd0b0e455413086590e4145564fe90fd22f2110c8aa51d3a2d6280c8c18a06a3a336ec1b28dbca39f3914723891f124240aa8e6c9fd02b244e413089ff0b0e196439051cb8e6e27fa8e4c9f904ba042a8e3c10b13f1443e77891851e0e3bac887911d1dda0d0c1ca51758916281445c8621205646cc3be88e6a21f443c01c8eed007645b48c289fb206a3bc48168955226644348de8a02a34f0b8c238515f85c611ca886d17113f6157c2ab910d0ef6457c81590270d461934341515fa2e2157c8af51c193f228d4082515f8aae44343bd90270c2a40aa8dec39914ee0e52887d10f13fd450e6c78da2a337380c81f8e04a2c325e44a351459d364512887ceed1dd63bc401b803b1e0600e44fd9185221e44cc8a98a3513f145b68c280391e0e3c147778ef11dd640b48b6916113fe27ec4aa89fd0e6e1964889919b0cb225544fe91490f5e24fc4bd821f035d466e50082c5088624fc4a187b51fba409c2c48fbd0e3d45868b0803922da466c5039185006e3c1c782803b1dde3bc47758eed205a459c4ff4ff7916e28128b3c9fd13f6459c4fc8ff714fe28041ce82c5088622848a15161a336281c8c28ef11dda0bdc1ca516da336281c25d8ef1230a466c5038eed22d9457617b8394a2db0bdc1ca51bb87ba11b28e2ca7908e945ae4fd873722e244343bd855f0aae45aa8cdc9fd230a00e44fd8f071de23bac8cd8a0122d20b1422188c912aa46744ff519ba05a3bb47758eef1e0a3c0c01c9185233627ec8e291bb1e0a00e47778f03006e3bb4775803b205a40d47789185233627fc8b6912922ba46e420590fca2bb27ec4ff90070bda17ac7e785870e6e27f439186d922ca1eb4050915d097245844558a9b237a087c0d7915f085e109421c90f90f1a436487b91c312ca47048d351bd8f5a27f44fd913921fa45e48839055087243e43c6890721b2240487b919512ca46428b0c9fb13fe1cdc2c3872322ca1eb48ae86d9200e17b42f58fcf014627f42ec9161043e06bc8af842f084a10e487c878d100643dc8de8965238246c28b0c9fd13f644e487e917922c2441c82a843912ca45d28b6d185007227ec01d80371de23bb48b651c5a29225543d7919913fd407e47589a7203e192a8e1d1911fca241a8e0d195237f3fa448551bd9fca45d28aac955119246728b5d0272056194c7f551bb9de246147758f07237600e44fd89551dda3bac778803b1e0646148cd91330f5e1f548b5915921ee46a44ff51bba23a3bb4778918506860e528acc55f22b2280a8d8d0070bda17ac8b191b0a2eb45c48ba91a1233e4644815519b93f228d40825169940210d4162515985be0e528adc8350729461601c918522b645344fd515b807227ec4aa915a9fff3ffc8d98906a2df45bc7525145a2de3a8a8d8d1a7236145864ff89fd227243f48839055087245828add18522b600e44fd8f051dde3bac8a2918522b645648b4803913f600dc7838f0500763bbc7788eeb206a40b48cd91b906660d1c19f91bb22aa465a8a2ca07097627fc39b85870cb21c841dc91b9140243f43d7897b228946ee4fe91b9227243f45289055236e27ec8bc8439231a27fc39b874b0eb246ec54f88951142227c501832d0656281445c89bd0f0a462c47351bba2e2401c8d08fcf0b9240ac8958feb0f1a194c813855714060e248d1832ca31724444878a12a3731d6c4ff519b93fa46148db915901fa028c01c89fb1e0e3c1401d8eef1de23bac816919b235e0d1c8dc918d13fe161c391918b22c946e61dc8a0122aa1ebc8cc89fea36f22b41e68a00a20b19343199104a1032474509519593a22734509515ba2b646148ca875313fd46568ad9185014603f48ca83b91401469623b8a5f08d946ae8d585dea367402480687d0a00f1cdc2c385ba9fff3ffc80087d0a3572a642f0515b877e3bb4778833f231200e44fd803b12aa456c81690351dd63bbc01d8f05007245a48c29159067e46ac80391b313f625543d791a5233227fa8d9c3b91401) (q (ReplayFast.packedGroup 6 0x49ce85490ab173142a6854927324ee417482f927520d149de8278b64a4e749745ba5275a4ea49cc4fc8b330a3a2cd293aca0124ea49cc4fc8b350a362cca93ac9fd166a01645995273966645ac59a527199d640f4676526f9a4a40ec693526d9a6649b469982b11a6949b650087b31a6949ae93589f91bee0f446fa526b9bea46dc6fb52699cca255c7335267940a3a4490b8e8ea14b3ac48228eb2a4cb3ae48238ebaa15b42ac5ce90ad24ba41945bc50aba156499482790a4a4cb49745bb5263983a27fc3388c1ea4c3053c0db81b0a4bf27f40dd804721f949765b780a316e1496e5e68bcf0c0617f481552599aca35e46bd8d6b1ada357c5398d54a4af021403d4f3f93fa06a479f81aca4ab281c4dd86bf1351494e14482ab04ed49463bd87daa49f225c4498a12a49b4034815524b92862b4449e5249905a155c2a752478b8e16f2922c5830b0a409a921c7af2483253c4a0523fa206409a7ddcfbb205548f6501923915aa213291dca0511c62b1c4725239908a280a7f3c9fd22da3f9c34e5237894648c491ad1f524670264814523182a23efa917cdbb1b7a47444478a02a45b281c4d08ad51351422e17a908aa4573c6478e81f8a45324f455c8944a44f485c502522588e6281a911ca0713aa23244d05221869e3d7c1aa521f9182230c813521d8d0227ea90dca010796013c16052198cb627fa90bc9bd090a281a90ac9f90bba3f2c909c5e9205548460ee81df2049483e4dc88b91355483639d825313f5482e5088259047208c2904ca3303f9481e4fd8175240b27ec0a081b7032d480e11d814103fd4806243823f03f547fe0ef807aa3fb08ec0ee813b03fd47ee3dd87bd204d47e605f89f8a2d745ac02a89fca3ef0fa41f39024a2f7106c20e8a10a387280416382cb1456407e8db89f8a363205c410902aa21f280c4258ac710993f2e4fc85dd1f9617628f4c847140546fe46f8a049f7f08ec11951f5845608c47a09131847a40a28ccc5ff0c02284a8a4c9151222243c489902b0bf217ec50951599c8a245c7235185911622448154f03940640ac2a990eb1099459e4a787b5127946e60fc8a2f03f945b634d89fca2d7015c28f8a00a3ab0a1c1b78350a2e7126c8b94f058aae16e2776c9fd140245a421a9179058206a47ae8eeb9e7e40a2778c9ff0ca61b5c38f4eef9dde3bc47758eed205a00dc01d8f051e0e00e44fd91d522d645b48a689fb140e12ec4aa89ff0e6e161c32c91130e3e1c848dc90fd12e624fc3d787b5140247641dc9166a2db45ac8ea8039205a45b47818a07097627ec328895513fe1cdc3ab91130e421c947ed8589204e1ed44b8893e9e0727e47818eeb1dda41fc8c2810aa2db27e47818eeb1dda45b41de91dca2d700e44fd916b1f9245628aad1951215473674b84a71d313f264ff87371f9145668b5915900723c1c7828eef1de23bac81691cd13f625544fe915513f625548a487af233227fa8aaca01058a110c464919d13fd47364fe916b22b2475401c89fb006e3c1c782803b206a3b847778ef11dd63bb4816916913fe1cdc2c391cd22aa44c48fa895d12ca3efc4b2895d0f5a23443c69129200e479c8df91e89f7f4594391871f23721d2c3ac86730cea194c89c90fd2252409c82a8f83084a454c80385511f7e17b42e585c923ce284c88791b1225612ec80f902aa3eb27ec4fe916913fe1cdc8e691310b0e47d44fd873711a21e348e1917b0bce44a480351f5a2ca196438f516b9dda3bac781915923ba27e451a8104a3cb10b48f25159807227ec4aa9158a37f46fc48051ed93fe1d3c3688722a3231cdc38f5159807227ec8ac873713fd45668ac919100723f244fd51eb910621fc8154fdd8f6a235449e4fc993fe193c2c387530e4145668ac91911f9200e401d91a913fd45661dc8a00a26327f487f84392267293c0d74fc9806e00e44fd8f05007640d47778eeb205a3f2439b89fe9f933f244fd514792de451a7e4d1b7239a27fc2c391551f92401c2f3902b22f61e1c8b287232372172487f912a9f9327fc2c38895113e3f248b287230e3e46e43a587590ca644e487f902720aa443c81585e70aa21702887c787233e406e48c891b14253f262c391b70f5a23443c6917b1f9246e43a58759227243fc82a8803233e240480d91369f93179c8db85c1077a3f228c8c3bd13f13f9689d89a0a3ab3bb477891d51fca281c17b8394a3df23344659026a21b1ed43e951d3858a28027f2cfe51dd647547788039007627ec78391d3221a280488e911f058a260c83d91ef0c5e467c4aa9190a3df00e44fd89551de247547838eeb1fca443450082c5130600e48f780391e063bb477580370076443c778903523aa47747f2910d14023c1c88f82c5205a27ec8e991332262447483d898322b240ac8d98fdd0846232448591eb0ca21a0435291ed208a27a44da916aa3e7316463751f19946090465251ef93f619444648942a3db27344e891e7142616ec40985830faa1ed481351eb8d4e20544c55159a2b244d2886c03700763bb47758f03221e47548ee8ef1226600e44fd91d3226a40d48168955221a46f450151e98bce479c81590f70f0e1f64804890a9fcb00e44fd89551fc9479e2f591df8bda46527f2d1d5221e00e47818f071e0a00ec01b90351dde3bc47758eed205a3f948ef516ba37a280a8f2c2910599) (ReplayFast.packedGroup 6 0x39f2829d05324d63802829d19b1c1d428e851926b1bfd428e8cd8e0ca09f413c9358dfaa09f466c70450b3a166413c83e8d22a09f49bc69850b3a4da34fa85dd0bb216641f469050b3a4de34ba85dd26d1a7942f685e90bb20fa347a85dd26f1a5942f69368d3aa18b431485e907d1a3942f69378d2aa18b49b469c5079a0f243149558ce8a18b49c467b50cfa19e43149558ce6a18b49c467a50cda19a43149558ce4a18b49c467950cba19643149558ce2a18b49c467850c3a186431485a8bf92179430e9318c24a4bb497486190bb21662fda92ed2631845429e853925d209e428c82990a124e946de8db83d113f1445e3dc87af222e0e5286fca07092e437a8ffd02f013647fa952d03102fa054c09b522f9b7636f491792a4a5730ea495c539f8752280c4dc92b8a73b40bc2a9854ea73740bc2ad854ea08b41144f45399a05e020403d501f87360f1c80f5397a496250c21f8a00a4a740cc9295395a05e02ec04d807aa49340bc9245393a05e160c92452098476050490492029fd740c47f55391a05e027c03d5149a05e47fa907d20f140d3efe0a68fbea333243c48891992291478e8f189f89e0b16247825163a05e464a8d7d1af13f1411e8239162a71f49e43ae538d940e0c0487150e9a06243a2878d0f1140d4e2e5e785ef17994e261aa8a6d06ad4e1e2189047078212e4263538586b228dc1a953838b762a7c2e0538193f6064c5258194a6ff281c23a8a7f08e144f689e89faa38347048ee510591a644129bec72113fd4dee81b80b8a6f31a744fe537788ea281a9bac46d140d4dce23b8a06a07b40f43b253718d3e27f29b7c6a113f94db61938a02a6d740cc3b85369a082262a9b3c8e114094d963fc8a00a6c7411426153618e4627fa9afc71f13fd4d764268a02a6b721245015359a0aa27dc31d5357a06609da9aac84b14054d4e81a8540a6a340fc45a50fba1f628029a7c80314014d368188136a6970c9450153498652280a9a3c32b14054d161978a02a68740fc1ed5341865a280a99fd02f00f54cf68168034a67706bc4fe5339a07205ba99bd04108954cd60d589fca66706644fd5331832627ea997d03500dd4cb60c789faa65706544fd5329832e27ea993d0310c254c9681e8268a6470b0c500532191c6281298fc8e514094c7633e89faa63719fc4fd531991ce281298bd04513d14c561658a00a6270b045005311934a281a987c9a9140d4c3682389eea617268450353098e4a27fa983c8dd14094c164d58a06a607269c50353019346281a97fc10313f14bf608089f8a5f711bc50352f98bbe27e297bd02f0a9d4bd62f189f8a5e717644fc52f18bc227e2977c5db13f14bb639389fea5d717744fc50618e4227fa82ec71d13fd49de82384c6a42f28144b19217237d4b1e020850713f542d685a92c717ae41b45e68bcf17b217bc5dc8bbd174e49dc5c6905b171d4b1e963905d17722edc830905d176e4b1c975927717522e44853925d209e428c829927521422c8c5138b24a0c32e8c5d3906124ed4bae5c680c1171d47ae6dd91eb1b794ba64ff871f156e1c8a778c9ff0e6e3bc2973c19113f54b9615582b320494b8e50389d70da248b2970c0c9018e409296fc7330ac216f296ec3ad07314b6e4fe817d02a641d2803c501200d4b664fe814d036e44e296bc9f904ba013408052d598a61aa462a5125a24a2812969c10713f14b46443888d14254b3e50082c1058a0a0c7859028a59b25c4965c943159e24ea93ad275166d417682e8bc0a4cf499c74a52c9a4ce3a4a963d05d1785413e8278b62a4bb49745b952c5837e1abc4fe52c382f205ec84552c192ce250a95fc0a104ba08aa95eca030f02226c42352bb8876109c50852b994060eb495bc781109d4ad673789731ce1495e81782ed24ad4ace651870b19494ac66dd88791b794abe86a83a907394ab635681db205640ec81452ab99be49e466e52a9996232cc6518ca5192e299464752a79ad620346b652a59112284a951c395147e0e7a950c7530e394a7e398871ea53b10dc4c08a00a53743b423c5299a2d614744fc529792a2492a94ac2ef0735494687b925120554a4e0d889fca52349e43a6874f13fa27e421e805320e94a3e16f839aa51b25e48fd893aa51721d44388a12a513209441490efa1de281a943c0a1094608aa942c82514054a0e11c8232a5030e8c1d9839ea4ff10d40ba8418a4fb1edc27c87d2a4f7195432e9026a4f327fc93c82670eae27f293cc75b13f141a62b985d8a34b469450350af93fa18dc8b65067a22a46e2835c9fb222a093c0c850579f663ee43e8506586fe21e45015063858e2802837c66d0cde409a855d02d09dd42b63348661204d44560a1911513f5412e3d7894f0fb541664fc907f146e042a826c36106ba2842828cd6b05ba35b2939d27320a2413482c90b717fe412c85690ab20de418c832905717be2f345f08b8d20d6419c5c78bcf0b262d82833cb6716f6419c5c78b8d179e2f345b78b7101da17144fc506797122ddc5c38b9d175e419c5e250aba1562e5c857906d175542b6857906d215a2ebc5e3906f17c141469318c28a4e730f461d9273185641446165273a16e2fec85f90c720bf498c61350b7a16e417c82e8bc724e642b45d8505f97ba41745e08bb717722f6c5e78a49179941769398bad175641ac93bd0a91725)))) (q (q (ReplayFast.packedGroup 6 0x43ce4b190f2a9b725c485754d99c5a535e71e8e4ea9ab0f0c95154d3a0ca40a2a68d3f7277a45bc9e090c7228a42d2a67c709205553361cd8a6f072d532e6418c96a9931f5456187d6a98f43dc815877d209553162aa92f6a98746fc7f69318a98313d485554bfa5ea2a8497554bd929e1e047dac7d31f6a1f6aa5dc4fd0bd216faa5cca05129e22dca2b54b793f2179c2b592f8a96b120c97d54b394061e044e591e8a96314044b187d2a95f15bc97b54ad913214042b0873f0b7152ae50287810c4a485aa49c737292552a695f94a720aa2402a53c4a302b24afaa52cfb91f6a16eaa2bca052892515aa51c213043241d2a50c49b26e9527e3e587c92631527606180c52049526e1178a4f046152660f581e92829525ea1e9292a92b252c4a254938c9e1ca2a48c6d928de51b48b2548f940e126c8d2548d8cce4172a45ca070936460a923c557248e458aa44c9b9140e489c0f09224a90f41745599360a90b079c0f29414a90713dc8554f33a84248448128f3303ed52069069360a8ff08ec0a69440a8fb198c32f9026a8f705e48125479a332512427d9382a8ef028c05092f2a8eb2814509918b12b64c82a39c74b0eb2462aa38cfcb25d63ee4a24546f8cae194c813546d89f242aaa35d02524225192a34c13d28cf05549a6542185f2030ca105465827a05c49a654638cca25e449d5461847a0264117545f940a272c3c09366a8bb194c7f5545b8abe179c2de5459a05643dc3c3934ea8af281498c931f0efa188c8155455917622f481354538eee4daaa28c731289f1964394544d8382071c880544ba04a484495254499226245481554478aca4e72a22c17513f648648c85443a4f24d82a20c233147608d2899c9fd226643f2a1fc65912a2251aa1ec25704be2842a1dc74b0e5a4df2a1cc03d018a05cc99e5437851e4d5a8c1d183140d50d6503849b26ea50ce0f581e9204950c693c905ca85f1d2c3959360a85b06dc0dd9100a85705dc82e542982a64d32a13c3e507c64092996d32d14aa4b9aa12c1b7037640a2a11c65912aa492aa10c09f283f02048a4541d84a647b294bc659252d506e50389b9117e4c02a0cc58f25ed505e1d7889b1405505615a82b72049504e46288c7204d3fe6462878b26d53ff67fe8ff9120150466e48dcb23a236bc6c88d9aa81f27fc32787312611428672490a0a81b389471d540b9c4a38da827ce171bd6413aa04cdc11ba9501e9d68db0a80b365c6d854039b2e36aaa00cd711b0d4e8e6a28d5aa4df35146b05271a4e249ba9d5cca9197943266548cc2a18b4e8464950cb98fe324a83ecc7f193142c68588c6ea4c7498c62553af9862312a9dcd26318894ede6188c44a4d749ac9db93b91c3149ae9358e26a76f4ed482793b71bd94ed69d993b51bad4ece9d893b31b854ec69d693b11b594eb69d693af1b314eb695593ad1b114aae93692ab1ae549b6936907d1ab949b693690cb218a4324687526da4da351a865d3a921964eac66a53a9a74e4ea465f53a7a74a4e9c65553a5a7424e9464a53a1a7424e8c64053a1a1624e84638520b94be120423e920aa16342e48588c5aa173498c85c8c46a4c743049318c32a53f27fc0ba8181253e27ea956c6ab03aa4ab29ffc9ff0cc61d4c2c8871ca2ff197c45e90310c66187c8bf51939066155481786cb0ade464a8c4d031118e1b5c8c453fd930a18f29fdc9850a594fe64ef8838a4cf277c3cb50a593ce1ae2934c4a9028d42a625e8420a16f42dc854525da16e2ef492e926917a9430685b90c1214a2efa896d12d24cd4efe9df9266a78744b49e153f7a77e4f0a9face431ca94fce7208e54a7e3390c72953ef9c82394a9f6ce1f1c654fae70f8e30a7d3378482953e79b72373a9f2cdb71b9d4f8e6dc8dcca7c336dc6e653df9b1e36929eecd671af94f6e6b48d7ca7b335a46bf53d7a166354283cccc920f14f566659078a7a7328465a53d1993e32d29e7cca1196d4f3663b8c8aa79731e46465273a4e6319a9e4d27318c942a65de90c0a16f42dc8548b94a16f2e445d450d19d52434285acea721a142fe7548eaca18f3a9c75653c7a78e313a82fd3c7189949ce9e3927318a1430e8618c34a78f4f1c82f90c7217e42d485b8bfca78f430c61c53c5a18630da868ceab21a145be74e916ea4cf3a3493353c39d16499a964ce8925914f0674392c8a25b398c89653bf9cc244b293ace5f24e94ef672e9274a143396c85053bb9cb24282935d3b91c29414e6f99052a14737c4851519b9bde466c9358dfca337466c70553b9a76e4ee46f4926b1bf14ee68cd8e06a76f374c9dacdbf276736a49d8cd95275f36149d6cd6f2557356483ed26d1a8542ce68a90b2a177344c85d50bd9a2242f2937cd0d218949b6864926d24de342c83e8d1aa4df49bc694526da4da34da83cccdb20f1433e66c90cea19b335c866527199a6432a864d3ab219249c466892ab19c149c69388ceea75732ec9d4cca7274f32449d2cc7d274731b49d0cc572163310c85cd263185d43065e9925ca4c749a493190c121722fd45e890b0a4c7498c6105269977642965c88ba4a14f2c9485352659646429a868d0d124ca429475b5265a4ca3afa868d0d124d2429475a5269a4ca3af2896d12d1cee49a4736512da25a3a0293ad2751cea49a47355275a25a39fa850d0a11ce649a473450a1a25a) (q (ReplayFast.packedGroup 6 0x58b682a934cac571b444ec89acac530d545348352ac4f04fc9b3562586b20a0c81455098f1e5422b11c9ff28de4642b07cf8f1f16583c4ff562180a645a2b05d60b1409587e4858aad120958760508354abef27f4afb961b940227f4025843523a63c348bc561980924702b0bca05137222e4b054f7984723de2b0ac0a113f1584e39985610b71584681a9028a53b474c88e929d20f62402b07c73128de4d7ab06c6c5137e26b2af7d5ef13f9582e9b38aa92631582636889d71359581e44894492c0b40d41b79028ac0704ec11d91b8ac031e3c9b555ff937626b2afec233146a08baafdc9fd267628a494955f9827a093c0fb55f780a63bb2afac955128d57ce12a81f6abe349e43a695f09ef33dcc7bc8a10a12b25fc84a555b940a409ca09955aa81f503c4ff55f1814208aa796cf2d254957be02395ed84ba41d2af5c8b913aa26b2af1c8b92bc557a6974936124f244e2a07c74d281d579e05092feabcb022c9a34fc5a0fe3c6c97e55dbabb63bf491090289f533ea47fd8fc4abc7275489d89acabc319944fe55df8fb63ed4805902aabbb275c98555db93f2043c04b92d2abb322644508a0305be0e7aaebcc5318aa07540ed9028abab0f2cae9c0a1069d484e2f392129e874b9c7a19330aba307dc7a281faab9f1464975529980b24a6450055cda1aa5372ae5c5910cae144ca36534b94064d2c53a936cab93120c9b655c793fa053c0db933aa09f40e481553e9a24e29c494754d1912a227c5095547940626fcaa3535b940655149ad50c3a4ca31044fe89fb185a54648618c4918b94ad695a94d0a77f4ad49df556baad64fa2ab6d56d2ad6413a850d2b521414eee95a93baa4d74994ab6956b214e53dc9358e3aa33755ac8cd53c5a4ca4f12938d4f724e142f6a7b90bca17753dc85d53d7a9ee4f5a82fd26520bd571693290c2a4c7429c9329262a78f49949e353ada14e53dc93293ad1b5549b693294f7214e49b2862d265214e43129d2d265214e4e929d8d0a729ee49949d852aba14e4994a7b92ab1b0d4ee6853926527714ea693290a727514e9e8539265274e32f2858d265214e42c285cd265214e42e2860d265214e430285bd265214e42da9d0d265214e4e8464c53cda7924f329e5d3c92795501e93294f7214e501a9fbd2b527ed44b695a912ca7874ad49e15275a56a49d29ded2b527794fb6ab693eca7d755b49f550a3aad6428a829d56b1bc6414aae1d56d1c355706ab68e1cab7f16242c59026ab7b227c98b55bb893e10ac1e28263097249daadcc157269956de812908b051e0d3aad5c7332b554ffe4ff93ff0ea61994813858f20b94a8695089feab6b056411955b39406409cad3877523d156c62c28669290556be8f88cb0a42b27e47cd850b242956b6387870d205556ae3a986650e5156a63c694fea6ab4d6c5619354ab4f20ac4169026ab4b10bc0aa9074a623275c4dc9310ab474cd452b9138ab4324dc9af559f940214644bf9364ab3b0da41b88a10ab37281c36889d926154a3e1d4928ea303281c24d9180ab332f3c2f78bcca4bb280c6c991d124b9565e2518159045956564ff86d113fe47b43a78ab30e39564e45c9449263d56468ac8e4eab1f1dfc815558d8e7e4c6aac5d0a724ca42e48f990b125aa3102ac4c50909e642aaac3c087047a07faac2c1592525560e4ff9061261216448b255819aae35ecabfcd5f2afb35046a451278752449aabdcd771a824e8aabcd16f27824514ab45577a0de24eaabac7ad0f62409aab9c39f299a0aa4a4e52738f5e25028a7d14f0731559e1dc82df069d55c64a78944a79349949e49571187e55bcab39272aae3417c939556faa3230aaab6ce11119e384a932cbf1222a2fca853d0a70a0a4992ab5cde711423792ab4ceaf21a1559e86193c6a4fb13e493e90050fa9559696a8c2caac7224491c5561924a248c815555f93ae23244d6555d850e0d7c9c25003a0062422aadc777237d556614883b906b1536ea6d89fcaaaf013caaac03d2679554e97c8fad25e5554682485612681553e2f484fd2976553654e85baaa9717ac2f68a12aa9327e42f3856925e9551e50187830ac247a2aa2ca9f1ffd550e805900526b555064fc902b0a1a4852a9fc9f90bce15a497c553d9dde011499e553b885e1062a9cc56d22c544fe4aa913ea08b254c82255378faa40143e9553585164d5aa99c94f1409539604994e4a007400c48055318be617c4509552f855a54b61dc92a29e973d2c814531191724c42a78d4f10fb554ae2b98704aa530b4c8145527840607eaa92ce391c95548e62981cd18a9548696a8c41276d49766cd906d9b5e371285bd0b720da4972a8fc121264954766a48d5eaa37314c3598c54aa33314c0df8c54aa2f36ec1ba8dbcaa2b128c148834f15060d6aa89c9fd0c5e24247f7936eaa2338a471c550f93f2028497e54f3a9e627f2a86d0c72169542e63d8c82aa1341ec1ac550791aa53fa8c2cdbb230a36f2a82c95512793f467ff8fd123d1540e50288bf2a031e044a794c2a9ff1dd49b554fd855e0aa481254fb9b26366aa7ccc530d563152a7bcd0723463422a7ac78111d153ce31b8971215e3ebc9b754f1952e1f62a77c781209553b608f8125205153ae9939026a9d3072c99b54e79b663722a72c07d267d538e1e189f8a9c30144a1c54df851a4d5aa6ec3a9072d) (ReplayFast.packedGroup 6 0x47c4656577992022b6448157779ad635b48289528aeeb26e4af55773a22a22e489257718e5a1ce450950d7a1ae280abb7c42d07f5435eb1990d6ae0b280c4399704aedb231c7f5576b847e08e450851c7812a471abb4d1d90b714e762b3939caecf08ec0a895fcaecb280498a8a2b20c55d8e4a5896b128d5d8636486cb204d5d7e6b591b11ad95d76500843d2eb7014c98957598c6a4c9aaafc6bf2abd5d5e21e8a00aeab0bec98556fbadf62a4ca2d575381420ef41a757518ef622149ae53c7999e4a7466653eda7da4f1cba78c48a78f4f1c630574f98a631546208a5b187d5d366c182fb1b015b86b70974b92de2802ba4c58b29055d1ea0994eaae8b12eca6ec2eb29b95d0e50286250f025d069838ad9237d5cfe91389b9268d5cf6500828306b23da488e573b8b0e27e2b9cc80d05a62802b9bd227089e4c3ab9ac1dd07c256e2b99c9ff2e631994b30572f811a093c0fb8a5d03e93bee77d9332ae5b281c45c90bc9ecf3d6c7af93409edb3db47b39340ae573d949b6572985024d5aaabc17b2aad5c9e5029367158a4c7ab92c9fd02ea41d2b91c58f0b22409ab90ca0100a60f0c989571f837a06e4508571d917e45944d6571b8aae4bdab8cd0292262022cb46d68d2d1e3c649bd5717928a2ad449d571593f20ef477e5713985a4ebc4fd8c5d18be546461f93b6ae230f0ca7e91bcae1f1d3c2c392f8a89f1d3c2c3944eae1b41bc3a785870e5145ae6e28dc72562369ca015299a53245ac4fc570ba0921702b84c63712e22402b83d07320e95c163bf935aae0714542899312ae03145428991d2adff1ddca5856fdab4e59eab7dc55f0bce16faac7ca0513725124ac996170c42563ab7cce4b24e95bde0fe8a3303fd5bd60e181cb22015bce651824719495bc6501934114664d12b77c48926c55bb64dc90bca79f1d3c82e53d3a7a64f3c6518ca51936299464756eb940a26ec8df4fcf8b763f3c2dc501da37e407499056e9a44e26e4b2756e79dae3b74845828907720d3a85eca0726022b0498255c1a0b64d7aa38cd6b103e35b2a39c9f928e651c2a4bc9fd06c20d74a169496a0a7414cae053eba0a64faa866d0cd2179417e82f8c60a7db4f1c63155c1ab824fb2b72d5c11c5d42ce8cd8dc11bb54ed6ab694f7214e49949da50bba17653dc8598d52adc742ec6a755c3a17635328cdd19b2b85428e6ef90a2adc325c422189fca53b094c3a289faa23f447c94e5459a8b22802776d61b1dd95ace7cc96b2ad733b6cb5c567b9f2659ea89fc971119244fa988c3e926222812ac9d593140956ae2c395aaad7f2264b5f4f2d9e6a3cb290acf992429555e05e9556ab531eb4ad455a582fa5692b6fd311140d3d467a88f4f061a0d62a83c7b52a0d54ce13d95330fb55b7633289feadb7161c3a585eb25d552863628a070d8e5282a17d42f13fd3fe64188ff8aa871b0c2ac9418a8d305c4a34543ba87627faaa2ca07137222e44d1500b85ca027c0429148ad7b0aacb5e55b18f6e56c2b50c04d2d41519e1f09466a6ab4d5450155a3ab4627f2802d0051406402caa29542a90f521c4ff56d98d82186c3299326a75f4f149d756d785c20d6ab6ac2df2ab15b4e4ea9304ada32554a9b56cf8f02253c3e956cd93b24c0ab65c3df07c24092b64c6c526015b1e50391f725f55afe2b096bead8b13f43ec56c3a3ee4d5ab60c9b9140d5afe3c089cb10a15af61ef9534ad77377485156b3ad662812b5cd4272a695ade45f89b926095ad64128a06ad6751243119366ad63187c99355b18a2256c2b57c9130f122412b56c9c9262d5aae3c494f320555aa627890aaad4f0f0c1d056a58f0252c2b51c9f925a628a48ee556baad64faab50c0bd02e65552b4fd6792cfa2842b4ed0b9216247cca8c8c3ea5334a6428d89fca4d349a40c251c793f24b4c51591c69e333c6478e81faad3722dc4b7943ead333884502940d1ca24f0c8b79569228a4f0493a91591c955a5e6e29695ab8637648cd56939dce3b7c898809529355a4608c85ef13f15a3e7928f2b03f55a367908f2703f55a2e2de8a930b7d5a2632c87370e525a1e36786cd204d5a165e78bcd023256644fc5591940a38847148e3f27ea4fdc8b79569228a4f04ac893bcaccf3c84b3356838e9e27e2b40c9c5262d48364ff920d2cff418455f935eacfb35acb398d6cacf7487c3bc936aacf335b46b582d72cef4a9c50056759ad629cc6b65673901a0b6c5005409a81255b2b38ca11085206f487e566f8f8635b2b36d1591c72388c714566b93fe4d8497492790e9e27f44fc805325fd59a602989fcaccf3c9c0fc5377940e4bec53e9376accb27fc3a3872f26c1598e33688cd127559864ff905d154a4c22849c96f2125597e15887b3140159767b490289e4707dc79181fcacb7325c656558d93f61404ac654d9a77a5704a6c5259a4b25602930d26113f959667e29424acaf00fc0dd819aa26308ec898565585d6594e2418478aca3281431091beac9f281c24c81e126fd4a460ab9290ac9b5124484564b9402418c53491d2a35746ac4fc564987be50dab23c13d033556b665195ad194959160eb81d91421590e04e933eac83377471e90a32c7f5704716563d814258a2b1dc43520e958e639a895f262d58de07480e503ed58d682481f8ac67157c8155631a5fa28f497f546782fa519ab17d115260d))) (q (ReplayFast.packedGroup 6 0x62ae4eb9848b15313ec2f49382abeb1ebcafa544f8da2513a871c2f721c5629e4ff97c32f6562969099382b1471e0491c58a18d9e623ac4fc9cf142550fe45b943eb13b0c2c1909844b0f730fcc3d89fcb1373ecc2de5899834a4bf2c4bd715312b48848fa5893a3d21de4adf58918f2260e2c47c5712e356236837987ea5db4a74976587ba77261eac20c5873081622e7de9026b0ef4fbcb1f9876b11349d4abc54b38ac252cac43c8990f021f4ac42c8ab114a462aa86d12d25925432c41d517205262066dd836f1b7961fe4a787af128d61f60f2985caeeb2094bba587ba3e65594c06557b9aae352c6af957aa61b22a49865879a06e5092c3bce3d1c525be67278e392df255e2b02cdbb1b7a545cb029184b0eb155ca9c581982966062c39c78123d161c65028f991f3a188cac9586f940a1dfcbff586d8ef21e349b550d7ae0a435aab1c55f2ac561ae1ba9028b0d3129c24d920eb0cf1aac356902ab0cb04f4b9a586393f21d4ca5b58619f3e3e7490992f5153654fac09cca33026329290ad213242a142c55092f4ad5341bcb549026b0bf512448591cb0f0e18c4815585d827a4d32c2dc2f723494ece4ee90929f6f3eb47db9378a4cb18c48e554b5940e0baca5a54c9a99213f492850a7a06e40aaad9c8992b655a2eb4585bf0a0a4b9ac23c8250f1e541a777ceef308d6126c249026a007400ca6754f79402436454d934eaadb144ca41519ba8124f1cb4ed1d11b2154368b791452a195f669e09144a6d30bdca9752c5a58a4da2ab4d29d26bd47368e69568b01b6034bec969cad334734b4c574dae9a6034bec919aa76b5d34bec980d27694f1eba697d9301a4f1cab694f7214e49949d98dd4ab234734ac8558bb01a5f64ac552b5a39a4ad2935d74d301a5f649e3926aa8035d34a0053dfae9a4f7a8a1d74d2285498ebec9262a75b5d34bec980d278e4eb2862d7d9301a43129d2d7d9301a4e929d8d74d301a5f649e393b0a7735f649dc53a9afb260349d453a7afb260349d350b1afb2603485850b9afb242e285bd7d9216d47cec0691f2a7436034bec93a0a79b60349e653c9b01a4f2463b8c8ca80f5d34c0697d9278e501a8b7d1cd22dd45168e69144b0b35d346c55857b01a31d2c2ad80d18e5614eba68d8ca2c319944a788bf0f5e4582c28c6d70db247ecc27d06f128d613644c85050b7152ce44c94b2b09727e43a7921323c3478497c5849a3de18d4480584780864cf2c22ca0726e6298497d58438b0e484c2e1584193f20f0c1ca583f872e290c1cf583d8c5e2454bde54cf8e0e533ac1dc09525fd60e64ee9708b06f416c9b052aba5c20e52aa0c3bd22b952de4fc8587114e52dcaa0526db01a5d34bec926d280259d49555579a39a4f0cabc534ba44e60c49a558359fb63f8c8df583392a2196449e583193720234501582f8c3e5baac16c8c92599530628494c0a1934324866582b91924b8ac14c9571279609e50389bb2d916096a138478b047253c45f893cb0433ca4785965cb03f0f2493b581d82b25102c0dc8bf2ae1606609c934caceb3554b3a8d56a797603463a93caa55332749545621ac422802c0bca0711924c3ab7ac95523395136a2696f5209960562de8a950b81538e82d858729c646f27dcd0571f722b3c3ec58138492091c8145811acbe416c1ca83bd0b0e27e2c07c66b02ee27f2c06cc6903c631aaad7cc8f193656bac05c11b25fd60261449024b00f1d4cac15805877a27e2c01d63f1c79600633292ccafff28144899318a8f705eca3d57fda4125fdabfdd3ab24e15fe6a019408afef44c4814808b03fd5fd61ab8a3b06b15fce63d91f11906596abf8c24f2b0d5fbe1ce8a7107354d9e88a9366afdb0f0c05f8398afd70f0cbf4c0bf07395f9e1838394afcb126c95f57e3afb203d40768bb9179a42e2bf0ca01086a0ab498957df91420e7abeed7d913f22edcacc90b8afb744c411a50c1a1825f665c6905b171d5dee6428c972ef5457e24d915eafaf570c6b157d5940622642b09238afa70ea4be8c0bf07355f3e3da87b7204d5f3624d82e3090644445449182af974094be4c09f069d5f1e502894f26315f161878358af871b043619026a183430485b959917715f064b888b712815efe3369326af7b241c5658908af7744548df57b9874a0e62827c36f1116413aae9c4a32ba55ede14884a32ba95ed61b1809727115ece4ff873325d15ec64ff86c525d15ebe05097a4af5b43346568cc0a6a74d4c81557ab9e9240a2bd4cf3704555e9eb4a8e28af4b0d3c53a8350af474974b4a57a1a20255741aa809720513c969b68f252689466e9e3919b24ca53dc85393b31bb543369e390cca76b4f1c9da5271a78e49c2867d3c7219d4f569e393d4a0f34f1c83c526da78e49b2955d3c72555413e8279028af3f0b84bcec27f26ad5e6e464896f12895e661aa8353236e41ec9a757978192013499e579588f611fcb8f57939e263c54115579182b20fea78bcf131e2e0d3abc7cf4120515e3694c851120e95e2e1ac8f1f069d5e2624b84a5261d5e1e44c85010b7149666b29258af0b161c3998728af07079c17f809d273155a66cd8db527ce55ac9f793f722de55a48a293c1277a393c71e963f2d763724a089781a562369aa85ccb125524acca85577f98a61ad462a4fe793fa14643a98fe6aefb35ac4088d6caef7) (q (ReplayFast.packedGroup 6 0x658e489878712155fa61de97e8b2c30ef4b0e595f84ba4bf2b18c0a104ba58c2be8c3bd2fa16576b728e3cb2b7644c9d558d38d7a634aacfc78d2b3d626ec4d85b8b2b341ecbd2595793fa3104a8c93a4b2ab30b44fd89fd18825464c8a59459abe4332c7ad8f52dc23fdc96558f5b1ea27fcb70866513fa10f450087af32896546ca880bf2d05654e3d7965f2a5a2802ca8d05b20b9653e8f88cacaeaf5b8445f92cb2ae219943d79756b29b487c4a2594b8f6e5a1aca4cdbb1b7a0dac1b98a10b0b7281c24b985ab28f00fc9995945b1b62812941c2572505650e9709540b2833314867593fa32e4572c9ece45122e391ac9dc6bb0e664d82827c375209d64e68378f33ad0e1d3cb305543a84e593a9cdc74d2d0e5982babd75713f951ae837921f128564de786965c9efb3174c2a592d927e2b6c49d57cba1165f2ab76ca07117e5bb29e0d76b03f564ae17f992ab2675aec6e2963f2d2a56428d3c483234d4ab69568c54af930bfcbe450cd9aea6162c7ad8f52dc227fc8668a04a797097484858f5b1ea635c50252eb9222243c4fc87530a324bac7e58f83a10a5122c8ad3b723e563d6b7098f52dc26454b2f98db1409638eb2f9928b1eb27ecc078ff7259564d60f281e720496456500991532525b84c9a98db140964d6b7099350f6a2b3c50089fb322a27fcc7a8a2d28720bdcc718cb909620ee46e884291a823e0c6ab824f1c6a369c61695c527da615c9e58e570cca24cc83790c3205e615464493d320f24f5c24d9933222a050409e91252476281471090251d0a45643c0891531be0a248df960508a25e2c1ac89cb2eee31ec9ee8c832552331486795c31ac635e4c2993df27c255ac9f793f722de42fc868914527824ef47278e3d2c7e5aec6e48db31b3e3644046904d047207eac99ca01077264544ff98f5145a0bdc4fd94390f6a41bc24d973d205e19b433287b731c612c42148f83049e64cc5008429145a3e0c127819d036e06e40dd992d2e7a40a4043978b2b3a0a241aa90251e3a0794a328451040164ce999803f226264cc0a692d92672097412b89f91efa5c8cc9b825d13f240bc127968704425b9c2b6946b2736550c2288f32b26f4474c8c828901464094a35954308a2580ac9acff7259564ce81492332b3a3ca4c98c257264964be78e8f2b2c5164b622d845931be519481258f593fa600445b8a04b2530bdca965927a58e1f4aa9ccdbb1b7a620c1b9836b2c8964564ff99152a72649ac95c09d069d532644c94c8a0af1b3cc3a5927adc2281486696e1140a636cb2f98d7140228b43c0894f116e226417b849b291261bc98c91bf2f762454c08992720ae40ac2af992ab24f226496f82f72912078450083b92e7a0e7cc9390490abe512481a84fd226264a49c15927b24e63d2c95cfd310a164a694e81feb24f4a74c0a592589fa5122c6bc7af31ad648e0ee992182a64afac8fc6d12cc164769709642b1ef07e452581fab23747cc642553993fe5b84a9c8a05219b281c46492cb0cde5514c6d87b522c954e6b7095390f5e636c5025539985a2e8c860971330aa32e44fd99152a3227fc17b81e109363fdcb7084b11f063744500842914020ee46ab95c527da4f2cc2b8c8927a641e45d190c1300231049db91f3190a4aa466290cf21764b2c337866d23e2226472b8a0531b61ed4be795bf0aae54e4647977b19824334b718d6327b25604c2993df3236028c050971b31d245949d58e8524e263dac8dd49b06aa08e4bb5904d06d6443ac7bd57b31ed6466a4d9221226154e62c485570d9e54e4b8d89f90e061c04ba99917a0f62402c8ac9ff13fa19947fb92ccb22747cc865591185be643e8809232a8e335ac6b694711036284ac86cdbb1b7a545c82758f79c6a2814710915931ed60aec158a06b0c315a4c30590ba77664269649144b20f352c6af504f9122413a91fc9fd215a48fac82d0cb2ff5640e6ba98591b3564061018205069d63fe6b582d31ad955eeabd9858b0e726e4c3958fd8f025f1ac7ad815257a1bacc7a58fba892241ac33cc5318aa575c81b9866b1f327fcb98c74d2e616396b1f8e8531c963de6d38da131cd63d6241832303ed63ce6d79696a4670d641aa8283246563c64dc89acb1df330486658ed80fe4cfac75c09f2722488403f9028b1d32e8c4fc8bb72b324312c73cdb327ce5044ab596bb27de58fcc72ce3d1c9e4ef4abc58dd81424b5a7bec2bb06b23df4c6e58e383ca079c23098df204963864fd81bb1e0e4e02c6fc28926ad63767b98a109efb12347be8358b1b722dcab853a9a75249c28d5c0a323554ad6063809d25f9535e9f7963f29ae4ad2a64d0f72991636627e87d4b1af22dc4b79570a487233c9218a04b1ab391448b8e46ad3b49e43a695f114ba0284116516b9b3a36bc8b5969d1b89634e31a96b0b1a35c8c8138513215557d646486592be96336c668a04b19f185c31697beb19b272ca5c58cb937e557ac64c0a12c61631eb9198c0b18b092c99258c38ade550ac60c75325422aec83058bf8f02253c4e591beb17b1edc8b258bba88e409ac5ccd4124d962deb918fcaac1b23244ea960ca8034e8ca0057098eea5802b55c9dd13fa5aacb8457b987625ee2c5ad63113f15b2650389bf2d9162ce4ff86590d8a4d7ac58d1572a714f1e9e393b11b4e4ac4a0458afa8fe48d2c56c0952051) (ReplayFast.packedGroup 6 0x69164cd92cab4872b4cbea5a419af2614a8a2c7af22894acebfd92b333bd466e9d6919ab47f1e043e95a15b42a2802d1ec2a931bd68ee5008d55254e5002d1cd7cf222e40c49705a37aeee40dcbaf5a35913213dc8b85243a4864dd2c99ce2130ae36cc9f2956b326553263d794c8a4835f3c9205a33877a4fa2a9ac2a92a6963b6c769024a1a3155c4dc8781113247a416f90d0b4630ef405f97eeb45f56fcbd950d18f0226e49248557014661cc4288365271145be8b790d0a3bb025c8ee5a15a1ee6852d03da072891689617b9a24b45b5054a4e9390b4570784b2a5a298a2e5d22d13d07b0f225d4ad12c3bd2c39688e82492bcabbf3f44aef8ffea42b3e6490a591d856a6474a0a564586de5912a2cca0121ee516428690faa14737148515a2192b2243c98c5a1fa2d6428ad0ec72f0b795a9e05f96a6b4375b8c6b15a19807e4e02d0bc5f1205565c6cb8975ea72b07ac9ca5a158a1e4362b21c3e923ee4374b2150afa15e27f2d09d18b1426256499054eba8fa53aad08c17930b9683e4ea849d22f9683697096a6b41732e4c775a0992ae4c648df8fed2bbd66762af999cb40f157c43b8850b0cb05e4c325a0589060b8c8b95a03aad207dad00d1b10fa167fe6a58d4133c1587624d961cb3fb409ca2a861f237d4dde91389b926ed648624d81e9324142bea3e90270a2e1d3485754cf8d76533c37959fb8c324c9a85ac30b06260d52863d0c72169625612e80a1077a6252be4c49b2f9167e62ab91e89f6f3edc81553c1875603949e05613913213dcb0959f7a96a2a1c8be59f587f20fcc9ba59f3950e4beacf8d0b7276d67be6b199ed9af2615a8bec2eb22f967ae241808d03f567a646186cd0c3218acbdf577da19a6164bbe93a32b5a5feab22c37506d659129ddce2b1c7239449de912d22de4344c8493bb1c9a3884a0559e79a826782c73d9dd31cd653e63d8c8320fa653acf2cdb51b91678e1de80a12d45678693790cd30b24a9c6ab93a2a593392c96459df98f64e948f897faae631aecb9853df8906593ac50c58931414ab69568c52a177391448b8e46b267366cc99535387724572a9ac3032a696186c3089f8b1633e4c7c598b0a02b22148098887202a4d4ab7ecf8f1f2a5bf2a27c737289d633e46686c1319d55b63d885852ad95d4650188932ea14f569ea90baa0f341e485d53d7a7aa4f5a85fd07927ad45be8b790bea18f45bc8635853b0a64f7aceed8531b41615ec298d9ea0bf417cc2b53eda7da615a867ccc7219d615662f9854b2eb65d44ff539ba73627fa799cf3313fd631ec6389feb083416cc205799ac525e62cc5d98b13fd64eec9d89feb0e761cc50152b5a56a27e28d3d1a7140d676ec9d89feb11f209cc4758c1b18227faafac96f2be961b645d986caf9b5f34503515fa2be281ab87d70f13f15ace7ce96b2b3b30d8c25182df07720264148835aacf73e3cb3d56b99dae5ae27dcc8cf07d9663ecc789feb1a722f4c6954b3a966280a7d9cfb31f715e0e05d9782af3f09e4bcf55cb8f62572a796cf371e595696ad289fcaa0f20aca8356dbadb627e2938c6cd117a18d4a2e5097a22a425a84ed2992139426e94c909aab734a644fb8520a1334a6484c509fa0f6427a8b5d16b24b965f6cbe95b8a7574eac938599fa3de667acebc2eb2fa558664fc81112c316756241972eb3a7079c04081f6b3a302049ca551393ba544ace7d1153351673691392bd1409533617583a92999672e05f968326c1672697092fcb35b4b84cd69710aa57277431a952ab38f2064ce2d19926a2462ace1d1992892157cc0a59c184fa4d5acdfd0e720fd5aa6adf8fad2d5166f604d92fcb13327e41de80a131324b5ca1951ff810a47fac4cc9f9077a6262cddc635276562664fc825d01426264bf258ed812263b2b40c89d2d01668674299a0b37305cc0b89024a74f4e9c93859339b9236bcc9959b794fe5fb2cdacd631af14dee045937ab3671cf4397918ab07727e4b48983ab36308ac78e8232b35f0bdcbe8577b995a4322cb6d96d2ef566b604d9256b34336d46e496bb20a66682b1ad9a5253a292cb1a85b8b3574594bba521593f23e6c90a59a9940a253c3c091beb34f1f6456787d0a7f74fec3af553f93f215cc4ee953f25f2554ca2497bd121618c43c49212b34b48242419718b347126cc5756ab9f4e409aa89d5132d55668671a8a051c424564a6b599faf9e5c2481359999132254cccc599d90ee4d72ccdd1f320f94eae86291f1275566663a096acaa1b4ef49dd950cb32f22dc5025995a2b24732cc9c86d10d65de2836d06d21454cae9948a252655430e8619854aa2b0ee4a8a5713ae266152cc8d309154e4d7ac2ccd7730b165364a7866d0cde5f3cca6598f8b0e1d3cc9d598da4f24c22cc5c587318161ae3a69660b2db65b465651d5a3aa61aacc4c9fd18825464936598792a61d04ade5985a42649142df5983a44e47a2cc0c3bd01f60d3ab5fd4b315025afacbfcbcf02362f328a2c8bf2ae14b2689693bb22de4b2485f914521a164ae1e5992ab2fb445498f5645ac8a40a2cbdc74b26c165e6a7e9928b2ef1cccadf935eb2eb5c8c9e75973a3de4b2ac9fc7af2cbe64facb8d0392eed65beaa59814a7974f2c4fc596da566323acadd95b24e165ae4a797c0b2d34ccc88a91beb2cf496cc5c5965ac6227e2c64d8c913f1))))) (q (q (q (ReplayFast.packedGroup 6 0x69d6d3a9620aee743e4bac5aa5a3a669d67ae9312a35b1ebc8d6560b922a2412d55d279355540160f19622b56b45949805a3d85ea68f2828ca0512a222dc8285377a2864f82d61c1e129355a064b09680b14b054c970518fa0f624128d0d1f7291d66f6502861d117a46faa52c1e1091e08fc118569b940a1e044b1969b0e6e226428091710fa252944fc80530796588441099bd294a27e41e5969b113228144b187810a0245c421a805326260a2439b8f052d4a12ec17b9a38b37b281cac78fcf20b64f2aa52ca0512c61e04b4d88990a021f4439b85871f9e5294cde969b0b0e52b439b8899140a258c3c085010fa252947e79171086a07848d088cf231e5124c549227247662948d891152076592cd61804b22614686b4d858703c2468450289630f02226428087d10e6e12ec32c9377356a6294d029004b37b563c50351a18b0e226439b85011e0a28144b18781234266f4a379ab5314a46ccb0588cf133612ec9c65ae9829a40a2b4dd69b35d2281cd648a050f02483caa2961711da1b64d3a569b940a258cd748a0735925a6cd5282fb2b4e40b4a10840d140a637cbb9944ab5d312ecb4d5ae7a2620b54bb55ae582ea4cf6a1281b4a60b555c812569b940a1e04c94952d140e0bec4dc9ac92d36233cb059301260a1b644769a74ad3754b417a82f9350264a45039ac9140a26e416f82fb07721e04a0d88bf03c61b64be7969b26796ace39c9ab2b5c752741cb5ae1aa365dfc8155051940a188448a923ab1ff097cd4b59ffa19a67fcc7f905130265fead6fc25d25b56b767e48c40b5b74154bbc5ad981aa0432b52c8992d496ac688a944a9e1341ec3c89720b37b20fc41e9152ae87272cba15aa3850a40a28c7ca0528924c7cc37918eb14b1cdcc525aa5855a6a92d69c14d047608b2d52c435354a27e41e58053350e6b4c7a99aa3140a69944fc83cb00a610d4050825d27964bfccde92e11e6e3cec11a81b51e1244c2ba1ca0512c65d0ab28c3b900a6028412e92e102196a96d6988cf3546281c8d19aa50e6e161cb28543fa3f650fad52daa335a66a9446791a3140e28144dc960b241e23b4d3686d90dae69d2d52dad3081a69cac0fc4a1303d5946b288501270553c650386c5137e69b2b46d1312d1a40a2d69c3b935a66a0c4fc80532796097495a80a125fe1cdc82d9aa3140e3bc4a785a5593f260ecd2a54f193f2032421a8053350e09748d19787113214042ab85bb29e260ec08d8f4f20526a949705acf89466b3ac28c96f30a16b4ed518a0735a61b6436b91a335616b4e32c9ad2b5af51c48665ad58412085c0fe5ad38e6e699ad68ce3523994bbe9788aa725dd6b3e1489790b59b22642809170b5971cdcd5f54f1ae4269ecaba94f0b59328144b1861d118e4492d63d2e11f895b3650386d12d996b1689881232ed56b0e8dc81f920925e1ad60da81204a01448835abfab7e4d7ad5ec1c520516ace44b9ab2b5774b841ce5ab5b56a2812d5cc96d249d6adea4e839cb56b18849838fef0d0959462808899140a26e44b1960b2ca21f448069212b56726d498b5ab1913269fab5bd6b7140d3d1e7a381f4b31b663497e5aaf8e6e161c9be592fb25e40a2d56c25d220d6a060bf9a80b55741543479074abe71cc4af95aa385ee6a8ad54c14d046d51a60f29468b54712ecd515aa7aade3df2d41c9f900a60974d415aa58276512ad3ec81f142552c63fa87f134b96a8e1568a05354627e44a887372346226428094b122e254bc78284352e423d3cd1c54d5855a5352d51c2f7354562a65028621122a4c82d51ca053546161c39b98a923460ab425d9a7d119e0ee424d839f29122284b05945b289169f625d9a7d09364692d51c2ad097664a2d50c3c107316806b439974a5bb3d6c7b19062ad1b021cb46533d855a28144b199a92ca24454952944b293a014499e92dd22d2140c7e89a00b53f46fc8ec91e8b53b3d948985a9b89262842d4cc1e1093644427c1c90f12223e0ad4bc493303d6a5694c805325e56a4e0f99440b523272ccfe5a8f893205641155a8d89325e42adac4992b696a2e39897c326bd596e641965b31dd54869d78f7d2a426152834c74f20d16a2687c9600b37f27e479f99beb50f3d6c7b182cca38f27e408791c6b50b3d6c7b19322b50727e41e598c8adf727e4029849b27960284b7392e0b37b27e40bf817d204a4b84cde52ab87864aaad3ec2f7097669f415698410cb21cdc8d1983f11423bc49af86d934fd69f64fc9a7d055a12ecc208737315228144a896fab50305f48125a7f8a022554be787d2adf70ee4ac7839f11425bead3ec2ad097664a2d3dc05307865c8440682ccb4f322fcb155847b08e66aad3bc6c50e62699ad3ad7cf287d69ce17d952cb4e31ebcc27c94f116e613acfad9f51c6969be46895a8b4db4c0c5709300b4d7272c30f96b10ac21ccc82a90e5046569a64fc80bf13f2097405083bd2bb5699e9af8aa72611699650388b925c5698e65690ceb4c31edccb9d06f32e5639e5028e2122b2639ad2fd0b7331e2ee2d2ec90b155e241acf7d5c333dd696e31586192e8d69664a787af1289695e27e85e90b75584e2c59612b4ab046c8145a538b0e676ad23c82d105641bcd235a45905a20ac8379a44b4a35a3c8145a4f874a0ec4bf75a4da26e53dad25c4fd0b75692650386d113ae605ad23c99b1275) (ReplayFast.packedGroup 6 0x44264ff86d120de27ec8849acaab4b40c4ad290272b7e4a64a415b1593fa05d48129b15009a06348a8553b8116280a948c085252222fc50252919cae27f4217817513fe1b44837966124f21d3c4fc925f369a1d1c3a88a05210240c4ad29291204e56fc94c8a010f7a520a840c94f1cae50540ba908111424114a9d88a11cae505421784bb081a0e249879729135e4094d8a804d0a0a46b4d3a553baa760f741ef930f362a4aac4d785053375420672b941502ea60fc25d840d261e5ca44d989af362a6aec2828a01210246b2cddd1ad14014206c3f896929a144264fd8737140a18748844f2589664d8ab95ca03140a22fcdb9972b268d531e4ff86d1106620c4c3558d9a1ee1ebcc6c94c6a767022c0fa572984f25ca27f6ca950fad3beea1290291df643f2af2ca03090e0e04af258ab89ee28043db906f2e92281445f894f236a251aba4c7b720de5d22dc9c8c9307227f44128a0310662b5c17d88311cae6e4cc558f8d13fe41bc368997513f23fb425d8a710816105cc0b92272cc25d242c5825d25324d7cd55929d0e664ecc500972107863bb47e2838d1e493fb641889ff315620cc8379b9315ae0bec4ff86d11f1a65d44fc88c9307227f472b96612e92162c27b825d0e8e1d4494c935f288a1cf47f6983913fa395c156843507866aacbef93b312022414b108eed124e259c81b90010faa6e5440d90809fdb28044b7987f140962ae4648ad7227618d44828e57106220ccc55893122ae4c9c7f699bb124e6e4cc1c882514060bec80484bb302e236c502500993fe280415689fd1e665984d7d89f924f2511402983c32fbe6e5c800d00120121f6adcbc9fd22d23bb481b9b95a05646c4c6c5b939cae1edc49798aab723280c24182eb26d9694ed2989feb71f0784bb581fcb71b27fc39997c334cd6aee1e19abab5d344cc949804b35d13bfe9498eff20e96e2e8308abb20b96ce6d9c893eb7136aacdc3ca5526693cc639985bb0b7a13f42ae9448ad1f0d8c9a34f2581163c949a38f4f1e565a3c9708f3103e96e161d497eab58f27f493c874f252227e41e180531dda4284d635351940e27fc82288bf0da22764b66930f106220cc4298861135e41bcb30987f0e8e1d444b48a13235a44dc27b84fd20964d4489d877d0bf6696c81556cdad9a281adc1c1e30d8a480adc0c8bf30656dfe792993726895b36b668add2b355b0eb619024b6fb020c9ca5b7b8c4a26ec98f5b79a0f61fa4989508994020ee48445b77811663daa82c6592a096dd66da93e72ad64fbc9fb916f2fb24ef47278e3d2c7e5aec8e88dc8b6e7489c241930ea1bb3b7476b90dd09360d3adb8ca01236e470c516911cb6df489c4dd9844a7074e0c2e085bb209222849b65b6d929e48a2db5c9ff0b0e5ecadb4c66713fd645661f89fd13f630ac96a9914b6cf19644fd51d7919a25c48eb5b6590f622045095b638eee5802db0d07b0f220d4adafc9f9022a0edc9695b5da0f65752850ca01085a0a2c98955fda3464d2279ed131205246e479e95fca1d31b5c874540ba8164282dadd3a131dd6d66050949aabff1b14aff5b57aeca474c024804f205209f48125aa984766aa2daad1a32de16d4e12e91c69dd73b7c78f91f49e1b3c347754f4193fa40a4a128f412bf56d46167976ab69f01448995a03a22a3f64d01555d93fa05d4217955d24be6d32d0cda1920516d364fe94252052053cafd530582b2097411b56eb8c4a5baab22c3732c894b969729304b6970534d725b49836e053494951dd93f2043c8ee5b479e8208c2a46c175291a27f2b4fd77704865a7abadca0107965d6ada2c9ff0e561d1c9b05b4393fa05d421a9afeb68318cca755b3f849e44c4b46814123716bd6d7a8a06b67b27f421a805335bd6cee24d95d4b6732b7c49e5001a00240344825b379e523c6c1aa550b990656bc64e950ab66b415431b822ab6673b9476f809722020d52be2c3092f896cc682d8394aba7422cae95b2f93f24094970804f1f896cb68fd98d0b6570ee4bc5c2912f1563f6c7e8a04b2db597cc1153a1a1824f146248f7d190a4e84cb691f2b6530f841ef949cb64f255c892586ba8fa61aaabcd3bd2af16c9625d922cb6474b848ff56a787525a9ad90c95112796c7e0a6823b045e08b40f19442b63b5084c329414ae6b5084b9a9414b63723dc71a5b1993f606ec01f9968a4a346fc98c8fed24a15b1640596c4b62f0b7cbe84f9b9f3613f4c2153a7991e4e9acafc9f90136657a995d32b13f56c5681294152f2d6c4e44c8f04b623163ca435a3b9a8268ead87c56725ed6c3616c9336b57b1e34a2950d39da6434ca91c085267d575e6298c552bae27ec96a89fd2a466af2d85c0a30ba64bf2d84c14d257d577650386d12bb96c1e25380a124416c16368930aa4fb49f48155b03a93a0ea416f8396b5fb28043d7896f35f96c061aa91b726c96bfe0dd804b2265411639e89b320896bf65008791114e4d92baac2eb2ea96bee15694e2b5f30ef4bf7594f98f6323c8f893acb20b31ec64791f1320947ce86093c518923df49db91f3329e31ec9d291f121916bdebe7967b204d5a6e156969aae875d0c5025a3f92c668fad7ac49922216bcea379a76b5e3226428085b6b5db281c4dc9aecb4fb206cd3e54938ea6524ad77c50124396bb6a099300b5d712eca6a552985ba54a2ccfd0e1333d)) (q (ReplayFast.packedGroup 6 0x670483190251ebe4d8a8c6ca0320525c64045821726924e1c8c65937886a0ab4501993714064824243823f24025c640fe808525ba0df409e90252de2670445087d4b26f4a44c9b84b32ddd64de1568a032e3e4a441d991691ee60b5cc9b56ef883a5bbac9bd9372de1582e15689fd09720f04bf097df20f6582cdcb59c7aa3231ec8f883a91746395cc9e99c7197249b2ce3c2ad280a372cb5d9053338e3b6c13c96bd04fa38d4b6193ef1d063884b1f8e3d2202684cb7c59c7a42240940429201252212849c35a139b765a5a9b1c085269146361c0971eb3830b4c13e90629ec33d848315b7f810a077c0fb501d904a280c56b89ff36e648742c38833106241bcab489fd1cae62ac21a817536926d0c15682fb203a022c042902936fe28147eb8e5705f662ac1569a5b13fa48740ba8833106227fc8378435104a280c56b90ab338241bc5018e5720aa054c8a09747204a5d2413c827d253246349a259c1ae4a4a4c94c81bd03725d2489d9031204a09e4ce09345081a100c1be837726c6284280eca0336e6161cab489fd1cae05d4da4936d268e28148d18f65129e44c481481f5206e0e1488a97bb2cc24c8480e89b30e961d64d09944911462254ce35b7f93fa395c0ba9b4922665c948a092dd268a6dfcc6c4fd7a07627fc2c38e5731560ab44fe8825140620cc56b82fb10624a6402980512e9244ec81886191fae4094909827904fa5af4da696c3120a236c987518d9ed24632855c9fd086a40b4028974720aa5c9299bd76b22f65c7c99b5099906620c44ff906f2132459439b9a66a1334264c55921d106620c44ff882515ae0bec4fe8e5702ea10d43db84f90b2241bc8559299226606dc0c4818b037206f4ae595891f1a2554da182ad140669dc80282ad1fe2280a802c737355e401492285d10baa175cad297f71142412481d8f671e1a463284cce57315648744fe8175106620c44ff906f086a42643db84f90b2242ac94c9133037e41bc27c89550e6e1a143108a04a13320cc41889ff20de459439b9a669fe30ea4b97808d34b6121c2449b731422078c1d997f71ece5f8290ec9ff23524872a99ca03011a4db48a8ca05117e6dca8d4c9fb12aa14048d45acfa0de409cbe7972328d93d2eb9499d91e966b3ab7cca051c425be290ec9fb12aa20cc41889ff20de27f472b98ab055a209450182fb22261cdc28091b5243a4544dc289f934ce69dca9981e322ca5d2494c952f1cae0ab41d49a5b222a27f421a84b3082e43f40e481cf1fe20ecc84c8a109fe33bb4bf780d12b0d45464fd8955106620c44ff906f0a021cdc90e9b9313fa46d472b98ab055a2b5c4129151097212cc20b8ff111ae1b5c89e9a672b8227e4a63805307866ab48498eec9fe327f48378737236a255472b8435055a0bec81397cf359656fcba48999131e4df494c8faf128e56f47f890fd220e6aac80c90230fee07240e793fb0bae49142e885d511422254a68904314220ecc88f97e11e1a41ec80d8904a2a36e4c4fd8955106620c44ff906f0a021cdc90e8e5731560ab417d984126be3bc49be899922ca5f3c7f889472e92408c3fb8faf27f649141dc97dea1335dac2439066a7f74e3c9fd9098ad571b8436f9814b58f27ec93d8955358d62aec5589fe9fbf3f7cb555291874e0e8cb8f4f1f9e563c7c11651f9a36e229c8fc97eeaa771f3487b87cb1f9d54ced3395cb22c962ae419883120de280450288bf12de61fa8a0ce5720aa05648a0892b212546d693c825d2b0627e299cc23b036e4ce29d9c23d27654d4625d8499345542068d197baa9a736f4a8b94d2b1b33d7c8315a5b89720f041cf54c18f6e5304a245b4d90be218c97856f99c525be2b95c17513f556962c297490b926052a41c6c513764c3ad8ac6870d095be671a91592df154de1568a00a79f27fc83786d120b64f3a922d0272f9e491427b9537242616ea92fca01055a497a884c04b21f96e4e4329b92b26f468c3eb4f0da53227e4909902b25f2605481b927920925e3487e8f3f1e1a64dc96e9340b23f647c4ff525f886a5c82d63c61b2b196e4e419883113fe41bc3689b9313f66b2c889861d14096e4edc98a04a98f27e41e180531f896e4e72b9b9313fe531c3688833106241bcb3089fd02ea6b1c217927924c21d3c4fc925f221220945018ad705f622fcd8a88a12906228445f8e5713fe1b44837966113fa05d4d639279085e1d3c4fc925f0e8e1d44b2f82b5056e61fcad2896925c24094a6889af261e5cac0489935267d5caeb959b4ca90760fc25d930f22025cfad8ace57106220ccdc989ff20de531c368966124f21ebcad288bf30fe253cd8a89fd02ea10bc3a789f924be1d1c3a8882514062b5c17d948334b6636481b9b4d21024d441af83bd013a0a1c24b835ab58f28041569ac6a907162ca4184f723696c5672b94c713fa05d44ff86d1106620c4837966124f26e4c217874f13f2497c4128a0305f6101c2028957080660fc50288a1117e6c544ff86d1106620c483796610e9e27e44128a03018e0ef48de5b15b58e61fc3d795a5362a5ca4da6903731b262ac72b96bd0fca54cac55d8ab34b720cc4189a5b22756b1ed638a00a21327fc3688833106241bcb30874f13f249e472b9b93298e27f4217882514062b5c17d910902ea497ca9d9b4d2522101c20284032e5268e4ad280853629) (q (ReplayFast.packedGroup 6 0x69cc4158a0134e227fad6ac397282e28143c09ad50752505c502878113723f44ac783e713f651ec1d49417140a1e044dc8fd1119e4ae4d0492c71fad6b564a787d2ab1f28144b184ff2b1d3f5e83599a89df754bc500511fa43e447a82fd05f18a64fb4ae28c2d1856296462a53b393fa27ec0df86b6a15727ec90c8182a743280c1738836b407255c20f5a6b8d8269aa868c82d21a149467da9250a7830e949e05b57b6ae2802c75c1df31d56ba6d7489fc9fb73f6cd015a558bde6952d60dac113f967f6cfe8a04ae1b1b44b865141a28227e29a8c3dd26a16cb68379b2ca16342c49d057739f1a5dcadadd0b136b561aec3589fe9f373e647cd585191926142cffd9ff14016b2ed6589feb42b3e64d0a5a899f266a22d17da2f13fd672e82d99caa4b31b14ad55ac79f2a6b1aba4cf8b2e916deedbd8a04b62327fc3a59b10b60f2754d834eeb9dce3baad56daad13f96bfed7f89fcb6a76d4c4fc50d383ce434ada4db4913f96af645d9abcb2db0ab4cb65b6391766d8a822c89f20896be617d9af8b4ef69dc4ff54938b0e524ad4cda99140d41a683489f8b55f6abc4ff5a298cc668a28bed17d140d67decfb8a06b4436884502599db33a280ab98d73113fd673624199cca7bf4f7c503570990465c22b06c8252c19471650391c526e9682e503930f15ae4c02dc5db8b13fd5c4e4d58a06b6fb0bccdbe5b79acbe6de2874c65f21d16c2e93c9b0ab5672594d5952efa5de27e2b3fd67f13fd538615794e0ad031d0cb405a67b4ce27fad37c82b34dd67460ef99d0aaaf0accaab5987936e661aa9ac3e32a69628641398a0b187209cc61501f9142407aa69d4d31b755486a909712ada75b4c5034fe59f1e3e5450389d51fc940767748ee52bad4b762518350a70727fc362873334cd5bf64648a053046636c4dc866f31fa23b447796fd2e3968762f59a1ca92b259ca4a568b8b7a4a74b4558ddb1ba27e2ad2c04702220432ac1c9f904ba5c52a60c96f30fd582e91389bb306257e2d38c96f34e15abe88097f49e7322fcdb64ef99eae3be479c5099a62a3c04989571593f20284b8a4f159e223c54c7b578d917e609ad87c551361d4cb699689fab26f078c913899325f546d630c9726b72b281445c89bb28ad5ea645c96d29e773cecbd454df894e22e44d651d783c6129c4cb9374b60b6c145035a8b93fe1964d4558a793fe3bc432c916535956d06142988aa15b40e48f55001938227145095915adc2250ab46d68d140561eec3d9914a4af3d54c455ab5b56a281a7bdcf7b06ba50f2bd5d2931dfe5eaac45ca01223a28b498a5a6db4da281a7f1cfe331155a3624181e1140602349b693472ba23d94b465807b00e27faa93c0852a4e495a90ed05b2f616b7ed6f89f910624874ad88f20a9d718a430c94ea9e4327fc3a991652e656b7ed6f921d104a280c4198ad705f620c4790900113fe20c4419921d215a263c4c6973336821edcba48693128e253c5025b41a43a27fc4c6913b140a25c4da050019192416c8008a01215a28144a78971128e1edcc538e5713fe0ab43db97cf22ca4c3cdb984bb03c20f9c9a8983f0c66475ca7594df063e680a800c9ff25c240c4be78971309e28128adc9ff0d8a5eca88fc971223d3c8690e89711cae6b7c90e88331e421edcbe78935140a20c456b8a0113fe45941e182ad22b612ecda0930e9e4348744188833215a23244a3894f14096d06418916510662b5c3199b4111b62194486511f8c666d0446d8908b5bf6b7c90e514187866cbad6fc9ff22c22812c44ce4b1d066222dc9d4152e8962ae1569b84a43b232472b89fd243a05d4c558435055a209456b82fb372627e412e805335be0f0cd569b492e4a41548a08f09223e497c7768901120a40dca638095124e24bc97092ff1e9e3c84c10934111424004dca891514096e4e4ff9b930d8a20cc418906f0e66699adc9ce5731564874da189fd02ea20cc41889ff20de10d441282fb0b0e6e4c12f91b528624a740f186d722ca5f3c81684f72e9255b494c9133326e253c5025b9393fe161c4fe921d1cae05d4419883120de62ac21a82ad104a280c56b82fb3726078c36b91652f9e13dcba4956d25325e34899910720aa42642438489140a253cb57960b2e3e0eccbf08eed20f640dca608904a1334a6472b9b4320de27f421a82ad21324a7412795832b4a1724824938331ee4b74898509993fa395c0ba843536926d0c1568a032e323b9c1dc8eecb72728144128d931a826e4c62089fd243a546482f9099185a57146248f7d191256bc64797f3219e570c9e493d327ae395c63d8a03203a0ea4d058d491aca4f648a1925930ae2e8c1d188a1074e2b5c4ff9b730b0e20cc418906f2ad262ac21a8175369256648f89b43055a374417d90ab104a280c80e83a3074e2b5c4ff9b73243a161c419883120de55a44fe8e57315610d40ba9b4921320ab488a93b31df66dfc7eb91332e4a06f48a09ad5270e5c7cbb5837d22323dac7b050aba156463494c80532e922edc89d9747275240c482a99e12526366c6da93e7338e40a4b8c9517011607849088dc91d0632e4b5d8e2124da414cb1f9405220237149a496951ea638a47a58e3f27ea5be28c6ce5720de42ac4a78a0336e627f421a817536926d0c15691332e4a4b6c82a91412f7e5d1cbe784f70faa1f4c8d1918d05a6) (ReplayFast.packedGroup 6 0x6fc35989fab75f5124bde5bad9b760dec6de5829919e100cc14584993ba6284c2456898e9e5a22ce7c1fb03fe489cce75babaf9e24f2dd4d65f31b56e9eb7089711dfd6e9624a9ba3888249dad0bc6d70db24594be7984f2e925b84b81555393f22814c3793192986462c3a59553342e4be27a5ca031b263d2add0d7cf1e716e7e5008d572eee4f72cdaca011aae5ddccda5b9d93f217b445192f8b7374a64b70869920e96e6698c8aab26414026a248904a19343148f890c8b1a719b4c694f1f93fa429c78f9424a97f52fc4fc530d93b61d644b6930cb37728142f385e92a96270ca5c513da27a281ab83d6e12e0d6d96db28dbca3e754648f9583d92e260f28fdd1fb26c569d67b4988ab2230ee4c8851538a02454a8d6d6e12de95cde25397369def3d5c77b9024a087141499658058cca25c449d510b9132442adaec55d30294e162ae902aab1b27eca3789630c4a5632c05c9f9008e602aab6c66f2ad952be41994ae9edf38d4dba5b97a89a6ba2884c9fd03764422d9ac3b92bb15f16280931aa4ff5f3c89f50a18f6e5ae627b96cea38728048149529050a470a7dbcfe71f6d406e8139575345161e627e8505205661e4cb45285adc225bcb2557e793f2267c17d84bb055a0f0c4ff9b31307e5f9c45080c7019247dc9429445232227ec502901b2d724b840aa987ca037267c17d84bb07860ab4d989191203627ea942c9f9250a27f2b5cc053086a0f0c156828b2d724284d3d91a3209546464ff865923214a1617d84bb13fe0f0c1569b31133e4ba439b89fb03c2406c25d82fb200a031c06491f7133626544cf849708f26dcc94297b6a037406c25d82fb055a60fc4509005018e03248fb89ff079605d421a805324fe106c20e8a052f8a12ec80280c7019247dc1568a0524fe255c029817505f660fc45083cb1336265483d828925c264d4d9a987d20aa2414bbc8915122624bc4b7825d372d5f16b9082cd34f65f148b08f6f29de12342499a9b14064a4412d90fcaf8b031c06491f7055a12ec5028053086a266c17d9721059a69eca6094ef209619bc3368a0323461ddc813913b36665b0cbe29385069e11e47b480f336b9406e4fe81e136696d7679a9ae4b66b12ec80280c7019247dc17d8995133e5ccc4b880a124f2126cd029b3514062814bbc882536b95f16419882d2f8a280ab47ca0301125a3a882cac50fa93f569fa93baaec3054cbf259559abe5df6866977d1ad9697ed2f9954b5e76bcc4ff5905b2aa6412b7cce3d2df156de25195b6b55b27f40bf804d355959a64fe942d214d5f4648b97c6a4f746dcbf756d985c644041ad4fbb8ea649e484851bb892e46ea7f7cfef0fa246cc7dd5af193fe6bc44a888bf30664a5c8ce8a012db21cc4362912324f21cc4362882b105a49ecbe88f8d3516448cd33905b0d1a27e4b349090afa3409c7d4960eadb36bc445f98330d8a20ac416927b0c4a5b64ba38fa92c1d6bc6412882b05f620b445c9af1097627fc362873128de4b8cae09b2534ce4d7c98484a713f249e4b8a80a1077a6c1c96983551e5240a411d822d20aa5b64adf5af185f66bc44b188b9137618943c088e92fa2228441582fb2a5e0ea45008561247245c427c84ff2ec251247ea86f30e6227fad78c73f0ac26bc2be8d7d10e6227fabe8c2fb0ac26bc4a9797d1140227e488295cb13fd4416ad3910513fa406c4ff5af1b5e26014821501bad3657d45005af1a95a1cfc2b08aa335e1410eb5297872cbe6cc2afbd5f714014fee4659708a14f27f49498a2d2271546ea8d90a72bad408e32888c912e2250a89ec8bf227940664b79962a3d747ac81a94d2b57f6afc4ff57abaf56053c8145827a826609ab15d13b2c556bb6503882b35d93bbe15b8eeea27b26ecd054f0d808e4162b50c2b72d415bae4b196eaafef202c87d4ff187d243b2802c2ad26a556269138453261d6d365e79a5517995b7e17d82df2dbe280ac6cca0107960a44bae5a1391e238d2b77d80f2dc22ae4d7f54ffaaea53fa78dcf1b29354d8e464896f127555de464896f2aed5baeb758a04ada72754b698abd26155df6866977d101e35aace0d0f7289218c44864f4b9b366dd2ce3d69523a23712b53c4bb055a5a9a9bdc09926f5495650388bf24a967ce50399f3244963c641288bf31e14f9e14883cb06b546364fc849b0142097491092ff366e40a27b0c4a7092e5de27b5d11522494c5e44c89c512be1cf498b51b5a89246d481559a383c2668a9c3d0552fc941c683895049faf1b143999442af97128cbe556a785d65a9a881c9fd0a3225fc881504792fa411a923c82d248d616e50383dd0976616ad04cf951f224454ba38a049fa312e47e852b98aaa6052823c8ab208d56164fe842f2b093fb67f687daa8f741ec3c897f4ab1f416c2c398052fdd3f461dd9276b5371234d4d533f893648caa9ed53d2049603650395a72d914226503913b244554dea9b9088b0f74304c3d558bab1660344fd5219a5d24d7c9b089fd24f2014c83a921902ee27ead6ac5870abe22642f393998a021cdc2e1541787d211ac1f38469293a505ca0a809f2731505e25d84692a5e505c50087af35a9505e23484bb2a5e2804415882d140a69c44ff5ad5b5aa0fa41f3949d140a11ac23484bb072e505c1d498732092027c99f5ad587d20f9ca4e846909766b5450284bb105a)))) (q (q (ReplayFast.packedGroup 6 0x6654a53951513fa48e47ff8665254256c441191d8b39b281c17b8a010796126c05081e10e7a1cbc8be9bc3244a280c4678a05244e673479d8395307e437c7aa80f901ee22841ad823104563bac989911d261a21e411d90552dc254a4bde99933389665672b8e35320a66529e0d65f36d958dea7e9aba9eeb53f484c4f4ba2b228127abc8cf1cae28041e58a070936028474283e31eae3d5471a8a051c420d6c8ac990533ba3d2c50083cb140e126c05081e11d0a47346c892092db20d7c18d9099009263dc88e8f7535cd6416abd9801320967365028a032cbe22644a787812d9e52f4a6185ad21d648e2ce8d9d1140d480e50381e133a2480a79dc49b0142650c1ca80f91e75674625d90e307ce482e1f484113285480ec6b8a04b853358cac0528d885270027aed6e112e225bc8399133262627f48e98f5d28495be671a93ef2df16baed7589ff0e6616cc2da8a07253a02fc94687af2d9e2812e19d6cf14096bae50382f7140e280405f89ff0e664a7494681e10b6616d4d759c331aae32e464796dd13fe1cccbf998ef140e28046a08d491abe0f0c05f929d251a47c463d93cd27a21cdc61695c527da3224ad7994127aa5b8c9ec8d632b02614c0f085b30b6a16c4e14912732525fac6c880e530ae480c90590cd33a2489cce68a0515a6628ace8ca0703c2280405f928d33a270a4bf580e524060e94c9484b1096e0f0c8938d9135d6395c6e88e852c6e4f04afc9a9931ee44547c38f89140a3884467823d0f02253c3e893212ce6245cdab8e4525766b42e19d0dd38525fac7fb80df300227f4bb09650b853597cb678a04a4170e9425b81e12cfa5ddc9e08095089a482a946ca0307520bac9465521822201240865441a88244c4d96c2d136a15b76b6e8c2d0e6e27fa843ca010772421ab6ed6dd365a430c4ff952138522802a90d6dd140e0bdcb6e9b2d13fe54848618a07097619947fb92cca51b280cb46808d022200fc0755521940a548485b8bb721822e8c2da85b32dba0f0c50380bf33ae0e54501965f2d9d6cb639b89feadbb5b74a9089ff0e6e430c85b8bb7077a43045d180bf2b626cb49f48a0310563c82d96d0c1174616ccad890b7176e0ef405f86650ea65ccc7908fc70dae20acd968a031402449ccb68a04adbb5484b6e90b7176e43045d180bf0b6a16c41de93e930e62812b6ed6dd21861cdc4ff5b2db65a235494656ddadba56c479088d522ce2812e18c3bd05ea0e52e17d5b11e4170b650083c32eb970ae500925f055a0f0c0298f5d22d14d9e500828905564c4a96ac9fd187e4b54dfb52e7aa1665027a1ca051e864b9cb039366a21b253c3bb910cb6c71ed4db15c298cca1ebc4bc9c29140e19940f090e3119e53045025c29b25a2812e13c5ed114a4bc2e12d22515124442b1dc1752c753d264fd81411e9207f2e11d22709066922e0bd101321e129ce0b5c219dbe3b9cb8c5c1faa9e6f02c3dd87b21956f1ede39c1ab627140439b96a536265f3ae0dc49b38356a5e2209a96b83b026478e8230b8370b8cc875c19b78e27f2e0bd2332fea28ec83d828335b65f6a7acc2891eb25fd2e0ac72f0e7a284ae09c66512e2251ae08ca050efa5ffa8aad18b22a9703e50288990f02516cd2b9c0da98640aa86fcedd1dae281c1f190deb05f60bc50250ada15a534adb2db651b7557fe45c95fea8d30f94a3453db87526b8a9ecd3d927b659d46b155cfab9e27e2e04c4bb381161263d7879127f66122e05d8a1333d70268db82f737f543761e580a1051243729dbd0c1276d701e1759bf4b80b0564ddb5c0381be4162e00c4b1096e2842c5ac053078662d2ba9c2f72ea56ffe0878097021957b64fe81592bd96ff6502877d12266e62882d6c5101613f48825bfba82a4a8ab2cc19f2cb16fe60f781ed2659567eacf8a00b7ef31247be5b99b7322812a75cf8d1f223e5436b94eaa1c712ec8715bf5a9fa6e12ba5c2832e95689e17b9a26b1ff12dcc7f5bf39422245c88c5bf1855a6fbe4649800ae835d045025bed940e12eca1990e2b7d7241456f8902ada31404b684ef393fe1d3c9b04ef7993632c2d77c95535dd3c5e5008291092e3c5c77b59459402355495399449e3b3c7479583549def0f94a138ef71de64c4ab17d62f14094d2e4dc934ab7530ab4dd4551ba0de5f3cc11577faefe546adf4d1f734096f9e16f96aeb7cb28044fe9b43055a69d48145be398f647c49d45be1829244e2defc5610b8569ae33688b731a669aadeed2992cbe0a441dc843d0fde4c4adedc73d2b7947ce62089fd13f630b48f95bd9a4266d72debc2ad36696f56368930eb7a7489cc18936cb7a3465450989af13596f3ea249a5ca29725448a55bcd940a26e4c7e5653892e594a8ddd1bb140d58be88a962f15ba4c828ced6e1086a4672de5ca05116e5124815877d2f8d5bb616f82f705f65bb45015bc9894e126c9875bc7829a06dc8535bc594021ebca2c5bc3a1c6281ade0db950bce6d72bfbc50d2fed5eae02581bb03696a3e0ac8eff2b6a6a3c78e97aa9e933d147a49328b77f0564d47822b094e4c2ab69d6d3140d6d763999b5caebb2804145975cb76f6edc4fe57c5af8a27eaddecfb1269d6eee45c9962a637445409e931aa21f169c2cf910eb773245445b8904b76f10f483a5bb593f6140498e546582a65192cfdc62d33f56ece27b9886b763) (q (ReplayFast.packedGroup 6 0x48f683996e113fa4cd452a9706b71327f493c9055371145263a6991e9f4b18cc8c4508d847e08f4b4f55f9811a120cafc5ba384ca0f4cdd155f983ca57e29d3d7cf2a094ace95993a6b2130e742328398b2bf27e4029995eab03597c3d79b85140163ae4a692c0abe357c42c389f8a7230bdc25d952eae8b0bdcba29499272157c682d95f131d6161cac093cb14015606ac089fcac87280498992cf05123cfc0b99024b1d763acc6b8a04b1d7416c25d98eb14065504b219031282a027486956438976416caa0965f077a63ac5019afb1402162c17195bf09360284b2183552276642293bc433079e49dac75d8eb11722812c75c0a1093612ecaf8905b31d60bec56a908d104a20ac4169af9200a597c15a9a25070e228485a82b7140228143c08fa52292412491e95bf2d8a224444591b49f4b078481291f72062409c7d29a3f13f651944b790aeb1d712ec82d98eb05c647fc95e9172b1d7078425d95f10da2416cc7595f10da24dc491389acb1d763ac9888469140a3bf4aa083bd323a688cbf758eb83c2126c25d82f708f13bf64dc8a04abe357c45008efd13fa458450252bd856e5502d8bc3a9362d3bf677e84bb20b6550417b94992ec26c8c77e84bb20b65504a4c82f72ec264748249415077a5fbc501905b140a161c4dc92bd104a0ef40f382ff2fca126c12e9715029a63aa77ecefd295227f277ec8c9300152a6af88a0112de232424d9371344e0784a5455f18b0e57c2b6ccee92db157c682d93cb13fa57c482d84bb200957c64649800a6e3416c4eb89d50b0e4dc450093cb13fa27e405084a7077a0bdc91089970cca0784b3092792be208c477e9c1d2f1d4f2e4fc805327954dc64eb89d50b0e27e4d128aa50b12265c57084a720b64dc4b8b937113ae161c4fc80a1154a265c253905b2ce612ecaa0949934de6c24adf89fd0cbe6d1c9845673a6e227542c389f913ae129cba9907b154a16244ca89972ce655dcb3d8a04ae2f280cb21896f2ce65c5c49d9577300a27ec81989fd285a603c0a698992bf5590e17b858713f2416c25d958f2a820c4418782b72932590c23c567381420bdcc0887bb08ce41bcd84930913fa6d1e93c9b472be14dc64ea858713f268942c4899720b61ebc9b891012e2a560c93c89fd2cc259cca3e5371a0b6161c4fc82f70f5e16244ca8a0334de2264adf9577206212ecaa09499323a4124c398a04a6df27f49b7937125323eeab39c995357a2812c84dabd1409502ea059908a63f23d498f4f89897653c27c3c8cf11926f0ad3bc65934ed6e1e4fe843d02b257b412e8053370d628e4e598a2b38b04ec0a483e92699664e1dc93e8b5133e5489d9a88b5430ab425c9aa09dd7369c92e536593f214443a994beb77b6ef49b24fb389fa3ecc2db5595940e27fc2c39594a1bf14047e7537b847a0d8c9bd4f75afbe401aaefd4c32bbd45ce25d91f7090645caa93c9f91402497c02993cb05124b828e0ca0105a24c52c76d08b31d93c067808f0b23815a8e4fc8097366e5a8a946cedd1daa3b6450391f737d94e8e24184bb07ba11e2c2cd0cd30b259d49d1504384be6a5aaf6c9fd00a610f4af658298cbe5e12e19c0c913f1538e4ff94e30e664d7ab84d24b127a597c8435287940e20ccb664f4b93fe3f24b4d89fcb0eb1b54c3a5391856a5054a4e8083272147363bb9026b6470ad4d919414ac0b0df41bb971e9e4b122412883a71e49641650289b9344170a60299178b0bb0fa4c2e58e7811a4802aa6d54d0b7d66564ff86610dae4a82a2fca050c3e517aac0c6d10cca1d34b305933a0b641727abc9671296251acdac9f9077a4b4ace6d65f0739480e6dd88891b79594e1719652a5f70c1c41292faafe76e1c83a56dd87d20f9c9705aebb5d62e8c86089ff0e661cdc64796dd2fe64f149f68c892b5e433c9e493d327aa374490199cd336a364479d91431406355c503849b03c23a147ab8d6332665d9c65c98ef140a3884ac088b730ae6744cca5933b5d62e8c86089ff0e661cdc64796dd2fe64f149f68c892b5e433c9e493d327aa374490199cd336a3644501993331ce355c65c98ef385164ce50381e133a1639e79d9143140e639c71a8e571b4e2e8c8608e8530ae64cc65c98eeb26764cc50288b719726412c99d9331b7636f4b0288911f32473c71091cc9eaf5b8c65c98ee9e774f646a095c2b8535b8ce1458e794020bdcbdb59b59402281c6d3849b03c23a1494e82e309064824e1097cd234e5edcdcf88cf1c6a32e472b920931de5b8cc8299b530a6639ab6ccee305065b62ce6ca0705ee6bac4ff8dd12406355c500849b01422e8c86093c527da4f24b6e8c8927a656bc64787332fe6433c9ea81e1154a1cdc742929d33a2673465c98ef2dc64f646b1958130a63cec5038cb9096212dc0f099d105ee280424d80a1119e11447ab8f4b250e597c1c9980513fa2264b849761293653f4817914920de07c4e19982920854a1e50388cf03c2674494382f714020f2c24d80a103c20974a3f97612d26526c0299651294a6aec11c8f71251a4b3a943c9fd0cca4b327a5ca0705ee0784ce88f571406364cc2b8a0703c2482446799d11cae28041e5849b01423a14c828d9b1e963884dba8e3505220f941f983f7250e5b6497095271ee93cee8d3937f140636449139857140a388479d88b714093cee44c99a90f02) (ReplayFast.packedGroup 6 0x644adaad99b23e25eb2885c5011fda442cdaa5739ae721f6aac9c9f9176e56649dc58c79efa55bc85b56d3a2765b4a957c3b91dc60a0cdf35b9786c60d7cdcb5147b22655bc86550a9a1522802811c955119224f43db8fdd204627f48a38a01255e631c9e55175a44e45d4ac950a985064702c63c9ff0b0e629a957c8c912aa24f43db8fdd13fe459482d91909f73097405080bf0219579e4fc825d2bcd3d66144988aa24312ec50389ff385627f43a691209eab6a0ca7083b905be0ea44ff88bf204a53f48198f551ea63d644a7836306be50b47dc86d70cda3e04d74875332664aba7dcd42d06be0d8c4a79a8313fe22fc7dc866f1f026ba49ff98c703c64824880916121313ee69a5894f350627fc45f916527fe6f24ab990a738326ba42068159321e46742148fb9007e0fbc99890a91efe680a7c0d6e1086a250aa52c1bb036e6442a7ac96329e958264dc93112c1157eea12836706da5c7aa26c9fd289a57eadc7c05322d9476e39b91dab257125c148992aad070b8c24b99352745486690c968326c16d46da882d922616b9eca08f3ab6a36d44d735973a47e56badf8c49903c24e8aa54c9fd252643f40a7804722014d4e64791f1192e698a82ec66520b956cead98a02a16f42dc7be98552e9e67c2996cf131892615496a8c2d33e13c1e5019a438f02272cd2194b2a5cf4f349735a47a0fa48fc9e995af348d61e6c3c89fab78f6f1c4fe5bd191726f42931cf1324c5615e6bd9856b3bb35eccee58539af6614a9eccd7933b95b8eb7193d8b7cb5b8c6b255c3ab864f62864d5c31ac9433e65790ceb1df32bcc77505fa0be321a9e4d05f27914fb69f68c86a47f4fb4644507da7da4f22ac5d58b20f9432eac590caa75f562c64250c1a1824eba9e2d0c1278942de85b93ae9f1b27f47c68f951f2225c491f5709a72e5c22c76d2e131d96a3ed4789fca16342c4864507f94a22804843815529f950de76d9436b0531b04c14520b881a482ad13c49b344d59660d09658b4133e34d0454ff9f2a53fab07d60f13fd4af624d92bca47b25c491e51498cca4522c51d8a3140567160be99c4b84f709c4fc53c1855a4f02b1dd63b13f970a6e1489fcb0bb05e4c2e57a9af52281a871d0e3140d62d6c5a89f8b8433b94e1058ff888263fab83c9712e0d520ea418a06b7a726e4de95639938e58e2b6fc2f72dbd5baeb758a04b5db3e4cd7654c1916e5302dacc4a736b168567cb9a14af1b5e3450350d3a1a627fa9cec827273947fe06391feb4ef69dc4ff51e1a3c227e2d44cf8f351161d641698749f6f49e405180fb25e97096e128a06a9d7231ca7559fb917a67eaa32c1dd28c93bbe0648eeea7f71ed49fd57499f1e5d22d63cf91358d6af63d69abcb4531ec4d144fcb9f963edad2fc6c30d825f3acc5c6653315583e2c5960ea6e3161c5dc56439882417c8619643197241e4ca0937134be41fab18c3bd2c614b9e9e992e6b48f650483c52e7a5ce41e29b8cc892b5d3c4e85b93c4ab4b0ef4c4a80bf01420974ad2507f991232149544ef7991e47c477b57738d763e44329861b2ee5590e9e48c8927a56cbe89d959aaeb727fcd29c74f34a5652682f8c7b2792321c9e9572bad365caaa9cd53903a2074cca45a45b0ca56dad1fc8b937914af62539816a6234c4495e89ff2fce2804416882b34e22812988c9ff262220ac41687af2aed4c464ff9311257a27e4d1f899b105a20ac8379a452dc241cc966923d13fa054cbad5b3793f2025cd9b92feaeb727f44fc83bd256a2804a7e975b05126cbc970964320fd4c464cf882d105649e44ff906f2be24172780cf01205155b678b993ea57b27fcd1f899f104a20b441582fb257a55b4ad35a75850669d4919561b82e2054c89c556d8cde57c4ab695b113fa0784a1899752c36546c502510393fa197c88152bd9f1a27fcaf892bd347e266c4cf8825105a20ac17d906f2ad207849888f1324f21d3c3a9937113fa05d4abb893d348e28044ab96e107726f94cb68a04b7cb6f94025964b37123c1cd04932ca6e30784412849b26e240c47c689ff347e267c416882b05f64d4c4ff882b105a52a29a9ca0107724d4ca7e9bf1013e5f244fe9919057a6bfa9a9ca0120de57c49a984bb20ba4a8493c99729e2741bc82e5311acbe4c440f0882526e2267c4ff882b105a41bcd1f95f12ad23e3417d993f08a612ec25b84b120ba4a8493c874f13fa3c4c1dc94a9348a5b84df2804b2c966e2416c82d534126e3a789d4a9140165ce1dc997313fa0784b709aff37c94dc64cf89ff2be220ac416906f26e24c440f09a3f257a266c41282fb286252a450083b932661d3c950961b348a5b84c7f8f1332da2812789d6e1140264cca18849b2ad240c47c69be535fe012c84c8ef52c966e2414490251e0e5efcd048f131e224cb4b1494a504623f6c7c08f78b7cb51fc500849b246a4cfcba59a74ac3751fc24d8a010772707415681752c3648d499f828337c952a6d388a04af275e4c77a9024a86f509ca1b531193fe20ac416906f1f1a6e329b8d2a113f9440e4fe8753220545ce4b798daa57b267c416882b13fe57c4b1150af81aa41fa959d3a5256568fe4fd882b105a267c4ff95f12c4546d688a9740aefb35546af8a011a825df2b68c9fb21be46a4b68902aa1a71cc4c5951ff85da47facafc9f90786657a76cced921a5))) (q (ReplayFast.packedGroup 6 0x4ae2af0c43d2bc224ea7fdca01055a57dad5ecd4921916f7e3999bdeb71f4a64dc752fd844608a497e5759a04e41bcbac500589764012787ca051e1e28048199abd1ff627e47a38ffb13f26af478784bb140240cc7c98f9505d655d47fc9a2509360ef4c9092e130da5fbcc6e9499323a0c3c94d4f479e8e64849704f4794063d1cb2f84bb2a813fee4688a010f1a1ddc4ff894f1ff64dac4c8899f26322444500904712de65ec8229a4c9ff71eb45004ff59a9649bad5eca010f1a6af47fa8ffb12de253cdde880b203d6ef6dde894f140225bcd5e93111406267c7fd8ff511a21e3476c8fed20b6202440396829db328044b79abd1ff6275c468878d1db227e44ff984b2361407eb0f90d8b77b28044b788d1357a0bec7fd8ff513ae1e3425d9bbd203e4d3cce0910b140225bc4689abd0f1a3fec25d8ff505f64c445019bbd20663b54a93931114063fec25d83bd252a2284b7f965513f5407e25d8a01357a3fd417d901f20964554500878d11a2275c25d9abd1fea3fec17d896f377a407c825910b33816ef65009bbd203e5b12885ced9140227fcc25c9f90ad23e7c7ce95f1309546c650099c129ed3b66d5e9311140612ec81992e13286505404e8ed8a2ab1e3446887e1100e20249888a03133e3fec4ff95f12d0759944ff8ed5097640ccb2a89fb2dfe521c44f96830ea24552b2ac3e903ca5954c2e90551ec1549e4fc89d713fe57c43a798612d06617ad67c7513275587e7d587d6b57b6af4500586da066650a787cf0f14020f74c364f0f9e1e587a7ead6e51c7a3f52b0fca0130db12ecd028a03140a4c443dd986c9e1f27f478789f9140a28044ff90472be214644bf88d10f1a6af48958995133e2294b0f99b325d13d1e988986c9e1f3c3c5028831357a2802787c3e9097640ccca1991d87d22804819846908ba11acc8e92e1077a505478797ef06aa69bc1888a029e9b3d347a355cfa196644cb4292acafb710bcbc84ff98eee3fe2c56d8ad2fb56da60c09b6913f93f2e4fc85191f96573ac39c89930e5476e8ed89fea71727e45db938b359d59de6d3916aaf17125cbc55777aeee59daa46ca01055a6362acdca071062566aa49da412cea614aa22c587288a27f43a99493291a27eacbdc5870e5e65ea805c45308ae4a8a8fdc71b23f660b44fe51fb8e36416c36c86d70b0e4f2c8fd8a00a5ab430496a8c2caf5f0a4425183cb2f5d6dde11e9b76a65b30fc99658a9b3da615cb3ad6751abd418e8318a6f264558664fc83c32c314c6e71e93bab6436c845025a7f849e27eca8289fea12327e40279090aa47027c1729522abfb280c41699f8a2eb126c17b83549f9f50848125acfb23655949d7544b93f6258cbe254299f223e4c36c9acab85b280476e8edb29fa70b2786c9f902223c32b49c7ed0fca1f6ab7ac0a1294e2974acb51ada35a27fa890d6e112e23cfc96751ada35a0bdc50382df14060becc15912105f20bd4b7a82ad2d2640b4bcb91650a0a22648868a04adeb0bdc50382df14060bec89086d70db25f3cb7e5693a04a648cc348a04a35b0bdc16f8a0304ba44840f18a073056232436b86d905f20bd402983cb350266e44fd865923f66a4c8d6947f119219648fd969306824c4cb7096f4ad274afcb4981a3259d46b6b289923068246b49895a93acbe5412890ca0505be280c17b82fb2a895d3ebf989faa18343047be98552e9e4edac60c9ff0cca6302bf9d7f313f944d662099f0a0eb27f483a913304be5814a1259bf8442089489c4f57a44e26ec912540f8d76503ad57c4bb229544feaf897b0a15327e41e190a8b5676acc50182df2046103420b840b14e212cc25c913f355e3d5c81184bb097212cc538840b082e1034d59913f355e49e44fe8a0305be27fcafa8a0107722554464808d075266fcd419421372e4d049a391a3244e485ccde9115226a078c36c912102a66a4ca145121a242512c819936725326b3a89aca0307520b7c04689ff2bea2804d579279372e27f4a1083b9119244d406295f51402664c5015135940a4d049a3973f2346485cb9b9a0b222a0d64144944a9eaf3d5c1c688a113fe1cdc280927913fa280cafa8a010cb22554dcb93cb154e699c89a8ef134ae3f3c36c904922ea57f4d3f4f5793fe1cdc28095f5140249e44fe8a0305be19644aa88c92b1e464477881e30db26e5cbe796f11eae251c4b6931b234649e44fe82df2bea28041dc895511922814c54900b14020ee48198edd0512685ca93500ba01640b4028916522d23bb481b91b12215402e46489553152281416f95f52a4e40943a5900b1e225cfcbff931924262444aca50a993f228044fe94c72bed4c6e98d92a4ab2b534480351219dae6adadcbdb9713f966fe93c89fd140227fc32c841708162afc3a799bf224227e425d9594b37f65444fc8053337d6abe4ff95f513fa28044ff8659355e27e4d9e9526a27f44fc3da87b713fe459432c9acb1f4a2812d59d02313fe57d450086590816232453884b3097212ecb4d92e3356627f44b8913f0f6a1edc8b29b25094e27444e689d521521d4c4fc80a12dce5a747dd9055207e45dc9b7905b314d3eee4ff875313f2028493c8a010772629c82d8fbb2e2a47d2854d02313fe57d4500969b13fa44fc3da87b722ca1964b3051f5809e48448fa823121525daa811d0230cb227fa7bfd7fb2bae) (q (ReplayFast.packedGroup 6 0x2814b62869524f24a6417b84bb096e506432c866d13f605dca9998d71402700c2aa906f329a5f3c3bb96e122123cfc87e955111420e347e2974aaaa3280c8809049268e5544bca9a852361700e94c92790d2a281417b94190cb227ec0bb95332d8a12ecc6b9c0330421d443a38fa72b7214ac9fc926720fe22dc38c8733302a5a440db8f3f22725b8482a994d1f266f84bde890913ae1bf49d05691a4f227e41de87190e6619644fd817731ae700cc0a96910ea241fc45b996511420e341c5963920b26c2c8cc811b22426974814994d20763e4ca628865213d659693c89f9077a1c64399817731ae700cc0a96911402280ccb281bb285a50947b196f137525b84d425965a4f227e41de87190e6605dcc6b9c03302a5a4450090fd2dc26ea47b18ee332c946c68d89028b7c3243c4888f0da3325344b1c53a1a74253127b1ca01140640a488082832de23d8cc455c039402280c4fc83bd256a700c05f8f0d224e6fd482c9ba937c2035c87396e122026a149a0582185ee27e41de974f0142579c24d92d9304154cea0c865913f605dc3368fa70e325b1494c9279140a1a5439985612a66702c17b89f9077a63248099814ae97253c50098db2dc2442479f90292e965ce4991553393f612ec17b89f9077a1a5493c92992e9e0284af3849b25b2635cc1054198e664a64cc65a4d92de1ebc464927925b2441c2059b8921fa24040dd84a7139a6444d264eebb186667aad6d5f126bd6e56d5989fb13f20ef493c87332c1a2264c64998d2a1e584c38c866d02ee0e4496f90132f3d62ce81c9776aaa7632cc1556c5ad8a280c16f95532915675e0ac843d2fe5554e5029393129e554c55396c514060b7c34a9279253226ecd1f99d71c42281445f89bb272654644a795530bae2edc789874f0d2a310462498c732e6323c2e88aa72d8a280c16f91d11b26374493c873325324a9c2868513298205dc32c866d25b232e4b2198b3185a6504cf898d722b26e54af19bfd3782646c6d395ad075254bc64b97ad1aaa5b8cd0d914333da4f846d9956b1b925aecb1f8eeb0aba635c45f89bb2726253c7879a71283226545019533049e023424191a3268e6c648804eeb9d065be4b4a8eeb219a357c6a08d48b3af28041dc938302ee3e9c33692d92bc65294c889139206a054cde083a92ae562ce0ac91073165554eb628a0305be1a5493c929913f20ef4be98a052726554c50399d735363cd40bb871934a93cd694c873333196e6eb429776b4ab27e494c9279077a4ad4500939305be1a54050950f2bce4b6424d96d90192695495c9821204a68e40a99b9b31b56086500828905520d6cc10988ab537280450389f9077a4ad416f81751ff65f848bc90052c766a6c14480c91e6a5b1acebd553140e2814b628a0333ae1c64c6b91bb376d675ea608a04b76f25bcc6b939305be27e41de97d3253249e495a86952a1e579cddb80c926e6675c8fb8fab36de52e28ddc2df2375554e3999553140228144dd939313f20ef4b628a0305be1a5494c984b1f4e19b4af18177140628044dd939324f227e41de82df0142543cd1f963d2dce6294b34584bb2da613aaa9ca0513764e4c34a96c514060b7c4fc83bd2fa649e494c87af29824d8c38c8fa70cda578c8cbc94f137661c44fc80a12bce4b64d1f835526e6440481a9bcaa72727ec3129112a02727e405092d930164632d35c2ad3525613ed98935eb31b27e4050998d26bd41fe4fc83bd256a41fce1699b8ae9f27e41de992125c2543a9b1c17702ea4d8ac59d8b32eae5d3ab62d2790e661584b6287590bae2a9c2e485d50ba26f7cc0a8fa3140a272cc2799990f0222dc4a785611132272c95e8733302a0bdc0f0995334d61f6c80982f727264c4481396bf35ee69bc8cb9508a027460cbea90132aa5613e503978d302e4e4c17d882b2b4e654cc27906f11f2612aa96d4fd2a5950fe4b7943ead8b2264b628fad13f20ef493c92993192579c9b998ccb1974c44c6556c593f20ef493c929920b6543ab48c9f9012e5a4497f5155a9a23cc2b2adbe531516f7e44c9bdea52b32e4c8e579f940e569ca785be1836e6f82cebc9f9077a675c0ba92b53242579c96c9415328657641f3979f34aa5532a93c4bb2a81442e41694f0a1f343e4971544ba89627eace0c8cf36dd4d3e37f86fb2ef16ede37f86fb344e5de2a25c62528956b0e050849b358541fe500907f376d598e4b796629f5b3eb47d59bdea6e717f4dae51bb940e46ec52f9372b807034ce015a4b9f5a692a93bd6d928494dce503849707ba4dcaa41ca071172520acb2d2d9337e6594814980b30296a6e23f81b9037a27e48d89795353612d493b51b193f2025c08b83b725fd3cd679a9024b09722f4b58545d917a51728bcc17522f15f360f097ccb31b27e482d83bd331948d674295f11d05550eaa18a069f7f129c7df92349ff31eb47fc568385ee12ec1cf55e1adc210b4af04ed9a2fe68bab04c8b92c1269929c5d32d27156ef6916931113594e2e61f89fd176e2e8cacc93b9271563ee1ee98fb14093c067e28f00b2b7323c8f8995aa27f44fc4ff557faafe615ab2dd1f12cb54a6e64b991da3e25eb2c6ecc7b36a963264fc83bd319161b69588da71b5d572604695c89e37440416f835ab18b5dacc625827b04e281ab67d7cf2d9d3c9e7938f1a9e8f19b449e52b98e66) (ReplayFast.packedGroup 6 0x179ccd496e112da4ecc36d912f207a4b44c515009940e442ca7886c510564022cfec4bb2a124d82dd2c65920c14dcec4f981f0e664dccc0f989f0e66126ca1c82f71f0e4d843629225244e1b8ccd45373940e1b1446487292d923e9c33695a6b26f19b4c065325848a4c92c4fd299313e161c82d9240b13f627c50386c5303e1ccc9b051cfb5fe6f9adecce451c8e6f648e7589fa532627c82d85872481627ec4f8a0305c6126cc9b8a0526e612ecdd28513153667f40f186c50d865284be18f57251a51541f387772d6625bcde2841136063e12cfed81f0e664d82dd2d93709761ccc50182e3303e4a644fc9241018e03248fb94a126c16ed6ccd991ca6e7126c50182e3326e12ec399981f140a6da49b99bd7086a4a64c4f851922666ed4a529ba533f94dce25d89f92796031c06491f729424d82c9bd89f31ae2812920c9f9077a543adecc91f12426f62c4fca01313e490425d993714060b8ca5088cf14024904deb86c503c61aec24d9c25140a489c94c894f37fa4dac9b9921326d2692adb4db6902ea512a920d9370d76126c36186c11402280c171981f25325f3c5029393129e22dcc6d924137166ff449e96e112da41bc89990330eee5294dcc9601122a2184434904d24263ebc97c992136f9413682689f8a6e7126c4fc9a8301420f2c12e9b0925fe5b649b98f272c226f2addaca050e6627ec28089630c4a6ed498e9bb1270a1df44899bfd33824c1a9c2c733270a610acfec73326c164de500993720b6161c9e55937b03e1ccc9b0512f893652948995577940e488c3d788332aed6fd6c2c8d9ab6fb6df4dfa5797856e5a84bcb80c90a0a44bc2dc58c79892631add2c94f116e635cdfe82eb303e0ab4dd299370a260f9c1f497c325561ddccfe94b6ad57635ca608f0f20dd64dedd2930d05d60ab4d7d981f326e5aac1dc92a2b74b4e4c0ba82eb055a4a0421a9afb0d8a078c94c89f929aa0f0c12e8f09307e46f4bef9ba5074e031c0649a4b25b647dcc1d95a323ae3d74bbc4faf8e66605437296ab916e253cdfe936b24261cccdec9a4b2d566054a2b889f112a5c9c36e8faf31394906345869922fe49027c2cf9f37b1568e94c90550d22568a804d06f0e5155de50388c91fca55dadc5c17737154dae7cc8f9d28ad54263628a06aa1f27e412e950ea09b0974ba7589fa0b6161c9e5529b991e4a6a8bcc79112de242c7f49092a54b04f49524fa3976e42dc4fc95992fba3c4ccb99c1d2a3230ac9d79352b13b40f48c54fdf9fbe4722d21c6c10cda4c22a1cc1e326c14b6ebca971f091e4892d6ddadb2b456d2eda59028b83b646c9a9581fad8a1c54c0f94c11409607e79896c50d8a281c35d81e30d2a49e494c8a01303e5cace0e8f311402607cb4d89fb2e5622642b0927925321a54b62843525b61b1438b8733055a50e45029a43313a17247d1589d940e43b415684bb13f2657cc1f83e73139707624d82f7055a0ee4e0e8eecb03f3cc450084352d8a1b14503871503c61a5493c87332532280c24d82e3303e7094502944b22f25e5425d82ad25014086810989eb03f12d4c0f4f31ad8a1c5436186c12f9e6ce44a78a04aec327e4bb096fab2bf27e4970995f20494d663369088a8734a64a1c984d0b7a5e5c9ac58cfb19e3cc2cc8c7af30454b6686699dca39b1ccc4db95bcb52328143c09a90b19f3fccdf059fd922a6e627d1ca05129e4fecc61878113966f7c7d199fcb6bb22548c55a4b916e253cdfe8733349616ecdae92b91e623e8c8159b99319e4732854ca01055a42a28a2d05b26bd3c064a7921f1279474e4fc96e1247a6a948e9814d1e015e4e1f29792b6176c2ca6258c9b43655fab2acd492ca94d662e489f8a7fb4ff49ac529bb2364a6aa0cd91b33354c767d78fab26395b1634a92790e664a64b628a0528321d643a58aa70b92253c9c98eeb3192280c16f9145140a456445b87332d8a50649c98eeb3192280c16f8d930d2a49e43a7929925b254644a785d7176e3c4c6208c49318e65cc64785c9154e374425d9991096212dc24d8e5731ae3e9c32c866d1972590c5008d57185a65041dc99d733e23cec71a991b2286325c94a9a1b2afe35046a48d5f209a5294a16978d1d0a542450182df1b260ea47109b751b364334b3c97772f2a5a3aa84db5d25726534be790272dc21ddca84936b37123fb44338fb120114136c6b8a010772280c16f90fd2dc210a4dd4994d25720ea489380cd0196120c9a3835d209a3e14c625145940e44f4a419987094e27348a294a5285a2804a60896f31ae1ebc89b8415081a102cb929a4d1e5a3fb4bcc907b0f1a468c04f906f26ae465c95c5145a906129c5039ab3137622dc50182df24f24e4c96c894f21fa44e4b70840b02a64514c6d92cb329a2804b2f902f25720ee4c8783a9224e6adc01f80d105126e547aa9644a32f50e48125645a3464d5a775c17734cd6326a0c8aa70b926f7c2828fa30ac222649cc8a050e666054b62869524f24a64c6482f7116e4e4c96c89cb257a1e0444c8561129e1ccc25d9991096212dcc6b866d14023bac1dc9b95294a06ecb2298a2b19322dc503980d0cda4e0ab22d645267d6e5687e99692dc203a40689ba907395e364dd95e2a8332814b62869524f21ccc94c89f9077a5064503978d227a0bec9c99b9514066324cc6871902ee465aa0cc9f9077a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31044fd9519185a078494d99f12b4a2edacc5d53b2272694cd415139a272662cd108a0323a2369c6c98cb9185a57145d190c12272694ccb99941348e27eca8c8c41276e4a6cb71914327c2323cacc953b2a1e3a1472b8dd1140a38848ac98d72ad6355cd0d957f1b663724b5d963f2b224fc4b4a957924ba393cabd95d51c793e162c38f9d1f0944e6d108a0313f6543c50382e32a7627e41e5961d285a4f2c82d90dd04ba014cb7d904d02a605c4ced874d227150466d39410b4436884a9d950f140e0bdc1dc849b2ea6694c0f08f1cb4435d4c4fd8a05116e253cd10817722ce6ce43db9b8cb4435d4c2c385610e6628144e588b731fa24443c09a21317e60044a798cd2ea627ec12786e3363250bca219bc6b19b5d4c39985870ac22264a2d94bb3199575671a93ab2baa2edade3d8d72a1e281c17b953b0772126c4fd9c19378e40a491982831ed20dbcc4598a335726ea2ba7c1bb2e9d3c7604c8f1d29355d3eafd9232aea7543c503849b13f654ec4fc93cb00a6097486e905b2baa5becba9974f02a641ecced8a05247a4d3a87ec8c122cd5046a0893d91b6559d66d393e527c236cc8e88d912ca94f669ec967533b96a5e25b9a96ab5b22dc94b553b940a635c500592d8cca25e4c96580b93f20ef4050825d2b06602c82d9814aa1f543c4fd953b0e622324d4986c52b5a280c16f83b90cb243f2ad6c8c90cb21cc436295ad2b825b2488593cb10566bca775c09906c658a2a87d53b0d8a1ccca8781771dd66632a87c7332a761b14a8795732b566632ab9d5732e76456c16f953b07727064de3990f094e520c502598d93f2014ccc6550fa2b655ccb9d953b0cca70641dc9bc705be643c2539483140955ce399953b0d8a012cab9953b1dc2012cb9d81bb37f640d48ad82df2a1e2e8c9e2907d0e664744a8c9a431aae1b1472b8da70cda1964332866f2dde30b48618c41239e44e49db923f1c6a41540a9991b27a623249548dd12bce161cdec95dd2a76456c7708665239e543cd21973b0376012c89c81532bce5bbc81a9055093628142c388c90d8a65342aa92b90bce5124b268907132a41ec95a9162abbb3a0cc068d932bba161c81a894f378157767118d4127ae4f748a193e12ad64fbcabc8e4f1c7a58fcb5d8dc91b6667b4beb9c1d0e9e275c11395dd2e1a400c3825573b31a49644649572a56b028cab355e780960ee44fc93cb2bce4ad49708f0b29fa3d62b9dc25d2e763f5aab9daff2dc24b2aa87d53b35064e0ca9d915b3506496436287331dd6161ca219c1911920ea416f83b90cda19bca878a052a76456c16f86c50e666a0c775865924b2161ca2183b9075206ec025913902a655cc01f96ef119226ec4a79ba9329a6e541ce9ab7205e468c0689a3d08c63d52a87dbc73222543cc0697372d1d473e1dc843d0522473a8adda432a761b1450189bf257a2324dde915b077253c439992590b0e15847eb8eeb3832661c44c8f9b23ce54ecd21915b140622642b08733306e5d243628eeb0b0e4964a7883b92aa626fc95e866d0cb25e7cad995a72492551c05181e131ea6bfcc8c51e7a5965b844b39aff23ce48ccdef904f2faa1f3c3e39b38a2b7280caa986c513f24f2c029825d20b61ccc8ad935f0cda19bc0bb98212f3d426e1d482df294a06ec0db97372d1e543ad21d8d71409449e82d91269ffb0bdc17d941aabab128c14891ad2ba954ee50098d7140953c617b82fb29e16c06d808a009fd3280486c890b12023fa4a9d5b01b6c26c02cacd0fb21b246dccac57a181fe5e8287edab3309d59a61dc9126a0e35d24838570d814615b4b14970d285a59a487e90552dc23ff2b62d42d26c24d7c93c8177295154f6a7e953cb06f1b14c1b96c50e66161c9b0550fa55e40a2aced33f2b3a57ea98dd40920a65b949f7931ab06f27e41de92990d8a5b1439998372a1d5e9e92e97a6b33305dcb305b8b994a09046515ba59dd23b9cbbb4f979f2e3e64baf4fa19f3e3e84baf5bfb9dbe3b84bbb528fa51e030cdfd513d940e1b1489e4fcd940e275ca415aa7b54e4302a50d4132bbd58c66a099e724de6772b3bd6772d2952b65018d9323a25fe27d5ca032e3e5e54a12808907024d1a7d8cfb11f561f427d6c2e3220258a2a6bd6bb1d0a535ac4fd4152d85490681993ce9f0f1fbc3fb8944a8731a2c34c8942a6e71aecce559fd8446089cbf9561f9f62587a8e2c8cf117e471299ed9b12679460e8c1929933f9460e8c19009303e4dcc17b873328723e1c92086c521e2627ccf952418e664d82c4fca05244e636c47898fca307460c94c989f20b6161c920589fb03e1ccc9b053738f5e6f745005183a01212643628a0305d6460a804d009253267f62c3905b248143e688590f8a013607c399900933fa607c3999373140e1b149b05373a0124dccc4f88991f5a1584c0f8733253250e424d82f71f0e52b4b18851326c21b14be194a1251a4894819877508222814c66922733a24f6cbe398a31f3a179c7e691e0a95b1ccc44c8561295a27ecdd2945b31996e960ba82f70e6627e49209797018e47dca509360ac6358c44fc5009a6e6635c5025373b03e1ccc9b999fd313e607c39990091402607c3999ba513f66e2cc4f999911323eb42b09299287241849b099db34863e9c34586c3213647bcccf97cf0a525d84a4a90a5140a63344e598db1f3a) (ReplayFast.packedGroup 6 0x649ca9d94f1319e54bc7c4882b2722442c5028781117264147108cb91a8230b4ae2907d0d8a576c835923f27a642fcb0499733282570c4dd9bbd13a227346e889fb2a32369ca179b6f249e3104b1c922f2b42649c3628a051376576ca9d94f1319e54bc7c4882b2722442cdb79a3f13f605d487c906f286156866c8914327c255acad0929b33e22edc05f9bfeab4338d48ac8e831a823524b2a8db31b925aecc3b96951b8a36bcad08d9ab7ff0ab41dc817504ba014cd389bff1dd95686d3895a11aae1cd46af9ad6b6df51f495055dbb24e633caed9a832bea2802aedca0513f2633c05f953b077a4fa450180a104ba66d4c9389bb13f605d43629a3f2c1253c4aed9a31029a06dc06d80d9045a3d1499959ef9a8228046aa92a733dd438e25d8fcc9f073e0c4745927b24e281cc67953b21c62814ba1862512c6280c171928d07524a3cba280c501860e3c8fb9b6f2e8202348d197d32681438e50384bb2a7543ee6a49944a20f4a6428c9106a81f1f243e59b98b24f281ca9d99272f9a280ac93d9272a76281cc67940f05ee460cca98a0726d20bdc87d8a072932104487150fba54646dc1de90fb1402201c50289cb12de44ac3c688b7129e62fcc7e861f2e4651cc39a88972d59503ea9d84bb140d41aedb590c2afa70cc4b615927aa7627e450398cf077a12ec17b99272fa6280ac93ca052a7627e4c6788b7129e02fc17b84bb222e0ef44fd8175113262fc3c0992720d6101c95158cfb19e503cd3b98cf34a6280ca0785870d8a1ccc44c921d248e4d8290ed8cf34a6280c4df8561281e161c90e86c50e66584cc2695b326be4d848f68fe11fb249e4d9390e537f26072d29d40f319e69dca07858734a64ae42f48f85319e28144dd94b8b4a727ecd298a05281e32e45d193c5185a4304cb99941243a05642519a47191e54ec0ba951905be4744acc8587085e633c3628dd10e66369c974935f2e76310493097f31dfe43e49db97a11402355494d8bb731d24a9c9ee9a1b275669046a5977d27c25044b5d90531c42369cd1d916b2d2a5b947148e3f27ea41bc8e8953b1b4e3e547c788c526a23a0cc0696991b265fe2d29da53281f503c5018561319e2814d839af130e5503e4fc921d2dea0b7cd838a052a7648744fc948d281e434c2c4958f2dfe5632869db0721a6633ab7fc8a10f5a5bfaa07db07281e633c362960f13f20b7c1de921d2f6a28144dd953b21a61624a09978904ba5572b7ac25d2de96c1e50298cf360e633c90e89f92d8a54ec16f958f074e5132d83ca03360e633c4fc921d0d8a1ccc9b09279296556869af95a10cde64daa59ca030ac228144dd83bd0d8a1ccca5996131132628c86895a73136504ca2f861f201e533cb7a544d940a54ec4fd8175291a4584a2656c593f20b7c1de921d2a7627ecc67842f0d8a1ccc97496c501424e22a26c2df077a10bc0ac95bb014251349c455838bce3edad83c9f92c120284b9d83bd29e21b144df88b9377a6c1c253905b2b065a8cd699028a43b48742c398cf140a22e4d678d410d8a37443998cb9285e6dac9b0875925be6a9c4b19b7b239a6d74e0f5aa794062e8c9e28c4118926a9cd2399733282570c50289bb0d8a68fc2c3873328863e14a9d9b6922b238846d389fb185a54649db929b1a926f94a4996752ad643e4500994528224974b5d96952c7e5be47418f0f34e252e42f492b8a5bf161c50289bb11721b1444c8781262e6ef496f990523bd4876c678a05137622e490e974314060b7cb75877713f209741de953b0e666da43629a3f1db26cccafa8ffaa43b32e4d6789fb13f202841de953b0e662814db498cf137635043628dd1347e487450289bb0d8a68fc4fc80a1077a584ca7883552d7e442cd76894f3521487650182df36664884a12921d1c42280c8e88da714024a9c6c98ba3278a30b4860997332823554beb99ed1b663724b5d963f348e570c8a193e12ad628144dd86c5347e27e405083bd2f4a41ec16f835513f654645dc91591172323c8048733129e45844b787af30e26ff462090d924b66d6c86290f71a9265542ae925d30165a5488096f9246a6c7a90ec9f904ba633c399953b27964874e1450f985be0ee4da19c19321d6b3ed678fcd14096b3e80498cf2be26b3c50288b9137643e4bb985012dd618944b187772e4e47348cc92b92a9a51bcaad87c528d943e6d2989fb21f2280c16f89f92a761ccc5029b69319e26ec45c95f1359e12ec4eb9149330e676caaf967f366e5f9c49896ab205e155495c9797233247dcbe391cb1216468c82a907b30fa627a87cd8cf2c2643e4c6598cfb19e27e4a9d8a07097628142c38a0705ee1ccc45b894f37fa688450289cb381d6886a458a02b19f54ec50381e133a16cde93c953b02ea0ef425d82f71402497c7fd843500a66f5c83d9b89366e2814c6784a737d55afe98896beb4bf699cd2f9b38b5171b0cbe7553baa766a2cd1056fb93f26484b7d5a8b8cb22554d9c87b50f6e6e34d45905b27956886d108a032a7644e4d41950f0cca0ee4502998b2cbe65aacc5d1273181543e50298d71aae456471090c3227232e4a878a073442280c17191d11b26126c61695c513f654ec7428e571b4e662ccb99a4732823cec8a193e11ba20ee4a70956b2b4a63246d98dc92d7658fc9f895791c9e38f471a82912f92509c9ef55a5a186)) (q (ReplayFast.packedGroup 6 0x58e69f796bb27ee600c9f8d16f2e9b393c9de97d8a7634ec46e3974ca1673714859585598926152b72d6e527e13df6b728e3eac7f58fc9f85a5fac7e38fac61cdb51b954f966d993e4a7a336cc6e5507da0fa4f429e9d07d27a54f269e493d2a79b4f349e953f79d064fda9e1ce8327855f6674197d8afd73a149fb52d39d0a4f0ada8ce852fb14bde82492f6b0f31404c3c5671ace227f27e5cfcb13f9447e7ca8f91223d63ee46798faaeb347bcbac5219a43227fadb7db6f13fd6cbed978a06ada75b4c5034fd189423f42bfbd7f71401586eb0d89fcb80b70144fe55c9ab92280acebd9d713f961cec398a02b65b6cb4da852af9dd24abaa14d42913fd50de17e9436b0531d4cc14520b87ce482aa7fcf9329fd5f36be68a06a7174e2c4fc552383be548acbdd97b13fd67160f299c4a29345244ff558ba75e562a792c41d1e4961760f2985cb5db3e3cd7653afa1824ebad77daef13f54c960dc824d04ae0474992527392de49ca7dcc3bd1f714e46817906eb62f2814d349b17227a4e449698733129e4fecc6b8f0714025fac4fc98c320de697a969d2d32cbe69a4d8b913d14060bac7be9b8513f2161c98683a90e6622dc4a796390f6e1ed4d2f97c320de65ec9b0856f1e6257248d19b9937c2462c45192f0a5a76c5c45b894f1e8e4b4cd34893d0cde5e34742939102ee636c4b698d71aae58e46a09833185a5714c0290c3247e3104d498f7d29c244f450182eb1b261ccc8ac95191cae3744a6680bf19724dccb2189f9176e56bccf8994125363884cdd94332b863524b2a8e352012450c6af9b75297e366c93c874b219a7064a389a3713864daaa66cdd134d26c5c45b939131ae355c6a09833185a5714c0290c3247e31047be913d14060bac1d48d932a32533425884b71972590cbf589f9176e663ccf895af25366504b718d492caa450c6af8ff127223df4d8b98db116e253c49e9a691e8e19bcbc68e8502ee5b84c0294e1227a280c17583a91b26456472b8fab219a366c71094331edd3fc61dc839ca5a7166c2ce910d2b7d3df6d8b98d71401498e9318f7ca30725c43328942b2fb1964d3351d392de27e412e83c300a6474aa19c94f116e23c4dcc91a30eee54d48379433205e65f48124fab9ad659e4dd282b91f5565f6a1388f132fa489cd7a57eb84ba0bacdbe9b8502e2054cb839ba8af1b1b14bc659b7b36e5faad49c8b71292259c4a25743a2864f8a7d5cfab226569e6d3c866d0cde44ea9c8d3912e8627ea9c8db17116e4e444fd865912a21cc4d34913d14060bacd499b8534be27e29c8db1731ae280287dcd4121f56c5ed8b9a69097644f2d8bda69362e4e4489e5b17b62e27e4d348a010f2225bcb50918322795a8650088a722556c5ed34913d362e5a8412e80bf25a60f9c1f48ff123ee026c9ca841135b269a405f825d362e4b4cb508ff107ba40248fb809b272a47e4a6a92a4b5b328041e1805335b26832952c79112de44aa969db1725a65a8495290ed077a4a8a969db172d42097405f9a69055a28048c18791254a5054876809b272a47e44b7912aa3f346dc45391f901aa4b4ad8bdb172e8627ead8bdb17140550beb5e9ac0b28b3524ca28d9a9fd73facdc49308a54b07a4952506b85520abccaf58cf80a2675ad3bc4b737471254dd15639913e58e2e18c2b53861649e7fe8a029fa3097c7e85a69b4d2649cd3b9a69324e633cd4195f5140169a6d34858720d6280cc938a051172253c16f942f319e654ce0989fb34d2426c500896f0e66280416f953b02ea649c50295db02b2128c21786c52886441c93095851dfe4404d808099284a0a1cdf391b7225623fcdf89482a1370b7ca9d952f319d50beaed8a052a76649c25d948311f623fc47b89d1139a1014d34906b140627ec0ba88b913761b14c6797c72e4e1ddc88a861f2e464caca17909b14021ebca7b949f2c7244dad34d06b14060b7ca9d89fb02ea2814aed84a3319e27e4d34825d014256ec05f83bd362e06dcdaf99b52712438c08983612b2e45ec7a2932aa0d728143c09927117226ecaed86c5377a23dc4a79b98b4d30b7cd3455dbabb6649cd3b906aa9e3567cb91506b9ba230b4ae2907d13f654646a095db1c6a649c36298cf197254ec6d3906b247e4f4c85f8a0522b253c45018d9323a20b7c1d49a31176e38848938a011aaa4a9c9ee914327c255ac88595f1246a3f34cb9994133de36cc6e496bb30ee5a5492e99451a92458489a510b940a45647108dd129e2280c8e88da7224e364c65c8c2d2b8a649c36295db20d627ec500910b32e66504cf78db31b925aecb1f942f1a8241f491f93d3217e4a9c6aa93dd22864f84ab590472a760b7cc6783a934622edc4dd9a3f117205d4a8c900936d63104cf8929b1a92651492e96952df23a0c25d99532d56253c4b79987205e61c4dfe92132bfe28044e68995226e53140519958abff57fc7e19c2725e2462c8db927b3812242cb41947b01a2033c09e8407285a066a89ad1352535442ecc795daa24f2814a788a03324e1b14aed953b319e0ee41569127137668fc4fd817531823f5c87c54f1940a649caed94f1140269bc885858f34e1442ec9394f1140228143c088b9320a1b14aed89bb377a27444e6942f249e58e489b94eea9e3649c50295db29e2633ca9d952f27223e24885882b2b4216444a79a90ab43) (q (ReplayFast.packedGroup 6 0x5aa687e95beb59340843c4887d10dd457e78289ff140a27ec889861d3626280c2418a0513f6444c30e9b1322be280a8c3c55f24713c164fd8a051e0a12ec8c34f05940a27ec28089ff0e6e3c144ff89fb359228144fd89ff222618748d482eb21be57d45005ac9b59228144fd91130c3a196445f96a9140a27ec4fc91130c3a46a432c873712c61404deb910d28524912b54d1672852546ad64d5f514013c1650196a511323c14d6497cea1bf196445f873712c61404d3583c330825f7c9af942921be16ec88691652f9e5aa493e52d793f247fc05083bd37d2032496b55259c6a4564a924ee79dbe3b9a8abd15722766c3a8c3c9ff3702196488987b50f6e50a48c35abf8c3a6afaa30ca032d4a1e0444c89b92bfa5f3a773cee728c2293cc5758a997462edcac99146a1934324c544fc388663f42bbfcc7b219a679cdd28fa12efd656636c883326155a169fd906f367167fe94c9748b0c3161c3a79860af4f1b5c336935eb0ef0ed4c3b5889b1125e9c71c56679aae3504b338d491abe2ee463d8ba333fe62e4b4290cab17331ec5d190c11906325c6a08a012df243348658fa13171647e3a7991eb61b072cd8658cfa886633aaffd0070bde4dea843ca01087a01441579086b5bb2e8c9e290c12ade6b74616577faefe656ac58c83331616ff694e945aa4ef126c93b5871991e5004d8a9b092eed592ed5989faafc3280415683b9086a5f84b25834d06966cb4a4d516980960b64831584f9192613ac70ca01009663848b452618b0e19bc837916524c15b464fd87370b0e695cb6856ab8b0e255432c95051fba1edc8b29190b71731ec86699e7374a575ccad5277840e08341059277214d613e39b895534d61964a828fdd317a613aa6bcda71a82355c50094d71b7636f4a8b9b8b112265c4bd694d8adf3355cc77951d33fd4eb66d79bfb32054076a00901d36294ec69d893ad1b2247448595b6b8e6e1964b3f566798f62ee4b335769aed2464297fcc7b33366c02b33d0b71906325cdc597aca45748acb3392feb22f4a14c8b988aa26b4fb49e9525d9132157c2f3968aa0732ee463d8d411a92357cb1893d933be6e6c8668bcf179a40e42fe975ea4b767848669b9b24b6677a8f7d1ef25996e6e6a08d491abe6e6ab4ad1a3209221049a4587787460e8291ac3c325c246f2778c9ff0c9e3bc4a14927eb7376e6ccf359679c5250347be9888b7374334dcd92b2ade731ec5d1940130263e8481c96f332cd442e6a4987b9aae357cc3d525ba0723e8492d58b9b17265c2ae9c3c30522574a7bfcc7b33ce4334dd28fa11efd449e0f19c331e8b3bfcb7358b99f3a496ac09cc7b28026e94dfd9777302662e2871cc3f21c627f2c59d9ed2afe6e94dfd98132f596fc65d19bf0aacb30fc4fe8ba313f630b49db9564b62b2e8c4fc8bb73629426e9f196972ad6426ac3dcc7b17464334cff8fa130f6496cb4298b2b1735a149365c338cca078c908966124f21d4ce1990909eff619ccad55939746564a7eacbcf179a5a142fe9970a76b4ed47ea588198f6545cc409b8b1efd55f6abe9492a1c75004dd29bfb1f42619cc0990e33171565e90d908aa1c72f3c5e696850bfa65c29c4d4f913fd5e36a02978ca93f687ca66ce35299964b63d7992ca9f3280450289fd0cca5302ab2d9132aca53e2a7bcd9b27c66682df8c9f9176e5664c3d5897a4f21d4c4fc83bd01424b84c4b5b01a3e2698a956cbb936aa68345e78bcd2d0a17f4956553b90ba54ec9ad51d5b5da5514b30882d28f94b7625180a1077a5d9c96e97a523aa4d6a77fc4a7093648b2ac2c6d70db269bc80d52618aae52ba84dce2921356096241849905d66092d66c78112c66b32a7ccba329f2644a935cf7d24d662267279888a20f539cb5d9053280650246d796971f3d6c56acc926cb0d71b44b66883130d53e7e7158f7d22b24fc2c35d28730d5423e45c908eab9f47c46478c7b1746656cbfd94f9a9f2432cae78f9f24b5462639b864f0a02258cb309acb23121874d8a55dbb0ca54ee25182df077a0284d9191bd307e4b841479649061a5b5a84dcf7d27e35b949f85a0db23a6ed4ab2958aa7774fcc9dd52d5a78a4b52952ce4f1c5238e4c44d63f31114bc66d391d125e15356d8b89feae9b4f8c866956b27de366c9fb99e52e9947e6baf90cca5e34f84978574da2de5aecba65ad9afb245ba7b7ca0113f270b4caf559d837606dc0de81b92b395e369f196972ad638a49f98e391ca25e32c02d63f1c525fac7be9804a593600c72793bd27c65a5cab58e292dca38e49644fabb7f66434a6b4ff1a8025012842d085205555beab790c0a6d7395c9de5643a4ea590adbace212a21590e9699642a03b4074bbb54cdb0064564a665b21919e6c82a6cda1b1a9259d46af956b219a4fbca0894d8a8674a9cd205bf7926e24c448054cda7de5332978d56b25e158664fc80bf2c31571e21e95c6ac7347449f199e527d658e29f8d3f727e155beab79bf6ab5f6d448b7578dafd65e32b21db51218d63969f28daf2ad6630cc7253739b5e3e5cc815263a16e55bc93158e5a7de5aecc7254d7a7c2539cab594d6a99b5fac727978daf1a431ad16c2b5293268b2ba6d8032e995366bf596bb29b2431ac02ce4f22de5e369de9b50a9b35364da852f1a9ce58e2df0ce2934bd3cc66aa8a01254e4f72ca2cd413289) (ReplayFast.packedGroup 6 0x703a9bad0ff26e95f066ab91591c6a62ccb7c94e72f814dd6175948aa37b43fc50291591c6a27fc7828d4117464f1463d913527da46f4a8c8cb9217e4dd45018d91371e30b48608c832a166504ae19143366a536c1569ba91cae635c4b88d5718824edcc6e8dd11c423eaaa6ddb3505ee4dd46c88ba3278a31ec89a8d411e0a46f465c90bf27da28144ff8a03371e30b4860950b3282570c8a18c8311321e04a8c94db0e9e161c1e190ff116e253c8ac8e3532d643fcce8596b9cae635c6ab8dd122ba38840638fab36aa4edc62086652b6265ac3da968725da4374d9d849b255668e4cdc8283291240c42ab9c11298661e4cc254d79a82355cbeb98b329ad6cd69ba8d9117464f1463d91351a823c148de8cb9217e4fb450289ff14066e3c61690c12a166504ae1914319061e04a8c94db21fe22dc4a792b1366a395cc6b98011aae31049db98dd1a9259546af93e305ee5334b2f988709ee702c24d99e929124034be354cd9ba21e041e182f722ba388407c80f52ad65334b5d99e51b36433424d94893552530cd1b5375a1fe0baca4551bd93fe43fc50288b7129e27f4ce89182a9b743fc50291591c6a27fc7828d4117464f1463d913527da536ca8c8cb9217e46f49ba8a031b226e3c61690c11906542cca095c32286374484e90ff33a1427672b98d71aae42746e88d9117464f1463d9135197242fc9f690c12a166504ae1914319060bdc0298bb9078628148ac897137520e547108fab255a42e4bf1997f09360974d54918ca13b31049db98dd1c423eaabe0d6bb1b36600c6d78e4f30735a5c8af9642a6eb0bdc87f948aa37b2e8c9e28c7b226a350478294db197242fca8c8bb921fe281445b89ff27da46f472b98d73002355c620956f1906542cca095c31ba24dd45018d912562450cdc78c2d276e6374b2a925b27c6366ccd05b8fa4e26c4a9bad0ff05d6522a8ded4db21fe6cd450256dda96a5b748de5b35886a0ab417b9b35241652d49ba8a0306961e0492f9a7b2095536e1e190ff140a253c8ac8e3513fe3c146a08ba3278a31ec89a93ed13fa30fc96a89710cca1d3431b8c832a163744dd494db29e66e3c9eb983905ee61047108cb93282570cce88e5731ae5f046ab87b50f6e5f5cb43909d23b614ac6169267276e4ab4abe94d91f563e848be909f1ec160e64fe874d0cca53cc4b89ba9116e6004c1c9891307a544c83d9313081252d45018781113243ac2af999d2472489c97d525b9a8235246af8c7b1746496a87fcd4117464f1463d913527da27fc87f9bef13fa3104ab7950b27ae320c7829519140a635c6ab8e572c12280c6c991d1373627e45db95932b32513c8f9999b25fe30b46a496552b865f5ccab94931ba259946d394e72d7632e4b7c8d9b1b5e3884a86566593fe6e6c4fc874f0da257c45029045116e4c342b99b9d2cca647c8c5866d0cde44ecde889672a7d6e6e4ff90ff37de27f47828a052c12280c0299b9b2e22437424d825d335a5294b0d5711b7de27f4c8f866f0cda57c4a0e86d12c12280c1dc98d705d6120c2b9913b36c6546c81792f731ee07dc09e94fd2e220e7cca180f9074e0a24d4b9b2d31156e6e5dc8f0513fe43fcdf789fd19722814c6b8d572c12364c6a08ba3278a31ec9f68c412ade542cca097d72a32320c36895f1232230b49db999b3166637489a93d72b86450c0298a0323a20ee472b848322b238d46e8849b04ba0284d548e212db26e6cda68d9b25666794b5d92c9280a5004dfd9777334a292c91550ff93ae281445b89ff37ae43fcd6d8f150f5e25bc882986130bd3c565028f0513fe45244fe960921fe513c5019adb1e2a1b44a2295f1283a0ee415682eb340a120c201845d31c23d247d691011e32589278ac74f0da257c482288b7261a15cc8029b9d326665ec8c589312a7f6974435953eb5b728144ff96091406482cd0250ff93fe2814b048a0322924b5c4fe5877ac122812dfec89937f665c4dfe99a4b64705d41f383e91e4a0bac8ff9b2325c209748fb9877009a5c7c87f9adaaa1b456471a98031c9e4f8cb4b956b2dca5432a91c48300960144df49523013e3c54b6c9130a4cb2454932533ba67627f2b19ca03262261ca9dac9f907d20f9cca150b39b3636bcc6190a320a6500c85993b49f5753647cb8d911406369ca6c96551f55403650188990f02253ca5e87db21d64034b199238a4e7226446088c3204e5ae6be796b8a67706ec025933aa71727e4acc8bb71746320c931938ab5df30b49d78c7b341a47caa86d50d22bf38a4a924f05940a27ec6158f0522be27fc39b8659222646a46e89aef0c3a12ecd898a03090649ccb5484bb096212dc32c873712c66dac83092792c9e12644679b2124626abc94b93972f9e1a24500902f13fa550c0ac95b500a24cd4cd89b2d20c60734d515273940a1874d898d931a822e8c9e28c7b226a4fb4860950b27ae32e4ca095c32286280c25d8e570cb21cdc64189630a0238d48ac88b7259a49ccd9c92c1355e459c4fe8c411402355c3db97cf12da6b2cadf93b72fae1b3c7e08fc723b24184bb48c8f302a3fcc44f88950f8253448f88c97233235b4bd698b31a92357cbbf8d9b35923fcc4b696e113fa41cc1e185cd36f25bec9c790210ebe4ff4df55ac993f2566490985cb31525feca00940531865aecd648da72cea59dc8e894032635)))) (q (q (ReplayFast.packedGroup 6 0x53e4a8c8a0112de2814c6b92a71aaa253c8ac8e351a822e8c9e28c7b226a4fb48f8984914021e444b798d7116e683ccb1909322f2242cc3f917d296a125424784093646635ca5a841130c60ef4b6e5b23b64627e4a5b96a125326e22c24ca031b221e049fd92b1359a68d46168dd1309243046478ef71906325c9eb935327ba67bc8a193e32eea590c3d7894f116e704ab21cc41276e644cbbd90fb1b366794b5d905327de67444fc8bb72b324ea4d1d94052d2e657472796432a4a38ac65c93c6aeeb6144bba587f94021e444b787af31ae22dc4a795f11e1e6144c3f9a710cda19bc4199b0f2bc6512487b88d9203d43fe50288b7129e27fc7828d4117464f1463d913527da43fc6478ef723e24f5cc8b8da705ee0ee4df889fd18825464b7d8cb9208655bcacc85873282320cae18c972f5a3524df294932cea535cc5497fb33ce504480390ff37e227f4c8b96fb13fe2814c8289ff1a823c1487f9bf113fa32e48f88c8f18f62e8c9e28c412ade320c64b97ad1a92645c9f68ef732826f94b7d9599140a253c45b94d731525feccf39411176e44d49eb95c3292659d42c3849b07720bdc78e95191b4e38d48e892af294a548c72b98d71aae4dd46c99bfd28023674d0f8daf20a63744b4b984ea6eb281478290ff322e0ee4df8849b13fa5294a9198d71cae32e44a788b729ae37449ba590594064c4444c878113723ffcb19855f208a161c45b894f2f8e577cc8297ff2a0651243da87b7381e13f47d8971d0e5e3fbc80a5007a9164604de18a03244e120471098fd30de1e0444c97bb2b3a4fac48a9213381e401c94e8c2d26526c5472b949ea02b40548ca584fb2ba4eec8cd984f1859548e4fe849b02ea10d4a919132a9af27f424d82f721ba6484c4a92e1368664fc4a296ef12796fc6c8b83b905ee35045d193c518f644d49f690ff1dee4f5c50288b7129e456471a89ff1e0a25c46e89ba9308232e4ca095c337e25bec82195991e6e522c8c09bc31406364491384811c421e048a197bb2ffe703cace929d0e6e6bac6169329176e562ca6b5bf19a822e8c9e28c7b226a4fb487f8ef727ae27fc502991712e26ea465c99412b860bdcc208dd10cca47c464788b7129e456471a8c3f25aa320c64b97ad1a926f94a49967537e232e46e882f722b2437471098ef05ee22dc4a791bd3826280cb198557347163bea4599d114063644a6b5bf193f26fc4ac987532ff6679ca0896bb20a64fbc79b948b2302280c6c892271c421e04c7e97ff381e63bc397873d310a3f2a79bd5b11e421ed4e0954d79cae635ca6b59179a822e8c9e28c7b226a4fb487f8ef727ae47c46478a0522b238d44ff8f05322e3cdc5018d9125625c1c4fc8bb7271656649a98c971ba2570c8a199a113fe281445b894f230628144ff8f3714065c1c4fc88b7307a161c3a992150f02645c4a7925cb34327f462095191972564cbd6995b1a925954cf393e31b366684cf28e572d765a6c8298e21185a4fbcc0199891c9e5014c1c525d85ee4604de192270806104cbdd925d37955c1e79b8a0325623644c8b8d4117464f1463d913527da43fc77b93d723e2323c50289ff2e0e395cc6b8d57221632e412e99412b865f5c8a191f9140a22dc4a79182a3f33104ab78c83192e5eb4c598d4927c6357c6e899a11b364334dd29bfb3345442e50289ff2e0e635c6ab8e571e6e280c95888991b22645c6a08ba3278a31ec89a93ed21fe3bdc9eb91f1191e22dc78289fd25aa60f46418dd126a6325cae197d7228632e4bd698b3221635249f18bb91abe66842c39aeb1b36516c8fc510b98f62e8c96a8c83192e355c8f897ad3166442ca7b5707b22e674279bd91705d6522a77cdba929fa3be479b9706b22f27fc5029917140622649fd90a13355541632c91672a0a62f48c8591793aa27fc87f8a05116e3c141dc849b237a27f48219917220a126c4ea88b731ae1ebc4b79bbb22f2424c9b184352a466aaca5b5105a20a364cc7893fb0dae1b64e08951aa20b3c1487f8a0513fe46f44fe8cb9116e645c6e8904309360ee49ba8e5738233c94a9197e0a6eb355c87f8c8f18f628144ff91bd13fa2e8c9e28c412ade320c64b91f12b2627e4acc8bb7228e5dec6a093ed1dee4d4cb2a913527ae570c6a49be52926126c7738f052a3247441dc82eb116e456471a995b2df2366ccf296bb1c424b24a029871280230b4cb89a6b0bce3dd2c8bd04307720bac4ea97e5324247fcd61805320aa53f48499917365a0e9cc1f51bdb40a22dc4a79bef3826482c3da87b71e4227e287fca05116e253c8ac8e3513fe3c146a08ba3278a31ec89a93ed21fe46f44fc8bb7271656642c3874f25524f5c9ba8a031b221e04dc78c2d2b16704417b83b9220a355c8f8918109366f0cd31922709023884ae197d729865ffcbdd9c0f22864a748b690432b3a37449948e571972535a8b6c3b905ee369cac591591c6a35044fe8c3f12e2199431b8dd1375245b4a799299230a32e4b9e93e130ce55ac9d297c0a65305d42019328af834fbcbe058ef9a8263bc6a496f92822355c6d391591c6a5aecbe098031b7636f4a8b98811c9e2244cb894012c8659dc8af5105913227e445b87af12de53bc88298610fbe6f3ae08d375140627fc87f91bd13f24c343a785870ae66e7450287810b0e22dc4a782f72302489ce0897c73366) (q (ReplayFast.packedGroup 6 0x459481794af204a4124b4a805131ee08f483a50ff940a27fc87f894f09324e8c501878111326cac50087af2096201c402880929124e8c5018899140a1e0487f928927466cac5008a0521fe1ebccf98a03129e1e04d1a87af113226e4afe94a0b3e70bdccf9548985ee522445b92512bbe157cab1931124726894c2d888d13f225142c39c0f12ea7052d95d3a31406226450287811b2243fc24c894f13fe2e8c9e28c7b226a4fb46a09b2b2746280c44c8a050f0243fc94490ff140a3c144ff93a31ffe4ee4a6182f7222d530e4ff90ff1e0a28149d18fff05ee67cad95c2f707720a44a4488b72f6e5564d9597c91c42530cc7e89f9176e4e2cacc92a927ae558c85d99712992355c9ee9143249a1ed43db993f1ba232e4ca09bc314064c4447b971cb7876f0cc2d94271e2e395c84399f51f5627f461f95933419493644c8781129e52f49268fecaac7558c5015289919e49ccb74928933f143be7999aeb20c1445e88b90ef018e0324a1353b985ee27fc4fc858727721d4c90a999f0f6e4e8c50190ff0932281444c8781129e52248c394c331fa435c81590eb21c246cc91c98350b5a4d829dcd99f0f6e1ed44ff89f90b0e43fc5028f0527463ffc50188990f02253c4fe946927720f7449c90f12dd24a241828303353e6b029dcd3a31b2235045d193c518f644d49f68f0527164aa49eb8bb713f2566462093b913fa546497f95c3228632e4dda9655333e1ebc6ab8d491abe43fc3db87b513fe28147ff82f71cae54645018dd10932388495888990f0236444a78d412912461ca6198fd2ebe43346cd99e52d7653ac9658f333426656cc0194012f196b06a189ac0a9d7280c336906f21c267e2ccfcf0513fe4e8c87f8a051ffe0bdccf94fff940622643c088bf208a58cc4dc93110aae3ffc43a9705370e1994ccf87b50f6e5f3c8b2971d29d659844e990d70e9213f483b99a6b33f280c3c0894f2bbd5c16501931111321e044dc8fff2e0a22fc4a789f9333e1ed43db971d10aa216ca6190d724263ec4977599f93f2161c50196330aae253cc4384f70b5a5e9cccf53a3a1fe126417593a334562814c6b8a00b45743fc24c9a2b07ca0f8c4ff99f7140a0bac9d19757238a253c7829b4f21fe12644ff99f734560f8c1f299ad13f26a243da87b722ca55b4dce90ff093227fccfb9a2b07c60f94cd69a890f6e1ed48b289f932663c1450290ff09320bac9d189ff33ee68ac1f183e5335a6a243c087b70f6a45944fc85872eae120c4a78f21341205648d1849934560f8ccfb82eb090640bca57856f10664bdcc1299b92d2a63dc795936cb4135f3c837946b286255a4ceb8051284e6dfc47e9a08b26727f43328753326664fadcecd4118f63c1450290ff0932471417593a313fe67dcd1583e307ca66b49c58ba3278a4fb49549b9d26a66a243d78d572fae1edc3da9165226a4f5cae18c8f192e27e46e88587176e5d5c24191f1129e546465c96ab1e425eb46168c411a9255f492d9b1527b23674918948924c25eeca18956936fe675c0289824a46367dc8b282eb09324e8c72b8e213456120c6c9940531865aec918849934560f8ccfb82eb090640bc2b7883325ee6094cdc98f700a26bfc11f99d722666a7412f9290a46341bca3594312ad248c4ceb804b00a2534cc9e942725926dfcd09962eaadb27f43328753326664fada7c3b905225f2cda787af2ad96d3e914893d13fa603ca529b4eb5133c1450290ff0932471417593a313fe67dcd1583e307ca66b44fc85872eae120c4a7981b245224f44fe980f2dde6a244a78499238a67dc17593a3245227f40ac893d0cde3d1c89d980f34560f8c1f299ad13f25d5c24191a30f021ddc8b2906f205e52bc2b792f7304a5a54c7b8f2b37216a267f687e5351222644509a9d01160214c1280512266571ca129529050a418ad44c94f09324714cfb82eb274648a449e866f1e8e68ac1f183e5335a27e43e99a8913fa161ccfb902f0db252bcc1285ad319d6a26d449026b53b63dc9a39a9d26d93cae0288f2b074e41d2dcec499238a0bac9d199f734560f8c1f299ad13f2161cbab8483129e1b443a78573283a6e7424199f709320bac9d19a2b07c60f94cd689f90b0e5074e1092090e9e15cc36897572cbe1ebc3da87b7235e1edc3da87af2cbe67dccd689f90b0e5074904874f0ae61b44bab914913fa0564ccc933b243264e4b8c98b1050a6dc4b4a51afa29227f40ac9999243264e4d7f98b10b5e16b48d791c3334d6e76dce92093842606c914893d1e8e27f433796ef2c560564b8c89af24320a148f18fed0fca54a480b9063382a22a4d4a51e393f215cc3a7877720de40bcc5894fd2d2a478cdb8d1af1ed26dc2cf9ca030f02253ccf9922729864034c7e5187940621dc8c354a194061e0498894a0a1ff27fc7828a05129e22dc87f8a0129f2635c3d7817505ee612450187811132126ca4497bb24a2577c2af9311271a48e420884031fa64ed42c3968ab093612417b8da71e0a27fc87f94f92a32281450098d7254e35548ac8e351a822e8c9e28c7b226a4fb48e89a0529164b5c71091612bea56646208c2d218632e49db8c832a1642fcca09bb51ba2482c9ee97d71a9243eca198bb728224f8495993eb2d7668ec9f798032cee393c714952524ea44b4863940b2812500cca798771b25612678289ff21fe) (ReplayFast.packedGroup 6 0x323c64b97ad1a923c14a8c93b732b6679ca008d9d0ade27fc2c39599140a671c6c98899262e4ac487085572e3652ecb4b8713280e670c5db93872f793d6ecae8e4f277a44b48b7990b2a4a388471452299a82281487f84bb13fe4b34c6b8d5719722e8c9e28c7b27da253c8c189fd188255bca8599412fae47c4641994b191e325cbd68d491e0a546432c8c2d276e656cb1899e70cde19b46e8930d0b0e38d425884b714fe120c4a296ef343a48a4231913b28ca6d8c8b2906f205e15bc97b94fd31ee6a74d9691310712622c7ad8f5f269148a65d193c518f644d465c90bf27da27f4620956f2a166504ae18d572fae47c46418c972f5a55f4dd68a0522b212ec72b8d931b363ed4b5d905327de5fac8b79b51277a393c7109802b43b6a4c2c3878111324c5cb4290e10aae15bcb8d9a1d0e264a2ccb789c110a1671ea0299c6b29743fc4ff8587140a253c25d918313fa12dc53f84831e0a1d3c2b9994b0da25824a0e991f333219b4337913b36c664e497b98f72402082c10390a703764a44d4e594b940a43fc25d89ff259a635c6ab8d4118f6253c8c189fd17464f14620956f190632e478295190b0e6dac61693b736aa35246af9135217e4fb4a8599412b865f5cabe8dd122b238d472b84b1096e652c3da87b72cde64e486698a127b2364cdd68d9b1f6a5aec82993ef2fd645bcda893bd1c9e3884c01594b97464f1463d91351a8243fc65c90bf27da28144a784bb13fe4b348c189fd188255bca8599412b86635c6ab97d719063c14a8c858736d630b49db9b552afa666c6e891591c6a395c2418945127a3d1cc07866f3816364cc599bad32962edc92d8d9b1f6a5aec82993ef2fd645bcda893bd1c9e3884c01594badc227f41e191ff04ba014cbf98153041653f4c7b808b1eb963e64ff866536da63e48b3994a9fd727fc39b86591fd66b2a7dad1d133c94b3687f89ff09764b347da93df07ca0f8c91487af2cbe3c1421e81591ede10f478295191f6a48a43d78d571ba21edc3da965f17464f1463d91351a8243fc65c90bf097627fc25884b7090628144a793ed2b32161cb37968927ba19943a99439229a4e6c83090ef297e30b46478ef7253a2edc2d485a52fba562cc89994124127084c8e995b2df25f5c6a49631280255f46ce90651b261e041dc8291334e54a498a56899e0a43fc25b84b1245227fc2c3966f2a323ed43d78d571ba21edc3da8cb918f635046209b872716564cdaa8d491abe4334b448d9322a63674a00963532b5454e6a08f0521fe48a43d787b50f6e37447da84b7096227fc2c3966f2d12364c9588a0518f66e1c9c58cb92a323104ac99b551a92355c5d193c527da55bca8592ff2fae357c86693d9226a42fcae1957d176e566471091f10976395ccf296bb22a61964496994d185a6284c6a8c8f280e60128a9d2291ba2350478290ff0f5e1ed43db8fb5096e12c44ff85872cde5a246c98c7b370e4e2c65c95191882564cdaa8d491aae2e8c9e293ed2ade542c97f97d71abe43349ec9135217e570cabe8bb702b2126425d8a05129e250c7998c8f25064ac4cf296bb11325664a8c8d5723e232e44ff8d41174623c4a8b98fd280e210c8a98c2c9edf27e47b783c3370e097402992e102e66a94b2c81b4a59b27f433292ccac6b6284c9c566f890635ac6b69ba537f659bcd9687c12c695a2663d9b87271632e4a8c8c412b266d545d193c527da55bca8592ff2caa355c6a48d5f226a42fcae197d72afa2edc4ff85872b3210f471084bb1cae28148668d9b20ca1d3cb449687285652046169aff24124accc9e94d328026794a0296bb300941960ac95191aae126465c928332b65004a0298c32d76545add6d1d127c5545e0ac843d1c424f7c25d8e5722b20fc41fa98051b7636f4a8b9bad20ca0e0c99c902922d2700299cc141267160169f196972ad660127dad22921fe12ec4ff8a051e0a3ed44ff84bb2eae1edc3da87af2cbe126425884b714fe120c4a79469267a161c7909b7f234654d4a3489ff22ca12ecbab84b114fe120c4a785871e4252bc4a1943133ae014481288fd205e0214ba38fdb204d6dfedbf92610f6e1ed48b297570f5e597cc07866d125a6534d7f913b0ade4bdcc7b9a9d365a44c41c49b40b6ff27fc2c3946922ca118c25d8a7f0906250cab4943133ae012c02899a52e5223c4812962f36fd4cf60ac89f91ede0f0cdc3825d00a605cc8a49aa526793ed6df789fca4532e8c9e28c7b226a350487f8cb9217e12ec4ff8a05129e4fb478292293066251449e8f4713fa3104dc390c3185a19bca8c959313f22edc9c5950b25fe6d54acc95c31a924acc6e89be52926679cb188fb51e0a28144a790ff097648a4dc389fd13fe27e47a3893d0cde161ca3489452bc212c453f913b295e3fb4b4a87e513fe41144c989af32f60ee41489b63261a41bcd3e902f29fa4c52b4ac8f12f8d3ed69ef8fb513fa1ddc837902f2d2a509a7dacfb521c25a54a139b6327213ed6502894f1fda1f946ab8e2127be3c14b7790ff0976395c4ff84b1096e29fc2418d411b26366c7da90ad31aa4f8ccf2956b2d7658fcbf5916f36a24ef47279a5f2d2a38a4a139697010a5014c7b908d28013ed64fc858709fa17a47da961f114252fcd4e87112e155a564b79086a95f6e1c4fc89fd02b251a4337980f0906468c3bb953520de))) (q (ReplayFast.packedGroup 6 0x2164887970eae0b323c773995b23e20564b829b8b1b363884cf296bb203a597cdee909931166354d969441300a526ca028fb72802179ccb8501db3ca5aec5d193c5226a350485f93ed188255bca8599412b86450c6ab8e572d4a30b480e993d280a6012d0ece3522b24c349fd99ab23e2126cb1a8c8f1dce325cbd698b31a924f8c6af9a1d2cbe413444c805335865f94d759b2d20aa516cd2b9285375d4136ac99b8b1b366794b5d905327de5fac8b79b51277a393c7109802b43b24f47a39a1cb817460c4fe5685ad0a27e44a7878111325a4c82283b900a6702c8269921358641ac1449b2d22395a168c189fcb8174fec4fc83b9129e6284e0596872d0a51ac83790312cbe5b84b30931324f20a241a699c8a873253c4ff90450b0e280c98b88990f026db4a1c98f90ea619943da894320c23c844b589770e5e6bac94594bf0bda16848009238ad275a4cd2c5635ac6a27fad74ca0521fe12ecd7490ff13fe12ec50288b7129e5e2c9ec89f921fe12ec502994b116e3c14b7d805331f24f2c24d94a521ba0974064961b32bd5e2e8c189fcb5d3635c50053d9a1fe281425d93d921fe27fc25d8a05116e253cd7490ff13fe161cacc8a05129e652c45b84bb208a2e8c9e28c7b226a350465c90bf1cae12c425b91d11b4e120c9f68f052a325e2c71a98d72306355c620956f1906542cca095c32fae59bc6a08a0521fe12ec4ff978b31ae355c65c8ba3278a31ec9f6994b116e253c8c18c412ade542cca097d7226a42fcae18c8322b238d478295191cae12c425b91d11b4e120c32c8c2d276e6d546a4957d1abe47c4dbb849b24ee656cdc598712c6250446ce9a1f1b5e374471092c8acdf24f44a191671e66597c4b68c8f1ba247c4dbb966f192e5eb4d208d492cea357c86694112d76414c9dd90dd2f0d4eee5db959332b65004b3b995d277650248cd9403185a6b546c95ae9a30627f29ecd8d7140149de1dc82e32b3a4abc2419b77140a635c6ab8d5f301e22dc4a7918322b238d42c38e5723a2369c3a7927731ee4f6424d848336ee603c45b82e32dc25bbcd749c1b334a293c110933929020d3c48b86f90dea463a9ecc945329a59bc6e886cf219a52049ec9411334a5aec0258e21337e4b248ba8daf063653eabc5d94b077243fc4ff84bb140a22dc171894f087a125c148955906be5e2c332992d278263e4b849099034e48dabc5d94b05c6125caac835f07725e2c87f84b709623c14afd843d13fe161c25d8a05116e253cbe5924b2f4a603c93c874f221248dabd2c3b905225e940519559129e69649258f870fea603c979998129515f2eca582e3092e5564148843d1e0a51a41dc8483210e5f2c154953521320c647a883173539411633787b71279652e50290ff0976652cc6b8a00b297281445b90ff097627fc2418a05129e3c14c6b918313fa6ddcca589f904ba48a4b2f90451e0a43fc502894f097627fc966848336ee652c9148dd10f6e1ed48c189fd13f209745dc8d4131ae355c65c8ba3278a31ec9f68c412ade542cca097d7226a42fcae18c832a32456471a8e57301e1964e0c8c2d2eee4edcd209b552072496cdd698131e0a120cdbb90ff140a253c25d89ff259a460c4fe994b13f20974c079c192eee48a43da866d2b7e1964616906f1ba21edcb2f805307863104c6b8d5722b238d425884b714fe702cb4385711b2651e489d92f731ee08fc11c9b2d041659c4c4590a707463d9ca1254799746546465c8d41278a31ec9f6956f2a166504beb8c83276e6d5481c8bb924b6366c7da9135217e570cd209bad2d76414c9f784bb1cae5fac8b79b51277a393c7109802b027323ccad98131b3a3ed4b5d905327de51e4cd58d93338e657472793bd225a45bcc8595251c4238a2822c9431f0248f48e9972102a60a249705479afd645bcda893bd1c9e3884c015229a30627f44fc825d128a24f491e980f02a641ac7ae594b9e0a47c46a08a0521fe12ec4ff92cd31ae355c65c8ba3278a31ec9f6894f230627f4620956f2a166504beb9135217e570c641951922b238d472b84b1096e161c9868dd13296323c64b97ad1a9255f46af9229127a459c96087b72cde43349ec9479208a408ccd59165185a364ccbd93b71b366d94cad8fb528025aeca028e21259151e65d193c518f644d46a090ff197242fc9f68a05129e12ec4ff92cd230627f4620956f2a166504ae198d71aae5f5c8f88c833296323c64b97ad2afa35246af8f05096e12c42c39229127a59bc86693d9375a1edc8b38dd1261a54648ac8e351cae51e4d6a8c2d276e656ca008d9d1f6a5aec82993ef2fd645bcda893bd1c9e3884c01547997464f1463d9135197242fc9f689fd188255bca8599412b86355cbeb91f11906323c64b97ad2afa35246af90cd27b26eb450291590976395c6c98d9b1f6a5aec82993ef2fd645bcda893bd1c9e3884c015787a3fe66e47ae5ad593fe4c5c44c85870a021cdcd6a978728f25da442194f49ebb0f0c7ae522997464f1463d91351a8243fc65c90bf27da28144a784bb13fe4b348c189fd188255bca8599412b86635c6ab97d723e2320cca58c8f192e5eb4abe8d491ba24c342c38f052a32456471a8e57096212dc32c866d0cde30b49db995b33ce58c4dd692292cde24b4be794011b3a3ed4b5d905327de3d6c6a08cb918f62e8c9e2956f1906) (q (ReplayFast.packedGroup 6 0x2812a71da6913fd4a7e4fc89ff00a61cccd7d9a690d8a4a7c9b094e32bda2754d558f0937ed578e4ff95e3270543c6cbb8a0321fe281487889ff13fa27e412e873336d270a425d82ad05d66cf49c99ba325024aacbca83e7308943c687f9977140628144ff84bb05d643c47c29afb129e22dc156954f13fe27f48049749140a1cccdb49a69261a4e4c4a788b71142227c44a97df307e46dcb6d918b281e6e643bb9b8d20de5f0c498855528865ef4c0a905533764b14853554faa9e515c24d8f56b6636cc4bd9579b8f5e5e6acbbc9ff21fe65dc5029a93b4d227f44a79182b2ef43fccbb9a9321fe65dcaf18a04b5271b1439995f126bd578e337866d0d8a26ecaf15977a1fe65dcd4990ff14063c044fc916719722e8c87f998f191e3c045db89f92b32546432c8665185a31049d58a05129e280c6c98d4123e22e8c9e290ff331e323c83e8f01176e27e4acc926332e64f5c32c8c2d1f46570c8a18665188254648589655375a35243378dd10b0e1ccc72b99e71b363ed4b5d9053261a456445b98d72b7a355ca2193bd1aae280c7da96bb1b2667dc24c81592b6a12dc2589283336208fcb4f8ff12a2d4ef671a93ef2fd645bcda893bd1c9e6574ce39401374a6feccd15167940a161c399894f22ce4f7c9af88cf0d821b0cdd55167a01222dcba4916737196a4e4fe8ff7300165de4fd9ac7222619644aa86e336721ed4cbb4f01940a014c87f894f1e0243fccc79a93177247c45d193c5191e41f46a08cb9217e097450180532a32395c6c9980f0cb21994e028c2d2186310471a93b732e64564c6b9c1d2536355c6e895c31a9259546af9143375a3f546cd8fb52d76414c9f797eb22de6d449de8e4f1c42600a780cf010d821b0cbe79b389e03253c399935f2612162c2c48f01243e5f3c9658f812d621a5cdc44fd597464334cf38fd527556a4e2c398c1370e40249869749140a1ccc4a788b72b7a699c33688b7129e161c399997b26c21734c0a86f10dde1554be7902735261ddc474891122a956f67c285870e661b8c37386e92f866054ade87771f05663ecc789dd140a0974bad8733129e634c45b92292cfe603cb98805304ba675cc698a0323fe120cbad83c30d760bac399993b368a1d4437d9a7725fa64ec37d87510d766d14c69975b07861ccc501838d07263d740458095268e3ca4b3552fda5fa531c9bf8ef91eb969de12e9a7700a60bacc2292251df2123c113983f252257a2cc7d98f13f148a682d8589298e5f3c9144f5d916e253c39992291eba5f3c48485551222243c78698149fd719648b38feaad0b6cb4c7b50ffa1fe2814b428a010976635ab42c9ff2d0a28144a790ff097656c4be495b1177227e45d193c518f644d46a090ff197242fc25d8e572d0a369cd748a03113228143c08d91129e4fb478288b72d2663e46ab89fd18825464ab78c832a166504ae197d7228664ac71a9159371e582461693b733366d54c59925b1b36374471098e4af935bec4fe9183916e460ac95d92b31b251a4a7e55b1a1fe12ec53f9ae9140a253c2c395b10b0e2e8c9e28c7b226a350487f8cb9217e12ec72b9685077212c425b8a7f35d2280c44c8a050f0236444a793ed1e0a22dc82296931aae5f2471a915923063104ab78c832a166504ae197d722865a94d748d9117464f1463d91351a8243fc65c90bf27da12ec502894f14065a1453f88b72f92460c620956f2a166504ae191430f022264b498d572fae320c8ac8e35208a3c14a8c85871cae0ee425884b70e9e6dacb048c2d276e666cdaa98b3262e1ed46e8968732723ccca15902f0aae24b4a5d959d3816126c86e9b3b00a6028412e907b05066aa4b0d9bcf25c240dca9e5c0b976e496c6cd9c0aa62f281487f9ae91406161cdb5874f0976253cb428a7f116e460c1dc84b1096e4c5c44c8f05297a621cab8893d35261414b70896d301e5674899929900a65524a2498fd2476270488a954b26664bd437b9480ad4b323c8f8849b2b3a325c78e97ad316635246af96a52cbe1ed46e89b092b266e2c6cd9c0b2c66114c8b289b92bfa6ef4824951b28d623e47ed97bead4b35048f88c7b17464f14620956f1906323c64b97ad1a92357c9f6950b328244d485f95c3228659d4beb98b307723c74a8c95991cae369c44c8a05129e5a94a5e9571127a30b4b7096ef301e4edc8999895321a6464dc59299176e6c548599ba532e2560cc5755b193fa1994ad892a12306280c44c8781119e22fc46092731fc66a647e39982b6130ee424d8f1d21ba014cd84992335865944d5d8f71259e10a4bb5553daa7a40a2e05cda71c426392be4ca05129e6ba45018781113243fc25d9685116e5a4c1dc843d092e0a4484381592f92509cb7497d107f55a164ff9ae9140628144a790ff116e12dc25884bb2d0a43fc502894f097622dce059ae9140643fc6e8858717464f1463d91351a8232e485f8a05129e1e0444c84bb116e5a4c6ab8e57208a12c425b92b11b224fb47829439188255bc641950b3282570cbeb9143343a6ba46c88ba3278a31ec89a8d4121fe32e485f93ed140a3c1445b84bb28723104ab7950b3282570c8a1894f14061e0444c96931aae5f5c64195191ba2161c72b9045077212c425b92b1087a125c1489b872b26666cdaa98b31a92357cb8288b7140622642b996350f6a4434411945310d6) (ReplayFast.packedGroup 6 0x5624b878a071172456471a96cd104a364cd6f82fb13b23744cfe8a011aaa4a9c6af8e212e995c3e36889f92e1e161c3a785e70bd241a4b3094491f4e3f7aa41d61313fe4eacc3589fd140e5b3494394831f925232d56c9fd085e05d40ac9865355a4c148ff95ef2d964094b949130a90720c436889f90e9e41bcb3053ab93fe584c9d5911f17464f14ac78c2d218248fc9e98d41383a32e485f99733282570cb0989ff27563bc46c991431406281c4ea948323e2323c63d8c83192e5eb4b2a8d4922b238d425989fb1ba227f46209519276e656ccf08d9b2c72281cd6f8fc92d72488ccff97e0ac733884b1c53abb83a29c4ac789fb13fe584c50393ab30ca3c6c05094a7271210b4bb38a03113226e43c088252bfa4adc42e95152e26565cd1494129e37584c4ff93ab13f23cdc50357678522128cbb380a1077a12cc25c8a7105be3c6c9f3804906ba0d848f282d9365a284412c90daa75727fcb098a0727561b144dd88b734154eae6208c8f1746563c4fd89fd2a32707465c8c2d294e27e4acc8bb72756350486093b725363524cf093c532e66504df2923f27a642fcae194932c6227fcb098c7b23e266246ce909b14e237441dc993d280a6eca84dcfc9140150161488a0723a23ed471096bb1de2364ca02909b35be5ae4d0b9222a60b02842519304b83b70744ff9613140e28048b0942cb83b584c4ff942d383a447abf0cfc32fc17076deb942d383a563c4fd89ff2c26281ca9d8a07227a56eaa9dca0313721e0441298652bfa54ec9399712a85b563ce0e89fb13fe584c7788a03246a3f24500523585be27f47e1825d02ea02841de82ad367a70a4c1f9235285a4a4414484912dad70764fc89ff383a584c50388c92a6f281cc8f92872b3641bae0ec9ff383a584c88f9c1d13fe584c4fc87530b0e281c3329161140254dcdeb929926fa70bca5f85a5221970764ff9613227a2e8cac78c2d21824f1491f8bb713f256649d792a92fba27ec4fe9519383a35046478c412162584c4ff97651de2364cb2a8a031c6a3524df293d327ae570ca498fc31ba2281c63d9be323e23c94cf38cb91b3649b4ce3913f35be3f24b5c92232fc267fecff9164aecb5d9450096131f9227fabb2d58f13f227fcb09976513f627f4156829136860ee40ac8fc30b0e281c7928fc92a6e622c94c94412e925ae4d0b935928615d967788a02ad7b61948ff9414b0d761ac503511f940e275445c894f38265ae4cac87b72f9e459488f9816b767281c5018899104a4adc3c089b92bfa6ecaaddc42d055a56ecc328f25246a0a2c17496bd22c25d94c1f831d063e5a1279bc8b9129e3cdacfec9fd00a60f0c21a8a0302ea6d0c12e9b77226667f4b1d95f7369606e40de905504166a1cb0291cb268a0e8cdf95bb3929e506cb5b86d710ae5f3cdd99af69de3281c4ea88b913722094b894fc9940e275445c8ff932b269c28a0d74926b1563e4ff958f2c2645044ff958f2c26281c7e482ad077a1404778905b0b1644a488691889de3563cb098ef1140d45065009161140d46268b29188aebb10b41e182ad00a670acbae815922826b92bb1ca07117e193c28087550e921c5cd059189135e44343da976329a13f26ac78fc913f1563e4ff9613140e27f4ac78a012d36280cbd392e10da26beed599afb232146a64ff9613140e46a4d5990dea5c328044fe925f0512014cb4d8a03077210d4156825d23fe6cf4b28947f35024b8496790a9225257fabd3d58f13fa27fc500969b140627e42c382df07720ab439b85012c26281c32c9ab323225e9ca14906137ae3dd4be7910d0b925242a4bc2df0772525c4fe558f93fe584cafa8a06adff0b7c8c89abf2dfe563aa4bc29102b25fd4df3949707fa4ce289fcfb5375a5aec8299159227d69e650386d1117e566cd5fc7370cb26afc889530395ba4c0ab5ec2e92d79565e1a29596a56f280c4dc92b6a2af455c8134fe9ad765e8c7f455ebad763fa6829913fb2ba4fc2c44d803311143fe1108223069d43c66169988ad7320c4db1574db3da5d3285ec899140e42f4c3a96b92b4d584eb0990f121fe27fc399913eac27281487896131fd23c3c87f89ff13fa69a450086c5137657ac4199a709fd327f487f89ff21e2584c5008fe934f228127f4da6913aa3fa2d3cc7af34d21b14c118ff9117e69e4337866d20de56fc89d94c51fae028cddf4fe994021ebcd348733201257c43c8979b12de23247f45a79937669e4c1154638f5e518c3329a292cc647bc46586c3345d43c687884bb140a584cc6b8a00a1e327fcb098a01140a43c4b06596f8b0e65bab06c9fd2c1a43fc5028f071f6627fcb098a010f2225bcd7e8a0533ee3c1ad7ed00935fa44ac4fc91b7296a1044b6e4fb3ac262804c6b8a04ac1b43fc4ff9a692c2628044fe8a0521e31994a60506d9b4e474483651738f5e45cab09c9ff21fe584c878960d34d227f4399913eac2743c4502878121fe272c4ff96130e6622642b0894f1f666e6445b94571f0a27e4ce89a92a0d741ac8e95b99940a1e044e588990ac2253c9fd8fb3116e6e64d488827340d43c64ff8a0521fe43c4ad589f9078665dc1568a0305d612ec8bf8665129e25c445b894735166cc2ad5d0f121fe281445b894f13fe56acc149a8b382543c6cbb82ad140612ec87f89fd086a43c494f89fd21fe538c87890ff2bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x584c50390cb13ae22e416f9c23246a12e4cfe58899c426222c8fd91f0cde1b44cbd874f0b0e26bc4a789d711726f6c9329047203244dc9098fed0eee2364c9c9a5d296215b43f985e49f9b584c86589ff1f9a27e44ff9613140e3cdc4ff9613219660acac591591c6a4744e0e8da717464f14ac78c2d218248fc5db89f92b324ebc9548cb9328227ecbee9aef1a823524df289fd2a323104cef963129ce4f4c9eb95c32afa4f846e896bb20a64fbccf096132f46657472793c322de5f6493a95251c4238a2ac5d613140e27fc86586d12b161d34b99558bab1e27ecac582df2d7a6ab2ac5c9f9383a27fcac59613140e69a492c89fcab17562c4fc89ff21961d3cb098a070da25ccaac5d0cb2b1627e44ff9613217b281c4dc88bf217a19b4c8f5bdb9366257cded558bab1e30b45d18bb718f627e4acc958b1b2635049e290c1247e4f4ca8593d723a2584ce0e8da713f637444fe8c4123e6655ca8c8d49219e4324ae194e722865aec9f0905336ea43ecbd1915932cf27e4acc8bb7174632e4cef9a3b280650247109966b6eb7074ac7949713f55b96b5d905322b25b94cae8e4f278645bcbec927536ea392a865dc1d13fe432cd3489fd2c26281c4dd86c5117245fcd3697b31f52704e4a79c12a19735045d193c52b1e30b4860923f27a665cc9eb8c8f383a27ec6e889ff2c26281c63d91f119064d4c64b95c3219632e4bd68d4937ca524cb3a9897383a563c61689fb2196584c50392c3312a573cc4a95d9096612e44ff9613140e707486588b9055a02841de843504ba46b4029947f2b0a432c12e947f235a6254aec89ff2c26281cac789fb383a4b0c15683bd13f605d4202916112e26384e0b5585940622644dc87812bfa5614b109367365a6d6411a9b25241e054c36b882b2ca2409c967902d31d9573e6e88ba3187e4edcb098a0722b238d486093c532e631ec641935323e2323c64b8cb92f5a35046a49be5247e4f4c9eb95c3292659d44ff91611e6e355c5dc96672b9e438ca0896772d76657482993f31c9e4f0c8b797d924ea54947108e28b12f280487d94f928225464a5396bb20a64754d1d995b276e458462051d5a2b238d49f78da72cee657472793c322de5f6493a95251c5652b4d5aca07298219b433788b9137269bcad39ab4a5e335046c996551c424bc2ac2ca07117268a4ac29a6f204e475477f90312dce625ac4ad5d9097227fcb098a072b1e27ece0e90cb11720ab44fe9b43367a05d421a825d235a6254da49c2909225b3c8d683bd37ce4a441449abaad9f280c44c89b90f023bfcc3495fd0dae20ac81384f72d9d5766b098a072b1e27ece0e90cb2586456471a8d4123e2323c5d18c2d218231ec6418c9719725eb46a493c532e64d4cdf289ff247e4f4c9eb95c3292659d4aec9c2b187e4edc9558d571abe3dfca088dd12d76414c9f78f371772573c871967732ba393c9e190c72fb249d4a928e211c514aaeac7961313fe27ece0e90cb140e4584aec5c2b855a0ef40ba843504ba46b4029947f385645845035c2bb8564d9c95581532f5662b2aecc3bd055a576496188b913fa6d0cd9e9235086a09748d680531406253cc4a92ab2c7626e43c084a705124d9c82a97f522e2472cab19924a5875edcbd7986505220bec961908b14063bbc4dc878125b9432e6a08ba3278a563c61690c1247e4f4ccb993d718f6320c9a995c3191e325c8f89c1d1b4e37444ff9613140e27e45db959921965dec6a49be5292659d465c97fb33c25044b5d9053233627e44ff9613140e3cdcc35519b94023554a7c9a3b254e59dc8b089fb2a3247c463d8c8f185a31048cd8e2b1efa4564b728e4f278645bcbec92751c963884a0653f19c523df48ac93f0b0d735048f88c8f1746563c61690c118f6320c64b8bb713f25664865977b1a9270749e2997326a66f94c358cb92ff66784a08923f27a64f5cae194932cea3744b5d905313f6584ccc49677275627f450384a30522525c0ac8a0313721e0445c840d2fa25dba9d5ce3522b24fbccae8e4f278645bcbec92752a4a3884714586bb0d627e44ff96131e6e281ac35dc1d1746563c61690c118f6320c8f88c8f192e2edc4fc959921965dec6a08d4913f6584c4fe8c412a324ea4cf0986b13fe584c50393ab140622644dc87812bfa646c4fc93ab14061e04b098a07137227fc15683b905222324be388f7241e6ef44159a16b2372804d379a70b0d745648f88c8f1746430463d8c83192e2edc4fc959921965dec6a493c532e64d4cdf29411247e4f4c9eb95c3292659d46e896bb20a638d49f789fd2a32310465c9b152cee657472793c3218e5f6493a95251c4238a299cc14d26714eae4fe958f13f635048f88c8f174630b48608c7b1906325c5db89f92b32432cbbd8d49383a4f14cb9935337ca546462093a933c2504491f93d327ae570ca4996751ba25aec8298da7292e28046aa9a3b2cee456465c96e5254e27eca8c89f92b322edc8f88c7b191e30b4b098d411746466c7158f7d1c9e4f0c86397d924ea392c710940ca92f3c944fe842f02ea6d0ca4b5c1d93fe584c89e9613140e27fce0e93ab2d9a20946c98ba3278a563c61690c1247e4f4c6a08cb9217e27ecc3589fd2a3231049db991b25526504ae1914310a636f4430886510d220c494389d90da212cc25c8a7131ba3524df294831172) (ReplayFast.packedGroup 6 0x22fc8b09bb30cca447cb999a0b1aae1d4c3aa8749137226bcbeb8bb928e2364cd2099ed375a5d8c4fd8c2d2cce366c7da96bb20a65d74ab297fb2802671c9119adf1c424fc2baec9f924f2280434b975d25955d8eb9997632321564eac98a01140a3f244ff5593ab262e8c9e28c7b226a350465c90bf27da3bdcca095c323e2323c4fe8c412ade320c64b97ad1a926f94a49913b03ba077c6e889ff140a078ca7e89fd00a6097450388bf129e6eccd0589b91b266afcceb8e3522b22754b5c8fc9244665646ab9adf20de357cb308f8137125fcc7849bb9029a68dc8f5974cb57f27ecd7d865921fa6afaba6ce212e99564e6a08cb923e2323c63d89fd17464f14620956f1906325cbd68d4927da3bdcca09be5176e27e4acc9593228e5fecb1899e113fe161c89a90bf2b86524c6e88a052276078c8c89bb313f630b4dd699891b3a3ed4b5d9053140e078c45f9a0b1372364c8f88c7b1a82323ccc499c7211e6b7c71093f0a11f423c5035303940e4c0c985513ba27627fccc39c1d2c26281cd349bef13f9661e89d9613383a27fc50386c5330e55dc5005987ac2670744ff8a0737de27f4b098a07383a44eccc389ff0d8a1ccc8c983c300a60974d639b872012275446497492282605c96596d3228a26c491e896712da40c482a93270dda65bc835519393fa44ecb099c1d13fe281ccc386c513f2464c4649a0b1362488c7f2930d10c221a483792cb2f0a259cc0f954b25dd6b1e362873313f66b1c32c89551fba4514adf907128a220ccd8550718d8a27ecd6394512f9e607c838513bb83a584c50389ff37de7074502913b31ae2802971d1592bd544ee5029613140e22fc4ff913b25c627f49d48053140a70744ff913b2b365bb46d39613140e1b446a08ba3278a31ec89a93ed188255bca8593d71906374472b91d12352546465c919d328230b4ae193b731ba3524df2949327c255fcacd97af275155fe71a917322b269946ab8d932afe539caf597a324b666645dc52e3a5c6280a8d4c9ff13f63fb48d453a9ac2627fce0e8a052276566c4fc8a070da24ea4a27959917462edc8f98d411a924f1463d93ed13fa3104ab7950b1906564ca8c92ff37ca44d49eb95c3292659d4ccccd411a92281c4fe86d10e9e66642c3941d1fd2369c6e88a07255e4824dbb975733b26bfc8145b77a3a2395c71a917322b26994e118d571b266ddc6af957f2eee539c8664fe9a17a280a866d0cd1fd1566eb098a0713fe44ec36889fd383a281445f894f208a566c9439b2f341651ac8378f472dc26644cb6977b0786014c12e9b791fda5fcc82a932711b663648e4577b9e6627e27f6c9fb0c3a444a89dc9fd383a584c5038a05117e27fc4a7904522760ee47f6977b00a6097405091ad28fe45cc78e9613140e707450289fd1fda5dec6a08ba3278a31ec9f68c412ade542c64193532276529c8b98d572fae456471a91ad01420ee489a93d72b86323c64b91f11ba222fc72b91ff19725eb4abe92f11dfe42d4c9196e72c6d3c76501889913721e04d768eff2bfa3c74c9196e728d641bcb2896e132da4b3a8cec9fd129e22fc8ce8feaaef73fb489d83b91b4e35045d193c518f644d49f689fd188255bca8593d719064d4cae18c8f192e47c46e89c1d2c26281c50288bf13fe253c72b89f9176e564cacc8587228e5dec6a49be5292659d49d4951924de5a4c4fe961313fe7074502913b1fda27e49d4951917464f1463d93ed188255bca858c8326a647c46478c97176e564cacc91472ef6350489a93d72b863524df294932cea161c6d38dd11cae474465c919132b630b4b1899e124da539cb3b9a1f20a638849f856939406364444c89b90f026bb477f8ffd2d2657f48378f1d1aae50c4a3f9777219a50446cd96bb1b5e414c65c9191185a4f1c9d88f9ea753161c8c889fa9fdb44ec6d38d4117464f1463d913527da27f4620956f2a164f5c64193532b86323c64b91f11ba27074b098a07140a22fc4ff894f208a395c36c86d722ca5f3c3bb90fd370225147f689fb185a1f9465c95192dde4edc6ab97ad3226656cbeb8d492afa5be4a089675275259dcbd19b152802569cb5b825d1f7d4ea66e896bb20a638849f84fbfb74a3efa89dc9fd383a584c5038a05117e27fc4a7904522764ea482d85870b12508cb5c935928d665b48e953a99a822e8c9e28c7b226a4fb44fe8c412ade542c9eb8c8326a6570c5029613140e27fce0e88bf2276682c4dc8d9322866ecc6478c9723e237444a7904519724644bd689fb185a3524b2a9519276e6eb4cad99e11b363ed4b5d90532752671c8b9908926b2355ccfd956928024824d1b542393f66e043da9abea753395c71093f0a4df35046af926f1aae4ea4a118c2ca277584c4ff8a05383a281c45f894f208a1b5c8b2913b36c555764fe825d09465572c46c8bf311942d677f90b4b83b2814e0e8a032c2627fcc1590cab83b584c50389ff219670744dd9a48b83b584c50390cb13fe1b44e0e874d2e657076e0e8da723a23f3450092a71aaa35045d193c52b1e30b4860923f27a631eca8593d727ba27ec4ff94f919726504beb9a4127c25464ac596132196320c6e88c41276e6d546a490fb282248d4c1597a2a46b584c71a96e49f9b584c50390cb13fe1b447e6874d2e653f36b0990cb13fe6994ac5958f13fe27ec1568fcd1e4a)) (q (ReplayFast.packedGroup 6 0x27ec61681752af610d4c6e805329456376502985b22b238d4ac98a0323a2369c6a097cd1aae2e8c9e28c7b27da27f4620956f2a1632e4ca097d71b26320ca8c93b7333662cca73913527ae570c8a193e11ba25aec82993ef31ba2edc92d97a332ba393c9e1916f2fb249d4a928e211c5155ee502985b22b238d4ac98a0323a2369c6a097cd1aae2e8c9e28c7b27da27f4620956f2a1628044ff8cb932825f5c6c98c83191e325cc5994e7226a4f5cae1914327c23744b5d905327de47c4bd6913b03c2078cd7d89fb185a54649db995b2af65e8ccae8e4f278645bcbec92752a4a388471457cd940a5f344ff913b03c26ad2be6ca0531ae280cbe689ff140a458495381e122754a9e620985b140a564c50191d11b4e364c95392631aaa35045d193c518f644d49f689ff29f255bca8593d727ba450c9f08c831c6a3744afa89fb185a54649db92ff19726374cf790fb29ce5e8cb725943855a0ef416f81e50976117c2359943307e3d44929526393fe28148b09593140627fc502913b24c627f4029825d13fa635c0f187af2dfe4d8cb1d821721f1498e5018a0531ae5f34931991f3481498eac98a0323a2369c6c992a7323e35546a08ba3278a31ec89a93ed13f256645db89ff29f2498ca8593d727ba450c9f08c83140a616cc6b8dd12276078c647935303c247c464b99ef19725eb4a7390fb2d76414c8ea91612dfe57d4878591f94062814c6b97cd13fe28148b0913b03c227fc502985b13f2647cac98a0323a2369c6c98ba3278a31ec89a8d4113fe2814c2d98d7197242fc9f689f913fa6b74a8599412b86450c9f08c83188256645db8dd12276078c64791f13152325cbd697fb1a925954cf094e72d76414c8ea96ff35f643c2c8fc7af12de647cd24585bab26281489d985b2f5e3ff489d9bd703c2281a7feca0103c63ff4bdb5bd7b0b628144ff9bd72f5e44ec0f189f90b0e564c50082910772253c45f89b91ffa4114dde9789069e028c92481e303c26bb447d946aaf5f616c5008a032b265ebc89d921b2b26280c16f985b14020a441dc913b2daa564c50191d11b4e32e45d193c518f64fb489d81e3140a27fcdeb90fd27164aa4ca08d411b2627e42c388bf2a0a2edcacc8c2d2fba6bbcb2a9135217e570cc2d8d572fae3524a4993e51abe28044a78e571ba2323c0f091f133b262e46cd91072306662290dc1e1140d616e50298d737af564c89d9bd714020a4421682ad30b6486c0ee95d2b0b727fc89d81e313f2616c3a99732b0b7564cc2d956737ae28044fc8f4b13f627fc1dc842d055a0a4498a8a05227627f4843972b348a61d485e9005248264d2d22c9fd0772077c0ee84a302b269148459559041e3da478f5567b7ae564c5008a032f5e616c4ff8a0513f23cdcac98a0337ae27e44fe8a01227627fc84389fd05be10b414883b903c6077c0ee97f52ace3f44adb84b3041e5114dcb5bd7b0b627fc502913b37ae119cd1d97b534ca53bcb7a94f8af6b28144ff985b22c268ecac983bd14060b7cbda955d37ae592cc2d54efb0b629c444c8291085a4584a779a7b13f968ee4ff9bd730b644ec2338a05356a564c65c8ba3278a31ec9f69a3b13f64e2c9549941176e27e4acc8c2d2fba6bbc6a09135217e570c6a49be5292659d44ff985b140a4564deb913b08ce37446d38a031b264744b2a94e72d76414ccb39593140668ec4fd89ff140a616c8b09496b2cf53e487d95192f4645846209966b47727fcafa985ab7af564cc2d89ff140a44ec0f19bd729f268ec1de96f52dbe576c0f29485092e650cc1f8ed7286e3d44b048a02abb728144ff9a3b2276078cc2d96ff356a576c50156ff93f63fb4b7f9460b4776f5cc2d9a3b348327fc4fc92a717464f1463d91351a8232e485f8d5527ba4fb4a7c9add2a166504beb9a410b0e56645db8a051ba2564c6d3913b03c645848c89609188227ec61691f31406364ca8c8d4921f659d48e88d9b28225e8c836905303c228148ac8dd12b26369ccb35a3b93fe616c5029a3b22c23102d1dcdd137ae32e463d89ff29f2564c4fc9add1906323c64b91f12f5a43ecacc98a92ff668ecb3b8a0522b235046aa8ba3278a4fb4a8599412fae3524a0892a7226a42fc9ee9a412cea5aec829913b03c2161c5db8da703c64644d5a89fb185a280c6c994ad2a3247447158e2124d55b56251821b069d559e25182ad05220ee416f95672daa0e7c107830d285d6f5e156959337ae616c4ff8a052276078c8b096d12dda61048c889fb2c12525c50156d1ab26616c4ff8a0522c227f43d7913b2dea07844fc96d1292e6ad450154ad9b4e52b2ac9d13b03c2564ad89c9fb1fda6c4a87ec9fb1fda196487e9acaab2728144ff95931f922802ac9ca072b264524ac989ff140a44ec0f189fd2d9a54dc1e18053250e27f4d3c953700a6564c89d843502ea528a943ca07117227644a796b9302e4a1c822951b20de5d647a386351f02236cdbc8904b4f327fcac989fb34f22812a9bc9ff140a564c50388b92a6e27e2b66c9fd2b26281c4ff8a052d9a4a1c418911f00a66eb44fe9bb3291a447add6c8bf129e41bcb84511f940e564c50289ff2d9a20c4943913b03c627e43a7906f2cc16ece5028fc913fd564eac98ba3278a31ec89a8d41197242fc9f68ef73282570c8f8913b03ba077c64789ff140a281cded8dd103c6) (q (ReplayFast.packedGroup 6 0x28143c099e3050e44eca108efd129e3b9498894ff13fe0adcd8e94152e6a5d044fd9031338a445487990e7224a5584ae59723133a62eaaefc8b73352577c88a946735c546d650081e107ba12ecb298a031dfa281489d94212622468c0ac99e3051e6a044a787af236a22dca0a949d2bbe453aba0c159085e12641ee83fb2e820a3cd584ee5940a22dc98c59e3940a12641ee97db122e281445b89b9129e4c62a7fc8c50f1a53fa873c9f9017e439ccf157c593f61cdcbe24ee9a2ca281a8d0c4bb28424682aaac17b018a5552d0cc5ef01d5547e0f181e134d950f60dd824f083645eca1e976b2a3d3d3e7a796f0a40f093c0ba920734315a3650183a92d196c1650388bf3609448eb9f8f6537a55356b348a00ad4f3d94ae4534d935e281a8dad1b526996d7edaf89f8af53489cc7e522588fa123c23c9417244962deb2f98b6b0df253cc375b05940e275cd825bd5b7aa281ab05ca072c165ea2deac9d737a945464ff915113fa1d343689732b62f6c5c89d5151a2764544b53905b3325454636889d722a244eca6a808d224627e43688ee91dca3b844eb8a05117e5d54dc2965f34d64f04ab89a7f1e815a9e36896a72246275c9819b670e9a4172db3d65f22765354db3808d13f23ba47728ee1140a22fcc0d9b8136e63d06b7089fb0282608c7a081f4b6cf093cdb3935ea60744ec89189f9017e59a2b53d12313f21b444eb82ad22765a9cdc282fb26062812891d13b362e02343a786d12246708cae88f4d055e0aa49084f4d8da26c5c0469c230e9e448c7a693d120b659a29e8d487267227ea8a1ce3522853e6616f952eacbb622c84c965ca2474a74127912313f542164ff874d20b9577e45083a92bbe280ac93c2df324d62de50289b912c6577acf2c2b52c91577e50287812bbd47862d591e0a0bb41744ff5823b01e608ac2cca0307525722d8bdb1713fd641ec838d4130b14dced349372b5b34ddcd6c5743ae866794ab596bb27de600cbf593e536a245ba9b9d51d1b4e4dcaacfcd411fe951664fc8a010a3225fca2c959f316d54c6a989084a6e74dcc7cc93d0b21767b4c855b5f81426d7a9e8cda71b22280ca7393d1275a6432c97d221325d4dce6c896552a3a364450194e727a24dcc8c258c3b3e26472c85d3bf32063ed4c8558f39b4e4744c79586db3ca61b4c6150a3af9e704a952d33920516576cae8a051c42456495253c9a0be4f228a1d8c92a3a450cc818daf3186428c9f9591da8326472b3ec4872e3d65364a7994d128559e6b3c967d374a6feca1e99a2b5b3539cc85d56b2d76642aa88ca051c424564a885be1940a38848ac963f37c26b629f9d69720a665749f993f722de5f649f2966d26d53fd67fa9bf4a7c74f8cbc09852b217600cb1f9ad9a7ee4f94d6c4fe792f23f9ace3d6bb338e600ca88d5111c964fcc9b5990ab18f4b64c8198c71f6a4b4a9dfd1d127c5642ec8593bf22dd631e8e89742a5a755acb5d92d2ab5f36bcc6196bb327a4b4ec01963f25a64f94ad7532da65a3c4cc63536b9ca24daa969ce4f25a54f96727936ab217395cc8557eb9cae5faa9fbce5727ed4efe72b93beb0a7614c9f25143a2864f929f1d85327c56166c2c99dca6bf4a749af574f836e5d3aa31d46313fd64e6c9c89feb45b0bdcd165c13916e704acf1d9e313f16566cac8a069e634b9c7985713940e20c44629712a27744ec0f09592b4d3369c8e894e6ab272814503959334d227f44ff87332f6216242c59413304e45fc7d49c12b4d3564c4ff913d34d1564e89d959303c2281aac9d13b140a564c4ff97cd140255bcdf7914911723cdcb0a9126a29355bc8a49593140647446d38d412f9a355c50089ff19722e8c9e28c7b27da3bdcca097d71b26323c92f92d51906325cc5994e7226a42fcae1914327c23744b5d905323e25eb46a4913b27ae650cab78a0530b6456471a8f37177261ecc44525faf9a28044ff913b27ae55bc92f828938654f5e4ff956f140a3cdc4fc556fa27655bc0f08a06aadf35045d193c518f644d49f689fd188255bca8593d719065f346ab8a0130b638d44ff8dd12b26281489d81e311726bec72b894f208a57ac4dc9b132c126ef4a8c8c8f26a607848f88c972b865f5c65c9aed28365eb4abe882d2b4e3524b3a946b20de67ec47c96612eda49e461693b73226656cb7c941125c659dcd8a9401247a0534d1b55eb93fe6becac997cd1402281489d8a032bd627f40f181df043a084c10d821921fa5294b7399b9214d57aeac98a0323a2364c4ff9afb1cae35045d193c518f644d49f689fd188255bca8593d719065f346ab8a01140a616c8ac8e351ba2369c89d81e3191e4d4c0f091f1192e570cbeb8cb921fa5eb48a198b32a3259d4a7395eb2f465be4acc991300a64edc8ce8c2cb5f728144ff9afb2c122814c2d91591c6a3504be68d5717464f1463d93ed13fa3104ab7950b190627fc5009afb2d3627eca8c8c2d276e4bfcbeb959319726ed46a4999b191e644cb7c9411226a4f5cae1957d2cea3744b5d905327de47c4bfd972b086a6bfc89d81e113726f6c6d381e32836605c95e9aed105a27444e6906f2cc249e4da490f9310636446cd8daf2d2e657472793c322de5f6493a95251c565024a0196f328022ee4cbd9470ab3331044fe89f92b3262a2d7dd13b03c2280cbe689fd140227fc89d81e335f6) (ReplayFast.packedGroup 6 0x19947f357d9afb25fac9fb590bb2166814c63588db11a281a903d20713f55a36b46913ab06360c48918a06aa0354045025a3f893668fc5035555856e55528a8d151140d6166c2c913ab39b0becce65255a63e4952a2ed45d1fc9522e1719a052915468689d82f7340a4682d73d50b25ce6b9accbd997339d45bec0193efa7de5fac9f297d9afb245bada8c2e92421652662089fd362e652282fcc4113fa6c5c63d905eafb35f64d029b50aa8b5514503531f93ae281aba1da052e85608ec118a06afd76814bf555afb40a56badf7dbef140d4ade95b8a06a1df6814877579baf36281aaa1da052a8561cec398a069ff33fe45035ab3b566281a811d023140d50a6a148a06abfb57f45034fa59f4a281accad995140d4a36d02928cb84b6814e12562fac5e281a9a5d34b140d60bec178a06b7db6814df65bcdb79a281ade9dbd3140d6e86dd08a06b00f601c5035b83b706281a9e7d3cf140d3ce679c8a06adfb5bf4503582db05a281a874d0e9140d6bd6d029af4b037606c5035a6fb4de281a921da052485469ed0291a6abeb57d45035831b062281ac22da05308945868b08a06ae7f5cfc5035737ae6e281aad3d5a7140d4606d029180a91f6814a475435b40a50d28d2da05234947ee4188a06a8bb23445035aed9066281aa83c6d9140d585e45c8a06b0a322fc503520f9366281a888da05222149fe36b8a06b4db281c36c882d34d95516d02913b119228144a8954524fe483c4159851140269acd599a72a4ff551436b86d911924e9c502927f0ef2585c4799506a4ff551436b86d9140a2544c288a012d3649fc4fe5545b40a28144a889b9119244ec916954535da0bec416945d204e47ec822545d940a517430e931ea3f757d4d598efaafd3422cbf45a05b40a47ec8b98a04a3f72814d02913b23f627e405f8a0107865864d2881e113fe22fc4a790451fba253c45f913b23f627e405f8a0107865864d2881e1049e3dac501931113721e04bdd93c1340a22fc4dc9bbd13fe253c82298472df54f064fe93c120166424d1181f69fbb27ec32c9a6b1fba6454805990922ca0ea450193111372537cdde9b53340a6fbc4ff5b5393fa6d4c0299aa51e7947ee5029a05227669448fd89fb049e07844a788c933a63dac50189b90f025eecac3931113fe4114df789fd14026f34b7e89172cbe1ed499c971d335640a425382f7077269d27b5d13b049e0baccea8f6b2d19674e6a08d571972694463d9a0513fe674cdf78c4120be47ec861950b32825f5c9e490bf2b8627f44fd95192276093c61695f1119238d40f08a011ba240d4dfd9b7d140a5d5c25b84b108a62804d0289ff37de27f40259a51227647ec4fd824f119207844dc894f0f026c64bdd980f23724b2ccb69b2d25096df65018d9307520baccf595f933aa6df4cf695c9048228147109115176e468c4a791592ab64c84cf8904528926474a8e93bf320655ac7da96bb338e600ca00951132b663cc3a796b92a56455ababd311340a27fc500913b31c65bf28fdda052045674e4ff99d334a2681489d91fb1406120c1d4808d05d65a9c0f08a0113fe093ccd299d5140a4454bab955b33ae27fc3a99732b3af27f402599d6b3a727ec39b99d2b3af6bfcceb980f24f259828fdca0123f627f421e97092f22012cce989fb35fe675cc07927926115e465029709340a27fc89d88bf129e4114bc89a7f049e1ed44fd916532f95e468fd89fd2f221e044dc88bf140210f4d2881e12276114c23199a8af235e44dc089fab3a768144ff865912aa3f74d33899d208a4592cd4d9a920ce44c4be8828535195c268fd929d2f2227ec39b89feb70368144ff8a012276638cdc05791940227f421e849934a2078489d94e1140a22fc4dc894f0f025eecac39791340a22fc4a789fd087a6bfc025980f2e115e46be8933920520a14bc8845533a6509a8fdda0537de27fa984da0513fe4c248fd937cb4a368144ff9b1737de27f2aadca0513fe1b5c36c899d132668144a790452ab56ef64ff89d70da26ef2ae8d5d134a15a9eb539346b40b27fcaf88a0511726814cf289fb37d227e478789fd0c9e1d4ca1d937d0e72411c89d84bb26d1411e500897f0a32411c9bc86790cee48ea787d9e513fe68144fd969b14023c3c50295f112a261448c85be9a27602fccf289fb37d2281445c98b6a08f27e4823988525d567964ff99e5140a0ab45009417272a51948b089fca72b4e54cf2d9e513f22814d02913b0f0226e498888b913fe57c425d936905ee280478792a3236e46d44cb9953129e69c4bfb944730de70328dad13b09764da47878a01140a68144dc931113fe5c7433794c0a72b44eca109414b3cb44eccf282f7272a67941568a0129322814d02913b0f02505c4dc9311236a22e425d817930326174d1299af344e4e7c1ba960712de589cb16919ea72b50540409394b0bb0ab45008a05236a22e4c2e905502a642544fe59e5a27602fca935417b40a505c89d5be9a27612ec17593db22765084df453db9daa3b5c9ed5a05a276280c17584bb28426814df483e707d24f6e15b93daa543193c95051b5a36a44ec25d82ad325146d650091b513fa27fc8b08a04b16f280c98884bb335e549c45098b6a36b28048da82f733ca1ebc89d9421350207841ee84bb2ca6280c17b8efd140a4c444a795df07ba12ec0f096531406)))) (q (q (ReplayFast.packedGroup 6 0x27f2946db1713fa28044ff866512f23fdc9655befb7de4a3450082f713fe6c5c4fe866512f2078424d9242b7df4a34d8b89ff37de27f2946c9ff251a5424d8b982d13fa27e43a994dd14062804d3791032e464172946d13b05ee4a34aa091b738124a8c7698edb082250d2aa0c9ff140260b4d8b8fe6b05b60b489d80bf2a820adcb2f9c3129ba280c44c9b1713fa2804cd7897f0f2268548758f9d0c5e63ecdf650ebb62e27f4b2f8a0112fe1e44d0a94dd140643acd168a052092628acd7d4dd305a44ec05f9541056e70c41de82f714062264cd7849b251a5264d16961d37da2814a0a9c251eae539482480e301c2233c20784010f02628ca558f42a8c722649cc582db62e27f44ff8a0122c22812a6ec9ff362e27f433294dd305a44ec1d482df28c668c482d98c113f1518e4ff9b1722762804d1993e9236e3f9aa6ed4dd14026c5ca3189fca9bb5374175913b09764f6c4ff9b1713fa28044bf928f227612ec1d499aea51f27e428c875309364a349479745236e0e3c061912b28ee47dc83d9b61308a0c54b6154dd940a0bac89d84bb075227fcd8b89fd20b653741cd965f236e45fca7899af13f153c64ff9b1729e227f2b2dcc8f2cb54dc69b899f0a68f28149a3948f204627ea9a3d34713fe523c4fd895123054d1e501948f13f627fc9a39297140244ec45b9a6b2cd14a5e45b9296a68f4d1cc6b8a00a68f280c9a391d11b4e364c65c89fd362e31ec82f948f185644ec05f8bb7216e4b9ca859941188267c476a848305d60ea4b4795d7323a5b8c9bb8dd12d4e456471a89ff13f656b46ab98c934d25aec8298e2122dd4d1ea47913b1406023424182eb07524d1cc2c81e1116e27fc4fd914b2c0652747a9833b2221580e4fe9b17291e44ec501808d09060bac1d493471daa416c4fd865902a6580c068873703ee57448308f2f24f26e9ab53c1e12276280c1d48a0305c627f421e89ff20b6280c241913b011a523c4fd86592d4e444c94e920d20c249e4d7a849902b26a3c1f19792a22727f4d8b913b1406023424189ff291e07dc88a91129e5f3cbc77a909724d242aaa47d48f0f5e280489d8a0330a20bac82284b709625164c2c91a31daa28144a788b72d1a67564fe804b037600fcd8b8483011a67540f0911531ee4c84d968917265e6b1421494e9030e44cab46d45913fa44ec501985105d66c5c127968ca91f614450182eb28b227f4d8b913b049e2814a4798d731b62804b4696e135fd523e502894f301e6ce2822d8512916280aa2cca0513fe253c8c14fe793fa1ebc4fc8fe70ea6440ca2c5851940a253c4ff9851208a44ec501808d291e0ea479c973f268e5bc48d191bf36da3ba4d05973732c227e4dea865932996f564a798512276280c046948f1e720ea4b7891a336da27fc8228ee92e7e6f54d0593472e6e65844fc930f362e60bc9ff89fca61f31ec5db8f1326324c3cd8d91f1191e374465c8c2d216e65ccd23994129965eb4b718d411c42369c6dd8d932caa4564d6c594d8cf6699adb6c9ff30a2523c501913b0752023479c973f37aa47c44a796f123464c64bdd8c8f1c4236ec6e88cb936da093c6c98f951f2640ccca69ba1274e4844d0989fd20be430c6169b171dee571463d97f124126504d2394cb327a5ddcbd68d412dc66af4b2a990b35b254746d38ff91aad3ce650189ff1ba244ec1d4894f30a2411465c808d291e364c6a08f392cbe56043d787b513f22edc6ab8ee924aa323c8f890271e7227fc4a79851208a1ed43d7965f227a42248379915066a0ce484c513d9e7244ec50189ff227a253cc2890450f6a3ba4d0592272e5e050488050279b4e47441b194d5204e3e449ff89fd1882417cd8b932d1dee31ecd7394cb328238849bb97ad2ad65954a8e9a692d766f84c7999031ada6fecbbb87bf21024ce4b978917244e5f1a813c9ff20b628041dc8a0323a247c4647894f30a241147748dd122760ea465c808d291e364c813906f329a6dbc818991513fa310482f949d362e4cb477b828918f66b9ca6599411c424264bd69081327a5954b979ad92f726dca844c9ff1dd23e44844525593fe253cc2890451e721ed4774913b1406523cac089f91a820ea492a9bd5360a31ecc1893cd35da64e29e6ccb92276280ca479581176e3c4c9f693cd217e1ebc500915113f227fc3a78d570f6a37446c98da723a20d8ca6a9777373e575c82d93cf33964214a43856d0b5627f46208c2d21864bd4cf8950b37ba5064d80991d22853ce6c288f39129e5bbc8b98a009e73280c89d83a91e7227f4d8b981b2dc227fcc2898333046253c89d824f14060234a47908122025cbcda49205267212247bb8f7aa103280c0a091012e7e4204b7854d5a276597c3d794d4ad5f6bfcb57579b84f25bc2db6ca0530a244ec501948f07520314db6894f22765384bcd8a00b6db27f4db6965f0f5e0e741dc8a00a91f0b7c50157b991f638d2dc9d2272e5d3b56501808d09060bac1d496a6addf24f4b778944a54b245c9525947849e06ecca351a5a34a0adc8d05931847264c28d2d1a1234a27ec89d84bb1da63b54062803d37262814501878105ee4574bdc914f07760eac4fd8175049e07848c0948f244a489c467971f2702255ccb451a5a34a0adc8d051a589760bdc24d91a5140a0f9c89d83e936066b345015a2da51a68b489d4fe793fa) (q (ReplayFast.packedGroup 6 0x430ca85994122e66b9c61690792a32355c8ac88b71c4240bc6208ee7176e67c4c8e9a1b21da656cc8395af25623744500913b13fa53849a3878133d63644acf97431c6a10f41489427351a5ba4be855af940a45cc6ab9347370a32e4c00905f13fa6c5c63d86592186542cca09a1b320e078489d824f14021e044a788b705ee0ee4c7f849b1ba256bcacf8d912412522c957990f09626752ad7ce212ad64d1c5029b8505ee369c8b98a01227660044fe94e1116e40bcc3695af2d7638d4bd4843d28d26ea47b45b8793f22ee4cf8991d370e70b471a98a0b70f27e41e1913b017e27f412e9b87383238d4c2b58a193f227f48179b17268e44ec6e89c072ad635046c893ef31425902e16dc2d28d24092c50d8c931424dcacf5c49b140263fc1dc9b1703c2538412795f9291667ac8d3902529fa12c4d969256a1db41bc7c59687268e2814dc28cb9300227f4a8c9b1718f619648618c2d18823b9c5db99f1323a417ca85994120f244ec8b98d571402456445b8e211ba255ac87695f91b2235049ce50eda0de28148b98a01227660044fe94e1049e4d1cdc288b7205e40948768d91227660044fe9b17011a280481794fd077265e4144988b096e12c4c4350ed940a45cc500906f205e53f489d980113fa53849a39b8521da388483c8dd12ad632e4a8c9b1718f619648618c2d18823b9c5db99f1323a417ca8599411aae456445b98c932f212dc2589057300227f4d8b8a0522e62804837902f29fa44eca70902505120ee4c45856d1f165a1c2c7824f268e6e1445b882725ee3bca82bd0572d7658fcbec93e5300638d421e8f68a9cf369cc4194e6b10f3bcc9a350579a824dca779c1e1365a673a773d06f268e2814dc28cb93002417c4fe9b1718f61964861917335ce603c83c8a011aae45647108ee7300227f450291731402014c83783c3227602fc2c79347129e3e2cb438ef320ae16ccc4399cd01be3ee2773c3c3227602fc65c980120be27f4d8b8c7b2a166504b2d825d370e706471a9856a73b6324a8e856d0b1e44ecc0089fd362e093c9a381e528d238d49f798032d764dccc368827273a640c97b9971047a673ae03d5f9380d615ed0d825d22766c5c12793471ba255ac6a093ef2a3a600cc2b96bb26e64ac4773849b01425484bbb5079a27660044fe9b17049e54648379347140a6e1465c917314021e044a788b71f1631ec82f8c4120f256fc32c980f185a430cb2d9ae7323a5a1ccf8937117722edc77980bf0786623c82b85b31b4e621cc9f94d5339a12dc2588d9101ce4ddc6de9539107665a283cd13b300227f4d8b824f20de4d1c5029b8522e628044a788b71f163e4483c968703c26544c0089fd362e44ec1278cb91aae31ec82f93470cb2430ca859ae73282686c9f18d412a396546d9c995132ea62d4b2f89f9339e097402990aea0f344ecc0089fd362e093c9a38a05370a45cc6ab994920be3bdc65c994120f23cecd0d93e31a825472adfd80113fa54648379347140a6e1465c8f8b1f226c5c63d8c411fee596cc8e968732ea2ee4adf4ff79f163104861932d17722edc2c78ff721dd6e16b609a6ca7c7615c9f1582ba68e60ac83782eb1f165a1c502917314023e4489d9975370a27e2adfd9f1185a56fc8c858b5ad0e083410399753169518e61589fb33e24dc45dc87370aae518c8304ff78b9a22642ab9398a50b6ce4b2f92851fee250aa31cc2b13f667c45db85cd28c541be83797cf3672253c502531394024094a7e828926255f3ec0089fd22761ebcbe78a01379a53847f68a04b79b6f34c949a612f9e41bcc04972114fe12c425b96e10f5e28041dc965f206260044fe9b1722765084812828926264a64c459b2d1972417c63d8c412f062edc996950b32826b9c24d81e112da259c4948acf268e2814b6c90510f02187493899bd2476420cb2d949b138a684c051953125de50645028acf268e48ec48b980113fa526c3c0921722b25b6471087af1aae3744958833d11464464bb894752cf21d2c6a09061374a416caa154199ed23fb2b90dbcd34c25b84be790310f5e597cc0089fd22765e0c4fc5543a9aa3642bd4d347140a38848ac956b2c7e5f649f298031c6a684cbd49542b01364a4de684b1096e6984b7097cf0f5e374449487b72cbe41bcc049b3f140a45647109347256228041dc8cb93002417c4fe9b1718f6430ca85994135ce44ec4fd824f2a3230b48188d5718820784a109a83204a0a24c459721365a2edccf599f11b22506494a98c92e86567c799995ab0131ebc4fd9929379a29fcd3096e12f9e40c4494965f1ed15e0e50097212f066022d9fd347227638d4d0998fd244e5084aa14f69940a28041dc980113fa6c5c9a3913b03c2508424d90252dce0a2404c909931165fd4b2e8f6926726cfc48b97a8b79b698449487b7268e3ba491688ed379964a6be790310f5e2804c0089fd227664a44fd94e132a564a63d78a012cbe4d1c89d99292a89654e8459952adb3281445b934712225b62dd2d51d32066324ba152bf93fa6c5c63d8c412cb64afc5db932ca5b3509cb7498fcadb32704c7e5801940a22dcc005777a0525ddcb6c92d91b226e928c0c2f723013b9e0f0849b1dcd42be4fc83c3215e66dac00d80113fd6e96c819742b0af0784c2b92d91b226e94dfd99a4b7df6fbc94684bb140a2804d8b89ff22c2) (ReplayFast.packedGroup 6 0x5b9cbfa820f062a6e5cc6f875307fe521ca125325a64a44eaaf2d13b140602341d495e536a24802aabd13b2aae62ac17682e905f6484489d960b25c93d160f18f452421471e8378a05227627e48e3927904ba27f495b913b017e664cdc28fa52b4d4ade4fd80bf33264adca84873322fe4d8295bd13b13f202fc95b999314065b048e3824f0f02585cbf481dd027a561c82480e535f261caac3d13b2b0e27e451a83c32c3247f40ff9029040a0a0cc97835105f60dbc9ad57e9a27627e4aab91c7146a0f0c1279421017e664c50182ad21165fa497280e505125b9cc808211339d4d869b095a78b16280cad39892a56f44ec4fc80bf332627e48e3825d13fa49e450196c12d6a1e0444c9873256e57f49be947d10ba5c4ab05d60b22754df689d85b10b324df2c49d13b14065b042cc859d3125471e89d89f9017e471c5019993268d471e89d8a052d8227e405f91c7078658648379617055a4f2c050909136be66d485b89fd01be035c06e903135425fb4d7c84b32e5a3e249809a6d30d247f40f1902904620a0cbb591c12b52406a85bd13b13f202fc05097e901be66d2996d32d216e31043278c2ca9db44ec81494ed26f568feb9f9a3f2c514706500842323813b7e89d8edf1dc6509288dc9ff22364c7c8d2922c9daf44ec76b8edd056a5732c98d13b0496071c0909930ad2f5a5ccae5b8593fe1cdc327937caa5f54bcdc25a6daa5e69b287ad52f21e94206a979080aa8b54bcaa25a6faa5e69bab17d52f2c5d4586a979160abeb54bcafa5831aa5e60c2b05d52f2c154c7ea97931eb2bb54bccae5713aa5e5c4ac46d52f31194adea9792b69de354bc7785959aa5e6562c39d52f30e53fe6a978ff8b56754bcd5951a5aa5e23245035429aa5e50a2afed52f2bf93e96a978fa4b32b54bccca5207aa5e58ba9a5d52f26956f4ea979bd2a83754bca0d545daa5e5172c03d52f300d6e0ea979b82b41754bcd0550e9aa5e43a2b9fd52f2e7d5cdea979736ae5b54bcb9655a7aa5e569a916d52f24593ba6a978ee8a3f754bc8fd511baa5e446aa83d52f2a0d5ad6a9796b4a69b54bc9a65617aa5e585a907d52f241d5b06a9796c0a60354bc980527faa5e49faa84d52f2a1150964fd9425240d630e620932d13f630b44fe8c412a32630aa97c9ff20de12ec89d82f72a5e280489d84bb234a468406282b713fe4574a9391b71fcd469689d84bb05ee469477d506fa68e41bc7ca8f8f0f6a5bf4c6b8f8b13f641bc4658f931f2a4e9ac6bca0131ae2812b7ed5a72df93e2e50298011f1641bc465934722b263f491393fb0f6a636cb70913b13fa6c5c127813d03ca07f40b8815313fa6bfc898828305ee0ee4c7f9181320212c4ace9292a2b3388483787b531b65b84c6b8d5722b260044fe8f8b28d238d4d8b913b2bf236440b881e53292417c48b89151ba232e477b934720de4fec3da98db11de0ee4b3d82fb122e5b84c0089fd362e3e2c09e817103ca44ec127849b02a6561cd7f933931fe4cfc8148f5f244243fc106929323721204ba74ef79dee126c0a99aff2672650495f9883346e4f5479d8d4137493e2ec0089fd20de40cc89d8fcfa9c23f3a837d06f1f1640bc7c8980113fa6c5c63d905f18824d1c89d8a051c425b6445b91590f0245cc5008d57370a32e483c89fb185619648a598eb1ba225b4d358d912b8a542cd73994130aa6324b439a830b1e518cd888fbd1f8e4d5450293471c6a684c84392d8a6ab4d544e2906122762804d418d57268e1d2ca38922f1a826e92830d0612ee2480c44997512e864d74acf888735c2656a9aad35523d24044af9924eb62341bc89d980113fa28148b98a01268e6e1445b907913f6452c6e8865934d63644d8b8f911f1630ac62096d931d625b4ae28c7b30aa6a0c6ab8cb920be542cca09ae722b23884d339b110e7251c49178d41374a38d48439b3eabe75dc4af95687a0de41e44fd86591f223e2cb439acab0ab32e463d965b2d0e6b2aae2d5c5265a61545dc93711132155c9cc96812a9569ae83c89fb20de281445b9173140269ac32c982b300244ecc199347370a0bacac089fd13f2163c0468483129e0ee4c7198ff0962419cbe255f38e964182833d80113fa6c5c0f08659140244ec88a90672be66cb48309285311649e40258283334541e68379347140a6e148b98a01116e40bcc0089fd2276538483c980f25963744bd496bb2b7e67ac6c855bf940a45cc8379347370a60044fe902f227667ac8379347140a6e1465c980f2b7e45cc6ab980120be27f4d8b8c7b1fee542cca098c930da567c7c88f8b1c4245643c0894f3672597c83c8dd12ad670b4d00951932b6163c45b92cb12da645496096d91882701c9a38d57319261b4500913b29c26c5c1278a050f0266dc6a0889b2a3a4dccc8188271f2e3e847818f9d2a025e0ccb8922703ca04f47915c07976e67c46169c071f7a3f1c44c8a050f026a7c4e2954b2731701ecf89acb185970b66e88a01227653846ab902f362e4d1c4fc80bf0786014ce169c07336e38d46a08d9111364fbca8e98c930065aecc3693733206209c7cb8fa11e063e748ee9970b01f41e48378a0522e6280489d980113fa5384d8b9519268e6e1465c8d5722b238848178c7b20be310432c980f185a430ca859ae732826e1c8379347140a6e1465c980120be27f4d8b8c7b0cb2))) (q (ReplayFast.packedGroup 5 0x422ca8f813d28ca054ca12913b037600fc0ba824f28ca0ffcb23542587fe50949958283033e0684a2082cca40b69cc2598a05255e280c4ff952f1de23f0c1dc969b362e05d421a82ad2aae471c1279205284a0a0cbfa95fb2cba4cac9989a6f222a4b1ca3e90e92aea6342d39d13b140a4abc50189ff2a5e0ab4aab9a73283649fc8515b17a2760264d8b94e1255e280c5028ef12c2e1e04b608f452fe2253cbdd5557a2766c5c9578a03140a53841279557047a021c04c8ef12c2e3d14ccb5557aaae4abc5018a050f025b04da182ad1de2585c82f89572632245c99c902908063f3a82fd13b1ba24abc5019557140a6c5c4ff94e11de2369ca108e21197231ec82f969b2186542cca092e72236596cb718c2d368605d41568c411b2254641279205284a620c9bb956b1f9e5b2c71a952d367a2edc6a099f12caa656ca738ff52d7636bcb4b552da2765384a109557055a4abc5018a051de23f3c845840d2a593f3e89d828307725384a32908b1f9e5fd47b2979caaaf41bc4ff52af93fe41bc502961722766c5c4ff91c70b0e0ea450292af2aae682ca7092272e5e04f486a9bd323460234b9f9831055a696c0a0920f269a5b047928175049e43d4a2e995936de588cda19029206e57949928379142245ecb8f894f20824cc4b17930d32f64b1ca2494d120ee1f42aabd13b140a4abcaab8435055a02341d489ff238e5384127927f3706601cb05903305d23ba477898e7227627fc5028ef120665c8c17483a926ca4404bcd94ecb1cf639c1d997492e025c0c7b98f4eb1cf44ec15683a92c160ba4d2d9b171e4a093c0f198e72e3e27fc8198ee902ea10d489992992e91582e89d92af1f9e44ecd8b89ff29c22814c03824f03c6639c7928435055a02341d4813d2c165ff4b7b82fb2d6a696c7b69b2d266e0ecc1bb93432fde032c89d533784724cdac03d13b03c6555c156808d0752471c1279b43007e601c81991fb2c164354812949d356e507cd0c8587236e46aac03d13b24fe541cb918ee928fa4d942d59806a55f44ec0ba8435055a6c5c046824f13fe4abc7cc8eeb03c6595cdc182df077240cc1448ee937ce5abcd149098acaf3f3c09e94652ffa0ffcb2b4eeba2763f0c16f83b9362e28149578f25086a02341d48eeb092228ecde49737347e4d2cb97835d066e468c4a7814137ce58bcc98943d122e6c345084eeba276664c05f89ff20b60ee421a82ad238e3bac09e81411f9e644414496e736864264051875323c24ba2775d13b05be3bacd8b89ff3326416c7e18f9907723c940ba8435055a471ca70824f2e5e6e5c89d817513fe471cda192a1328d6e5ebfe92110512) (q (ReplayFast.packedGroup 4 0x1cdcd33542993fe281432c942913fe50fc9035421940a44ec4ff9207268e5084a608a030752453ca0a82df27b63b5c908916113fa054cafa8411342227ea8b0c9ff22c2481aa60c9ff2982196490389ff140a4584df7913b268e5c9c4fd9b1d3652280cc32949d05be59248d1828f140a128c1d489fd2fb6253cb0b89172f8e4454dc9572793fe530432c913b13fe3744b9391c7140643d465c80bf176e3c4c9f694c1265a542cca08d9333de69a479891d11b4e4ddcb5d90531c6a657433298f33186651287ad20713fe43d450296171ff26564d3854c1940a5304903572798f66fbe8e39beea40f471c5005115a276445450292072e4e468cde951c7a27627fc8e3906f13fa60048188a033326416ccca89ff238e281483789fd3826428c3da950727fd40c64ff8a0520de27f4a9790a3206244ec50289ff077255144fd952f20de27f4c0091c70ea64584e0990a324fe66547c6992730224a64a10840b2aaa4c4a837d06f22764abc4fd89ff2d36280cd598f98a0df41bc4ff52af93fe41bc89d92af140628143c096c113fe5a6c0ba824f2c2e48144ab9b1934e62814b0b92af14063bc4d8b87812d820ab44ab83ff26323f3c9525205a276481489d9a7309663f0ca7083b9362e4abc50189ff2d36281488d96c102ea10d4156955705f6) (ReplayFast.packedGroup 2 0x8e38a0513fe481ca97896f34de62328e3c9ff240e471cdf7913b285227ec5029617268e50842598a03298268cc1d482df24f6693c9f483bb011a3f9c4a78405082e3b7c840932b2cfa5cbaa14c9ff2276280c9a394c1346650a44fc865324fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040020000000000020000000000000100880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040020000000000020000000000000100880100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040020000000000020000000000000100880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 100, 157, 205, 218, 231, 235, 250] 0x4000880040020000000000020000000000000100880100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
