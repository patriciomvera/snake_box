import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xc21742d81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4346)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61b43584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6d66234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeedd63aa)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646a859)) (.fork (leaf 0xea19431845) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c578a7)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe2dbe37a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc758723e)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f82e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021fc3d86f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdcdb224a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b43582d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbfd782ee)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12d8aa)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe7dc8250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1021c428831) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1035ff260)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xba1542681d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720d412815) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61ec35863) (leaf 0x125643484))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbbd702de)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x13625c49883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12c828)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c678c7)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1288a0)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10716f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1be17c2b81f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3345688d)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac678af)) (.fork (leaf 0x2022043e879) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f2fc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x610a212422843084)) (.fork (leaf 0x16e27c4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d21e434865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xeb5cf252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d638c5586b)) (.fork (leaf 0xea1942a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd259d338)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x105e04406)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c698c3)) (.fork (leaf 0xba16c2681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x110a1f)) (.fork (leaf 0x1a228448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf0dda256)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xda1a432825) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac578ab)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x120810)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c440871)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x6704e)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf8dea25a)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21a432829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe95cb252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd0d9a244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x131832)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1742681d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10317b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb024a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbdd742e6)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf4de2258)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ca19422825) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668cb)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13623445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc6250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c437851) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x121892)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1025fd260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646a899)) (.fork (leaf 0xd619431843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17e2dc4f897)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x2022043c841) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12781e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11f80e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xfbdf03de)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61b435863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb4d62234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214426849) (leaf 0xed5d3254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd45a1246)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10760740c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xba16c2a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e434839) (leaf 0x141852))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124818)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb7d68236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16224447889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b8a6)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xca18c22825) (leaf 0x114621440))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1622bc568ab)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc7d8830e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xbe16c2b81f) (leaf 0x134838))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdd5b324a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x5b036)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf7de825a)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x102139) (leaf 0x1de3ac738e3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x129822)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e00260)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1742a81d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac5686d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x126645274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbcd722e2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x20238460881)) (.fork (leaf 0x1a625c49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf3de0258)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ca1d432845) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668cb)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1922a444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5250)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0x10a16f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1308b0)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021842f851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be33c4f88f)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2022043c871) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe05b9370)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc4581300)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11a804)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12a8a4)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae12423843) (leaf 0x123816)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xc21742a81d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12e25449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf1ddc256)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1d434865) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe45c1380)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10116f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc9d8c240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xffdf825e)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1be17c2b84f) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f44087d)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2022043f871) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d639c718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e82c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a432849) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea5cd252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1d432835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x105603262)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xc217c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10817b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11d88a)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x1aa2644a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf5de4258)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13623c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe75c7250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021c434851) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcdd94242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x102dfe260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235464859)) (.fork (leaf 0xda19431845) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c4f89b)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x20220438841) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xe21bc3582f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc658523e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf225c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61b43584b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214426811) (leaf 0xee5d5254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd55a3246)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16629c51883) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x108e0a264)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0xba16c2a84d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021e43a869) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11b806)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x14224447889) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12b826)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b23544c859)) (.fork (leaf 0xea19431825) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758730c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe17c2d857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb215c2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b435865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc05792f0)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5602c)) (.fork (leaf 0x13e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf75e725a)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15626c45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe7dc838e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c54869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee15c1b817)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xba15426845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12581a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ac3184b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbc5712e0)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c470881)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12c8a8)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ca1b432825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de39c678c7)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe5dc4250)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x108a0f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcb58f240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x130830)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x10aa13) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x17e2bc4f88f)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043e871) (leaf 0x145683504))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe05b924c)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1942682d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfb5ef25c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d21a432849) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12a824)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x106605262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca29451825) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a22c448889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf15db256)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xea1a432845) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe45c124e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x120890)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xff5f73ec)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xbe15c2781f) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e440879)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac738af)) (.fork (leaf 0x2022043f879) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdedb624c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11e88c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf95eb25a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb155b2b4)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2344580d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe9dcc252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd159b244)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1318b2)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x104a07) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdbdb035e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11d80a)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf55e3258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be36c678cb)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe6dc638a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c437831) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x10f19b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1025fd3f8)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23646a859)) (.fork (leaf 0xd619431823) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c5b897)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x20220438861) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12789e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3584f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11f88e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d61b435863) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb5563234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeddd4254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1328b4)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x124898)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16228448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf05d9256)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1101d9)) (.fork (leaf 0xea1b434865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac568ab)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc024e)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc8589310)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xbe16c2781f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021fc3783f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf85e925a)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3cc738e3)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2444688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1298a2)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21d432835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x122894)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x103e003fe)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x102a03) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ec3584b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbd5732e4)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x16626c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf45e1258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ca1d432825) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c668cb)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x11e23445883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe65c5388)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c43786d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23646b899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de33c5788f)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043c861) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe0dba24c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc4d82302)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xfbdf025c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb4561234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x148860))) (.fork (.fork (leaf 0xc214426849) (leaf 0xecdd2254)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x123896)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1941a825)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x107607262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xc21742681d) (leaf 0x133836))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd95ab248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61ac3184b) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc70881)) (.fork (leaf 0x16625449883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf25dd256)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6985b)) (.fork (leaf 0xd219422825) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba354668c5)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15224444809) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x128820)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10416f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xca58d240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023fc4087f)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043f861) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b736c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12e8ac)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21a432829) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb255d2b8)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2444788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeadce252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x140850))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd1d9c336)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14227c1081f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x105e04262)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xc217c2b81f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43584d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbf57723a)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12d82a)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe75c738c)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1021c434831) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xce595242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2844f88f) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x102dfe3fa)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646a899)) (.fork (leaf 0xda19431825) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2dc578a7)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x20220430841) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc6d8623e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf23e2)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee5d53a8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10a177) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd5da4246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10960b264)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e945b54fed9f4a2da27f5cfa3161d3fa67d18b0c9fcf3e8c5854fe59f462c227f1cfaf15d93ea67d48adc9fc33ea456d4fab9f562b3a7cfcfab15993ece55f8fb31f3e2ac27efcfb315593f764cd80a29fb7266c02c4fd990b6296c42f4fd792ea1d744634fd5934202747e9c42b02293f464028fcf90fe21627e6c685146e1a0a7e5c5cf0e053f261c88f709f8f131c7e2c6130d0539ee73d8f709f8704644d04fc19932326c7dfc75f05f626a27decc7b1efe31f27ddc6dd0dbe1b843718f770fd61fb44dc4fb98c3a1b427dbc9a1022a392c08d4f01916e22e47b94f9b835e198a7cac9a7067a39541a24f978b6202844d24fa596ca3df45b34fa19706187c5c24f9d96e627d45ba4f99973e2e847d3c1910c66268a77fcb911f0a2e4a7d6cb3902162cea7dacfb516962ce459d8fad1f6a3ec47d18b4b1dfe2bfc5878b211f6a2d345948b329f5b2c4c4f58b149dff2cec59c8af513c22bda7dacfb51dfe3e8c5888fb116063eb45798fa915c63e9c7cc8f9d1f423e947cb8f951c4a388c5394f959f2a2a027cbcf97151d3e967d28a989f433e845534f9d9f3a2ada7cccf99158d3e9e7d38ad49dff3e8c7d88faf1f523eac5928b2716262c545878aff16022bd457b8aef15ba2b3c77f8f9f1f362abc5588aab153e3c0454e4eff957e2ae455d81111dfd3ed65948b369f673ecc54d8f7915393ece7cd8a9e9dff17844d04fa3960a3e0c5834fb19f5e3eb45784faf9f5e3ec47d18f9f1f362b045618abb155e2ac45558a9f1dfe2a727d8cfab15a13ebe7d48ade9f5b3eb47d58fa715a53eb67d48ae09f572b247c08aca9f532b5c7bd8ad89f4f3e647d18ac49f333e747cc8ab49f3b3e847ce8aa49f433e947d08a969f4b3e947d38e231c4229c27d3cf9514fd3e967cb8a8c9f473e647cf8ab29f333e747cc8aa29f3b3e847ce8a949f433e847d18e211c3e29ba7d1cf9514f93e867cb8a8a9f3f3e647cd8aa09f333e747cc8a929f3b3e747cf8e1f1c3a29b27cfcf9514f53e767cb8a889f373e645488f9b1f3a386c70c8a689f3b3e5453b4f9b9f2e2a127cccf991f36387470d8a6a9f373e5453c4f99950e3e5e4cd8a829f2b265c53a4f93801228bc0054f91801228b40054f8f801228ac0054f8d801228a40054f8b801228940054f89801228440054f87800a27240034f85800a271c0034f83800a27140034f81800a270c0034f7f800227040014f7d800226fc0014f7b800226f40014f79800226ec0014f77933a26644da4f759336265c4d94f73933226744d84f71932e266c4d74f6f801626540044f6d8016264c0044f6b801626440044f698016263c0044f67930e002a7b2c98500153d8e4c1800a9ec322540054f5f9126002a7aec773000d3d6e3b880069eb31dbc0034f578eda001a7aac76b000d3d4e3b480069ea31d9c0034f4f8eca001a7a6c763000d3d2e3b080069e931cec0014f478e72000a7a2c629000d3d0e31380069e8318940034f3f8c46001a79ec621000d3cee2ff80029e7317f40014f378b8a001a79ac5c3000d3cce2e080069e6316fc0034f2f8b7a001a796c5bb000d3cae2dc80069e5316dc0034f278b6a001a792c5b3000d3c8e2cc80029e43165c0014f1f8b2a000a78ec59300053c6e2c880029e33163c0014f178b1a000a78ac58b000d3c4e2c480069e23161c0034f0f8b0a001a786c583000d3c2e2b180029e1315840014f078abe000a782c55d00053c0e2ad80029e0315640014eff8aae000a77ec0070aaa001277dc0070aa6001277cc0070aa2001277bc0070a9e001277ac0070a9a0012779c0030a960002778c0030a920002777c0030a8e0002776c0030a8a0002775c0030a860002774c0030a820002773c0090a7e002a772c0090a7a002a771c0090a76002a770c0090a72002a76fc0090a6e002a76ec0090a6a002a76dc0090a66002a76cc0090a62002a76bc0090a5e002a76ac0090a5a002a769c0090a56002a768c52700113b3e29280089d9b148c0044ecb8a420022764c50500113b1e28180089d8b14040044ec389c20022760c4df00113afe26e80089d7b136c0044ebb89b2002275cc4d700113ade21a80089d6b0c3c0024eb3861a0012758c30b00093abe18480049d5b0c1c0024eab860a0012754c30300093a9e18080049d4b0bfc0024ea385fa0012750c2d700013a7e16a80009d3b0b4c0004e9b85a2000274cc2cd00113a5e16580089d2b0b240044e93858e0022748c17d00093a3e0bd80049d1b05e40024e8b82ee0012744c17500093a1e0b980049d0b05c40024e8382de0012740c16d000939fe0b580049cfb052c0004e7b8292000273cc147000139de0a280009ceb050c0004e7382820002738c13f000139be05a80049cdb02cc0024e6b81620012734c0af0009399e05680049ccb02ac0024e6381520012730c0a70009397e03a80009cbb01cc0004e5b80de001272cc06d0009395e03580049cab01a40024e5380ce0012728c0650009393e03180049c9b01840024e4b80be0012724c05d0009391e01580009c8b00a40004e43804e0002720c025000138fe0028023000d38f60028021000d38ee002801f000d38e6002801d000d38de002801b000d38d60028019000d38ce0008017000538c60008015000538be0008013000538b60008011000538ae000800f000538a6000800d0005) (ReplayFast.packedGroup 6 0x2ca459851a39fce2c628d0cfe71fd22c7a7f3cfe72342468c7d48fab233e3eca8d1d19115d546868c18afaa33f467c4d08abb0afe2ae28cfcab922022aea8cecc6d1f1231ba8cdcca71f0e32a28ccccb50f2a32da8cbd197134235b42188d6aa32f35ac8558d6ca32b371c8828dc8a127424c4d64fe39c0e3e4470451939c1e3e4c7084feb9fd22c8c7f591831f622bfa7f4cfe9232646447f15193a3062bf28c8cae5133e022c573518f848e0884041899ea31b08dc4d2518ba0c23dcc3c38858a313269430e871f0dad461e4d6907f230b41844a1518395ea3e5c57b518199d233f467f8cef19e2338c5108cd8a0c7269430e871f20c545fe0408076a2fb26b44a4894b101a41fa8bdcf831ee945e64d6895d0d5a25228bbc2f906560b628bac6130d0145ce37086df204d45c67bf831b05c20b628b7cdad08d636ba8b6c3830fb6269a799c9a5134216942f58f330da945ae4d48931208245ac3ac9168a2d744bc3e25169a0823dca78ac67f1e7a3c547bb51679356459c52f88229e6b26847958f350bd5459e40d89aaa2cb07c44db4f3d8cf63cf433f5163870a0dec7ba5161934a44648afc0951ee9457669e8d3f218a21044d5515b935a250c52f89489f930e3c7e45159848226928abc8f7149223fa8aac9a10b9e1c942f45153935a25d44558942a2a30ef475383c2a29f268c0c784ad0369453645188a51ee544d64d38243048a09247ba8377226a26da8a5c1f903f63dc28a2c9a7068a3e54232845d1d6645128a4d019007203fa8a3c95b1136252a8a2ce8b1ee9450e7528f74a283127c25489b6a27f276c111513d848a0564112513ba0323dd401c8106a273080c0d08513056a0a0289bc4e90492088289ac9a7093e0de41a2513383f601da898c24503f2053c112512f8f121e3c7b9512d894e10e422e512b8186031c7b85129894212ac4db512793520d5c1ad89d321562682892c7e90fde3dda891c9ab0e9a21ac3fd895b22393c9e4d085ed1e4e17a2890d00f067d447e141828d141e1c0a88ec81d1355446e122823ea23308dc11e8e83222f091c7ba511592222454175833ca2271c3c4cf84112223022407e510f926e19ea886cdad11b236ba885c83d10863dda884c8b111e9441e10f89d70445441625a8913134d440e43d88851371440602b8581135143fe40785d310b143f67408f74a0c3203c83050fb805e267a87cc77d1ee543ce40690f2a1ef37b427d8deea1eb18647b950f38efa216a849cde51bce424c4b089aaa1e31a0c5198680a1df13c41d350ed8dde26e2875d0270f6d43a645788ad1ee5439e1aa89a8a19b222486650e597b22fba871cc250496309a870c62b2081437e2d286d4a1bb1d0441150db823a268286cc8251355435e3ae893720d143564d2872b0b521aec84250d389ce088a868c8cb14a6233a867d0710f69433639a898c9f8f13147e350cb9bae3e346ec50c994160a0a863c9a1056a047a862cd3d07a234fa861cdad1b5e23844718f76a183047c4d050bf8e561cbc7e1506fa0de269285ec7990fa142ee4d089dd023142e631888faa0df18748374f97813e3e5c4d050b79a26349a85acd771f1635e2859c931120142b66f890aca1631b644d24f498eb23d2446650af935213141aa4f8f9f1e37ea856cf8f1bf1426e84d89aaa157224421689a8a15318ac30c904ca14f25bc4b489b8a14b0a145048280a14725bc394898ca143232453388cca13f18ec47e5085a10a269284ec6af0c01426e1d58a170759426649888f8a12f18b438b868b0d054256345868f1371424e6f284f31bcd424641b89b89f1f37d47c78df6a11f1874463508d8e564212845c80b1e01422635f86bd1ee5421e8158942a10b25dc30e86cea1071e0442e5079901641e2840c9a70fae245c3da507f8d761ae47b9507d915623fa83dc631120141e64048f72a0ef269436c8a4d0da141d6443885ca0e719ec522867ca0e31f543eb89b8a0df26944bb89370d9e1aec35c902b1ee61d64463506d92d625c44dc506b88c2285c231506993521f1c52a87c4a0cf201443f8862a0cb193c3298fcca0c7269435b89770d9d41864068f72a0bf26b445588fca0bb0d644d4505b8d6e26b282ccf8f0a0d415e15d828aa0ab0c641898f70a0a702342d089aaa03f0c9480f505192be26aa827c9a512f21b3a826cf7d0d661814300504b935a1acc824c95f1289411e4d28167048141164cf829500fa0402821c61b1ee5410630c867aa07f3df430286370c0140f60fb828aa0770f3c1e58f74a073256448e898aa06f3e4c499896f131940d64d6895312d240ba819c7c914a61f32818c95f12c60e9a817c949135940b64cf8089052a0402815c8b3116a3dca814c9ad0d66292c7b988b31295409e3ec87d31eed409643c8881137140864179020a04721b443389b8a04320c47bb501f863a3dc280ec619116a180280dc685148219fa80cc123024a3dd280bc7f30fee3dca80ac7cb13513d564d5881d1eaa2082809c99f0822404603f80fc9f9f1fc47e7500f86ba0d8c7ba500d9c2e389a7decfbd190d402e7de8c84a0133ef464150079f7a3202802cfbd18fd3bfe77f8b9ca0073bfc5cd50019dfe2e627ffceff172d3ff677f8b949f433e845c74ffb9f422e327fccfa117153fde7d08b889feb3e845c34fa59f4a2dc27f9cfa516dd3fc67d28b6c9fdf)) (q (ReplayFast.packedGroup 6 0x3f867f091971ae53f8685a8d7ea32346448cb8d6ea32342d46bd4fef9fde46447e08ca4a323466c6594fefa33233027fbcff71fde3f046514fefa33632c27fbd199197d3fe67fc8ff71f8232827fbd19b195d3fe68cc8cbca00340047fc8fc1193d3fe68cd8caca003466465d4fbd9f7a40048ee8c6aa003467463c500ba01640048ee8c68a003467463b5009a01240048ee8c66a003467463a5007a00e40048ee8c64a00346746394fff9ffe40047f88b7b1ff13ffe7cc8ba6a307460c7ff8ff71fde2de28c1cf9917493f967f2918323223f847cf8fdf233d4bb67d4899ea5d722a430486b324c54ba66b08d5f25d2357c2098d60a5d321bc4d550aba15610c44d051439efe269c1a28f9522860b6288cd11913494b9e7be819702d20532972c29302be088a8ebcd3d1a7e45748eb52e39efe1e1c3ac873ca5c3063c8d452df9ef616742cd51758d1245d296ecf7b00fa01da89ec95d12c6257c8e38464a2ef3dfc8bb51c192ba4702887c04f00a2440488789a8a27f09140ac913f22794b6e7c882a70a3d4b6606b8203056a144c0d0828ca5af3dec04d8076a2673dec8995147a28e26b288dc9a502ce446a96acf7b00fe0e2c03b50cd9f26433286bd0d71351428e7c990a2a0bf144c82f52d3863e0c5c1938fd113514b4614a903ca59f26b44ae88a7128940767be901ca59b1a5c0f38b51169e17d48ef8135133d45fe0678f7b01320e2c0ff917ea5970f1c4ef83c0a593216c51e8862a58f0a0c4ff8286a58b3aac7598460a587268c0da89f1036d42ee85d90daa15322d485452c19f0602da95fc6d713494af636989a4a5771b544d252b98da2269295bcf890e6d4ad633189a2a5670e9c4d552b19efe1cf2957c7c513514ab67c8851ea55704044cf52a9904626aa953c81f135540de44290369fbb3e5c7ee52a59efe0b62951c82113554a867c58896a53f1eec4d3529d8f72269a819d03313514a6e3e789a8a5331f1c4d452978f9226a294acf7d02994a4e1d289aaa5230ea44d5528f875626aa946c3af13554a2e7c58436a5130eb44d552879ef601da942c0fb133d4a0e082899ea50303f44cf527f81fe267a93ec103133d49ee19e89a6a4f33de401652778676269a93acf87062149ce7c2817ea4e33e34271526f8376268a936c1b5134549ae7c08070a4d306c44d15267836e268a932c1b91345498e7be8600a4c308ec4d2525f847a269292ec2391349496e7c482cea4b308fc4d2525786a626a292ac345134d494e1a189a6a4a30cfc4d3524f8cc2268a926c7b1134d492e32f89a2a4931ecc4d352479f22262a922c7b7134d490e1ad89a8a4830d444d4523f929226b291ecf93131948ee4a189aca473252c4d65237928e26b291ac945135948ce08b89a0a46304544d0522f9ef6166a916c5ef134148ae2f489a0a45317ac4d052278bda26828d1cf930a513ea6020803f134e15b44d14ff19fe23ea45ac8b5b16a22d3c594899f0256268459c8b3f165a468c8fecb130ba22c527d4cfa9167247f44cf8b29165a468c58980c1162948960fb9223856a0a32910c1b31345487e19583311ee148764d689770d6e456a90dc0d501a23dc290cc85914ae217a90bc9a10586013c08a521597a61a445ea521388763dc2908cf930a1e14a2907c11b134148367bc877b0af61592905c6891f89482680d8f3d0d1a3dda903c839107e26e2902ce591ee9480e495920191fa296447a519fa33e2af27d4cfa91685424e8498deaa3ff424c6f451fd9f522d128c8d19115d1460e8c18af8a3f7247c47e51f9934e00ec72d833ea26b091c12289a71eea0b9c89a8344a3770c7c1918315237623d28fbc9a5013a0b0c8c651f58f6a269a8f9c22113ee08928f8c22513ee08828f7cdcf125a37428f5c15d23d547b619c900f066e057422d91eb9d22088a8f4ccef06ca33c28f3cc250dca309a8f2cd3d106634fa8f1c9a7067a3aac19f51e18f2a0cb442d51df8d3e07bc7bb8f871ee9477663091ab18bd476e6198c35184a309c60c8a0d1821476667787db19e1475e41d89b8a3ab1b3c4d251d38682269a8e8c99f01fa279407d51cf9efe0e248bb51cd898e24e44d451cb934e0d148e4c9cd0681471e17589aaa38b101420b90611fb1470e4ac8953137147064af896313560bac22e51bfa046217a8dec931225e23d28ddc931135146e617584f108b946de4cf8105139a04028dac9a5048608fa8d9c18f05260a228d8c4c5030e126a8d7c5690f6546b631b863d1ee546ae15c82c1134a1ccc4d051a985320a0a8d3c5af0bd1469630e867a9f67063c1414fad8c0e182c4d182a1006206ca7d1c35713513ec6325864d1ee53ebe7bc85649f6b191c3208f729fd3269430a86df0da5423684689a49fd71ff43fc8f729f4b26847e189df023d3e861e683c9136d3bfe677837519e13e7642e8a5d10b146868d08f9d1dfe3e847f98b811f4a3fac7f48fb51f5e3ec47d18b61169e2d8c5898b291f5a2c4c5a78ae501ba267a7d6caed16023eb458a8b1316a22d3c57a8af7021217744d04fad961e2bf45868b2316663eb45a34fe99fd22c745948b309fd72ca47f58b3316923ed45b14f9d9f322eaa8d0cbbf177a46845d68f9d175d46867f98b7d1ff6400c7d5cf9917513fce7f98fab1f522d248d08feb16693eae5af8fa916862ce459d8b5d16a227bc5a74fa9a342) (ReplayFast.packedGroup 6 0x28c494e542d8afa268279acf3525454f864d286df27c1414e8299280a8572d445a79429826a04e47ba5427a4c63dcaa12c6e31371508e69a8d46a84301e4943541f857650760cd8280a837014c9c454198ea64a6aa0bc905121e26e27f8d1ad11ed400e97f91971f1e47fc80190ad1fe15056497923ca8271b847bb5411857a26daa07c2b5134150364888631125623e2a05c62b0c5e3dcaa04cc031831501e8fa8a4f248950162be90d6a80715a47b95401850227f414353ff8ace3eba9fec9a50c221b7c95f4f3f9e8a3cfc95f53fb8976126a9fcc6310c9246a44d153f7934a18742d7897f23a94fd64d080d727e70ad491853f18fc21f7c4dc53a5a74a26929f7c0c501923dc29f6c709277e1c0a9f5d35105da26aa9f4c74725c54f9e4d384ad007a49ea9f2d26113f2497a9f1cf7327923eba9f0c615257d41de7cb9076a7bf3e5c04c922aa7bb240c47f53db8e124f663168702a7af267c01b813924fd4f564d1926d13e649ba9e9c9ab05d20f2c94653d18342068c7e45359a04e1bac9ac53cf827a04ec4db53cd926e46929e5c9a5048a059c9cc53c98c8618fc7b953c783163dc29e2cf97013a48aa9e1c425017e0ff29e0c2b305193c5695792971e9a3c529dfc6390c6a3dca9ded01b0d1e1a2c85353bb8ad23eba9dcc03122214ede4cf80c527054dae1c880c526d54ed60a9818125294ece322893111e94ec69288a1524a54ebe4d28247012a49829d6cf77204e1d5494d53ab913a227c7b953a98e864ac29d3c7090c761c0a9d2c5a50dc242c452192baa72322749c853a389e648da9d0c2a3136d4e7e27d923aa73b0a5406581f705194e6e46a88d71eed4b7e2d192dea733269492c89e322b14e5e2799234a72b18ec4858900a7270c7c0649362a7231d1497152138872484a888c99f054244429c7c97713494e364d5937d26ea021484d538b85be4a929c4c0310192061493c538782b649929c2c72113494e0e4cf82a100fa4a029c0c9a7006a4dba9bfc2e325494df60ea81d920754dee0b49294a6f3268c259815f26ef49a44fd9220a6eb07540ec8f74a6e70224959537181ae10941fe536f934e0bac259927aa6db0acc14c818305194dae04d807d22654da64d182a126cf054c9105365935a256c4509234a6c700cc0cf9278a6c3105c43b89aaa6bf0ccc19a8f70a6bb267c7d4935510d64a0404489aaa6b7229c4548f72a6b341c43739026a6af1e4c42c5355a6aa21bc20989aaa6ab21cc4d3535390de21ac4d3899f095a00f4928535185de1d3c4d3534f9a8e35248628d31269b345468f534b935621ac88e503984c2086a7c8c8711f221c4c81c5349933e4a0c4ec927ea68f267c09a9345810a4aaa9a1cd911b4146466c38d6323214d066a08d50a67f346c69952ef9a3634b297bccf51a15401e6648cdea3373324672519da33a466a802cc2b187d40066158c44a5eb467c60a4fc197fe30528eecbff18353fb67f68bee9f333e645e552f997662f2a97dcf9917894bf65d98bc4a333466497e8d2ea333466497d8d1ca333466497c8d0ca33346648ee8cf6a33346647e08ce0a333466497a9001200a32428ccd19919954bd697a900725ee315a97ad2f325ea3102979d2f125e630b2978d19f25e2305a8cfd19f25de30028cfcfed233e2fc299ecf7f13521d643e787990e793fb67fa8fed17b53fd67cc8ff5178d3e667fe8f991769452671c8e37133e02fc8a4533b9c5638a47bc805120aa00b299ccf7b018601fc1028076a3bf1a5c0f391dea13b18fc44f8f7d0c32182484e53379312211a99ac43301494cce219805aa127134c2684fe38a36133a8cac51704c93f9e28b81f49fe73fcc7f351839fe62cfc8c1919516ad3ff67f98ffd1fc62d02865d0cb21254bfe97f9092a66336ac6dd532f9b5236ea996cdab1b714cae6d48db8a65336346ce53279b1a366a992cd5b1f3d4c8e69d8d4ca64334e46a6531f9a76352a98ecd391a954c6e6898d28a63333ac680531799da340298acced1a054c4e7f78cd49f7b312c7de5311989a3ef2987cc23186d4c366108c36a617308c61c530997ee302a983cbf9181946868d08be6a60b46845f24fe7967e3ff27f9cff31fce2c6a7f9cb17165d40366ff900c9fe337f48064ffb9bfe380a801cdfd1c054c0e9818bce9f574c0c5e651a1a60646845e84fff9ffe2eda981d3031f56400c7fd8ff11fe62dfa981cfff17754c067ff8bb8a01b38048064f8f9be63e3a849cde3212547fe6f091fea197371486552ff9b86432a7efcdc11fbd465e6df8fde9f3f35a47cf4fe19ace3f8285acd65216a465c6b850b5a16a35f297ecd1925f7342497cccf323bb33747e0d199198d3fbe64b8fee9fef32547fb4ff999263fe28cdcc8f200146668029199233632347e08c9ca337466c6555199a33232e27decc5d1f79402e62d900aa0133164804519d98aa401a802d2f7200a467462991dd18c546768ce8c70a5ef30f497acc2925e7304c978cbfd25df2fb48cfcbd71fdb2f0c7facf9917613ff65aa91829f3346547cc8ffd1fea2ddc5a98fec9f333e645d15195967a3f8e58b8b2a9fcb2aac7f2519395523f92806d00d23263f8c7065193a3263852806d00d232a3f8c7055195a326384a865d0cb1baa46546e650cba19637727efcfdf1ba646546e54fdfa196376a7cfcf9f232e35d27cfd0b51b01))) (q (q (ReplayFast.packedGroup 6 0x55fe1c380cb084252faabecbd317aa079c0f78f74aaf710ac04e83bca0630bac8185579934e0bac252927aaaef4884743926caaeb26b44bb917caae708747448220aae3269c1729254aadf15f4913556d824e04a44db556b8e4a4f6aab4c78b1fd94b5604d92d4aacf12948dc55659cda399c10d55639346057cab0c0352abf0634910555d935a25dc843555b842a084422e4ffda3063ff4a608b38aab3172c31c8579277552964d489372082529483452f3934e49dc50e9252a64b26ac9929292a32326ac044951d09e24c9651192b29fdb221c2e78858a5f74d5485583e710c552467c28f76a7d74fac4d354eba6a253ac95851efa3de52428c9d43b1782267c8c98b2925f64394a6a8feca00747bc80152e9a5d24c92a72d4e525d2464285ad2e921694c06a1d9300a33b50e48ce4ff9a8723fe2a1fd43b287e4bcc6224ff7a8723fda989d43926253eaea1d8faa9fff50ec7ff4f99a87e50ec7cc5303a8764c0a97ad43b287e4bd2978d43b287e4bc28ccd43f287250ec8cc5557a87e50ec97d5555a87650fc7f64ff5a87650fc7fa4ffda87650fc7fe5183a87650fc8c1519fa87650fc8cf8c1aa6134c149845307a60a4c1a97fd1ef25fd432e8f790ca9fbf47bc7ef5197a3de465a994d4e526514c9ea7293269fc34ba47f04f9fa5d235747cf5553a9ca3622aa8d4e51b154d469a882f11355553e4cf8125006e4a0aaa6c2b525a1552e2e4880f10b1394e9108e5324c955260ca81991ee1551e4cf840928f9551614489ed0515550e4d58f732a661d0488e55418342068c7b851bd8c9246f2a9fd0e3186554f63c589a8aa772684215920f1f8602640288f70aa73268c14c818f244154de39286450e0549f693e89cb2555513e3ac944eaa6b4a9c52792a2aa6720044018f72aa63548c7568f74a6f3268c01e82a126f154be81d909aaa5b267c204952b80664a02a94c9a700664ec2a93c9a90afa24dc9575525984a0984613552387aa0f744db5521934e0d8c01c9252aa3f0c6c1908f70aa3b26ac04484f125254b1e14a92c6aa3706248d45519934a25dc30e92beaa2f0ed41db918caa2b066ca89c2b30511544615a80bd050d543ea1f943b1fea4854872550d914248e2a85c299031e0a2aa84d50524a1541e1509280aa0b0d7c1b089b6aa071e34a80c87f10c953fe3c194fd90d6216aa7dc99f24fe275c93e54f98106091c11254f782be53da888c99f007a1044888545f89e2517aa7bc03d096606f2a7ac6ad0d62269410394f385660a2aa78ccdb135233f467f94efa3d2338c6618ccca9c73e3c8ff90ad29c553b67d888f4a9d71dd43bd8f729fe324447f851a1a156221c92054e1921223faa74c089133d4c16a1d930529d22f04a7394e1234153a67d591a0a9cf51e45d654e59b0622c46c2543b96e605845ba543fa326267aa1cd439287e26aa974c99f25d250ec4d354e39c0a4032a70cfff2605537e2e485a9245d510e05e82bb288553764d68977115640baa6dc9a9110e52baa6cc5cd0aee4eeaa6bc99f018e0a640189280a9ab48545d754d3934600c425394d182be4882791cf231e3e48aaa67c04721f649e2821c40d082a26da9c3c1d5270d3cce4d089a50b4a3ccc8ea8579208553369aa84052591532ea3d93d31ee953264bb88ab1299531e7b98fb5298553168558883078d530e2e685771f5d53065a8812b169d3d467a888cea97f10141fe54bd819a032c42d54bb8b9217347b954b99ee643a430d903ea96f0144a5954b591422532a59c03124f152c64d68979246d3d6e4d488ab125225dc3aa88d11eb64a6aa57c9a9126215f47da8f14a95b43ec02292789e8b26944558977125218547a288cea957244483d54a983360aec85254a7935224c42be92aea94b1d647b954a38d12184c33e5421811e50827a8cf51118d3cd62f985f113713cb67968f34a9430a640c78284a93f3a3c7ba549d8d1218447e6549b934a25dc9f0542fa85e4a7aa4cc36b1ee9525e24e89b6a83b0acca0e4f459e8a4afaa4ac6891eed524e345867ea923369c9989003291f36dc6cf8da2a91b0c8418d944a9e4b1cfc958545f8112517a796cf2d1e4a48a2a45c4e520b1437e27592aca2e72694813917321bd460e5949182a91302149ba54879f524a027f2c13724b5464e8c98fa91fc9501e8139406a90b33e4a41cccd19c552065e986a317a951fe4d1818328e951f69558e51250151ee4d58085079e426aa3ccbd303ba2f52a3bcd3d07c234faa3ac9a31eea4dd4a39c03727a951c630988cf1e861a0aa37cd931b4551b64d0809d246151ae3788f76a867469430e9432a8d32f4c34f8bd4a8cf3064a32cbfb18053fce7ff8bc917ba2f7c5e98bd525fa069c96691931fe53d064d286110d063d0485854639f7e0f1aa30c9a50c224afc7a08682a8bf057c10e545d824a2682a1ad1ad2869516e45b944ea8b330943788c26a21734f48858d3ea8af3cac79292a2a8ab3cdc79792a2a8a7057c2315451922223da798d0d91e624472a27c7412561513619783291ee1512e10182051ee151260fe81ff1ee1511e04892c0a88b26a494b8a512029510e14c8183050951065e9869717a950fe64482f1191550f61718f70a877357c9b08d60a87332249a88c8aa86f0a6c14889b6a86b180c93154339e1e1a0aa18c9a92156109481985731341509636e9424a85f) (ReplayFast.packedGroup 6 0x4c3c9858c25184e30746088a0d181d5b061c6838724313fbe43587fb10c93fe63c988f6a1c324dc8705551935a48d45269238a9e7066ca7951fd93422ce48fe91829f3f3e7caa853279f3e4c9a804d0091ff13eae7d58be0a6534c0c5f15551aaa24ca2a1cd5511b3142d685a8d411aa93fde7fb94391fde335ab5fcff719a5554e7fb8cd0a16b42d4aa94fe19ab23f82b43c0d92d0d3e6e9768f9aad7b43144d5910b0d3a1a648eb5691854a267a9d6d3ad135145368a69690aca33bc4b2853eb9dda3ba43c9963ca9d73bcc45b912f29d64fac95854479c7a511aa55c92b115652aab5dc9ad0402561ab5cc29528920a1a7f9d21f1ee2484cb0b543ba3fa50ec7f9538f8a260a54065819b27814dce4d584f126e5576627a95d89cef39dc9c754d98c5e53629c3d38713455436a8689aca9ef0a84a7b56b7822639040879348a96f02eca5b5507933e15a42b595071345513e3ba944ea8b71dfca2d5431884250c29fcc64527f14fa644e93e8ad6b26b44ad889b128944ce1c586b72266026c4d251338d6e26940409132a6c70c949b154b99de652e2b35c04f2cd55ace3ee91630fc65242ad3c80d2b4d582e2b4960aab7f11d4adf56b188720e241719176aa6b54d44d552d7840a03641c892d6ad5f1abc302863524c54ec69d889a6a7231fe49c852f9a6024be29a2d345133d5ab64d08091241d5aae3c987911ee55aa64ba9238ad4f257c91b56a58d6248d2b51c95b13595a863a689a6ad3f355c7f0569da25e26a2825c9ad1172412ab4dc57d0cf55a660cc969780a649e2b4ac4b725595a4e14b828f136d5a467b98fb50c2e1aa4b42568f935a1e4cb46cf0124755a26b4489acad1722844ad9238ad131fd44af86ad29615a1e06d8f70ad0b18249315683915626b2b40cf511eed59fea829254a95f26a4a538757295d59f63468680acf7259c9235679a9723dcab3bc42707f959d64d082b501ae109c9075673807a267aa5cceef1dd61aa4a5c5671819e034c7b85589ab12267ab37c9a1241e274486d52e9a5d24c9ab36c781134d59ae05d81852965593eb27916d136d59a67fa955521ca51e45e050c19342483c4e990c09cc339847318220accf267c04191b6accb22644949394acc7350cb30d5531aa642d28f0c3172c5e47829f2d3e51349597e7358e6f0441399e7338e6d044152563469494acbb1c84381565baa0a26a2b2cce3d1c6a445c04a92c0acaf38f471d8e35222e511ab2ace3d1c7650ac4cf56538f16221c42c516d99de45b46785651a29a1d14958564f99e233bc1b7837f2c9b26a48ec89a6a9cb33bc5108cf0a2db45b41b989a8a6834d04a7250f98f0643e2b25d10d1b46363c6c95649a2c6591e4d488870afa4a5aa0cc9a910fe5062b22c9a1110e48aab21c9a324de273c93252bda57628fc95e4ffd933e2ca4ac48b151ff959064d082b5241d58fe0c4818d1ee149f693e899eac7b24acb1dcfb511e958e67588f74ac6f08747348222ac6b269460791e72c67306461754f1933e2ca47fe5181a30253c2b18c887134158be43589a6ac5b00dc0ec81bca88f4064a235117848a445a9dcc99f080a267c06493b8ac57068c71483250066583ab14c03324f5589e2e7961ca92f128ca4b562581e603dc8f19018a3b730d48ed8c0f1831588e43587fb29fe43cc7b956218512279c140561f840e48eab0ec80511064862b0dc1f7226d58664d48fa31432439ab0bc2f907124dfab0ac975228d584e4d282b5049213dc04e925eac23034c93c54fd8ff653f2b07cf71225649e2b06d0ab110e3edab05c62f241958260679600ac0f268c14c926cab6356c442c5605934e12948905135a26a12944d34e559caa3964942560383d207b44db560181324a1aaffc0b901763dc2adfc4731eea2384adf55fd881e26da8fcd1e323f23dd2afdd5511b2d57e64d1818b2b9557de3858919248d57d6879885b0f064222af9c089224557c6509928eabdf11cc7ba55ed8baa174c7b955eb93560ba4aed5233a462279491955e9a6aa21ac94755e78d22406aaf2cfbf259547264d384a5062e403c8e49144abc70f0c50c83c0abc3499472990fcabbf1e1c7f655dda01e26a2aedc9ab251a276494854638eb6518aaecc9ab0822022494755d79f1626e2aeac055215d574e9aa885aa26b44d44d355d191a2290446555cf809642eaae6c08b133d572e4d184ad2b8d44d69d8803922694736873905d239a3efc46355c990be3f648934f819f020f6c7ba55c7807a4882890c9a7062e4482ae2c04b21b543764d5886b21b9570e7cb809d20c557060ab821cab7f3e047bb55bd9f2e418aaddc9ab0e8a256c86c55b9934e0bac8a255b78eb64ac2adac95d129956ce7e8887f2b631e348c555a7914e569aad7c9a524b2277493055ad82a656ae150821cab53269c20893e6ab4f1df49d455a5934e00e4ad1c4112af1567642c93572b395686495959aab3f1e4cacec7912111566e3c094aaab3324444805597934e0e04208803924a13f5e49b8fd6ab2b00e47ba5593a6aa21ac95955918bae5174941538f9ce24b9c9c7558fa3564afaac6c9a91f46490c89389d32432173c4d0545d8b9e51744cf558b8baa41828a8d5851f6e45447ba5589818217444d0558792ee48eaac2c9a10246024c9075583a502399c93f55818a26032ca5054938e3a524a9fdc49d27f5)) (q (ReplayFast.packedGroup 6 0x26aa8acd11722b153c6a788f579626562458a5767980a3064bb34f4b9e963d5cae857d98afa222c3e84feb9fd64b22ba6c09d2e995f5eaa98ce6a8a7129ca2957d58efe1e147b957d382be5c4abe8cf7101360ef2be7d00f04ae5412a6cc78329b15f360cd93c0af9700ec7269266a7ef269439593f6af93394472c91d2af8f393c72491d2af8b26ac1759190adb30ffcb6c555f934600c4aaf549187b620f4a4857c39f5200f494e57c1933e0494bc457a7915646f2b39ccef22c633c2bcfd009185e310ab1dd58926aa0fb47ec51bd926223d432391bd2c762694bcf8977230d5ee61c48f70ac7746f4b1d880f126223d4324970113464ecc8ab979f2f722684a5d90bd2ce646f4bdc89a1110e5e7c49888f50c8e5e9c4cf5673901e2684443886526aa15f48828931052640f486491ab07ea0fe41f89645278a3c749cf83bd1f7e529c3e8834b0f364944b3989a6af735ee405e899eaf734ecc15a893111ea1924b80903d13455eee73c918caf6b59846c950bda976594abdfd7bf077946f64988ef31de222dc8ab93b32e0246f44d190bd2f6a5eecbdc57bf94460efa81ec29320795ef6976929caf77268440688b71efe24c47a392e30eb226943d28799056a218c87990ab2b12027491897b128960a4c14557a5af4a48eabdcc9a7116e455c88289312e02268c7788ef3237a0a4c4cf803d02be48827a3c8b70eb25eb2bdad0bd134222dc498970113464ecc7788ef3237a5ed47a382932f725eb44d257b9856a5ede0fb9544af6b203445b92e2af67055422e57b1a202014480a4e6ba56639ac9465009a60640228ced3032339402e981900aa6234c0c9884fbda6063ef2bd7d6bb2a895eb64bb96dcaf575134b0757a99356257c88e50bd926222dc8ab97011de23bcc8de899f13460a6488290bd02be4882bd3c0cb2dd942f64cf857d110e268c40688b7126200f485e89a6af4b292c91c57a393563dd481d82e525115e864d3857d1262529c3e8831506ca4952b24cf7506c65922a48d4911ee942f6971875921795e7e77788b92c755e7632287250cfd5e6e1c4979985ea4a92bcbc9311f6a2402bcac41113555e4e455892911fd400e90984a509354cc61e183c121563efc94d4e819d0239fc93251ef9b3e50e46d291ef2662364c8018d8f221a36d2a44d28d251e0b94a4457919352221c78a578f9f7e0be4a93578d93425e2e04e9640af13267c01b9348ac7724c4b1d5787871a1ffc4d54e65878e39941de578588060e1c1fe578385264f02bc0d0611efa3fcabbfc9a9206615d49d6518199d24602824c9ad0ff64122bbec15f05265124040821caef726b4402923aaef3268c01e9538aeef3bcc777857d2dd55a164529684aeeb479469554659866476c8f39464aee7268402a8fa4aee313c410e576f89ea257410e576da6aa1024208885b0ff626aab3ec5752cf95186a8a89e728393d064d28f4114765182bb5cbd30d4a2f5279ec57d0e4a3cf2bb4ccef0fc633c2bb3d0e3185d5d96435877710c55d8e395861d0db556fe6d68daf11c656faa4cccef19e23bfca4c5761abea1af4af6524fa56a28c4927575f8e0e1c344dc575da6aa21ac9f3575b9dd63ba42ea95b2aeb33e1c7bb57578d6255aabaace672ccd5d4e4d282b524be3a0c8c65751848a088aba7ce8b08c9595e0419656adab15dcb6a574d856a4632ba5c249048626da7cdc1610e221a2c7cd574981224302b67c7932d9d5d1e3c0886b25915d164d4924313a63e8aba1c90312422402ba0c6b30d6a3dcab9fc7050e2e1c0ab9eccef224a33c2b9dc9a1017a267ab9cc99f052a5cde4cf81232ccd5cd620c95fcae67186c93157318f0253f2b97d105096659b447b572d8d5a5322833c78b20cd5b3e2e696ce9f9f1e2c7e751ed939a47b48e9572b935a5b6c91d572989ea48fab93d399048a4582b92c09d084a0ef2b91c9ad11425b42981cc512d22313a994d32926065c845e45303a6062f82b90cbd317aa28145e0571f9a0e34141c687ff135556fe6d695bf1b5d5c769ad9426ae370a4c06b818f24495c664d482f7078e3ac482e57178bea17dc7bb4f3b9e423cec7b9571589ea48fab89c08905420874b88ca0704354d764d3924526ba4a7aae9c4052ba55c3e45596baa70b46ac14690a503ee4e12b86c99f052a560a808c9ad11365542753cea31d4e4a229f7c99f1ee24fbc808570b934e1294170927aae131e0444c892b12122402b83c193296d5c162e385cb1ee55c0e0ed81d7136d39867ba9117010e597e733965f1cc24b02b80c8ff148e23d2b7fc51303360a32b7ec9a1084a3edab7dcbaf25f2268c5ee8bdf28f22f0497e56f981960a6486456f7a3560ad4a16867ea193432414256f58e5a2214b79c97b247952d64bb86ad12ba52d2b78c29328920a0ab77c7411fd64ac2b76d58920c22162b75cfb50cf55ba62be96d4a78307dc9e056e79a8635148f28d2b25dd5b96498907aadc70a548958282a12320d484856e1925641cab6fc2232c6e3a3480751018afe44044d056dd8c3a24ac46356db871a1fec4d556d9880e26dab6bc29501960a0ab28d5332ca15b5639591a4ada7088c4ed8224ada31fec98554a981ae52a2b67c80511062162b66cc2504ba309ab65c9ab2512276c94656c989de4ab2b63c7910f2641fab62c92b20f55b0e14189e905114c2e4ad9550a61f) (q (ReplayFast.packedGroup 6 0x62cc88c8e3b288e3b44a9151f1933e11dc24591cb090e24ac9ca98171d6618ec4558901121e24144d389a512de25a427d91f11d6626941b1911723e6020c7ba91eb1d0a11bc27695af2e1e3d5a8f8c9a92ad22684b9b809d31664d544e6976d10c6440c8f891172ab656428f8d5af27ca187c84b58b3934a3e54c398f751d0a56bab87c9a11f12408c96452618c7624ac4d688ab0d7e1af4244899f318a4adcb558477090e4e5490e848b091a0a54c61c9a7133e102493d8033302e2694c398f9526d6472c75991f33186020c27a8f7524723a1427d98bb24c23f247b883fd07764a9295bc92b135a22ac31d86bf0d7a63144d3921d134a267c243847709165624c6496ab272a5db4c0b927b30e6039c8f952b584a64b02c17c9ad215218c44af88ab133e11dc24580cb2e8e56244d3904924721ad44b789692d5660bcbb692c910b2241448793e724f6219c81192ed212a4ef438892b50bbe1b0495b58cb935a632c0fb970f1349632e4cf829508ee122c24684892dae0a0cb6189a12b125d1cb2989a93192632c2628631135a22ac4cf848708ee24acaa896d1316647c427a98171f063a448e458cb891611dc4cf848d052a122414196d72d862684ba398c92b12594c4d389a923960d8c1ae89a5222e47cac64c0e501c649eac63c9a7133e472414a9754b18b2444bea8900b187267c4d384092eaa4512c60d3cb22c162fe4b49238b17b07dcb5d89a4a1c315f487058bb82ae4a52c5cc2b501ae0a02c5bc093025e0f54960574dae9a26927a3cf4720fd62d68449536b16725dc395861d1ea24822c58d7d529553c963a88f24ab331de4acc58af8c2e498a904d20b1eee15c490458ad8eaa1f7494c58ab81ae507ac54c71f0e054e5644c9394b14f080435b8293050562667529898a90b336c4d489a7198a47a4a4256858c82185cb4258a58af63ebac51cfdf29c56236c46867aaa2b07dca8a58a1a8ee3dd4c4fcd3d07b634fac4ec9090ef22402c4dd10310c93e0669e8d3f28ee3e0488558999d620efac4bd2950452088ac4ac7450eb24ac2c49c4fb228d6246ba59398aca31af435f912f21121d64b2857778d2e1a7c7bb54af934226a4a578f399e725ddac47cc25303a309aa57c9a11352222c2be922b1e3a44bca57588d8c3e3c460a992949e1b3c34788867eb117057c8f754af935215f44458f27295d62263568977246d61aec358f76aa871acc35a9542acff1fd43ad945aa1f743ecb3f588782aa54e2c42cd3d07ae34fac41c16124c95dfe813977eb10326a480a8a35253546663ee8f76a5ef431468a5669a3fe42b27abc4c12a0947be27a895b08b943de87b91eeb03360647ab9668a3273d5cc0c9192aa1f60647ab950eae3f5c7c97b543f9eae6064a1f531bae3e4c6a85bd71f216d3e667ab8f98a5eb3d5cc0c92f4a5e33d5cc0c92f0a6075c7cc0c8f5726064662aabcf572aad55567ab98192aa93fd67ab8ff4a3073d5c8c150e5b03243928cfd8191eae467a984d81926114c16c0c930517ee30327c7d0f71f1d42b687b90acb0ff5c7c687587db0322fd2c3dd81917e561e6b8f8d10b0ef24ac45089090c8a2402c3ac4f5246961ce92a8f951d66445ac38c29d03ae4992c37c645121222843bc90b2b0db22ac4ba9239228e13d422e586b93521d549d68a35202961a630d88c6acff010c93c56eb8e4a15dcb7556d9adb259faa09c6df2825619e01a933ab0cb055494a5863856204b4b56586182ca4a52763c45d1d8e1182c2fc9a708124f9aa71d0f72196538ac2ed0e3181d616e27a984d2649616601e9284af3b15c434f979cb0af4d448e5585598622fec7e05853b09a5dbac28d03b1355613e1e98f74ab8f24244d391051216571c4d1584d92b602244d5584b935a1fec9b258498afa3c9c78a5847910e1e2c42e58399cde60e2bafc87d2ebd61164559202b08715f4498867ea7ff15bc9ff5001a0024022c20c9a3007a60dac1fc8ab243960f64d6895d2d4960ee50d9276b07342ac44183beb06f268c0aa983589664882c19c1572ee160c6bc387fb251160be455892b120160b67449398b05748dc531972aaadf2684443956ea74f1c8435393a6a34710a48d15829934e1e048ab58279e4e5e42c12c9a7096649dab53c9ad0ff65a9ac11c15f2ee1539666c94e519b543de87b8ded130237ba87bd0f713494c1ec0c8bf5260d476e60f91daabab57544d45821935a22ac91f581f935a13d49cb8a67246d6076130825d1ee9606e0aa937ab0332fa41008beaaa7f26946088c1d2a7d5a7677589a90af65a72c0bc46513ee1182c0ac61f2731604e88b91f2b0234d844d3580f9cae3dd2bdacda31a865ed2c06c4c109765d2ac05c08323e5448601d9120b01319b43388f50b00f582c8445805abf63692c01c7870f1a3dcac00d2ed24f558a62089628afff191490157fd856a59c414357f188225fc29e3c193278d5fee89f97eeaff340148ce57f7934e3dd401c9604a673026c1c59338afeb3a147489398afe70bac92a57f180720d1a9a0d2ef26815fbe88b8f75010e0892bf6c75520295fae1e289e3078d5fa65fd90e3180658cabf2c15f2fc93d767a78f5d2ba15f9e15a80bd2a155f9615094f8af8b1044be257e38a265182bf0cb51169e17ec2fc89b8a82b2224a0a57df9eae268459d94c11fe95a76b4e9444afbb055c97357dbaa66) (ReplayFast.packedGroup 6 0xf476588ab125663ac32488f511fa1e5488291d324f63aec20c9092b1d7268c4d3803d0542057cc1a58e990d657b47ec58e786ee5d2ac72d2fd21c9638e85583f110c5638643592c8b1bf3ea401e9248abfb269ca8295fd2d01637605e954cb1b734f469f98a107be0f5cb0158d9940e4972b00d8b31b5d486e90d9600b1af439460258d58e4a5a6ac69c1f725c963468728fc0b19f0e1cc66d03b22bd590e210842513525ba44d054919a7a34fca3b9490b07f60fc4d657af9346060c149892b135a22ac4bb97af22b6071435c86bb02be590c93289a7220a5f5447f51c9999e338aa48c843292145a67da9168aeef36b46d78e8f11c211cc0f997771ee956466718d312cb733e4b7bd87f1a3d4ad6115822d07793ae675c8ebd24c95926677836b19e157be4d689771156268c149923920fa5cb48a384f5220a057c972926508b658dc7298e8d2bdd3b1eaa2820122b53d5ea199470ac87268c14981832c855e865e98bd52afa5dde7c19776b0ab3014c2a4f9b93460a4cab15561aac2268ac2acc0f2c6a3064c2a515f878e0f0c17b915eb163310c804582f9c7638fcb66957d185e4d368728c0518315c7e4d3803b06c6474a97bc09d2ea5538eb4f932b2bf636946da919729c543de4d688ab12ee5b1c8ad4f9fa20a23f27a3c9ad1156630c4d489a723d2336c6628baf1ffe4ca4983987d18124c3c61d8fbd26264c64c5e89a305264fac6ef8d2b1b7a192447a87950f223d1c74289a5182254fc5fd90e32fd2311c621900b2012554c6669485230261fcc3c8d25263634d4991934f2d3e3e7c87b966125ee5c7c803919d200a3f048728bd317aa51040d281a703de079c7c091d31a860d7469897ef2699424e28a84cb21261472742c9ad2e82412290bc09d242d5a06b4089a6b1871e2c8de4fdba2023f6abe5c9ad09f608b491c84f512be4b92884c1f709ce09249724f47935a22ac9f589a305265c8caa896bb12ee5cb430e97ad09ea456c97288cf1f7e057c259845b08ba5b1c7a38e9108e658dc884900f1eea1924be5905caf8f0be495257c991325382b6cc9a7062a5b62a23d48530fd5a0692a89cf24a551c6a389680aca326b4b28984ab16711cc23a8f74a93b1c7ca4e53a1853e4e82a0cc9a90fba506297bcd211a625b9c97b8d429f2b024cb3758c7809e02ec9b14ecdae0a3dcc2bc8faea4c322ac93051f1915a513a930c63b2b315cb64af972ca67700cc99d5873813a48ca768d1011f495bbe0199278b11b059480752b7817a0a549124ea9a0324302c36c86b0f022192c3bd1e91985617e20592acaebb401cb8f55b78e8256dab61c0cb017a5624b2989a0b18b269c204927ab197121c23b89ad1156632c4d198c50402267cc6589a3135a22acb6196a5054248744d2848708ee122c246892b0d7e1af4bae89ad31965b0c35e86bf115648744d296a5133e268c150848708ee122c246892b30be5f54c3b981729a6622c0af97e52472394c932986d09f63a3c7ba8eb31d523ad43228901121a240c95b85cf1fde42ac443887d298a26a482e90a71f921314880871931194ade4d08425013a0efabaed75d2d564b24431885b134242ac2ea86fb2bda240495b89ad090e11dc0af986ca56f027495b98173116057cbf292391ca6572c93284fb134e3a3cb778f751f7e3ad41df58c5b18a26b295bc2a102be571ab61c9a3090e11dcb618201256e07dc4d256c39346267c14c89ad1156121c23b848b091a1224b1091a92d863b4406589a12e8e5d74ac489a7239663249f39653259200f475d841901c226a4b039577201e3a54a91987331894ade4d68977311648dac62d88b246961ceb6396591349632e4d688ab319648744d296a503ee26b4455921d134a18ec4cf848708ee122c4959873135a22ac90e89a50c76267c2438477091624ac35f86bd318a269c8e592b72d564e544809817121e49848f889d7053e0a8c76689a709825414273846f318d3b364d495691342027476689a513420274151829f13ae269c27d8f9526aa4becbb680f710c642ec37a966f10f644049de4ecda47213d44a891ef02ba0834b128ecd26aa4becbb68863217659bc37a887b110a4404c594ecdb02e472c75d89a51f2a45147669523288d47c6930899f08ee122c49589ad115618ec35f86bd318a472c24389a7256e5aac9ca98171d6648744d291f1247213d4baa91eb228a3dd49aa92fb2f925f1c96490bab0e748d48ad96b509ea47bcc0b815d052a61cc31d899f019611dc24389ad1156122c24684891256630c4888781120161cec398e85133e11dc24589a7239647c4baa95dcb19726b445598cb12be60bc1009234b05f26b4c65895f115648d44cf848d0912632c4d6895f31122694a30962123560ad44d0982f05060a6c854863105563b44455848708ee122c49586b5247262c44b78969134e472cb558901121624144878f9b2d5611dc24591cb134e0a6c243892b081249ec976803301e603e4a6392d71efe3dc4bd08ebb1eae0d7476381512c920254a9192b4af4326a43ac88872f413e6e964886710de408c84a927b1f365bdc763965aaab7267c4d391cb236e3acc80c570fa4662682b52c9ad12be5a92742c9112c771e0448055dd8f165772c39d5892e62269c8e598c923e6091cc39900f2c7626a2c59d09520353e564d2809d23963acc75d8f9530e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4982c4ac89d31296226c4489acac5358a44d35871b0e2268ac15d82b13595a76774969cae37144cb8d57578b9e5d5ab7ac93b2de95b46b6889aca9d73bc4a75538f83ee4e3a73bc8b1272d5a163549684a67702ec99d54158e6a5052bcdc2db2f3555663bd95589cf339e473b545b9002516ac80d90130a93cee7858f3ab0cf0634c335005a00a46727f1d661267e350ab3fd0e92cfd587e7939026aa0321aca8055cf93420494ae7542b80fa0872c7fcb51169e63fca15592585e64a92bc1c1832f055806b008dacaf5f236c6d754e3a5d2351ca7156dd8f1623d2804c71f0d4e1c0aacfd18d1cc64962c91d9231d7624ac32289ad12ea22ac8ad959f11e95d9e6179000b0c7618c4d05901b2025d9ac73d8e7222d50fea1f9008b2473aec4d1992303065b744cf82992f5e0acc4d6897511566494ba38ebd1342587c82b57afb2462694bd7899f2dba648c4d197471fc6510c4d0524da53a29649265925aa8a08048ad57b785265edab6ec9a71346648c0c181cb133e0a6401e93d4a60f1864975567fafaa56dc7b9588ba1ca47729fbcfc12f424392802d2f521c64012c91cebb134624acc9189ad1156267c9fb988b2cfe22ac983588b934a622c43587812db94fde45589a312562684ba393f7324a24ac4d093f713465d1c06582992cfe22ac4ba8ecb247214348ad954d2c3e480c27a895f235609bc3238f3b25ca52bc884815f21ea108475c974b080261b4339922d279e4f5c88b8367251561b64ba88ab118e209cc365925adf2192490055dd90d61e04431528b87a64a2a9fbc9a527ee187439586472ac715dc33d588b81ae0ad4aa6c8ab2406192481e5307a406191c98350f5905616ac87a88c6adbb218c96488f51052209c4d086492dba55344d25923935a22ac75d8975134e268c49593eb22b648e4100992309ea257c25992e5134a622c12282470526057cab1821d133e6474c78807d1ee2192475088f52bba472a9fbc9a527ee648e83f897f0eb622b4b6e5921af8240ea933d2651396499ab7dd6fb30f561fe67d987eb23f267c01e829924fd64764d1829903126102c54c64531516406c808c2eb23710241a35919a01e0d1ab7bc9a3134e12cc14c95ef3082547aa42d4852ded645e4d48887294d64568139646a9c31e0445094e0a59b43949668bd4b227106c4db591188ca27cc22f586781a6619ac87c86710f6218ac86d6031ee954d62cf88432a69642e15d828cb0370604c0d5909807a12cc204951f068d641e5a88b4f0bf217ec85359058e921f4c94e5903a46a257c4d64fe994723fa2a8dd51b134164068f38c10a59b2ebc96689a2b1f363e48ce517b9b5a36bc861847508e645eac7fcf872e2d48ce91989a0b0e761cc4d058fd80766092919c09d058648cac7dd4391b4963e6c689004a33333144d389a919b647a4bae58f7b1ee26a2bb4ccef19e25da48cc58f79f6a63d63ac9526b1e73efcbdf554d817a5532c78c9a3053260d2c77d12b235163b606591a8a127338ca1d584fafd63994c2751eb856a40f28cad85521c630bac42d70327a947fe435878110b542b644394bb1fdd4d3e69e8d3f07ae0f7c4db5835934600f4c1a582f870e3e841e352cda1ca60649668bd29f173c04aa1cfb5240155864d184b32ac15c66623900a9fb722c4c3a845aaf974d548e855ef934e00f4c6251bd8f1622848de56399cb658e2bbbcbdd30f54ebe9d7900e9fcf23e453088f4afa33f24be8530b935a22849854f47a3be2f52a1dccf930fd47f64d6895f0d6a48d275dcebb135a22acc615333807a581a75dc9ad11563aecbff9332aa370b0c7ea53339d7626a44cf892b1346269c01e89ad115648744d296a5054212cc999864911ea1e543c8879323a65c7c844835d309648d488b84f502be116c10d92691d1e63ae041900ea667268c150815f24413aee4d1899f12563aec99989a71d7626a44d688ab133e268cc5e98eb0842032c18a84092dae546c1fe818d1f9163ae4d3899f26f2353c4d688ab317a267c4d189a7007a3aec4d482a1175e24ac5e098eb0c9223d447e879521ee44144d291d32a220d344d08b3923fa50ec97e987b1e8d4cce4d688ab240262f432496d723523af6ac49730a60f26b44bb907f22b53aee4cf8ebb1fc6032c4d688ab317a268c150892b24021924145850d135210847658c3b19b6377c6cf8d2b175e3ffc994987d260e36f43c083f907ea5f2483e8d8f220a2434481815f2abe394c93292211d7a071474a803d1782132c66193eb09aa13349998fe72eee57bc4d28c1121c66374be5930d23fa3f6cb8c8fbd2df64bf488b931330f63024a9f8c472016554c67393152a8613d427384f1247226dcb278d1512de25a47c58cfd216e26e4c3c869b1a4607cc69a982f2646310c8048ccd19c633e4c3f8d1f269e34c4993932b25fe3e3c7fd900d215a47fc8cb8db51b4a57ec7f098851a85550e0af886b135a0a8497282272092257c36280892a8557be4d688ab317a25dc30e95ef119d3f8e76589ad1156268c150892b2e8e5cc43c089a12b125f2483e88f5317a4414324815f1ca6499414590572a9a3af474a84cb134a13347f195512e5a25dc30e91950a3213d4467851525ca116cb1b91eb08e63b64c0e82629d7726a44d1899f134e00f475d83150966631275dc99f13463aec0c198ea9d7726b44cf89a3134e) (ReplayFast.packedGroup 6 0x67064d688ab24396666ccc85cf135a1fec8ff59bf8eee5402cdec4e720b166664cf9999271e2692cddd9832cbd617e25185090546617aad5c15f2b553a969ad92349f8726847e18ea5203166e60ab9106acff21ac87c92c8a02f405cb3f52efa3324bbaaeac46708da55b2ba7d74f08b93a9675295d4b36f40acb9959b588923b2488359b382ba097410d59b1916a498a873d0e71d4b3a9492050cf934e1de486759af9f7e1f0c92058eb934e472cbe7910723e60574c7559ad817649e281cc08320714e9e2e793a6b357422491a595d871e6572b24c35d2c9166a685b931cad270d7488b518f893e66961b091caaf9f0d741b197ceb11f445c1b6974a9dff5c1c7b852478e1a491aa08c2ad28215f3ecc897ceac930bdc9214ff7a8763fdcb248eff311e5fe2b17c795062e58bc43159a786d249c2a1bd43705194506a82914124a9538e4d694e30f2a0cb418b89a70ff621aca7e92c9133e17542e98fa3134a1adcaae59a19342015416197dd2e1e025c90f54e3a9c622c4cd0921d134a3e8c4cf59a3935a1ac482459a1b3422694a7188b1135a668c3fd85cf2d4a669c0fb8441088a0b9ccd28fed1fb2267c3bb8295231d66964d282b303ee4f2c2629987334a45847ba836106be13e427b96932c6d669e4d699a30ff65d1c4d359a3b346267acd2c4c5330e586488b8f7500a6087c03d9212b34766849c789a4b33b5aac9ca51a389f2468acd0d4e311624872a71d4e3334266744cf59a19f46267accfc9ad0d62666e4af997ab33b6674ccd85cf135a538c262999f04021ac435e86bf3326661ccd080532fba0b9c1708f71222e01f414a91f2b3431314cce89ad333e1af4ccd85cf0d7e664ccc386b70d620804a718ea32c320d841af82b32743445c9e58f7522c2020c27c84f7274247caccfd99d333626b43fd94e332f613d44af82e7052a667c0fb94e2b33f173c26299832cbe661c7f68fd90eee463ab2fd1172cbe3dd2ccec9ad33361fecba389a6b337538c9c7899eafbb07e4bee514b9ee2452cbee5999935a22ac90e5473935a256ca3954e3935a2694455921ca6470134873524790ea491a8c0cccd230233a4c3e93151a6a61e499194e2ac2b26b43fa9614a48f255c92351af934e1e0c8d7568bad1626b2ccbce8b043566564828900b327221cc018f9cb30b067ccc2542fa85e269acc8c25f04b63dd27d1c9a100aa0b0c8af4eab81064a0a751cea31d563e8ab2fc0832cbd59963c59664a31f4d548c799832fed663e8809618ac67300cb1998b0a36312b48d8598da5f24854bbb4f2f9e5e4372cc5c15d220e3a4423157499342048cba45983848a660a8afc9a1085661caa98d53122bd5ebebd78dacb31321f48df5987809a0d8cb0c5985832e3dc2cc1c15d220d4e4e0299392b30310841fe597f83be07847ba597d9d5e445aa18c7d92861513e459944eb2f748dc5339234ad5b268409196acb2f326b444d921cb2ef30bc80559758dda5d64c0e5973916223d29e7d553279d49ce12a9272b2e31c5495f596fa8925bfacb6c9ad0d6e25dcc1057df933e2ca4bef596b82c254e2cb4ce371c6a38e4a3a592399fa61e2c65d8cb3245659e8ec8cc4b2cb268c253995993460a4ccac5333a666268acb1c7fb13595a86b5092489e073c0c9245961915650cacafc89b2865656e8ea995b257d657619497c6a86726944bb861d210a5464a19995b9e523cfacacc15f24c9655ea2c95251e8d65564d184a702be54e2ca9c03d03124da291ec88112fa1cb491e595191fe23e43238f00a9a30a84a684f3f919e3d4479f8f76b29f268c14c818f29a65bc2ca6d4492dc550b6a169644ac6302f4b185591999a5642a39d35b2aa1617e276985ea01b268459c92cc9f1f3e3c80659438126436aa4dd49b3285587e4d0872513521ddc4d085cf110e591c2be961eb143268cc5098db28e5652e0189606a80b26a44459404b29326a43ae888b2a4d651e2be8f26b23700f4c8d57259f7e1d74b9259458666486c9af590d87b66432ca1d3a5328326a481393ad0ae640cac9fcd431fc1642e05e990aaf6f0accbdb52e782a64b9ac13c9a913421c944439826aac71c94ab1593d831e5be2c9dd6bf19cd64e66a28fe0b26f103cba553fd934a184436f93fcaeff5dfc4d45427a792509a7fbccdb1352333c7fb8ce3198647a4a1d5631ab1258c44305933a79264cc7b95935935215d43f19444b26715ec38f91a49d73268405c8eb8b26355dc7ba592fab12173cb9b89a0b25b18747a85337a66e2112b38d67124453c367868f76a7fb42c451d93fcb25758d4c5859298d261a544dc5927a2021a02c85c2990306642a945d18325f94f3e673986d99fa61f2a89c1832a2546d615591b4b21b0f841eb990c9d73026486d50f5809649aa8cacbfb180647748ca54af93460a8410c95caaa9b34dc6a34ecb813a59ba98dcbd303d62f527fbd19b287661fc8ec8cdb200d639eba5837d31cd5f3ebe782552a093d1e7a38bd2a91326ac2089488add73bb477496eaaefb38c4714977cac5738b4715962aa6234c447fb4fbd9f7a3fda989d31126253fee7de93129f1f3e3c7fd5879b0f24c6a8ced8791a4961f6c3c8d229f573eacc3e5329a65261f2805cc49201561ee5ef987ab0ab260427d89a4a15b1ddc8565727ae4e2692998d5e32661531eb5594c6aa6b54d44d552619252)) (q (ReplayFast.packedGroup 6 0xcb44d488870afa4554d30833307f244e44cf51559e4e55bc8aa89ad0f2a0c7c4d38fef13560fbc1f483f307f64ce49af82951352221c2e78fef13564d1c7539757134626a444385cf1fde26ac2be93d7126e64548348f851f7e20acbe84ea7811251f48988f7520763a9ca0297eaafa340ecbf54f65933e2684d30833307f244e69b5962ea7e726b4d30831f134e0cb44d4833506660fbc1fc83f307f61e549f991390afa221ca938fbf0eb23d948d597d1289650744d489370afa221ca9387591eca46ac15a93c530aa5dfc2e485cd10aa3cec843577f9e4e5dfc309867d1e8623c486853c59352221cbc8904129763c9abe8d7d1077a3df4a5d93c4a27369841fd83f9066a0ccca2583ef07e6268489c809d328a5ff4b2080ef133d3d96b5c899ea7e726a443f940521ae2684880809d27e5527e231949f24c957463eb9071214e57447b2894ca91b26a48389103206569864d69a61134e22aca4683f907f646ec9fc899eb4c30fe41fd879534c2698cb7888ab13595bc68ab891113465bc449892010c925be44cf56f193520ca4197963f2de1391e4509a229d433a847238e7ab4c7698c4d655018fe25402d31c645308969869b5899eb4bf490c7279240adfb268404e96fcb4bb26b44bb9186a373057c25991b8a6ef4ddc4d157bb935a41fcaae5a49b49226aa73ece7d2f75672ece589ac9fc34254878589784ce09b4c4b56e7adce3f827c4cf892a09696e49588fcb4b30b9c8a251b1a01e46c2cd5d9ab135946c64d4905d13aa490acbdd97b135943be4d582eb21dd695ed2b8795236259b2d2bc78b13514ace4d5808925664a3cab98ead2cbd69564cf947d3375694e4989598b4a313c417199eeb14736c46ef98a2b27b144cc9e56c989565b22d27c15f09e25c44c1150e5a1ca2f4c3488bd4b49b26a43a9906925321f7492a56cb8d62257491f549f9ca6527a758d2ed24a155c64d582e52ae23ac4b655a4b93560bac9b95a4985be4acad23d44b2445691613091f2b487048c9a254358c1e50d2d20c2b528960a02cb7c29532dd68fe171845eb45722acd155a3d8b9e68ee4438f9cb3d767ac47c5a39921624244d1803d134d68de03f9608b46b56248885a33934612b4999528da156108490c4e6b9cd658e49465159a2b22692d18c95b33a968beb6d87fb2d9555267b8954900a6074abf9c9a7094a5fcad16cf4f1eb24a62a28c63b28a168ae494878b2e0168a627a923ea27f07dc149913eb44f07dc0ca815726f56896855842510b9688e4849156b4435ddc90a96fab22b26a43bb9914b1cb2f044d18bad242a6392c7ec9a706c663f2a6fc6bb29bd687ea6c90a91ee56876100902eafb324dcbec5a1b935a1ab44bb902ea41f2684094841f241d66c631a99b0b43324ac455959ab42f1af480e5a15933e00e4092927eb4273c0448896e4b42302244cf5a0f9a8a5982d06d8031fd95796af292b0a7cb269404e93e4ab6b1ac4ada5a0ba6aa3f62d04d47d2075681e43e89b8b40b1fec4d582e9338957fe4d095ff1ee2013c7d250fd9cb643f2c73c245048e639c1bc83811ee944864d384ad1c6a38dc8905a0386ce5d2ad00c0892b5a3bfaa62c3cb05ee5312cfdc99f2aee67eacffc5d50ba64b8acfed5690c96193483059fba0324d22971d02b1ee64184971527d810a49f2c86c3df321952269be94889dff487c77f59d7830e675aa5ad061296967e625397b2b28726840919942b3ef39ac8a259f58e4640dacf9c61f0d01509e30c9426b3e30a8488b965f02b2441acf7c15f225967b63bb8feea1bf105486f59eb94ca23dac43c9a3094e621a7ddcfa90ad2568acd0d9a10fca3eeacf4d0552f8d6166437886b30b2269a7f5d6ab1fd5679e7b890552d2d6796458892b2e015a5eaa49696abe326acaf89290b3c7300ca9f8c1f28c961664cf829930b1678630f861d2319677e4d4887f0f161d749574e699cde39a494859dd9ee652ec9dd59db8336060c7f889a2b3b30f3c04981232581675e2539386a32b44144889264b20344bc766519fa9e24c045e49777180a467cc809194b3ab26b43fd92349f2b26840918f94a4cf499c4d159d380fa56aa8a5d213229567463749358a4af26a492b8a1f20b94ea63ac93a8b39f26b48309234b39b0204943557daafa48544d15587935a1adcac359cb8d6e48eace4d787070e4b22c07d3d52aee603ace3c9ad100a454a8d4c2010d6246a2bbdc9ad12ea5deace2d6db0796576ace1d03b2bb54e8610092c6a2bf124c4cf95a3135a125423d878129565346a6889a2ae7f1914ba1973f1371534e4d182a129a5568ead189a6b0bb12ccc2e89a6a1bf12c486f54e38a1a14444db585d8ef244142539792a8030ad4a259400a87f0a540fb9510a5e33f6443187872bd94656a78930117925ddc97e90e5232a2fec978943f30ba4002b17d541256d6686a1287e71f756706ce08317134e0cb43ca99a129fa26b2cd0d9c1065a0cc42e789a1133e0154cd088b1135a48743fd89a52c5e0b0c85594e324256686ce0832d0b9e267c2ea85d3135a1fecb1790ab2056668490e89a4a9c7026cb8759c1935a67043fd999eb383267cce094e313420aec02a915eb38326b44d288ab24393a964d6895b1d494a0e03e9282a9c7538c4cf5999a1124e7aa71d4e33332269c252918f239667041b1835f06ba26940fb82b32741) (ReplayFast.packedGroup 6 0x40accd189ab133e173c4d095892cea3e94091812931064dd4b81937d1cf20e3427295ea9cf326ac4d6902b32f65574c1e923b09ea269473c92d505d257ac236838908ca3dc4247966ab107174c4d685d52056668c4d596750c3e267c2e789a12b12620cac595ed2aba48ec7bf89a51cf24b547d198731ee226a485598c7126e67fcc01875925e23c1c4d3503da07a517c4cf503d93561fec752915b243a61544d293cb02be02747d1962d1352458481e815f094e123c4d6997b09ea3ac48f7503d831e40f4a88899f031e0a4c0fb886f1fb2174c38085d50df239ec752964121564becbb28795134e129c0af861f007a53dc17395cb2d724b147598fdaad73474c3bb92fb2d7248c2b20c4a702be187c0c782932462590407a99552d7206f2a88c61f03ee129c0af89ad052659dcbb290ab246259048809511037e40acccf98752b5603b40de57d9933e26b481589a12fb2658c4d597c128be26ac4d69061031e5b3c0ea861931055b3e81d89ad20c23df44d089ab071a68dc4d696cf340a576c80c9502a2b3269404e9158ab67562cc1e575b935a1fec75257d9935a40acaae97d92475540e17195fead9f13d4b949a1b2fb36154ba64f078f2e4a6ab3ac61f0ba626b42ea902b133e173c4d09589009e06fcc41958b2bda557491d8f7f134a39e496a8f70b107498c8269882aa2324c433d58ab8f2a1ddcb3bc9a7095a00f48f156b9837e1a447e64eb19d5e514a969c4f5247d5a864d3886b2d413aa64d082b51d514a9e95395cd250149668d5872b24b142ce3c590b2af27441425299ea9e17201443f878d1e1621944558f0b2f26269c3c686472e724b4c9aa875d10fe24a448091050af63ac2b9cc8ab125223d2c6cd8d923193ac64d392af0fa23ebc1b28eb0a9db3bb477488ab125253b286bc20124753c2ebc9878d1ef23bb477595890baa52ec7828f0b21ae4d54b9c598b92ea5aa4525923aa83f0a54a24828aa79b46ac15d93ccae7326844cf89a70eba21fc40288ab1252677c47a89010fa20c5c1b2910524a2472c01c9a3905d60b9c17089ab28925ce4a1f89a0ae732694b9697391eea507cb54849109ea662aa0fd41f2d71435e7758eed297626842ea899f1e163c14ac49793134e1e343ae887f100a3de486b9067063e102428988ab1252677c48087d12cee0d94882925123963a74a2498ab2d72269404e951101e659d2b5cd3cd23565ae2bc9c929100a21fcbc98f072fb22694b6795030f1a1d744ba8ee91dd65d6cad988631e0a21c443487d11e861f5c3ae887f031e066c4d193cd22ea5bd4d334f439e8648f44d2861d133e413c4d2887f100a19d43eb875d12ea1c6c4dc9091204e23748504f4390fe1d743e887d7100a218c4388975279a5bd430e871b0d0242448138f432141413e4d280bd12ea0a5482b8201257e413c2d39358b4d3080414c8e7ab4cf1c6c81390918b4e4244416575b900a21fcbc98f0b26ad3c1e455935712523c1abecd79310fe201449497d9133e540ca1f96ceafb322ac9ab8f079e164802a80d2d51fe55b3ebc996cf13414b861c394beaf27540c402887f2f26435c3c68eed1dd62194a5d8f0b133e2684494887f100a2194ac488ab0a2656644d1993d2b024b84a2191ab040250ca86bc78d115624a44328f0b11e95e4e3c6875d10fe5e4c43f90d7065a540286bc513133e21ac4d5887f0af655fc86b5793af2622ac494879b11ea3c1c3e855018af6435aa81c78d100a1754a81899f2a021934bec89a113564d54044975b017e541c90657d98eba3bb47748eeb1d9a1e74bec5a6584021ac4a2f4e7bab121bfc14556f183ee660aa1fd43f14026372d31c9ad114245e2925c9a3277e492a8ddc57d126e4102756cead1d6a116a851c93321455ff644399eca4fb267c80c927d1ee9428e44790a2a0b3092482c5381934e0c949c05945a73e41844d6505988da4162a2fc2a128bd434627a99cea10f3e547ba577f9346056c0ea9266b03307dc14a94f8aa1f543cc0c89a2b0a338ec71a96db0ff66144af14f2b8d6e62a279bcf371e564ae29e2d0e328b226929f1cf730aee4f8ac00c9a7062e6002a07d1010afa503c9184fab9f562f4c9948fff175e2eb45018bd4b3a326944c084fca33f56242ec5141862e4502c4bca0b312d65be065996eb3bb43e4cee5a138ef2684aa13ceeb284d64067d89900aae355c44d354359dde50d2aaad555233d5a5e7169696b36f3baccdb59c58ff66712cf4ce3333d13fde7fb89a89ed73dacce859b18d7a66c29d4c89d275166d622399b4ac9359244d4518f862e463acdfc7f1337d661ecc389a8a5cf07e49735631819658c2c56d8ad135156de3f995b6a57b4af44d2541d929626b2d0bc63f342d676604299d8a1bf0aa486f54df901e537acebd9d71345491e48e9246afbb10ecbee59afa15666baa0dc32f283565d63789974a89f2004a27570786625c1acc6d98d2df550164d384032701644ec89982ead535aa44d64f859c7238d4abe50699c7e38ecabe59158c3e073434053d7998a1e8c6614ea7807a4da29a3c889124e428a7f7d10533d54f7648f93dca42f485c4d04ecb9d96268289ccfa92501455643e9061339e219443491c2b4c34dd493356fd93420b0cb7e589d92526272c26c4f512ba6134ad65999a0c266627b2c4f909ee5c0a9f9c99f27e63d9439285cf34c2))) (q (q (ReplayFast.packedGroup 6 0x38c01b952ea9d31c24a7498329e9324447a45a71b4e2268405e899e9fdf269c17592552fe63fbad37d105094a23f2d38c9ad133e69c44d49a6f2b12032cc23956933fa1e2cb6d880f101a22ac494890128a226a43c59a6f13561ea43cd990131023df47df937f22555146be289a6b05b059cc165a71b4de26ac13e827904d2267c06380c334e21e0445594512c2e3dc43c091552b126194ba189a52b12191439086b112ee187c95f93a51efa22ac3c0965d0d8e532483093ff12563cfa8aad4ab13455d0ec32861f1efa1ac49a388ab0f02606c81a86452a6e24acba187050e165bac8aa89b8a8a3517c04489a330663fcca285a71933e69bcbe289a6b3d3269c208803d26dd584625284c509354a4e4d584e507ca4a4ad36d85512ea69aac20c85d10be203cb55595d85c6657283ac77720e95e6616e9798ad2726b445596a8b4df267cd3787fb1359699e04498331fe569be4d69a6f2b12032c8ff89a70966268c31d84a5220a3ac2827c7191f9569bed3780cb135a3af43fd80bd1342413c4d4826904f2031c0619a67307e667c4d2969304fa02f44d0827904d261040ab98bb30c24dec31d98190c3e403c8e5872512560b9cb7086831eea4404348803924d603849d856939ee23a74c6491cb23e60d8cb495a6f819626b405e89a1209e26a4134827934ce5624d379a6d01ca5db43c987912112584489599112b8169b613e826904f2031c06580c3017a2684d339a6f135a3af43fd904f13525624d3681571ee20b84cf45a6db06a69b431d84f511564d1cc1f9911283a269437b86bf0d7a56744b496ab10fa4b244369611225662ec9bd861f125642543415a6f935a1fecccf5a6d84fa09e4134821d044658dcc6480e305c24ec4895900f1d0662ead35c9a5201e025492f824f1cde54148d1842906920efa848c86f24f5413e3c59a3cb4cf56244d39731135961860a89860adeb1e4c7d74f0d8fb60dec4d34f3d9e7a3c327a1cf97013a540e4d087250b9e50b2b67cfbf2f593c4e7ba9375006e581a913cf27244e3c4c7bb5489a91249b2918d40b315d3f6e306924aad730aec0cd80bd05360a32b20c9ab09ea0bac99252cb87d64d54964525385ca494ad14c7fb2d69607617099eeaa2352ec87c885cab67267c4d18e351c7200dcc079788ad931054b6457c5af8a26aa94fc9a32f864a7c8829376a13b1c948d5871f1faa2692b08c2e12f8d3eb64d189a70966603c173835d24ed3a9e75389a2a7574afc79491d4abcb26842e788871e4d60f64d6889b3079644627a84f113561feccbd586b8ae21a3480d55b7915a56da7a4c7811e9145ce07a80ed26494f864d493a527c245ccc3557b1818e00ccb4b4f498c7667aa914c9a10afa222c39585af24515f6eae680892fb648bab2ec6b72cb93fe6406880f20c246b47fc59ff8f221e4c742596b8c623ac6455892b11f94816ac192052761574614d92aca17312cc88290b9134555d60c696f8b46b268c0c19332b0e70ad4c3952d5a3561c7c142575b935a5d6c37f88ab2ef55d6ebad92d52fb21bfcac486f90e02063c2e785d30baa26844cf9a35094e26b481595752672574413d945f1d6217542e989ad20561bfc4cf9a352ba209eca2f90350b9e268438086f92fb255d415a95c3094e0a6496a95892e0e00c44d49349126e40dc091996b2bda562cc01994533fe1d6491a981f33c24d447a4895931665ec424799109d633dc4909990b1efa05540b295ed2b16651481d9235303e4704bd989a726a23ac487c95e4aba3267c38086f90dfe5f642e985d50b9e2684aba818f256d65ae30c901d209a65aabd8c9a9126e00c4815818f2b5252cc88097b1294a406c7af95d1212a1a6cb035575935a40ac4d294332aba55d44bb893720c213d44d497332e0e5df4bc05a35b46a13d42e985d52756267c2e789a12eb61bfc37c8701031e26b491a957522fe41844d28f7d0c3240747b88fad0062443c95b847d2c2168d62e985d5275668d484e95b3135968d6d1a89a70b9e26848bf899f0baa174cbad97d90dfe1be438089ad2a225c4c0fb81613402685c4d4958b2bda600c9d45511935a2694caf955d126e41844d48f7d1dfd5d6e2e789a1133e0a647bf95ed0baa174cbad8f7f25aa1bfc37c83cb2076174c2ea95ed133e5444d28575b87124b5437f86f934a24eac84e942702c202244d6975b2b8660741c484f5345255d4c2a89a525960ad40fb82f522316076aed821b2e260b6cc0e9518aa230a649d5909d284e44fc0b08089135a2694a8c8977303a68a410d4eb185d23c1e1ca927ca5ab56244cf829928ba5e22752c9ad10023a9273cc0491f49620e19a966aa42310bc9085387897a130c4db56758fb240cad04da09251d642e7b8921330c95cce4d2861b2e661b2495f57d9afb226b437f95890df2173c2e985d5134240ac4cf8299321659d425386ff0ba626b42ea902b0b9e2684bec899f32161be438099a3317a267c14c89a1135a063cbc39061270e25dc0fb89a4a70f48fcb949a050c324e1ab3ad783317a26943fd906112ee186c4d59a29257e057cbe0808904366814c0e503d83aa056c0de512d85c644b29c3c9ab24c641340b086c9270e557ca3f92bf289667641718e68afb3129c28986ff0ba626b42ea902b133e173c4d0827b04ee143c285826b2b121be4380818f2fb240f42e989ad0baa) (ReplayFast.packedGroup 6 0xc4b4b5ab186d2680ad57d0612ab962bec578f72b55b02240928037020d4b76a2492dcb5574dacb1f596f857665bad54c18320ad6a9e4a889b8a953144ca5458bd915662f2d52c6470f26530ad4bc9a7007a12b4204831f23c55e1ebc387fb352e5faad51d7870ff60f141e789aaa48326a417c9240b22f063c864524186564902a9ed53d322d6a865e0921535156a7ecf19718a11713d4969908b246d6a76c2a923aadbb3bb477496dcb5370a4c912554b910e552a8c2c9770d5a22aca5c9184ae1f42ac443970e9d13268c0ac8e8904456a667248e4d24d960b6c1689a4b52f0f2c4d55839934a0254c1c925eb52b0c5ccc35a938c8a24ac48052f3b0aa4bcaaf9d5f304496a463ca91050902455a98bc6452e11464e59d89a1133e53048c955b5913656d298ad315262e53946735a8f82b64652ce1c9ab05b6670a9acc9a9110e1d64c0192aeadd324dcb7450eda9e24bf2c82d905134d3dae3eb87d51ed643b49ac4f9f925619147cf59c39c7e38e4ce189aab51b650c7ba58f5b1ea26a2d45cbc92eed6a264d58fa12bb54bde97b89a4b02b41cc8d29814b50f13c4cc1512da7e64f0a9ecc71f27b14bae4d383252c514a9e4d590d910de4a9a826cf7d209a4bac9318f7113460584896528780fe4a1ad42c95d1136458a8d8c9a91c7a38fc8d85205a4fe478c90255f3ab9a57cad41c8ab2ffd6a0615582b7136d69fe10086b7051169f6208985ab37b3b74ba599bcb4f707c4d3cc691134569de0fb9a75852a0a1abc5c9a1084a5e2ac07d27f2b06603ad39c9310f1623e279fcc1d18654ffe38e8735137153263c09a22a55b24249565093935233648ec9092a34f268439591a6a57f2f4c5ea869b0d4226e27e3cfc71eed5a6e498969ab0b7256cc2d5743883a0f24bf551558e2a1c0ac15d6db30555f461c397d0a36310848d84e818f26673ace4c9a7018644ac80f82df27cd54be43688672129514620889ab26aa1fec42f4e458d6e48fa84fc90b213d620621489b6ac772424b1d52f392ee5d32c80c2f92f7d413e382904ea7170be49c55163b0aa48fab3ac5732ce93b363c194c2a55b68e488292ad134d3a267448e8d24c9662ecc589aca303441425688fcb33b24accce4fc182724a12956d83b25594ed60b493b4b24b0b6cc925a6b89ea58dab6ecfb12db9494e1ae9252a55b4414d1c927a9ce75f54723559d9352336ca4c9318b06f1e2c9d950ef935a1af4bbd5001935a1afcce352f5a5ea438c8005617ac2e26b2823c245208d585eb0b80c3133d585eb0b90ef01b6484cc1b88b12ef61af435f96ab29d943bec1b880521de60dc402958911065674c1b880522a543be4d090ef22a553e68979738afd3268cceac15f1ca560deb0b9837087210ec895899eb06f60dc4d686bf0d7a5aacb0b88b129d943be35f86bd2c2e034c90996ab21dd5d460ae9750adbb24a4b6e58cf8842633a8d8c9a9062a46c2b8ad8552e2960dec1b80cb133d60dec1b99d4b4db056c22d50ef916253b2ceac9a1017a267a7fec78b2e7160de4d6899f2c2e22c406380c3242660dc4d497ff2c2e64447fe8d4f116209fc13c82752b1209a44d397c50ff668c4cd199d5243a456c6c789a52de243bc072976d083208748f98795087e11141249a6d239543be9809329260a2fec603930f198a031cb0b80c31162269cbe2921d182230744d290e318664c4cb7898551b3e484c695827f04fa09e413a826921de2eb4cc697e92016554ca7c89a7087e39cc22292ad20aa63ac8e58ed334d553e6594826904f209f4b0b88b1018e030c909921d134a5bc48778bad134e39748718c1117f633146de8ddf017a2ce4a7c821d201e037404480e327622d3c68a87952a1e5c04a5e8fc1117a20448008daf1a7e4602877c9a71cba53dcbf281ad096647e43ca94ec9cbb268c0af9834b06f1e2cc1b55f1935640ecaf854ed8c8a69c649588f4ac2f585c4d080bd133d585eb0b89a734e21e544d694ed062e22ac72e892b2e013976b0b89a71cba64744cf4e5dac2e269cd3894ed062644ac4cf54ed935226b4b0b89a734e21e54ac483fb110e68f47f6885d2db64d54a769837203e39748775837b3fa5ce2a76c9a9110e5624d38879507f626b442e93551fda2034b0b827d04f209a47be9061135215e4aa589a729da40ccc1b9a3d135653a47be89a7347a26ac1758fed2db6552c9df965d1d9a26944cf92ed30c251ec8b158379efa60dc9769900a2c7458c9795827935215f4c135617b4e20fecb0b573b89ea65eab0bda710f2a585c4d4973b2f0e62044cf573b9fda5ceac40d6171352562405e89a1110e41d49aa80bd1342030c13c9881135626b4b0b89a934e239143ca827d04d20224278919105c63dc47be98bb02ae5bb411394ed2ab23a0c4d19955006e532ac40da710f2a5624a7e89acac2f1914b0b899f310226acd389451065609e4134912b2e7e62044d589ad0d6269c4a28952f10fa22243ca958933923a0438495369d030cac895988701d23a02b0bc9a1017a267ab9fc0893065672645586b1339240d4438973eb10369c43ca958929fa26b2a28d845135954bed388e450f2a562490c885d1f3a5e1c9aa899f017a030c4d0952f1e921e547ce89ab243226b4a6c9780aa5f26b487f880d1d023ec4c224e819346030c4d58e4504fa09e4134832b1fe6129cc8598871d02)) (q (ReplayFast.packedGroup 6 0x62a2d54d3750379687e8c19300a5cf53c49809a212eae2ca4a6051a79812469aa89d5131ff64b9c61d51a7980a476a973d83f2f89544e14a8bfb35e66bfca3881f72a264b9c8d380bd0c62687cd548bad29e266328d3d2e703ee0a544d08b3923064c04cc69aa1175a15f41598183051656248d3878b2f4e26b2d0fdaa112623ffc9808bad23062cec39598430caa1e2c47c52e783ee0a54a1f89a11672460c980998d35422eb4395857d2fc653ccac480c7018626b4cb888872c8a484c35694510d9a4b9cb53912b13563dfcd0f99c8aa27479c9d38b3b23064c04d109329260a4c3c9868c0718222fec38f86a71652544c9ed50e5934a30448718f3ea5fb2ce48c18b29331a4bf460290e520196bced798fff26523cacd798fff26524c14d7b9ad133ca268c9d39ad133ca26a4b0b9af31ffe4ca459d9183331a6bfc604931323b651946028c0f2a366392d7bcbfb180e4c3c98999e329e26632795c9a518226c1487193131866307460494f13319444e4d28c0f23ce3cfa758c123010a041a8c9c6a71dde18d430299b6a76b1c2435393d92152562c35b89772bda22cc91d59e5b5a2585c3539111359a26aad81c2e723956b46d798fff265230ec7fd9aff29e26632d7ac2f923416bce4d49af3175a2ebc14c9af50f2a0c5c1899ad1175a2ebcd8189acb5a330ec7fd9ad135fe51c4a2599e518763fecd79947128966bfc5d68299175e02f4d549aa129e24c02cf2cb3923064c04d50818305660a2c89599e527696bd65d794f126024ca49829af5232626b4d7a8eb1175a00f45d789a92c2e67044d59113098a5f6479589a505666bdc5d697d9338226acd329536b5ef268402a9af7227e10ac7e15193b542302498793132a7e678c8ed8bfb180a1a9c5d787093152173c8c95b059822269498290e326196c0ed819b05360e2694d7d8bfb260a6bc4d7d8bfb21c630cc59494f126026884a609afd180e6c02d78daf126256c1ed8394f126016c1ed50947935fa5ddc59494c0b603304460e5afba9e24c04d5097571f456c16d829afb35fa2cecd808b3b23064c0499494651f46303ad80d18326264c04d805b05b6063024d7f953f26256c0e99494f126016c069949affa60a30249875afd8d6e0c5c3ca863b0e423f2c32d99eab5f72f047d5930518124c3c989953f33c6476c5fd8c05274e464ad7cd11117593ac6d7a94f126024ca45d68baf0c7626b47589af5175a585ca78930126524c14d7c9af535ee26b2d7ccbfb21c6301c9879313186630746089111307e26aa758c9a5181e51c435b931328ca688438f8b2929823f2c32d8eb0b5ef26a45d797571f4540f6259903cabfb22acac3546598123074a3255138b9e53064d08b3b29823e62d7ad4f126024ca49828bad175e26a4d798c3b1ff651c49878c0718122fecd5090e3261a3044d7a818303ee0a64159828b01865edcac495130a1e142c4d686ad24264ed489595fd30964b344d555fdb03a46e4a7b82e109ce26ac0ed81d72e6257f2d7ac9ad175e60448c252cd87124e2a787c0bd28e20ad49685af3863253c4d7994f126024ca498283191e1e38a461d97b130ce2f044d08b3917926884604930f2626678c8ed953f17f6301496686a70b9e1c24c5452cd975e4bf459492ccb5e73fec9809329260a38a49878c092df65ec4d505af1980e4c3aa38cc0f134a4c14986930f23ce2fec6034f0fa6024ca49828e29175a6634604930f2626476cbd898e51809507627a941cb02322ac9f5534fad562402c6dd8db03c607949a751639136458a9f0d855304146ee31f872523753fa67f493e0a49f493c4d151b7933e46dcc0892aab133269c173989923a56bae5139aeb242559f649b967ca53726a483889b912464a6a820d0410c321a0c7879470b4b31294d2c5aef9d5e118ad76cf1b1ee5471e4d396db0fea471ccfb5aeb934e0bacb14524da49a269a8fdc90523f556b604495acb5d33a4488355ebabd626aad73d77f203157ae1e595eaa3eb268cd2894d31ee14a7ea17929ea48b269c92291f526a2564ad72dae1293d64ce49b9932b2174f1cc85512d880a44b2a8dc9a100aa546a84ec6830d02440484e5ae3934a268404e82b525ee4542d70ceaf08b96b7e4d282b52b86497ad6ece3d1c6a0a5488b808303ee47caba4c9a1017a0ad4ba45adb91de67fad3ac87110b94f362bd93cd133e02f4d3a5ad9934202f4ae75ad78b9e5ff2c98c9a305ca12b4c9855f58dfe57d28aac6a70e0a4552a58c20103ee52c44d253a98eee20349d4577181125dc2d6ac9a906d2490a727ce4f1cb242ead69d6db1359401e4d080bd2032431a918cf730c0a48c2c3fd43b30fe5394803569588320aa4b4a5a4b93561044d25596192566582bcad795349165c64d085c90b5250b28d3c9a11106469acf3cf71006a679a9d6c9a9204e40cc49b857527593dae4d28f6b32e241c2d68d32929e24c02d67d617330154ae4cf808908220a54a955611862e066cb08521b9c6238bc90d5acd935a668c53396a6b59740ac4d65ac98a265b5a89bc089226d6b1e83f923ab58b144cabf5ac393463bb4774891b0ad2492ad60d0cb1fbe59a47c75abfa01e5fc2d5ec91f12062402d5dc6ed04962692d5ccd3d107634fad5bccdb13524c5498c98772aa5688e3ca83153446269ad5ac12500960482d59c1ff03fa5a5e8958f71243e) (q (ReplayFast.packedGroup 6 0xa32d5fda0306e2445ac47d719356d680ed01988eb5f3481ca4a4fdb8ad23f6a7e9c0551fa55e5643f880710b152be60798d0b23f42ac2129218a1a726dcba590d2a34f118c50a845eb1cb3064cbb55dd8ff65772c13c9a10b9e609a8c1d1832eee61ecb90928aaf53687c5e4987b35422ebc94553d7a5f2635c90a8baeb53f4c24d4f4f0fa3ba66f4987953f1e1d4136359904c9f33687c7cc587d99fe61f28ceccff233961e667f9878a62b33f48ce56bfad7e4c5297ed6bf19d1554eaa99314ac6b554c674500b9862402ac58cc3131613eae7d58c06a8cb3eac60453059f564c12994d329180d66f69948c08a3bb4ca4982550faa1e477297cd50f180953c6a7892f8a60353c49805183a3064be28a0d141134d3b4e76999bca5eb144c9e899809e27060c7895555aaaa4bd2bedcee92fb54d667799358a7c75c149f154279de6509ab7dc62d0e2e1c1c381572f894e5cbad51c80535456b161969ac4b4470cb4d1154e98ff65cb2bc3c8052f0d44b61c3912cb46368c44d65047a08e2692b48d69129d15b2eb6589acac83257cb20545188125142d21da43133d427e450909ea4230afc908505989ce4162afbc9652bed3a967788ea4b13b2264c4e5873b0e62682b64c2a32d9139ee1008e7aaf630c64bd850b9894a42e2d14da29135950d67799434b46f0e2cd1b5851900a61429f2d85527c966de35c99b69fef3fdca2355fdabfa26b2bd2d7a51359681e0698325034643ea90dc3912435435e45890d6ab6f1dfcadb518fa31e269ac13d82713413f6e4d187091fb551c62e786b1206a51c49a39a06a8e326e4c55c869210543fe3c090feb60b6c144d298ab1672460c980932928e2303cb7d9a73198a1e04a5556fb975e5beca329311201658d497e937917816c16c5589a134e633144558781360a4f5cd398cc50f0222acbd489a305326394bd489a3053200f48d3841127ae063c256914f2aee647c4d184ad031e00f4d398cc50196585c75e81f7011252bc9b498ef07125e52c72d1570f566394ac480cb297a43cc407963cb1cb1e04a7690c90c926112d82c9a9360a470432286310c82191c3cf98e520c24b22bd4da73198a1e04a5551a7a7ae69cc6628781115662ac59c9183134226ac3fd886b259252f48d38409135621ac3c087fb297a00f414c97a90f4e455cd49993ca34f268cd799757234d4f5ed398cc50f0222acc5589a127ae22acc5589a134e6331424b849135f226acd5f96db101a203c7da9339360a4e2c9a586b31efa3bacd398cc531562684d7c89ab357e4ce4407880d2db6124424b8a0111562ce48c1930126524e2c8959111331a679c61d8bc117926884d7f8fbd2e324b9c918914d23e94d2e8308f7929b264747b853d7b5e6455c4d193d70f4e1eac01e829923824d2c3c091570f56414c3c091570f5e6a94d79991d12061eac48689a309720fe4c8d8f7f32121904c225909a0c24b241fa850d0a223a14ba094bb1ee626ac91a88651ef60bac4a995d9110e222443e990913720f347c489a8b237032c208991d13460a6401e82eb32360d74c07818d27dd414e964880d101e58f29a5c9ab12be1fec9a592cb297a414a8e0c9a91262591abd4d0532f516c166628781135242cc2be888712624f5c94b5abfb4e63314c5589a135f2124424b847f0912144c3c088ab25921eb4d529abf34e633143c08f7f360a44aca55991cb60b69cc66287810a2662ac4d092c90f3e6be44d58411092211fc50088ab1672460c8888c3b331a00f414c9583360a48d48e0815b323224acb235abfae8248d489e91c102c23a2cd5f864120396afe4d582eb082242f4a5d89a9243242acb209649010a6afc7ba5af98a26658cba35a9fa61e6a7ad82d30126521ab4a7a9b0517823ef45e4971934424b9ac8cd0491356104418b998d095a00f480782eb068d4446cd189ab13425d5c88889a2b23f0c5c4d184ad323e64c6ac18e57326264629d9c779276563964d18299115669cc662993d126248043248e5ca34f6634c8bc299322d663661d930126522eb4cc69aff1f7a5c648d398e50566066c96858ab915662aa787d7191f796a7ed4f8fbcb5e718c4a6058abb1565f143fd96a4a9832444a6058aba9e262acc6e89a50d5a303c61d829535e602f498093291e1e3ef4b8c94653542415c8249a4b2db65aeac55daf334e633147d394f131564c049948c3b287e063c0cd947131ca6a84d7c8fbcb1572444a605af9a34e5c62a60c78111ed6bced7994f12df56bced798c3b175e3ffc9949a73198a6bfc6048fbd2e32444ca1f80bd056a4b443249844a5cf3024a9f5af3b5e6268c01e9954b5e769ccd798cc4a62710acd715af38c8a6112d39da7335e6268c01e9954b5e76bcc9898ffb187626b43228ffca62769cc5d78fff26526bfca7896fab4e769cc99494f12601544e4d28c1121c64c32d39daf3260a69cc5fd9513360a3fec9898c3b21ca302497389acb4e7301c9878ffb262630eccf19a7329e266345d680cb21ca4444c1f89aab4e730ec87289ad34e626b414a94c1135a0a5459d8b390b9e221c05e945129e24c04cc69aa1175a6be40c789ab347a5cdcc55937529ed53068c19301331a6884d508bad033600f425697d9165253047cc88872caa585ca289111135668f4c55815f355169cea78863b0d6e66345d6983734e622dc45c865b2bda) (ReplayFast.packedGroup 6 0x3dc490999f8a4af1e0427882e90b9e53f44cf9a052ba64642988c99f323609ec9889617066247d413584f12ea2398417b8f8727ea173c4d68a010a16143c89b9a0529a602248f9824324ae0bdc1988e290b9e1314ce080532f6257ac8d096c1134d495e392862d24ae44040288e412036568ca4a928d2bca51c404484bb20864a02a38d4712b19495e198850b0a1e58ac4d3928d2432221c8d092570976680aa38dad534054c464cf991b135a2804bab94d2b237585c9fa991b262208041018a0b040a487c4d69acd13563fccd1385cf2eae268c45594712a11689e4d080511fa95a1e0b0955ea8e31e049a386b10c8a54dcd5e87050e1651c2a84d9e9133d4c46c8d89ad0d624c44b0b991b2a125a1c21d9a270c8a068449598bb0c3e39c47be89ad0d626a6c35896172eae4ed44d09225041e6b7cd0c9a852ace269ad4dc9a311560a4cd4d975b13425bacce786cb223d4c46d6689aaad0f26b43589acd135667347f95509aa12646c4d69687133d54260d194d3133d5a1e7168e292c5e5d5c4d0591ba7ea26b44cf991b2d0e267c9fa89ad32366864a845687af8a68644d35767aece520ab78c9a108566b62a84c99f052a26b40fb9617134e0c5c2529509134e129418b93f5135a1fec4cf9add052a07dcb0b85cf2de2585c4cf82952f9a4fd44d6991b0c5a1c94c3585cf17f64c049949aa133c64c2498790e3180648545e09687175a43b4c45997726223314aa989a7094a0c5c8f487fb03ee353c35f86bd0d6e68346088cdb31a25f5cbb39923199a511c671919d246206840d182712ac6267c14a81f705ce0b84aa0807d302651f4b55976caac7472c1b1835d222e604c9cc807d0c3e3dc47bf90891256558a918c9a7094a0c5c3fd82952f9a07dc14688ab12560aac15b920b22164c7c91889a7094a0c5c27a84e709e213b4b548ddf1a2a54146958d1f239634d4698844b08aa351c6a18dad1b1e5a7c99396611b3e57ec9959ac0a46348c4b55976cade36444b78900f23960b9c17099bb2fee47d401c9355081e10647ec928324263dc4aa098bb1ce20a341149106aa132684215809d056a6b6486081272cbe139c27699110d6e6c0c88c981309f203c40769508b607269c1ae9b02acbf269cd6e829503ee5bc4b2f900f36054a0e4cf829503ee01f494191f31c966034b0c5687ac2e267c14a97cd27ea26b4c8d862d03ee063c253910928be6a6cb4389ab134246ac15582b70ff6173c8f0892b2d2a517c4d587fb2e8d5a564d394f70d2219fc84e85770c325a5427699112a0a1afc9a98feaad2b269c01e92d722120a540fb92312d2a66ec2079602b23707dcb0b89a332aa517cd4d803d135626844d387fb2e8d5a1e0c7829305196a6e0c79a9ab39b026c1c599cca7eb4fd4d62899ea7eb4fd4b0b85132d0e268c0c7991b065a26ac4cf82992f3a5e0c437886b134e59dc01e980eaf3b4adc4d05783ad0e268c4cf8299135a4fd4b0b832d0a2626ac3fd88ab031e646c0fb99592f06057ca69995526d639749c28e5324263ea4495849b0c8a5a94bce98cb35ba4d44cbe90d9249a3cc47ac91df1f8d4fd6b4389a3327a267ac84c09509ee094c92f597d89ea256c972997d28a5522e128846f29155a1e4cf96870812269cd0c89acb583364c6d2948f1b4636c4d605687ad0e0cb428980cb25ea0a548645687b2365a1cc8489ab135a144c19696170ff64fd497a99811156126c9fd9a1903ee13044d396a5133e3d2cc2f939d24626b747e482ab09ce6184b6c82e72fed4fd69fa899ea5af269c1ae91d385ce474a9fac9ad081268644d35687935a686421c843b2d0e4fd496b952d24253d2e4d39529069e58aaa96c9a7133e0a54a9653f5a7ea26b4c8489ab065a144c21c843b2d0e1fec4588f4b25ea66047e48f89109621ac433886d134e267cb159393220224ac31881f720f6524c8298905277a4334d5392389f133e2414a899e9f13144cc8489ab116210e421d9687065a3d2c97a8f8903ee4fd44d6991b051a4e1486482b70c5a4b6c289843908765a1c1968f4b25ea4f0449593f5270a432431685cf03ee0a3415b9223321226ac4588f8933023f247bc95cd135a1fecc8d90891eba267c9048f270a2610e421d9687065a66047e480332f16269a793d2792202406ca498f270d1e2224c7589ab248e481c86e58eba462110493d52db9f96644496d899f2f1663aa7c4c217334643227a5c99f0812269cbc5da1913593d767aa893f1eb94fd6289843908765a1c9fa8421065a3f241fe978b24264b5c078899e9ebb3d747a592a8b2136b144cf53f58842268404e805127e9646e25389a3094a269cd0c89aca4131c943169208a0a746ac3928280a3eb068ca67572190de10249645283933e0a549415135a26a639c4d34e799342049473c587ba25e5c02a78d4f12eee61ecb9090eca29b00e49d858ebb5ba0a54c7589a6a4636b7414a89a72ba263aeb7898eb201e0b9c9d88039337552be488996aaff35fe4abe98d0b58f25dcd6358b1b1165e7cc5890e3295d4b9e20293729f7b5ddca739182a0f341e4cc557d1884238e417b97d0b5ff470c853923eb5ab26a417b9ad4b443060cbdb571389e25c4aae5c9ab070e532ad19da331d0e572acf3d1cb08aa116410e598da87e2692888c0550cf5558e32195629fb7268c48d8fdaa6974d448d7538bac2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26b481a9a1b12b25232813d02713515dae9aa9a24a9035204bb59758a33b21f4434885cacbf54149d856a1807a3ea4d1c96a0b4c3111421e9a60af0b108418a9784b25b24acc965315a62a597c8ce515da2ba6ae4c9450998c8a4262813d0272fda3ddac94d9292d79631618d98c4adbb5b744d6593b99b226a4c9d9966adbb5b744cf55e3812a0f3caf156ddadba568ca4a89a31f461ac438485cf2a6d52564559495133e568cbff9626b18b00f425982e1318946c617b91b0a92b22accd189aaab4726a43c588ab29d95d8e3ca877933d163ce8199015215663ca760c42f20854e9e3c5990eadbb2694b6e899f11564e9c7609586a013191480456dd934a5fa44d588ab133e268cb6e97ff2c4d4286d699234adbb26944d495fd11563ff4b6e864b20c140f614c803d20793a6677a975ca91326ac4d1803d29114e364d1938d27a9413e358904eb15721f4c554ec18c7622ac4078ffd13523e8c4d294b92d5624acb805501984e6aec612573d9c7e38f4a4c4ef59dea3bdcb9e4efb9df63bf4b9e54c39c6a38dca4c5967b0da659c97e52eda6aa426aab5c07f30615cfe4d689772d955d66bac957ca68326ac68b90c5268157de43895f6ac4f269c01e841105d667a450d9824af2b174cbca5257a0c2216ac45d88b1f9561fec3f8d1e9f7b2f247de57db98225f6c4d25173934e0c541b1914ca8db42ac443946c9e133c2442e51338c3e47dad42d43b2339669e49490e91201665631d9994a9df64eca7752fd999a4bf2c3dc92930f55f6ec6b97daa49f635cc4558e598066392bf4c7fb2e594bf697e97e8aecf6344bb34ec9a0564872b48d339339961a618f840326e146868f493cea703269c175938123413c2678487c11fb21efc407897720c240acc3456cb935a226cb655161a6aa1014431511bb0aa446c8b058fdae3e4a0cc7e52219162192424a88f49d53268c7b893c729a5546e88284a722ad61f63fd894ca8cf269460786ad28cd63e64d28c1121c663e2a77d86d29de61f2cbed0e32c655f6e60c8fcba1c65e7a8e9c9a7094a474ab16c2eb068d634e85584252ec93aae4cf81231d553f568f28d2b1a6156f685d95bd21b53f964d184a72efd677e49499dea13b1e5485583ef10b14a0e3ca935507d2216ab1acccd2c6944468809110aee7268415d9772b213269480799092a094b9e97389aaa10342044dc549d8c5a52728cdcccf2335423e4bb908eade3407c89a599788225902bdcc38b2f71494e92989a69d233a44ccb56f3924e5bcab26c28b14020a1ab39c4f924215da64d184a71ca55cf6b9e9769134e47a44d45499a93259ccb2653f5934e3dd4807914ca62353c4d508baea29b10248a657a997825ea2bf4d86d30fa597ea728ce2ab9f268421395ceb39b5ec47b859d593460a4ccea591bb236280413599cd134e1294b2f97e932362804b0b99cd134e0c5cb2f94cf06c638e471b8e35094a4c444d59963333e09ec13b826b0a16143c9fa99c10c5a267cb7880392fee472c2e7872526aa103c1708fd92506484c7b898bb02ae187cb7091012c3224ac25d909d2e96434c3488fe49f6f268404e8fb6acbf267cc8d89ad262226accb1999f339a269c18b84a504f609dc1358a012c2e6c0cd6e8e5d2cbe445c7ba98133382644403e86f70d6e4e6430f81652dc244047ea962b0aee3dc47bf9088b39b26b4ce6899f323626b498889ab32c6667c9fa886b2bea644413d826b1402129c0af95ab31a6394cb1680372de21c9431681bd0b9e4b247e581ef2432195c80d9a170bc65f6c87c58d3b2364c444d59963333e26b49fa886b2bea6444c69899f04f6674ccbd82770a16143cb0b911705ee6ac4cbe8485091e484cae485cf344d6736d0c89a2b2fb057c253997d23dd4c46c8d827b04ee585c9889a27339a4c444d0809d323609ec500961708766184a8d89a7062e12944cf9b031d516736ce68ff2b4233e8427b948aaa37546cc8d8a0104d609ec98889a1013a09dcb0b8fd500966844d66843b30c240ec86089ad2442646c500827b26222684215809d2c2e546c21d9861135a267c75482f72d225e1cc0f5691b236280413d843b30c2585c98889a1013a26b413b826b2a366844316899f1d520ba48608127241e4ed4b48850b0a1e6814c1e99f91d920584738924f2e9a1a4427b956d292e12ec23399a69d933b2427b9a8522653b26764925ea443268c25381552442267c4d0809d1d5245cc07a80ed05d260c4c0f51739342027475482e922e53b2622e845f1d92525a899d49708b96846d089832aa374c44c8d82772c2e3f54880951b344e5ac44d6827b14021bdc37e91331ee2484cc5d861f125619ea988d311323609ecb0b9257323626b42e7827b04d6589cb9f86b12ad55cfeb9f899ea4af67347f95627ac4e269cc8e899eac4f4c449fa85cf323626b413d827704d62804285850f2c2e589c92b92ed251a486443e8889298654047be899f2e7e1ac4c1e981f32f63b04c8d89ad04d609ecb0b93112a02267cb9f86b10b9e55aa760c9591346621c253815530ca3ea43c09265293e41ac30f885b012a021476091b71d3204cc4db84f7321211c4bdf958712ee3efc45990a127c624942d494252ec55406a80899ea987673490952ed901a203cb5899cd1ee25e04a6c8f7d21f2268c253815524424f2497694c2a4af4fd492b89aca343) (ReplayFast.packedGroup 6 0x484c04792c12eb25dccc288ec5136e3e4c82759a7a59a673294cc9a92532296c80a5611ac22669c4d589ad0ff660f2cd3d6112dba669cc8d89a92cca5b74cd389ad0d6259ccb08889b323626a44cf89a331564db2b39c9ad0d62267cd6696732dba669c4d69611307a203440796cb12ba1ac48b1850b0a1e09ec135991b1352267cb0b981b0e121834044891b277e492cb6e8513135a60f4407880d277e0224306991b13521ddcafb96172db609ecb65896f12d21ac4d66973f12ba458c13597d927da5d4c4438719233a5564bf4929aaea72684d71809d2ea664849769a24a497492c7ed94872e3a187c9799a431341606ec8d89a90eee26b4b6d93392c2e066c4d18fe532d2129cbec981b20763e547ba82e9340a113422b84e52abe49947b8970305ea613c75b9274ace75f144d35a438b9e4e8abf4c8c52e393e56c948f94b34f2694b9f9611ac22267c2e789a12dba669c4d398c7094a5fa41599617013a483c73c97d9134617542e989ad0d6240acd6689ab267210441759a4327c259ccb6d958b28f656d48c996af228644cab39d6dd2c22267c4d686b1359a26acd2193e1334e269c17584112fd24ce42e789a1318e12941599617013a483c73c9673033665ecc0f913d332e5d3c0428f752286119c2369410b487669c4d389ad0d625844d6689ab05d6267c20897e92672174c2ea902b2dba12942e782b32c2e39e4bec89a3134209ac13d9a43353a5b6cac595b5232644ccb575a9d934e0bac81584a5303e5574d4e9145287a47da899d715226550f60b4901eb34f5b74bf4991b13521ddcb0897d9134617542e999a6b253221ccf689ab27465b04a3d5611935a1ac4b0896dd135a1ac4bf4991b135264a4443899f287a269c1759acd28a24642b08dacd13554db6b0b96dd26da0814d6689ab26da080cbf6543dadba5fa4c8d89a9135a49844cf89ad2dba5fa4c8d89a93252221ccf689ab27465b04a3d943d2c22428c35896170336268c7f284a71e264f4c272981f101e2034d3a89a326da129c9f0819b27024fcc211841b2f325c0cca5944ab4eb69d4827543d935a267c3589acd287a5f144d3543da87a64a44d696dd2fd2646c4d490a30a26221c3588f910eee4864aac954b101a418481593ed0c0a66c481a871920e219dc819543d933e5fa4b6e89ad0d626b344d593393252646c4d490a30a2609ec44389a3287a1ddc90c9a752a962034827c6451156413c7d85929935a1ac4c949acd135564a6b6e899f32524f84bf489a1225a584499c82b3013a585c9078e79135a1ac4d6690df3572269c20882eb318e4e1cb568085079e42acc188858a70f450c9c384c330414e1e4cf89a12dba64a44d697e92c22437c9f09ab9134e631c20884a50d626b3499c82b3013a585c9078e790336450c9118291304212f49c38fa109ee522c2728f75340a3b2ab39c4c32ce5608625293390336126c455901f02d26184979903b30425cacaec5143934e0bac25282b30336080ca25901f2f7222ac80195b9228613d42728167343649749c353e1894613ac20a95d0b5735b74bf4991b135249844d650dfadba1ac4d6689a103364ce4159809d2c2e483c73c89a31fca129c9b6829921be40ec1018f952fda51fcd5c9a052db613d427293e11eca075cb81938724214f864d1960700623dc417a93e1078164a64d69929101a671440793bf2db6267cb6e97e913420accb0b8e790d626b3413d826b323626a4d5e89ad338a5b74bf4991b24c226a2d5ec9a7094a10441759a432b6a13d4d5e816725e66082d5ecf75302e125c3c58eb31fdd50f6c0d97ecb2535fa4b6e89ad0d6226844cf96170a1e142c13d826b0a264ce4c8d89a903363f64c0f935534863b2c23f96dc9d972684765909d323e56e2765c9a1242e3b2cc9490192e9e6184a1e592985d2575423259c5933e5b74bf489a10566585c04e920f0a1e142c4d686b1359a09ec1359339323626a40cd89a31fca129cc0d97ed0eee3e54a3f82e935725b6cce284e52e06581c0188f71092e5e62d5cc2e91342607cc8f95eb242e6ae2bf6d7ed134d4976ba7824d2e2a4972adad74f29955fa6bf489ad276a2692bf4d6dd0336267c7f297e91356268c14c9969207626b44d289772b6a26b44d299292dba268cd5e9a572fb2570c8ce996cab875b74b0b89ad1346268415d95c332522694bec9758ab6b269ccf495b5323a1044175956b203d570e4d095c31fa56af6b6e819b133e3f94bf489ab13460a64cb4903b135a26944bb9abd2dba26b44d299292ed6268cbec8781233a65b2d5ec9a72b6a67a4c8e84112db6407c03f909ab2db1ac432288ab32da4d1c8279abd12b26bfabb5c9ad134a5b7413b89a332525f64b0b97591342570c7e94f9593423e54bb59a42aeb326a43bb99f50d621914455996d22aa6af481a89592eb2470c88188691e1164a6b6e97e9134a267c0cd8fe513460a64cb49928afd32694bf489aca8235044a1b56118f021e2c4d3961113514e061c393f3297d62ae49486452c753ec635887811f6262acd5e9afeaa274c14a8953a3a6aa101483a53cf9986269c4d48cd923b24f3aadac9ab082200f435895b505d64e8c9b79325063a01fc9c0592993561014c9495caa1273334849529f8fb24a7abf6d01f33d164a627a996cb34f18ec48899a6b5735b6cbdc981f087667e2bacc9a90eee)) (q (ReplayFast.packedGroup 6 0x214c407880d2c79563e372958ea9af26ac04294cd29ae51eaaecd19522ad535ea6b97b8a91326b44d294e913522694a4495d9134e1de48ec8cc3135a25dc4558cd90d5a479c607993b32820a640c19479187626ac68b923f22f25e94b9584f51b1e61749f69a051a564314a5c8baf32d25dfc7ff8f75299640ec8ee8f8326aa1014aed8ffb1a9e53c498c99bd216e444c98e971925d24f3ca11969f325652244d689a912522694aec89a70ef252e4bef89a9134a1ab4443872b29355f7e5d797deb257635cc9590931a3e34c4b318d932872523c8189351134e36b4861844f253d40c6c518d9f1b45628eafd98a2a97326b44558911297157664d694e9328200f44d6897711561ab44d58411247e5cac27a95d920620e74c2e903d2c5a39acd1a9115297152264d489ad134a1ab4c9d99410532060c3ca88ab12ee24a4c3e923f2f4a5cac27a985d101e2034d029489135a22ac4bb97a5101a203c4948795328264ecb8094b9235a125c32e94432cf22682a44d4892efe3c4c4d38f832c7a125ca2189a1110e59d2d31d91d2a3d6506c9d89a3328222c4d318fbb33fe07dca30892b2e013eee4d69a6312be65044589a1b134951862489460b0fb257c356897730f9698ed3197c5134d5a461749190b28365044d189ad32765a444558fbb0ff64124a7497a504022694c2a82b32c425fd47d19747134e56d4262850b0a1e125c23f9b03318226b43fd94e9134a3e8cba389a711564124100993b05665884cff92cb2f4a412cb6190bd26ae53d49c894eb05224954c169908b183661cc6057f5b2823eec4d6993b29d2269415987fb13525b0c96855b5935a22accff89a312565c02accd1ad2b313eee4d688ab13465f14ad089a6a327203440797811dd6464ad31c9ad115656844d152cd935a203c40691ad2db626acbd8841105d64b3418b84a52fe2698c4d28fa326725e047dd85770b9a5bd2966c9ad135622ac9668f7d27d64182bf8c3632fe1698e4d688ab0d5a25dcd3197292b6960b6c1697f508c14d5e443935711561d64462903f217946c64d080bd20325dcab48d6913276032cca082b325a15a464d689a50d5a5a444af87fb32f55a464d688ab2d2226ac8d89ac5134e6bcc4d151b1935a22ac4d49691134e694c4d1565d8a265c02a5cd185297224a4774863d269d669e4d68979334d3fe631b8ff8ad2326b4455993b3282268cb48965d23622694cff81f72fc624acb805691b276268c4d689a92f8a257c3fd90492aa208044d297e32d2146c64d686ad2091597618a97b1081226b44d5965d05d60e1cd62995d343268ac966917323623dd49bd9a1b230a13d431e879333ee67aa9bdc151134a512c9bd5691a3fa412cb48565d93560e1ca3d59a7b34e26b2d48da9124ed5a4689789312e01669e40297a4b28326b445599410336268ccff892b2e016506ca097c5134d4b364d69a2b13524b34cd3969100fe2694ccb86ad29b940feba0903ea7db26b440288ab331565060ce819b134624443c099ea9fd359a47c7542d8e5650b2b3ad6751fd26502a9cc46724e13fa67f489a4acf352e4b3c94bb2a714a2684a8686b56b10ac04e9ab4ade71cc444496f2ab2b53ecb339594a08726ac7d090432511415e05e9056aa7315e4b7a50b18bc6179c85854e7a9ce53c28cbcdbd232d42464d189a7323a269c01e84b321214d5e2e69356a123269cac480c32256217c82a82e12121464e33c99dcac230d7c2078346acf721b4389967aaeef1e54b8059f79216244488299f6ab9f268405f95ceb4c369844d1593badba26b435899c6a9cf539cd454ef59a623bd4b2d4f99a306539c7cc57b387320e5cbd9532d9b3e4cbad5fcd93357d42d66a190b4a6874d0c6d95439a872369aafdd5fb26596afeafd8da6b1e734dc6a453219a6a4c82986cd351a9147768ee930ca60b4c14986530fa60a4c3a984d309261d4bfe6ef92fea197377c86556699bbe59a2917d5cd245d4f3631793ccb34f4154cd35a09b41226aaa22d44531e53b2676489acb58f6b1c4d65079a0f226b2769ced91da546168c289ac9e273c4c4d1503d830640f2b3ad6751351694e3189a52b5636ac4d5f57d19c7e5f428a6d14d134d4d667789358ad73142cb5c54279dde509a9f0c50b27c146c68d889a8a3eb0cc48fa58d9b1b22692a87d2f92a1d4b3618992cc9d4b3bb475257b19c525ec2cdbceef336d53bea77993aa5f353c497c5421a8423dc2d30c2e934c13e667cc9776b59b42dc98f562d896658b2849c9a71986424acefd9df13515b764d686b12dba6b344d556ddadba5844513899f23264ce490992eb135a5b748c9991b13524984a9c52eb934e0bac9755193935a54e44d29193133e5844b6e96170e121ac44589a1b2b0e203c40690612b164efc9f68f792cba46ac90989a100fe0264ccb8fd3134e49844d45539935a1ac4b0896dd359a267ca9c95ff2672268c14c97d90336289c21d8fe5323665a490997ed1352557c44393a308865b04a6555ff933e54e499c89ad2dba268cbec9611134202f415989a30532066c51384390876484caff966b242e557cd73909d08866812a9cc9a3133e0a644d686b1359a5b74bec96111162066c4d29a1b12ee561c27a89592e56203c40695eb2c2e289c7f2996928ea522481d94cb010a269caed840d080a1054222953924ce557c07a81db03ae) (ReplayFast.packedGroup 6 0x48e2d26c9a9126215f44458753349a1e54a534e51a5ee3dd2a02c32128096be6345868f35f147f640191fc9f333e649885367934645fc1499366b44f689c4d05079935a22ac83c4e579cae3942968c15b293d60e669590c52845532645094c8a68334ac9a054c3935a530c91d5587ab0e26b2acfc9093525415640199aaa987298c91b573dae7a530a7d9c5131f65669e4d68f01334d6abed5789aca07b26b4c088977308a22ac32090612f494fde97c8c189f0347ac59c5079935a6114320864720f14c1e3209306a1d326942d386e1257956deadb8fb521d152d6b84864729695b367da9708a8d74314aa650e78386439ad5ddabb28d552064d2872b32c14f2e4d282b303ee4f2a9e2c61f31b1530ea6199912c9d54960ab81fd2529394672893d4a8ff34c4a3f526f8526060c937550fad8e5a3aa78cbfb175a53c460189a32a1e3fd4a9258b180a65122a92d79f2a4a2fecc58979f278a52027fcc9111ff253028bdcd312986596a74cce9922f5689e0699a26ad531fd4b545203b236269298ac9a50d6e269438f94329fef269c252831705ce0d7492a4e679cce3dd2cbbcbfb26024ca498899e3181e300c60c89a513462f045d790ed32ee336cbeb9957199a338c7fb9314a3d7192432291eaa0b30f6482c50e9a1d2480aaaeceef0d725572cadc9a50e561874839857132b550ee8bf8ff29df73accc0b58bf92a262fabfccfb52da943be9419276a00322ac80094ed21de5aaac14c4b3220a60a27e2c64120c14576885915d1f89540686295011355627e5fd9477313e5404bfc595797f64c446018bc113462ebc87699569fef3fdc77d943aaa035404b668f809df75cf477d93f6b11746eccc9595f926e657ac68d85522b546d64d281f7236951fe6cf8d8f300a52448bd96631b6a364c6c78d9f22f651faa2cc9370c3a41caa51c93729455b9648596e4a9eb2284a7a500b934a43548058eed2911402e4d296e921aa3ed2c51cdb5314565decbb95252015561e44d9586b0d30e1c2899868a01765dc80594591e8e63429b3d3671ee141ee49888a10f16242c83d4fcbb2ae3f2cc4594d52a1d53d6485863111f961264d498491341650635d907f29131d64a444fb385263ecaa44d02b211f24dc8474fcb9f96655acfbc9ab08060fd41fc99f6a35f187449b857d0e5641cac9dd02b32b5655e6078c19134a5e7ccab98b0a6234c0498852cf935a203496755e9b00a598caf457b7935a22acbdb89ad32761fec4af91af29120accca08299030667fc82481f724725544a7a8e7b30aa02f40618ebd297a3e744d089a726aa00f481e90552b3e60e40b492d0a0ab269c259900f304a4ec4173905526ea05540de52d185f244aac9dc9ad115646bca44993b25a25d24ca089ab2c4e0acc14c8183135a4ce404a96970516031ca6b96db30a23fc4a3d84f909ee103420a80e93109535eb4b9489235e26acca0962725a25d243c082b3135a535cbd2816930aa25dcacf5697a9124b444d591af3282589cba493390f0226b410194d72d2e203c406963ca5a326b445597b7235e65044d596270f02522414c8183135a4b4405e80c7018656244d0961d251a203c4068ff132d2675cb1e5969b2d25b6cac4962728ea40ec17b82e9340a5e1cba184e509d642ac21490832e064d549ea80e330614a36a4491af2f6e4b44ac499411356589c4d680bd1342587406180c70f020a640c197a5299a4a3490c98552b4265a4c66816904066194d309190b19b1e040c197b91fe65314c6693752bb13fc6406880f0f0224447f891ad23262402968d941327652240c182b325a15a5eb589696a35f650414c8183135a26a445591af0ff65b0c82451af935a22ac4d499410532060c4d591af010a0f3cccb91af135226b4bbf80bd2b1264a44d0577fa91264ec159994103064b42ccbc9a708220bacccb947b30624284b61d6c329e946be8d797c5134d46be4d59941135a26a4c2e892911560a640c191af017a5624b6189a12746203c406959932d25dfca3a903b05d268ba8d7d93b29126504159818325a157a66da8d9328ff368cc5155d982b657629c6cfb530895edea44993b3282060cbdb5489934a26b44bb88ab29121ab4ca0829930fa48fcbd2972b135613d4b13880d0f024e34a3f8085079e51ecaf495db26a20b8c8d7947901d244ac7be815534ba4ddc8828f032e5d51e64d29489328226b4455987d1356589ca3c938d28fe021435689772e5648fc27a83cf2bd2576c9a891af05c657ac71d91b12f4a203440792cd098a5bccca784972f5a1cac0e48fb5335e5ccca88594fb276653ab79d941094e52244d289ad115661f44d5962728f24e34a3f80850d5a25dcb95923f09ea0f3caf495db26a246bcaf58e3b23625bcc3c097a5101a203c4ac829903064f549338fa92f86637c0b099a111d666dcd2e94bb2a225bd433b90b0a59b2694a449941135a22acc3e89ab2c4e25dc3c097a5101a203cb1e51af922246bc8c2547fa91265044d688ab134a61f44d596270f021ab44bb972b247e13d4af58299030651fca449941135a22ac4d2987d1356589c3c094aaa8ff51fca8d977ea71b5224ca089ad11562694c3e89ab2c4e1e044bb97a5101a203c356972b247e13d4af58299030600f42089997271a01fc9668ff124263de48c25479935a2694455897730fa52244d597a5358a))) (q (q (ReplayFast.packedGroup 6 0x673e6a78cc3135a269c3c098e11a2e30ecbdb8bc1341e68645d7928b2f522ca497c971929aa5c248cb90612f4a25dc49590cd12d24b244388869257e5f6c97e98392d3e363c8628d2b28ca3fecaa999a925d23044a6689a3031e546c14c90cb339e3f7c10095e119b659548958155310e367cbb480df300a2d3c802987f1a62598c9a09320a2db5354af197092d62269c4d69a191346063c8cb87812a360a64c70933920c253348b684f52bd66afca6299172b66124496894caa2db353c66189ad134e1e04c708d1718765edc5e09a0f34322ebc94597a916524be4b8c94d52e12465c83097a512ee24ac8668969259221c443492bf2fb64bf4c1c969f1b1e431469594651ff6554ccd492e92bc6268ca8d93392196673c7ef8201298a45b4bd78cdaaa7b26a4a9e91c10afa221caa587590fae1f54bcb890d0f426a948975513935a1e04c708d1734322ebc49590cd1a56353c5e0903d308a4c7cc0891572a26190466d9061121a3fecbd292c92622539c876896910d21e6ca9f92bf19e25c64bed931925fa520ccd4932ca68b2ce415a9a10acab4f8468b8baf134630ec6c78d2b322e45b42878b29053243147c19655012a4d148028e6d30fe45bcaf455e192561e04bd755e99a62367caf455859ef25614d525abf93460a64101944b225600c4c0757af8afa221c97187592f5d45b6a4189a3031e4f8414c8d171b1e431469599172c9a56cc28782ab2c0245b4b2d8d312cc66afcc518d9f28dd5316b5889a3031e0a64063912b2dda642c0aa94c52bc15c264d389092e1222643208647135a4d0c4ae90612b4e4b3c3a1950d117e1b0c45d52f9b1ae4be4834944131fd53564d297b729aa1ab44d654d5a9aa191438f9961135953564d394d51352476466c8cc32f6e2f044d291e7181e4c1461d8ffb26321e049d280bd1b3e43146958d4f135a5a14d0c94e9115625dca738d8f13462ebc68b992d2e565ca49889113053243b4cd495eb2e324ba4bd093cf269a60e4bcf969f29066014b2d8d312cc651bcd0d98a312b25f0499753a5935226944d093a52dd2221c35598f6a74b26a449889a513421cac9d2857d26b265c4a6d54b5a7b6566c2e985d51e0153564d38781134a5354a5a89ad343222ac4d1951b207a2694356897711565ca4a74972b2bd6268c14c97b70c3a24ac21580bd2d62063cb6a97a52b1e203cd57943323564b54248949f02b6055480c953aa96b269c4d289ad2d0b5a14a5a56d5934a1ab449588ab12ee509486a94dd2f4a6abc364880d2daa62baa6ac9a52f6e268439589ad0d5a4354d579960a7ef4fdca6a934cab0b3ea4c438ff2ab1f2694cec958f2b0945be6d68daf22de56fc2388085079e4ffc9608131136d504eaa08282a7ff02141f193feb28f268444399469df33bf477c8ef70e56504a9ffc13325813f56a1f89a0aee7268405e9772b47702f4ac49a3b13415536aa68fd531e53c2e785902aa0874fcc4d25a8981126a242749042b1c31fecc7053ad935a666c35a967ea84b26943959518b33726b43fd999aa933144c8965a11817a542c1018efea2db45b4b279a1129315ebe3cb87d0a65f26a43bb89a5265e36b46d797af2c02237c4718f83284a4eb2cc9d4bb33254e2e149818f271646ca8b5c9a5056a02748c65939a78e6182c4fcd151356336c66294832cb634c4c9f989f32713e3eaa090c8acd322acc96589788aa625a8c2d1850c6224acb6a5aaf8c82191cd5750cb935a3ba435a99ce9d0324ac31889ad2152257448596c5269e1ad47405321b57e367c990559992525662c48c9a503ee6242997c72d206d509643d86ad2206509438d9518a6434c8499790cb2cd23e3a74cd40f28894d06a3793411d32628a866c96f219944be89789ad11565d048b5903527fd4d0e4d688ab12ba4c1c7efc9ad2e82673ab34d6691fbe36c49a1910d1b1d5196a32930ea9cf539ca325a0f9f7a5192897c9a90c8244bcc7b57f992565fe2ac8ccdb1a5633144d290e318225e7cac89a0ea8ef508c9868d3d1a7e51dc69888431e8e5d9cb2d5a0f9a56598cd07989fb13e4bbac1dc2eb096660ec9b74e7d856a689abdfc2f928954bfe6cf92fea1a310ac4d2809d056a1e448cb90a92e825aac86899451ef65efc17c944b1ee25d347388e7d08b9465e45589acac9722ac406880f10a658f298fc8ab31854bfec7d932f25fe3e3cb34931f2c96465a8fed1fd135961fe8cd987ea3b7476cbba9878abf76014afd8fe8aaab22ac4d64fe9a5fe4c7c7f4532dacb64ba4698930d2d3e598cd5f932d25fe3e3cb3491971b3e51ba7ccc9ad115625bc91c5175a2ea28cc9054ff59fea30444d28f992fb6555461d96dd1781504ea098f770c221b6a9ebcbfb27ae53c2848c0cb212155764d68eeb2ab952267768ef12911539e98094e726213ef6bd49a1f1f79432e6db90caa32f36dc8cb4fdf9b6e3f7a98fcdb5232d4c866ca8da2a5ff36f497f5879b0f24c8285bd0b72641648ec91931ea3b761e498f52f9a5f2476ac6bd8d723b544e689c899ea85f267ca1797bd26ba44149b453d7a7ae3f2aacfc8992b3d3fde7fb97f6a4df49bc4d156a9ad5226b2c5fd8bf135960a62539828a00340044d6542da85a2682769cedf1da55016a0289a6acf7243cb3d58c5b18a269a9ebcf9927ad48f6497923ca2cb2f4c5ea931b22c9529e4d6894f12d6) (ReplayFast.packedGroup 6 0x512cadc80f9092e126418e9a46a897104425289a52af24bac18e901f289639c48b5575b8c8a26a47fe89a326725d6c0c7803d0532104405e878b2f2622ac859991d203e55e49069256a62726944d093131cfa5efcabd5779a9aa26b4aa593b5134600f4caa50c5aa9626b4a6a90a9218a685aac1d58323f1552e9f689ad29aa552c4d080bd2ef256a414c98672c5a22ac495972d2c4e684481e89a4ae5b26ac3fd972d333667fc4d2820111ea0ad4324828aac5b5354ad497792a9626844d688ab125658b44d5895f0ff65f9ab16c18f062e00f414c80bd0822589cb168eb12b3668cc80755a9935a268cad49ad9115624accff9700b5b35f14a6a55a99346552c4d09779085626b4a6a8317094a56a43fd9a1911565cb4ccd9b032f4a2694100985535b25d2472855a9af8a5352bbcd3ed135a26a498f97792a9626844d695a912be1fec45597e7a092554410097e7134956a64d688ab13565354bbc803d082226a4aa589a1053256a4c8e80bd031e68ccbd1962d1d62453c72d8f751d6655e43ed84b30f1624c49a4915f20265e6c89e8f712c1e5adc880810d2a165114c2a9a1cab5353544d582eb031e12cc14c97b7126202f44d68631343222acad492eb092e0c74b848285235246aca19577993524fb44d6931f2f6e268c31889a90f1624c4aa589a1017a26b4a6a84a52ef2257c3fd990f2cf66864455972d333662fc7cc9239134a080484a9855056a027497b964d33c21a04880857b2c563e9474296251efe125c24c9a409deb3bd477b930caef35f14a6a554b935a22acaa589ad2ef21fecba394d5360a6b6c01e829923fa67fcb908fad33fe24acb804fadb23a24acb1e88f51efe19248958faca55b4ab422c892b2b8e19247f35adb934622accff892b2e015de6be294d4b60b5354aa591e927da34ac4d68c3b360a5edc18b84a52ef21fecba39adb25926c0cb90886d10ce539c4d69adb0ff64b24433886d29aa5c84ba384a52f6e0bacb1388153002268cd5288ab2095539e68a94e7053200f40c793e72e164d44c0788ab35b6412cb62865d3549539e5e09adb0ff64b24a73931110ce21b4ba38cc51a9e268c5d6921521da635cb8c9553115618c490a8cc535b61fec4af95512fb64bf449590cd1d0262fcb6290b7212a363ca0b92e90e3a524cc3598430aee457466d904b2846520c9a8969f2cb65484a3f5779a9aa1294aa589ab08225ac4bbc94d513560bac20884a52a9626b4bdb863132625b543c0879111de5d04a4094d5094a4bac2088317135a4ce4d7597811d024d64c0f9412adab5edc4d696d52f6e18c4aa589ab2d624f84a6a82eb0822129418b89ad267255048c29a19115642a47f7918f25d66004d75835f1fe6512cd52986120c23fdcbd2808525260254c2a9a8124be39d4127850f22815de64d1991d2ef20a6401e818f2256056c936580fb23a44acc07504b8c626b6c3fd904b12be48e47ef92b11186231486698bf1fc164c6d5294d93001552e4d689a90f16552c44399310ff6412cc7a9992b2635f14a6a5413ac820214adc520f813a483ad1bda372825528e4d488870afa63d4a9387552976528a936d26d062e64c493f5359a15241d6830997aaf470c942088eb1203e01fc08381252f725e8ab84d44b2fcd69a63bb98e0a75b4d4479854a3935240cca519226a1df00f42599b0305ce43baa06c7812819463605e9ab49ceb588473a918cb56b0ad4d5a517b8f1668ea7d6d27f2b063eb287ac12521e94c366958d151356508c986917b292143d601c836321e947fe80f91f8a18b0584bbc54d5a9aa26b435890c513561fec4af997aa9ab43144d589ad0ff653544d391ff218a26ac4d687fb29aa269c435999b04021acc35a93ad21f22684a5e82b52a1668644d151ffa3fe5d1c4d082b50f0226b4c22999b281a1924d3489a2a627268405e93131341535686289ab134a26b4356999a9deb345497e94831a2a26aca11930d1dea442ad72c4a702be6b94a2950c5a7da43129fbd3111782555c9fb50c5af6e43144d394d52e1226b4d41991b20ea26849ac818f13526174bad8299056a3d0c49b87770d62585c99c919734321914d49920d24ae3df4a13861902c25da4aaf926724264134bdc906b2e2a3a3c81d915126621e6cd12520d8eee4ce47bc920d1f521ea4c4399fb1fb268947b882f52f0d495e4d48f43126e1ddcca2906124ae647c3cd8e98a6b3269cd0c89a2a0eb26a449b87770b9e15f48dd90752a96591c9ac879d27c5431686294d51342689c4d489ad287e4c7ad13d0c529aa268415a89a7344e68464d6842b013a0ad405e91973432268c14c9a11308a6044324864120c20a2cbd2944b30aa6402d08c2b526725ac4d0850c5935a30ecb848d8f218a330c4d397b70f02465ca89953d29aa465c4d38781135a68644d1951b26725ac4ac2934513460a647be86410d66186493196871fe54d1683097a530aa4d146618c3b2f6e2f04bd494651ff6269c4d69a19175e4a2cd0794d526725c24ac296b11346063c8cb87812a360a64c708d17125643346c790c51a56353c830916d16525e9496494cd14464be44bb896910d221c4b8c8c11257e554cbed99a925fa4ba4c1c969f339e13d4b2a98bd13595956b2a878120c24b24aa595e12179595666d9655018e44ac9098155310e5eccc3099f92ed2037c17496591ee9)) (q (ReplayFast.packedGroup 6 0x40a47bf945b0e82546caa298551f7e518c1de809b046a6194a268f710062533cabb9607319e643495357c9935a144ca5789a30532611432488ab125626ac20297d10f025f2483e910532ba51ec8358e571ee93a3ea6a957f135a22ac289930720f2630c4d4506b82b641ac7479194a60f5354983917329aa55fc4d38409135253e4a6a957f135a26a4289931ea60f53544d384092afe26b4455892b0a2214342899307062a10849f6964b2f4a6154d3199ff334607dc83e965d11ea44144d186492bde0a6401e93332a8a4944abb8ec3055654c2d31d4d52afe26b445585133022269c49589ab05d6698c854996b2cba67dc3c884f51fbd4c1ea6a89a7081255fc4d68513135253e498f5a63a672698a82fd0a930f5698e4d389a334c667a2a7cc9ad115624ac289998b1012202ca7c8fb5220a417aa7cc80b11562024b1e87951f6a25d4a7c878f260e1acc84591c6b20726b428991fd2a862004c814e57934600dc20282990196546c90086491cae394cd4c810702aa01fcbd551c9a39261fcc3b965ab5570a64d558e5ca4474414488955eabcf4404af3557f935a55fc4d286ad2446666c4d55223a9aa488cabf89a533026b1481e54c7916e22e489c94c6aaff26b4abf89ab0ff661a4abf999f135561a6a6a98692df219240659917135a6114cc0557fa44655fca6a5981935a488ca6a80cb134e1024cc09869134e00f4a6a8409135a488caba9acf2db660ecccf89aaaaeb5354c3496f92aea06247e4900ab3032694cc096db2f0a26ac4af9888af0b535406592232f0a269acc0c9a7062a6602d67d22329aa269c18a8409359d402ea6a80cb2446269c18a84093301488e4d489ad2446402c32295790ef246e44d594b52766426445b88b9120624344d686ad2d4e21ac3fd95ed12da4554c4d54b5a016488c8dc89a930d255e44d589ad031e1914498871f0d5a0a64a5a90492d4e21ac45b88b911ce25cc4b695ed2012455472e870b219e3ea4caa51b9af6e402c32289ad24461c7c35694d5237244b4cb05579a016488cabc983f135555e64d4900b0f1626b432295792e71402e80592232d1240f432389ad0c824184a6a80cb27f223c4b5d500ba446402c4d589ad0d5a666a805d00b135a488c35697b729aa44b4cb098692d12535406592232356528481e526b83de49aa805c9a92f6e26b44d091b929aa032cc3482990c92432480551b9a44626a44d097b72dd15a269119689237226b44d4931f134e4144a6a51b9b0d20a644d391b9343618c43248e5cb43726b491197b713421caca6a89ab12be26844d589a90ff6221cd0d51b993525a244d689a730d255e4c6191bd116246e2abcd869134e00f4a6a8409063e55e2b44c9ad134e61a401e94d50812488c35689a912620a64065968912f226acc6284b32ec650141759277326a48a4a008eb121d25acc7a089a912625a74911986929aa0a6406592d52c7e3deccd34f419e824ff4318864927f23ddcb7b95771f0e397c89d4f41a44626b44bc97b70d5a43a44d49689135661a44989763326a3d04a0c8f76a45326a44d092291df26934b8b9348a44726940fb9222af2326843929848a44726b4a6a80cb13521e2c9fc89a530d20a6491189a92f225edc49894d501964fe43c59826a447488c0c79738af2353540659869135226b44d293f90f16645cb9c5a1b935215f4498878b34365e42aaadb0327e961a6c3489a32aaa26b4b6b94d501965e14a7489aaadaf68644d35555aaaa268cd0c89acaaab5354c3489a52afe26acaaa89a3125618c406589a708120c54cc099a333fe07dc47a93d12dad55fe9f9957ea35f550480159a5934e12bccd25869934661a44d189a90f1646bcca4586993521e2c4d689310c6222ac47a51af93525edc8d789a129aa26b445586ad30d241244d55869b0d268644d35949934a07dcca489a9135a4c7cca4937f29aa2694aaa80cb2e4a42acb52888713515a964d096a531726b8ab92d37f29aa2694aaa89a91262549cb92937f2aaa414c4d497b729aa24c44d29527134618c4462969b31aa46acd3b572593425a94b9298b9b0aa414ab52c39327a25a94c5c5053935a1fecbd25527aa4e4abc4d09101084a61ca9bfc9ab134a268c4d6937f135a268cd1589a8a6ff535489689a1019626a444397b72152549c7df937f20a6528a9bfd339070e126424a937f2a816526a6a89a51352032cca489a1084a0274a0799deaef307dcd644ef992f21ab42d78ef8b43726842be9947109a3cb2828c9ad115661a48289a1aaa97102418f9370b4ef53540659a76a5eb0cb497a53718a264f449b854d5a9aa26b4aa58645115624acbbc9617218a4ed4a7489a313564604bad8411134600f414c818f346649b2badda832c4d4316aa589ad218a26ac358999aa18b552cbbc89ad218a6a0cbad954b135a22ac86294ed0f2a3e7c9f59a8329aa5de44959757213e0bac4d0962927da4342badd627134543164d297793236552abbcc9ad2a9619144d48ffd2ef2552c4d686b133362694bdb954b0c8a26b44d48ffd29aa24ac3c59793218a609c35889ab2eb65edcaa58645135a22ac4d490b3121e24ac3c59995135653541759a19272a3ff4bc990c5304e1ac481a981f2b1641849ed96fb0af61c9c88189b930823d8494b581f93564bac4d293392426104405e88ab273e607c992845d010a) (q (ReplayFast.packedGroup 6 0x614cc2692b30f1a05844d1841126aa269c42e9ac30e0e440a959c9a513420ad405e94d5052a4acc94795171f6d41864d6889b20c24714ccc923927d2616a738c9ad113626944d082b529aa02240fe8f7d052a187c0b48e712da65dbc49b8fd7046608c485086bf0dee19ec880857b2e1e462a850c9a1017a02244d681fd1efa0a54cbd90a1101e4184d719803314a68947d497ca9d4f2694cce8089135a07f47be82951d4e2684a1f86fd1cee39c4bb7864320e939de37e89ad113626940fe8f7d25e65d3491f9945309a18e44d14f11ab12173cb264ea78c8e3df496c89ad1d4e26b42e4880f2ca53a9e0d092e31ee61d0c4d386311d4d5e4696c89a5333a0a540d089ad03fa3df495b89a1110e5e4478882830f16191cb764f11834207f47be82952c2e1bf4146862d0c86268c78890611cee56b2bc8c1a12f223a9cc4e89a6af2341ec4d652d9abe62694289999d29aa0a5496c89a1110e06849ce91ab271e07f4d64808922623df449b97910b8e5c143ac9ac53006549abc8c937135a226c4d0857d333a032c44381a103fa6b2420280891efa0a54d6283872f22600c35f8f23272e6822bc8c9a1135a07f4bc898f50dfa18b49e489a31e466134cbd55f3852a2694af992d913426674289888703424e748d5938f03fa6b244d6895b1efa3a9444d8937358a5434778880130066252a86d50d1dd24152a86d3c930066122752c6ff1d4a5c12af9d99d134a57cc4d0943f017a26b43fd895b01123df414a889b27225ad4cd595ed0dfa1e34ae99139314957ce4d681a12f4a269c83d8ea69e230684a6a81fd052a268c75381531e22269c11495f2b33b26b44d581a129aa07f4cce9ac90ff6256c7be829511425c8ca869235134a615489189a71d4e41ec4d4831723fa0a0cb1091af08ee121c9d78157312e472a8d7c1a11efa26b44d581fd333a6b243fd895b114248d4b9189a52246269c7538e331c5641ec4d491fd062e38bc8d751fd88fe47f2722c9771c89567e3fd9746b46326b435b89770ff6530accec9ab333a26b444d8f7d34621afc87c959eabeb600ca51599d935a26ac4d3889b346206847538f7d3339448e4d5886b224657d47ea53afa9aa07f49d79819311a4a529d7c14f1ce24eba8fec1a113563a9c8fe895b0ff6228491a8f7d333947f6a6a81a11d4e0c5c0fe89ab0ff6256c450923912ee269491a91fd1efa50fc4d0912308766b744859861201e3fdc318892b23964d549a793511e333c6488e51239356448c78c967eb33b1afccce51fd834222840fe8f7d3592242c32286bf12564d3a938c69124e13a9e4d184ad1d4d61f6a6a829512ee0574bb882011156456cb95923b34962034407938d134d39fe73f94d5133d39fe73f987d0112267ac3ec4f112ee55cc35b81f7231209740ae821a9cff0a544cf4e839d0639fc10d53079cfe662c74184f10435662ea6a899eac673ef4b194e879d0e662ac70d4d5052a1e04ba398e113560b8c939d4492ee15706a2495c11ee168de05e9a36b1c34b24c709361232165fe14a89a32c7e3972c72d18331c938ee71f8e3b32fe49cad07c03703b249ba7c0d4d51f0141e6a6a89ab25ce3e06a2f82e3289152be4d582e325cd610e84a9842ab5b53540fe95aca8435124a10598b9d1a086abd2c77731c14e8e20893a3134d58c63bb87fb10d658c2b64c50b2d914b0e0fb94f2b06707f4c195609866a0ccca24935f1f9201f4b0454ad866a067ca564fc1806e3f02955c08302464aaa8ffc9a3094e5342abbc9a30542269c01e84ad1d4e55dc8ff92c2ac9746ac38f964caf6f268cd288ea8b5d3032cd1d4e8b9d166ba277ad1ab056a5462a72d4ef29ca61b2c1cd8391de955fe0d1933a9deb520c6958ef49e1721bc2048fd8af2b5decbca8f0aa9ab5354abf8513135a22acbdb89a512ee592cbd257b7a9aa55fc1fa97b717825354065957f135a144ccc59845295e268c7c08baf1ffe0a6432086470c926a0c61d90791a5622ac49585110a1a683c210930712be61f48fe99032a6630449c68e732faa08048148f7f289e516c6c7907d27ba5514c2a8cdb1f7e518c45f890d056a0aac95a93131cca367c6d78b39184a641cbd48f3f1e1e5c64d5b95351346546c21097d11cae60bc1d0839f1eea11a4d3655359a2a54d45948f471fea4014a7791c9216e34c4c7993272bf66a3cc9f5307a9aa55fc289998b20f2683c21089ad295e268c14c98450c924c1c455892b135610143c0951b31863e8471b8e57006e394cd4c832905f20b8c9ea84431cd641727d0d4d52afe144c28689ad1256662ca579079308a1924d0789ab080a1e0483e89a30a220a64a3d97d11eea056c8ca81e303ca3e84044909ab41f55fca6a8513331626a44d688ab20f2630a7c0cf81341d662e4d3930729aa55fc4d688ab1256144ccc58315215267fccb9965d21721924af789a2a1535354cc589a7081255fc4d688ab125626acb1389a321525974b5590cb01125902af7d5ef088a63c2cc5d4d52afe26b445585131352662c4af96a93185662e4d494d52afe26b445585131356630ca6a957f135a22ac289998b1012202cb1e905f2ec6268a983d4d52afe0fd49835a8fb1b66a3cc505307a9aa55fc4d688ab12561444286851301964c1ca579079350661144d186490c8e190414c8e8f08425f244af91fd320654cc7c597d50402) (ReplayFast.packedGroup 6 0x1fecd4889ad114244c44ad94d5242a268c5ea8bd326162694723874d02be60648ef945f1e61391ed48930b134a3f9c3ca89ad114244c44ad94d5242a268c4d3803d0812391c4d3921513462f545e98e3d06ba494c8ef93ad2d01391ebf2957c9fcf53bc90a89a305263f9c4d694ef1c8e269ccb184091142455cd1c9215134612e4d48913129aa0a4c5e990691f0a688c3fd91e323f24c2c041981313493f9e4d68e47134e48544d489311fce192472e5963a9de26b44509157120e6a4490a89a305262f545e9869b0d421fecb45996310de219c83691bd255a26a2cb1da9129de5c8c4d289ad0ff648544d188a1259252f44d091eb125623d2a77d4ef0a266a44cb1850f0a1626b4875970f135248544d1818f29aa0a4c5ea8bd334f65104a349a692e1e26a43c5990529de4594a77851335225c3c4d49a3b32c626b490a89a320d22f4cbd292c9134e21bc256803d2e1a47e28b2c9a122ca5c8cd485165a2ca2692d34d4d31cba269cd34877710d6268473888b12426674ca27991109ea5d84aa8998cb20b125ca7751658a266a44b8789a93476143c28590eb242a268c0c798dd056a584cd1e920f22c939c6d1d89a3031e0a4cd2899551cba3ea44d39a6910d639c44d0990521563ddc7c19ae509ea139ca2b94552ada5e344d289772c963ee2a77d70f242a268c0c789ad29de4d8487589a113526a44a3b9ac935ae4854d48970f135243aca3b80cb13460a4c8348bd3134e12b401e831f0812560a9b0c0bd256e629c4d254779346063c14989a1110e51dc3c58f9ca9df48544d1818f052653bc9b089ad21d65c3c4d492151346063ca6a9a9105264d94b18921513465c3c4d4936512624d84875818f29aa5104d6495f3134a4adcb0f5631b4d258c44d08283051a0ad4af989a4a9df39744d355f39346057c4d6818f0526562caf988b109ea53ba9b2d36126ca6a429b0c9ad0ff66a42875d70f13524854a209a91135a1fec4d681f7134a25dc89888b10402268c0c782932c1a48dc27a8e5d02be65542539ae5134e47bc7d48f830ef24d4447390eaae1f6a44b879131115626b2b87d70f242a268c0c794d505264d84d488fc52e1e5a2a9b0c15f29a64d8427a99d32c6e57c29b0cfc524725d1e45589acae1f6a443fd89ac9f8b26b47e29a912e1e269c0658ebc9f8b5c3c4bb89a51f8a144cba34fc592ee269490a89a3031e0a4c864897732362692af8d21335c95d1ed4887fb134e48544d1818f32366374ba389a0ae1f48544d1818f05263972830d06113596a464cf89ab242a41a47c28089352226b4b8784f12be2269c7e289ab135a5c3c10081f7134a25dc278808935223e14834903b251e1014af889a726c21874a6a921513460a4c5ea8bd30d361a84a2094692c1a226c407880d205e25544a79425135a5c3c10089ab03ee26944bb84f101126a447c2906920764a3c44d902f129e2554c2d95f1134e18740ff81fd242a268c5ea8bd30d361a84a2094691dfe226c7c289a512ee2f54a348f872afa6764cba98092a313bfe7bb97a12756670c396866f1dfe26a43bb948ca84b26843959425211a43349d599751f2e26e47a38f772736086c960887d0fca058409a9511254266dc7a7866b11a53f16d28984530223f14c5e570f9356535490a945f134568964d2861d0e56169495c50cd926a4332d48da9113555836b0689acb4a30224a6a89a30526694427898332efa3aa2d48dad329aa48544d189ad317a517a9add35b22f9494e4d3925305ca0d74d48585b882253244d3560d840207dc83094c2b58762f44d6551f934e10247b8951f0066478a898c9ad040207dc8ad906192ee2692d3ed105122269f44d3574d900a26b2b0dc295271e0acc7888858ad235a444d5572ba3c226a2738c86b0eee218a96cc97725b157ce35b8977246d415e14a9056a5b341fc91b5881883a6202904c9ad12ee4e8691d958b2741508689597b928413b5e7d3862d05053b9e7738ed73511528e87094a2a25344a49335477ab12173c141595f934a657c9e6907eaa0334544d594232a0251daaf2c937134215f439295e52411500ea0193e2af235354ce9963ea70700f49c1963eb4fb0c54d8153e9935224c4c24591d934e535414a89a3323a3974ce9818d318a3dc29d4c78129553b3e745815d234d3b1689c8fae9d573ea47554e939d263b1476789b6ab1726b44bb99caa4470a5491154efac6e6b92722ce451359480e7649202ac67438c5fd8c3b287e5c6459c963329dd63964d290e318222fecd0f932921ca6392753c9a513420ad4a1f999d034226b47be82951d4e562caf68e7b32f64ea49f49a7d134d3a9e4d6889b134a268415a943f017a3a9cbc8850f0a164b64af9999d011207f47be82951ce25caccce92d92f223a9ca6a89a5134250fc73889ad11360ad405e850f2be6022414a961b034207f47198e2b1efa1afcc01920f013a4e64979974d0486418489889a51efa1afc04e98030de60ad405e81fd052a614cc26894102c22164ae99ac32c1a616c4d382e522b144c691c96db226210449aa89a710ba6894b87978d220203d49dd89a322524d9a898c50f29aa07f44d289a1056a4e6428580bd241e5d2c14a8089226206849598213252a123c23c97ef1ca6582cacb57efafde55c4a8398a4ae57483c9cc92f32e9a5d2cb95923f25a665147c68955129e))))) (q (q (q (ReplayFast.packedGroup 6 0x129c0af9ae128a552ce4cf936b242552de253815f05420cb40d194b7283600c4a6980c9134206f431694b30e4a579aa95c29508aa1164170944928563dc2d24c1fd135602242089a49289244aca954ee583363b747728edb1daa3b8cb81880f101a1fec4d5977133165b6c939849d25d622acacc4e79934202f473c5703ae06268abb8c80513525dc40fe8ff903fe5c543fd89ab133e0a540448201260e07dccc599db09ea086c743825d2a91676e4d497711ff25c549e589770ff626ac4cf829501120804407998b33b648faaa4c4c52d6255248d59518aee31fec4d5998b133e0a54bb85715b3161fec4d5899f01120a54b8a969933161fec4d5899f1346683c81d8ff92d9269440cd880f101a022414a89a92db6614c3fd89ab1346683c81d96c9135213140cd80892db607f40ff82093566487c94782f933864a44206999104ae398c8949aa2b0a7087427498531c5e226ca10981904ae398c4d298b12d9e0f12c29c9ab133e0a54cc58089043a13a4d2898531346683c81d819b135255f47ba97eb055a090c0eb98711d2e09649c589a524de11f4bb9847912ee00c4c928f7122564854943941f1f2e1adc95d57eb9352267c4d19a0f1eea0bdc4d582953316022410e84e934a2614c81d96c9098a066cc5897eb078e2694c2a935b31de0cacbcd82db35aa22c47739a891c8a3a4c28791b2b1df267c4d289a9033626ac4d196c9052a662c044821d09d262c4d078f7534a2614c7bc98ef11363912c77c99f2256066c4d1941f31de26a4262847f092e439c933571589e2086aa10c9ab133e694444d82953316022410e84e930a6268cd07903b2d92066c7ba82f7284262c4bf583c5078e2694b8a8e4520ae3f7499a84ff33a2143c15e9a7ea843268c0cd82ad30e211fc9c5557d933e268cb649a510336662cc0c82571cc62694c5883c505f2226cabe8f79284162c64d1841d225310a4b81d70322514a464d58089135240ec7ba9291338662c47515a9593521314d4a5699b31626a44cf82950ff626ac044880f1ff2676c262880d2db65ac4bb89a4b09e260ccd02912b040207dc0ff9449134e269490f8f7923ea014cb4c8781244625dc8c38f752c323ea4a1a8f83224a4912cedc7fb13563c042788f79043a5ac4a244ff991561fec4cf96db1ff21e04d2589a69ff3203c406899f052a1fec4d596db22ae692c27889a71ff2676c911919513463e049be95daa4e70a544d594af24e548568d58721283d3f9e8d5871f283d55f64bb907f247d47fe03e921aa7c7500c9f18fa923fd59a64cf96692afa3f9c90a89a3135a53bc14991df32fe26b4d488bd517a648544d194ef26361a6cd3d86a111565354884878122ae24344d687fb10d652f40fb9845317e47ac9fc89a12b3e4334aeb94e2a3bf269c72e84b30c9222acc6189a936061e5449588f4b2ff2694cbf8781135a26944bb9a910ff62f545e99215134659a48ef94ef358e573404488ab22b61aecc22963d0c3a199c79b90dcb58f26b4d4887fb134a25dc90a89a311565e82cbfc9ad12ee6a443fd9215134653bc4d3997f00fa22acbd0597f935a65fc7bf88ab30226b1abd0d4d5226248e427a95aaacd326b4a6a92151346057cc0c89a512ee38f4b3497a0b4d744c4d3592389fcf48544d18fe702be26b4a6a9a9105261fd4ab0886f1d4255844359a909d43269c01e8e5d1d4252c48348e6d30b141a690a89a3134e12cc8348bd32afa47e41738795304a286c96289a912624882750c9a7096600f40af906917a6020c03e957d23f20b9c75092c5304952c68f9821b09ea52c2ab0c9ad35221fd4b4989ad35221fd490a89a302be53541498bd517a61a6c35084f512a2255cab09215134626b4a779a9105262f545e9869b0d42454c7c28e5d0c9261127c2c4f5242a268c7f3815f135a53bca6a9a9105263e145ea968b2c6e48544d1815f05265a2caaf80cb135a6a444ab895109ea5324a349441204253547c2935122ce5734ad5821b040207dc8989449134a22e449e82dd32ea55f4bd092bd0b5a16bcbea89a11d564a743f2923d257d58de22e845b116244c4b1b892b308a25d4c598665119d55864d3803d0966558483390251352218c848879525ae55f4ab29666aac3268c0af8293134e5584c8e98c52891454e4ab8951204a5772b45d21513462f4c0d489ad3522255c4a887f529de0a4c5ea86a1288251a4b4587850efe454c49588ab350661144ba938d20fe3b1c33486650cce3cec7a88f1d134a0ad49168f77245626844468f34ad1744144559156a99326b4d4887f5242a268ca6a98bd28bd3f9e4d694ef29aa51a4a209a91242a268c1498bd517a61a6c35090691f0a22848988fe70f2a1feca6497230f165a2c4d389a5135200f49859021294e25c481190a730b6494c73097fb074606ac93d50a7934e26b44ad9215134643649a8874b2f420d7425991caa6173f9ca77930b0f1626b4a6494d535225c8c3fd88a112b62694b4598551352269cc258795226248544d1829317aa2f4c34d86a120d2429caf18f31242a268cd4894d5135a228489897232fca2692798d57d23be403c17b8f3126a23aec8e595c92e8a586489381a91cf644048d58f2cabc748544d189a7007a22848348f8530b6494c730957d0736578a853c9ad10ce21b4853530b9fce212c98589a90f163f9a985c9ad3522) (ReplayFast.packedGroup 6 0x22cc45a9705347a487445a88b32e0a267ca6a8295065a0ccc18f83351352269caac8ec92a665cec9175a3db47a5caa8ddc9a5271e46ec31689370e4a15f4a0187fb2e0a61ac90592df204d47963ca9a3d0b9e5cae3fd972aa45f3dec2d4922f2b815ba6b2d987f290663e4b748cdaab230a5403e80c32501654eca989a2af3f269c4d491e919b633144d290e32f3e520cb2d8bfb31f256448cc91e51fc569c64559a70b313267c32486311cb93db67b69988a68f1c1c31d85cf268e47ecbaf91bea79b269430e8977279a59f449b9941327540de3939036aadf2684392956eb5cb267c4d182a135c94e16072821cabeb53544cf5073934215f4395997120e6185cc015937934e64dc89a55c5ab8a2682870c9a913424384afa54a9a9524e3c4d254a9935a25dca54938535a60fd41fb88ab274152a64d68977134202fca54842505761adc14a85132dfe07f4b0492e1135622ac8ad5385910e066cc5382950196144c9c294af30be38a496e857d27bd617e4d6998b314e617c18f833526be269c0ab99ed24e5617ea5785130196662c14a985f135a629c9739a4b0ff622ac90452e7934e67b44d592e7080a022427892e105d251ec94795c108460f341dc83b5076652b47ba815d2ae63a0c7488e3b32263b94c5e54af8a26032c4d694af0ff622ac90458a7b14e4fcc4d28f210d6e26b2790d8a704026b2479093f3134a562428992c7080a06847d39ac513525ba44d0960926e13c869f989a5314e26b435c958904020a54b2691ab0a264b1cd6481a31f4e5354790885510ae54644d189ab243626842e694bb1efe550403e91f320563c9430e986b27a26aec83b92dca4374fcc4d289ad314e0804d64921b27e62694ac498a704020a54b2691ab0a264b1cd6481a31f4e2134a8c89a31e0a51648d289a927a247fcaa59541242645dc472934aa43741fc7bf954100fa486a9f9c85727e62144c5382010b9e56249b58f8f2f1e6b249e881a3135a54644d1921322e268644d34f0d934e0b9c78691caa7e726849f98425287e629c37d86f50baa3c84428958929325bf4a2e95cf1c9e42ec8a6910129495266a6a9519134626b4a4c84092752269aa4cd589134210942ea98a730be4dac37d86f529324fcc7908855109a48d4c539519135a38f471f85d521123dfc4d59547134e3fdc25282e71352547c8e593910876055c9625235935a42247bf86b71342080488b923509ea139cb5a89ab1342020c0919657316e0f84b56994330c653ecadd90d9058a525c72093510e82548c90998171d7e472ab5acf752d6a56bc30f81651ee2068c88799ad2b7a03cc0769812ae9f42244d65547935a68644d156b5b0aa40aca0e5235a22e2684cc199b91eea40647b899431c8253eac53d519314e268c4d69a19134d3e3e28982951f1d3f562e985c91fa9629e42a997b09ea26b4c53923512ee269418f84a52f8a5ad44af95472e9e0b9c22e81571cb23d8aba7c4a510aa65ec27a89ad314e48d44bb89a5222e66e47b182e12e9e6b747ba4e59871e5e62aa3d36b094a102418f95890072551ca7d89d728ba39641a3851305c23e3acdcc1f933714ade289954b256d551eac482952a8d48d642a88b1314e48d421c843b1ec726b44b78f6312ee2694204831f10ae2144ac4951913465f149b589571ee2068cb7791012ef250fcabf98c7135240cc49b92af118a425c9f890712a515de64d085cf2ef15b9e99f96e6ab8b0494ae25581884a4b82b46d68d1359629e4d68855115648eaa8cd519133e063cd6481fd03fe4d7c4d6993d134a25dc28980cb314e56048d598bd29ba6b4c42987fb101a203c27a89ab080a52fcd6293c3349242ac4d489a51eb63d1479994311eed6926d2489a6aa33267ca8c94d50542269c2568f29081200f492899cb22426a5c4d694b7318a5b7c10086b7134a604ca5997e500fa4fd4c9c8f70adbf057c150818f322253dca2496deaa3326b44cf99cb2e362684a8c88b51166591c7748783031e4f8ab23c9ad2056646c86a5519aa32672cac5991b1349672eb8d89a10e4a173c4d499cb2c8e5c6c4d08ed513521c942e799472ade3bf479e56478f1626844d4857d110e591c9578f4d244d672e49889a8ae3726b4a8c971b134a25dc45599caaa3326b44cf951935a63ca43fd89ab080a144c9e15519aa323c7c4298855109e3b544cf89a10e4a26b43fd880d13564f24d6289a912626122a8cd5192996540cc8d89a8aa33418c4d654cbae36418c4d64f3d8e4a24c43228f3c9e5326b479493f320c53ca679489ad0d6e4fcc4d24f29933e535476a93f3134a1c7c19689a9126e3ca44d68f7b26be0ccc9e38f1f1de23ba4777899f05424fcc4d2861d0e3e532c4d0832d13520fec1f483f3063e1e54a8c99f512ee561ccbd918709ea3d9c45899f926a26ab44d28977134e21ac4ab8f6ab55b26acd5694529e5326b4a8c948912ee3ca4c9993c9116a41027b5cf6b285d532e1968ed5299626a44438795237663d4c999042a99716a482154ad819252b276ac9ad1daa26949c7899ea8a726ac04482a12b1648dca6188b109ea514c74894ca9dab267c76a98831db641e276ac7fb1156562ac41c99f31060cd476a89a10b9e4e24880941b13523de44bb86b70e4259142d493b91e02456a9dcd3b913553b569c789a49db7267cd6989ad1156562c9c789a4abcf)) (q (ReplayFast.packedGroup 6 0x45eac15d82b13596446c8889aca2fb62b48be5a51b4a2267ac3ec99f30fa26b2c19d4d530655df6a6a977ca5cb53549725adda9aa6b7289fd4d5227d4426a6a9108a2cf0c74b855301a9aa2fec9809328b11f678cd4f988ea7af2f04aab93d69ea75504d64536380a64d8aa6ad4d5133d5fcea6a899ea3cb47944d65299a3ca26b278bd1e513595f36be689acb4e369c44d65037a06e26b2d16c7fb13595dc6bb889ac9cff39fc4d658e1b1c226b296cd2d91359567eacf89acaa1f543c4d658ad92ee26b2b22c7fb1359531ea6389aca19b43344d6531fa63e26b2d41da8313594c5698a89aca91352244d6508fa11e26b2ca0d94113594e369c689acb17b62f44d65467a8ce26b2aeed5dd13596996d3289aca1ff43fc4d65811b02226b2cb0d96113596866d0c89acb5af6b5c4d64e739ce626b27fecffd13595ce6b9c89acb09b61344d65845b08a26b2d0bda1713596816d0289aca9bf537c4d659fdb3fa26b2d09da1313594b8e97189acb04f1fec4d6544fa89e26b2ca8d95113595386a7089ac9d7b3af44d650ada15a26b2c61d8c31359498693089aca3df47bc4d6586fb0de26b2bd3d7a713595d86bb089acaedb5db44d65731ae6226b2b76d6ed13595b1eb6389aca9fb53f44d65623ac4626b2a99d5331359435686a89aca1e743cc4d65085a10a26b283fd07f1359579645b89aca56f20344d64fed914e26b2bfec8b313593f467e889aca3c325444d65347901e26b2aaac957135962d635c89acaeef1aec4d6541d8d7e26b2d5ac7fb13595d2645089acb45722e44d654c18d7a26b27a4d3c729ed696eaa696e6b4fb26a4d3e9a5aa3cb47947a4899f23ca60fc4d294c1345626a43fd9749134202f4d5a5749ae92268445591310c7650744959777316950764d294d5052a3dd4cdd941d30aa4bdac5ac9a713526c0c4959a6eb4574794d1554c1a3ca18eca60878b2e7153063fd91e50c7653043ca9a70a983267ca6a91e5307e2694d6e88ab0c7662fc4d4913134e21e4c3c899ab09ea660c2e788ab0c7653044cf98b51f3e55549a351e5a3ca5f34c8d89a8af9b5f342e7899f29aa4794d6e81f723c21fecb0b82952ffa269c2528f0b1fda47843fd899f2f9a173cbfe89a71e16221c8f2938f0c5a1c9449b857d32364adcaf2982721c259143aa98ad345a212c78b92992fe63d4c8b34fed9fda577c3c6908934526444cc19205007200cccdd82e72396451475988b12426116c90e939f1ef6026c0b09993311666c415993c4af9b47940fb91e10ff6585c4cf94d513420ad4be689a7323626a4c0398d332225e34cc1901933c2144c9ce955927a210e4bcc59e1af9a269c8f2991b1352601c43587fb33c15f368f297cd323626a2be6c9a1133e479495b87fb2f9a21acc0399e0af9b47843fd89a123ca027481b8937094a5f3431682b503ee585c4cf829520561afc37f86bd0dee3f6478598032b626854855991b281e406c33d98152a5e445cc5f8f0d11824052815c99f29aa40dc49b84a513424794d6e81f723c21fecb0b829534526444cbd998312a240ac7ec8f0b2df6408cd0a8f7505ce4514458862d332a23a485959e19fb240ae3fd997b12ae25448f281f7133e5354c8899831342027481b89372f9a18b415a96170df217542e9902b273e678484b8fcd0cf61a3ca9790952202440cc879007218e1ef47c3812b35f24a82be6d1e513420ad44cf94d535ba07dc8f087fb2c2e0a54ce0938f2f9a5ae44d4850f013a65e482398c7206e24dc31691e50ff6585c923886b300e513c3bb8fd931c665ecc74990f0df2503c4a886192511631e4d384a5318e1bfc2ea85d3205648ec73c920f25e64f9488d81d103825d2cc739538b18f631c2528fd91e1621acd0a91351eea4f948f982e7228e01f492a92131df565e64cf938f13420ad4a6a9add03ee1fec14a86b7243a65e4aae9911116222ccaf698e91cf23f644d399bb10de69628f2d83f1349601ea279806a3c31fec8f0899f23ca2684cb787950ff6643cb0b82952e6e1afc37e86ff0d6e1bdca7e909d2506216c4d289a730e64aacd0a886d063a440475396712c5e585c3ca829500fa44e47d7902b283a4ef424b97ccac5f125cb17567184021adc4d28295064a0c747678e2f0932125cb385737933e47944d0996f0f2a1fecc879617052a65ec4ab97371de63bc477688b31d924b8c91d89a510260ad47ec92f128da1c0437c9101277a125cbe657378f2a65bcc889a290ff647944d09617133e0a54b9b87952f2a1fec4d0899f29aa0a54c7494fd31a63df431a88b52aba1be4898923b134a6154979987335c6187c8878e9f33623dc40b0942aae6f269c18e83252e6e564418e83252892535414a8f7d116a407c91d807d25e6087430f816133615646af69283342a3b3cac88f7b1f524efcc528f72a3c326a48f085d50ba6480a753c795133e0a5444d895b1d4e625480f99ab00fa3b12767d449094a53547b8921302ae469c7679ae11ee965be8f289a12c2e1e544cf8295065a0ccc18f83351352269ca24996f289e18b4c0390631352513c289899f1dd63ba4c9989a526d658ba831d559134a418c4bb861d1d923c6cb25949d27b23f3483293ab0ca2501aaacc51326d658bac03c6ff300d47968f2832d063e26a44d3944f2ab242248f2832d13520c7c4d3944f0f2a267c8dd8795243a) (q (ReplayFast.packedGroup 6 0x65f4a41965b2a9a5a7c97f979f1652555a7ffcbad1ffe6a84a04997d29066a148ed92e92fe23454b2d954d2d3e4bfc876979ea2b3269415a918d22b16a2e662899f34e65354c1f8bfb17823eac87297192aa659a460889a5227e268c5d798c528be3ffc6a78d1535163ff4a04997d1352336cb1a92fd23d2520c8ed965b25d25534b4f92ff21da5e7ac62c9a3318a6aaabf8c08905d65fc4c095845b1ba6112a99d8dd308a269ac6ed4d5307e269489f899f0c621924320864713466374a9989a131da24accc494e1134d63b6cc4945f2212269c68a959f31da551428685110556593cc1f89a5133e637489f8cc31342269c6c79683317e460c66d944f2159460ea6a8bfb18762ebc7ff9329307e26944cf98dd1672460cd4f98e532fa5afc89f963529ca59a44d189a12b3e68845e0928b31f2466c8ed987f2a9a4c9c0af90e32d063044495975d267e5b9c97f8781219a60a447f93dd24ca2434bf098db216a2ca4981583f933e0a54c1f89a7331244c4bbb92fb2a1e69c2be7d00f2f9e602a898d13f315a5a0c8ad583fa27e60fca6a8bfb2262267c8c380cb26024c2414a8c3b315a5a0c495915b240262d4bbb86310c92191c9fc8e732faa550cca8901713462ebcaa295330a1a14446c791f1220a34aca2f815f2aa2662466d995933aa636c68a9a6b09ea330c74a81c72c024b947448ffb178208bcb9e959d2622655c8769977181e519ccd494832a02596c9938d31327e367cafd5187a30e44c489f983f29aa267c14a98ad2d0618744959ab52e46604487b917d22b662fc83f88f511fe5c0427a977733123dfc7928649220a268cad589a729a23a24cea945f02be5734041959f2bba5cc475e886b2b6e1d0401880ed2f8643747ba919f1ebe3f9cbc68f371d5a4cdc2ed5187a27e42ac8c395dd12565a0c89f90ab230e62b48ad9201316a5ddc32397d52a8654ccca884212679461e89f899f315a5a0c4d3915b316a5ddc8c3964326f261ec21089a8ac87269cc56913f2d06456cc5a9187133e0a5449599892c854beeb22913ea30f42ac89f899f052a5a0c4959ab5302243dc8c3970125f65bb47bf89a327063972898d13f2d0644c2768d0f10d061a048d58ed0a4d700dc092926aa16f42dcbba9acca70b03ac9c2507ba6aa4742bdbc9ab2f6e44fac61c9ab34a244fa870d0e1134558564d488992c2a630c83d89a3133e26a44948899272245ecb2885d52e2545ee15089a9287e44c48bd89a12a1653ccc259ab5217a46ac79c507b935241ec4d6597d934a3044cbe513f933e44fcbe289a6a27f44fca0689a2a9ef0a54c19532393520d8c9914eef8f223bbca875a2babca68aca7b4eef9dde3ba48c3513f935644fc4d5899f29aa057c278922333d20224bbe82a12b823e04aed9a4f134a62b475a93731efe61f43c0821b1cd23dd49c6899f203202f4bc4538d934253349a3938c9d6b517cd028eb520c2435cd1f5223b0fa267c0af92230f025a0c8ab5233a156221c9195061a8be02241508201349e4184a6154f7abda53f2cf4c99f13565354a2f9ad3317961f64cf987d33d25fcc15089ab0112269c208803d02be0baca7b982509e2086ca8e8e6f2c7167a689f89aab0fb26acc3e99e9133d61f6324879534e144fe89f987d13493d5e30e8f569cab26a40268e55215d53f6a7e899f2ee254644d191e52f8a68644d35771b506267ca7e89a72f8a4794c1f89a3134a6314d5554fd933e5c4c4d191e52f8a68644d35793b5a6692c4cf5713ae265e4ca7e815f2ee15c4eb1389a72e62267c4d5998b01120a84afe9a4f1349589eb1395fd134a267cbc9998b02be4de4b8991e51355589ed5a9ad33496267abc9d4fd1352267cbc99627262a5e4ccb0899f0542269c32294fd135226acd5a96831f3e69c48f293eb0f2266ac27a8e5d21de5fcc4d381f72f2267c417098fcb2c319144d2905b0e3e6582bc9da83262b1914b41892b262a53f4c8d89a8abf3268c15081532bf153f6a7e878b133e269cbb686452f8a6ad48f297932e72268c01e82a102be5464a6895f92ad212644d0970b23a201f475454fd933e49844d194fd135661bc4d2815f29aa5c4aa7ec78b29fa6b5c93089a32e363f3c98f586fb0de498432297a7307e26aabd3da511ff96b5ed6b8fcf0f165e9ad6bc9a135ae26ac93090ff1212694287fc9a124c2268ca8c9ad71356267c9d180890542268444390ff33fa42ccb0b94c69c6b26acae996909f9f3f3c4d192611c6a1e2c7e8899f134e5fcc71c99c720b62694100974d052a66ec27a96929c6b1e2c4cf8fcf134621fcba6886526aa4794b484fcf8f163f44a8c86452e7138e68b989a90f1638dc71c899f00723f3cbb68e352ade47947e0556f93560224ab7942925093f064d4899f1f9e1e2cbb68fd10072268c7e099bf276e58fa7e0c9ab1352267c7e78e350f16268cbb680891f8255bab1fc9a31cba6314b1f4e358f165db47e88e391c6e38d405f9149227602244d54fcf852a267a8a4d1491f9d3dbe4d1818f1cb943be4d3835d21dd68de14a9a369ed33da47b78f6cb4d768b4a6a9a6a9c63030c71892dcaff33bb477497f8b13f5fccc4f579fafe65e7a9d0d8ad27415656aca899ea7074e0c4cf552ba9aa54aab62d6832d895706a6a95c0a30f62b48c3550fb15a543aa7ad4f513593f067e0899eaf6f5edc4cf517b8196) (ReplayFast.packedGroup 6 0x26ac89f96cd34a157e64cf9ab5135644fc4d18089052a269c20895f9007a67249405355a6aa6ad4bc95355934e52ae3c094aab497267cd2589a713560a54044983309e24d54ac99a0905c644aab72d7492dc957064cf8295011245fc17195c09ddb267c7768ee91dd615dccee8ecd1f526552bf9d0ab084a218aafac99f2bea5fccd5a983f34ca5464c8d82a120b668ac7bf944f2bbe269c4d0803d278e01f4b88907b32221bfc7ec53c7933e269c0af82a1278e4794c1a5a2b933e5fccd5a9a2b317e416cc8d9241206e24dcc1f9a652a3257d4bf29a2932f661d4bbd915b2aaa5c44c2a807d1e8653f4ac485cf0ba657b44d093c91efa685c30c98d3133e00f4c0e901f278e3d247b88ea924f21a44c9358d3934e21acc698777321e67bc84b8659210167be75499ef1d363a741de57e5933e57d4d32905b2fca4904c8d89372fe66ad4c1f951905420804a0e94c12e9e6834c0193c92bda63a47bc98a50af62684d0589a71f5247448b3807d278e3d24c8595770d2267ca82dc99f323657d4d32815f054260fca8c97f3356a49044d298ad20b6562caae918932225ff4af69933207263a40c79a0b2f9a3decabb591b933e57d4d32815f054260fc25397f3356a646c4d298ad20b6562cd189189322222c481c95e7031e3c5ca4f591bb07e646c4d455a5ab4a267aae8c4ed2ba169964d191e52fe7267cbe297f33432269aa37d46f31455fce4cf97f31356268cd3282a1134213c4044983f29aa517cbe989a5315a3c1cbe0899f134613c4be989a5315a6994150808933664622be0d7c12a9e6b4cc1597b721ae6bbabe0c99f135613c44d194d52fa65f04783d58929f95ede4d5838b30565edad77daef1e0e67e2be0c99f05425fcc4d089ab2f822694c569a6509e257ac7ba99d904c24622764d83328754a6686a9aca9ccf55cc7335241933e49044d29299134e3b24cc589ab356a21acbf989a11f460b0c04e89a92eca3f64a2792330baa174cbb09acb31a2073cc6c598b933e49044d2998b13525fcc7d1598b933e662c92089a5011213c4b8889a3253249844d34ec9933e60fcc5394fca483267c9208ec9135260fcce089ab1cfe13c4bf989a1085653f4afe9589340a421a920c99f307e3b244d499c113565fcc4d0842b098a015492081251d726614a7e95fd2b121754bc08331299d3b2694c89a71d9268acd294e35933e26ac2788089259238d473391b69d933b2494c9317134d3b264cf998b13460a84a7e85cf1342562476489ab2f820224c1f8187315a675c253815f09e2517cc38821b24ca6a0ccc881db28ea406493e8e631d8259ba764d4fd0ba617547645a83933e60fcaf39a0521ad4a66d3c899f25324de2ab3c1570876559abf2c99f01065f94b88820132214cee4cf81a326754f369e689acb2bf657c4d64ef59dea26b2ad5c8ab13595e06bc089aca95752ac4d6506fa0de26b28eac20103ee4752a35c031133d69e6be2899eb5030d7cd4051a19352336c8d0526b90de21ac7fb51a1934e33148d050f5809643d49359a78aa9b5534a3589aab5df129ccfc815535dd3fae4d384a536055f36be6983e9de744fc7798eed1fd55c460af82a12e2256aac1fd83f134a6a0c0fb9532b5070a544cf5533ad0654ccd41983713515fce2e794fcb50754ccd4197f32d0653b43ca89a7133e44fc8f289a3007a12ccc1f89a5304e6044a99913f3506269c8f289a30b9e589ac08c9a130221e44a7e90012e9e66acac4992f273e13d404e842b2ea26264ae28f74aa6754ccc6e9683307e24ac4cf920134e223f4a7a8795220a68e489f899f134e654c4d189a535ba3e6c0af9109318a54acd1692692c2a49ec8e599a52c225c7cc499b03083243f4d409726aa676374b41983f1256267ca9998451f5669c4d3787951ffa26944d0809d2c260ad405e94d53606463486091193376604c09380ed09f213b4078965e9ffb3ff44d44fabb08a54ccc6e9683307e24ac4cf8fab34e269bc3ca8ffd330d3eae4cf9533308a3314d398d8f31ba53545fd8c3b2d0660fc4d2892b227e2f047d590e52e32554c7ff91ab0e6a1c745199a7111fa69bcd4591fb31ba3ff28fdc795121e47ec4d48cdb23ae47a4d8197d72fe23454c369923356a62fcbf089b920465514a6a8bfb17823eac8729719198a336cbeb986d135259a460889a5227e267c8b9918d1a9e2ce49748b292aae4f5c9fb98f92f3e5ba48cc9a5b25fd5516cdd9545134a44fc4cf99bb3026445c27a95cd27323d549519af932295516c8895451cf63da2cc3c9a505664f2cd6e89a93606403c7ba8039330e4ec425f84c903a2103c20c98909fff63747fe9533133e3ffc49598dd1876363cc229a8b22ea44fcc35910b34e21e54b419a6f198a69cca6a983f17f62f047d590e52e32554c4d29add1352336cd3e964523d245ccbeb97f127ea5804cdd8d1509ea61b4b499239324634acc2a942325ee4c9c59c8fbd32fa520cb2d8d31327e367cafd4fff9256637461d8d8f2a666114d459175227e61ac885968323f623f44879a710f2a69bc662899f34e65354c1f8bfb17823eac87297192aa659a460889a51a9e6ad47fe90cd317e26a466d97e123d26c0cbeb8fff29aa60fc5fd8bc11f564394b8c8cc519b65f5c4d48d4f2cd23044495913f133e517c32a8d150d0661b430f992325d2456459c8fbd2812)))) (q (q (ReplayFast.packedGroup 6 0x26842e685c926aa2694c5682012d1941864d2935520c25b1cbfc95e52aa247844d298ad2e462684a0a95f9307e24ac30e8f6f0c6254bc87857f9ae464184b6389a12b2a5fe44d25595ab2a3ba6b9189a126aa269477494df102e4b62b63d72313424d54cad92c9134a62b4b63968f2e4643544d05061933e5f14afcc9a72bf2267ccad94d52e46269c4d0959f26aa26ac4d19061318563eec7d946eb2b760fc4cf995b13526534b9189a1134a1cacafa9519314e52a4b6689a31f9265c4a1699471f2e38c47b88f7f281624c4b9189a1135215f444389a520e63c52cadc99f2e46268406589a50e564d54c569ac532b63e9c0cd818f25ea268c20489a729b224ac94c861d1dda41fc7ab9a251e6e3cbacadd5f5133e4d54c5e9ac8a5335c8c4d089a5315a4a64cad594d933e38a471695f51ea64d54c5e4eeda1aa3bb4d654ef1933e535414a81ff1de15c8e4cf94d52e4626ac044994d26aa0a5488384f5317a55ca883c9a526aa5a0caa85723933e653405e935529aa0a544d295f52e460574b4198bd2aa213d48838e8b1d1a60fccb28483092a118acb2d9650506686424891a7134d3bc603e9572b29b60fc4cf994d017a4d5414a89a5315a3bc4d618e5d094a57d4ca0819b0576415ca0f90d704020c7417092372c7647bc105955ab283267cd6184a532826534afa9667052a02f47b78ed71d922694b2591a51cba456c80c8eb3203e3dec9e64eb3933e0b9c4d295f523963accc0b96d11fda657a80cc99f234a6b0c4d28f6f017a0a54b33964b329a4064a448f0aaba3267c20c95d0b283125c4cf89a5329a6b0c7b791a5017a0a54b33964b22b6129472e994105ce472c7599723302d65064cf89a5329a6b0c7b791a5017a0a54b33964b20323c2ca44d355134a5224ca09459210a55742bd9aeca2b762b4458994122b556569aa89a5315a41fcb464f0b933e4d5414a8f0b2b29599e4cf80bd329a6b0c72e8ef1040207f40ff94492426407c25282e12cce0a54be791ef0416556abe7d355134a62b491b5667934a12941709723302d46964cf8ef13586129472e80bd052a26a418b8feb20324694a2482e12396599c80751a5933e6b0c4d483171cba3facafa8f6f017a0a544d2964b2c9a0afc8d2850b2f9e4754b9a8f7521ea473430e97fd12561a0c317940b20fe4354ae251cd933e26a4d6183171cba3fac8d295f5017a0a54b2682bf0a165f3c8ea97351eea012c4d289a9315a10ac30e91ccae6b267c4d289a9062e57d405e82952c9a0afc157964b29aa3dbc04191f304be5cd425d961922021874b7051d5933e6b0c4d483171cba02f414a8feb203256528d2c99f358602f414a89a52c9626a418b8e5d1fd640647b78ed7234a267c72e9ac32bea3dbc05e82951dae593415f89a52c9626a418b8feb20321064be7861d23aa3dd487a892b1da146967fb91d5933e269430e89a9085602f48ea892b23495f3e4cf94d5052a5f3aca0d9410af651627b7c99f052a3dba72ece5d031e68644d14e5d933e0a54d619a191cb944464cf829529aa114c228821ca34b3e5c30e91a52222179486d5ac3b29a2694b91899f329a6b0c04189a7133e4d544d298ad2bf25d1cbd089a2a3ab267ca6a8083052a2694c5691d5348a4ae2d61dac3031e268cafc89a6a17f267c4d1803732a957164cf8125017a26944d4842b0096571485f8f9721096b0e4cf95f5134e02f49aa829535866b942488282b5cb4d544d29a192d066b9427a95509de3267c77890192c56267c4d381a33432534ab15c99f034658ac08795f5133e02f414a92b7214a593428595d5094a0b9cb1d4ef1933e068c7bc994d017a3bc4a698efb26760c94d038033135268644cf8295134a62b4ca0915b1162474cb338f749df7267c0d194d33432269a778d723134951ceb519355134a51cc77892d8a3a7269c25291d305ce3beabdad7b531453b264cf829503fa068414155f992221e04b62594da27e653424b95f91d92267c4d580bd1f6a530cb83829501124064afc91b7134a62d4bbb90f91f524d2492487432e925fca764da1931854d26afc89092bf22444c614fa9933e3ea49a457f3933e26ac0448295135244fc05e9707329a28049aa90192bf246dc4d294c3316a5ddc87c97f30a264b24764899f21f60144d4654c3a6aa2694c5694c3318652acafc594d933e44fc4d580bd2bea65341c49a370402269414a917f2a824b548528e332f724d7c0449707203246dccec899f2f723de48bf80bd26aa1e5490f8e432fe64b244d490db1f2e41bacecd0fb1eea67641308ef4b29b44fcafc9355134a62b4ca69581298652acc61594db29a26ac719913f134a38b427895c1287610e44d492a51f7e5a0c847594d933e26ac05e917f1c6644fcafa97072a826534d1b90a521f608047ba99d904c23bd2ac0c99f2bea02f414a820109320a0a9afc99f227e26ac9af95809c67267c89f89ab2bea38cc0fe9a36ae0f57e4b8395f92c1a267c4d29355315a530cc5a977721f226aca6a90612dca268ab06d60d3432268ab83da19318558364cf93552c1a26ac8bf913f29aa26944d49707202213d4c269a012f72670ab1dd355134a62b4b0690d7302d3ed6be2899ead9b267c7178e3303fa3d4a95bc99f017a143c15f90a4abf3267cbe289a6a6ab4d54afc9ab5268e4adcb665749ae923ed4498963aad9b) (ReplayFast.packedGroup 6 0x7dc7ce92f535923e9c9f45339ad1a267ca6a81f7052a4ce48f99ab5227e3de40639a672d1a267cafa8f79019656248f99ab5227e50fc4d089a9308e4e8cd4391f3356a5e4ad43da87134d3de64cf968d1ef247ccd5a913f2bea07dc14a964d23564b0c9a3968d133e57d4a1f933929aa02240fb82953046699c8704f79a3e6267cb469ab5227e068c7bc94d5268e02240fb829509e25e4ca699a05134e604c7259a13135147cec1f968d133e57d40fb94d501120a548f9983326725a8ca1f93e12426268415b94cd271e4b24d4396f1134d6a1eb46899f29aa07dcd438295011260cc278886b34965a44bdc80c734a94e3eb51968d133e57d4a1f89a103ee0a549c780cb1f666b14b2689a3135246aca515213ad1a267cafa8295011260ccb5181f7287e59344d09589018e030c895921305c6473c4d493a335d24642b51d6a3356a44fc4d587950f161e04ad289a8ad4760fcb518781134d5a8eb46899f2bea6b74b51878b1352130425d879529aa07dc14a84a509121e0424684872ba264dc86491f301ca038c7fb970b30c244aacadc99f2d1a07dc14a8489091a0a22ad2c99f01125694cad56a38f1657d4b518d8f226e26ac68a926b307e4394b46899f24d653540fb998309ea56acaa850e58f025a344cf8cdb187653545fd943f1672687c99490e527965ea4cbe988f18222f04b1990b7134226a48d181f73306139c27684f535ba38dcb0082450f2a269ca4292f51ede55346a795ab264e5a7c91c96a930aa34ac69888f311da43c471b868d1b3e5244c0250f1a1e2187c8da92592a0a663c80d5805b00a5ed2935d83f2d1a267cb51913713566b744d4879529aa07dc14a926b2346586476e8ed91dbe3b8412484f709ce434c8f999b92b9a01f482c8f751c963dc490982f934be3b4c1ef92a926a20ec4be34ed39da666d42278781134e47b47fb5619933e5a344d49add2c32403c3c089a6ac335a344cf95f529aa50fc4d09add135244dc4d5926b0f2a07dc14a961922964d44788968d133e1e54b0c9add13523dec7248f750f023faa7bdd68d133e6b744d49137135649accaa8f7b2d1a267cafa82b3055646ac8a587952c3244044d491a335ba44dc4d5926b03ee38a47158e2d018e068c8fa8f532dc63dd428582f71fd63abc92195c90efa1074c408fd52816525c938901a9ef75a344cf95f532aa0acc8d587952c3244044d4943f13423dec4cf8795018609cc13690032cd93dee7bd9243084257247ea85cd12561e448b44f119e22593406595c905ee0be47ba912b1c923df40ab87812c0a4e14b5584f51e325cea725c99f018e47d282cd68d09ee41628a5d68d0f2a58644d4914b05660aac72590bf008e5b82725d68d133e1e544d49add1eea1e047f5514b933e5a343ca96192bea26a4a1f89a135ba44dc4d5926b03ee0a54788964d0196031c06195c905ee0be47ba914b217e392c72696e10486496a8d1d68d0a1e0adc8d156e1ad1a267cafa89a92dc20be43ca9619220207dc7bd80c32a825494b10899f0f2a1e0423f91caadc3267c4d48795248610a420e94970f02472a7bdc99f2d1a57d44d482f903ee0a54b2691ab2a4a3dec3c9879111da45a2a92d1ab24263dc4aa095250c3e5b8289bc99f2d1a57d4d6e89a90f2a53540fb8295011244dc99c9833350e47cc121983f1fe64f8406391f52c9a40ec7ba82b705ee0ba4d58924324ea119cc4056a3933e5a34a6a81f72d466a1c4cf96a30f0202244d4879522215a8e4cf968d2d4607dc14a94d533ce38dc71f9812b3cf5a8c4d487810f2a4446b46899f134e07dc14a94d535ba444480799e6ad4726a43c08795307e267cb4689ab2d46269cafa94d503ee0a542529857330613b42738455231e63248e59a812c99615e4cf89a7094a020cae689ab24d6403cc2b911ca5eb5a344cf81f701966b2420492f4b2b7267cb4681f7052a53547f59812ad1b60fcb46995b2e4626849aa96532aba269cd3c899f2aba269c4d4831720c213149aa968d32b63bbc42c90ab26465db42529b03315a5ec4a6a8295134a673477789a9133e55744d382e11efe12948309379062e1314b46995b2e4626849aa885925925db4d7a8ee9300244048d696f52b29673689599cd289201f48228e6709ea5a0caa84eefa6aa26944778eeeb15b267caae89a713524184bd8819b2e4626849aa8295134a62b471781fd333a559c9098157135662ecad590f72e42058cd358ff6b33b267ccce80892f755576b46995b2e4626849aa955d1352221c90c555d933e656cb9189a126aa5a3490c888721562694aae906129aa0a54acf808909e25ac4a7b912b2e8e5a34cad972313424d544d2886b2c4653fc87994df10324b62ba3d7471dde62f49d095d32ae638d424b8e54ab3f656cb9189a12b3e26aabddc99f29ee6672b46c99f20c2656cac482952d1a5c8c4d085cd0b924d54a6a89a52aba5eecd658f7f2aa213d4b3f89a72f8a5d54a3992e30f2a2124c018ef313526a549b18feb1d9e3bc47ba52e3933e656cac482952d1a5c8c4d085cd26aa26942e497bb29aa59fc4d397c528e66b2caa884f52eaa3dfcaae92c910264b8cc1f899f20c226a4bd897c5352a49ac7788eceacff267c4d2995b2b120a54b4693552e4626842e485cd3596554427a955d147a5354b3f90f913564584044902d2d2251f4733568dae46)) (q (ReplayFast.packedGroup 3 0x610ad39c99f2d1a5b144888cc5134e69ccafa8c3b29aa2feca1f8b39343e4ca488297a933c65c64aa98bc1267226acd5a96a313425c84482890f11ce5a846c79add1a2a07dcb3489a919b6468497a91e91fee42dc86698bf1a9e38dccc192e92fc2580427a8d9f16525544b4993d72aae30446959839249e627cbcf98fab2ab268ccaa8f6f02be64f4a3598e1134d4416b46899f2d8a24444d391052bea50fc4d0933913566ad4b5194d503ee0a5415992c32a2a586cbee995b35d244ac24b90ab2c926a5417098c930255b16b5196c4ad435a8cb50890b2d895a864cf933913565a8c4d196a132a93e76b46899f287e) (q (ReplayFast.packedGroup 1 0x65544cf968d2bea50fc4d0933913566ad4b5181f7052a5b14473890f1222269c8829a7335d2221cb2691ab1f3a629c9d38631267226acd5a90cd317e) (ReplayFast.packedGroup 0 0x307e5a344cf95f5287e268499c89ab356a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000000000080001000000000040060008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000000000080001000000000040060008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000000080001000000000040060008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 102, 114, 156, 175, 219, 231, 235, 250] 0x400088008000000000080001000000000040060008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
