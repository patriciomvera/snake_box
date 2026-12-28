import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x115623444)) (leaf 0x1622bc5382f)) (.fork (leaf 0xe615429813) (leaf 0x1fa3b4758cd))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x106a0b) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1468dc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x133e604be)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2d81f) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x150870)) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xff5f73ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x124e42274)) (leaf 0x1e22c456831)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14b866)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x102145) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e25c4781f) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x141e7c284)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16224446889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x15787e)) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 28 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 37 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x138840)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x157ea8290)) (leaf 0x118a2f)) (.fork (leaf 0xe21a432849) (leaf 0x6704e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c32863) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13e2444788b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1538f6)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12c651278)) (leaf 0x1e62dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63dc798b3))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x12622c41803) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x14d86a)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43284d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c48821) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x148689288)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d432835) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 47 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118e2a26c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3b4728cd))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x15369f28e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x5))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x10915f) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44688b) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x176ee65ca)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x128649276)) (leaf 0x1762d459833)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63d4798e3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043e879) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14c868)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x144e82286)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16625449883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2b9)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1762bc5588b) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 29 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 56 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 42 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(start h 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1398c2)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1a233448851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14a8e4)) (leaf 0x19631461883)) (.fork (leaf 0x1d61b435863) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1418d2)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1558fa)) (leaf 0x1a23346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1d239c54869)) (.fork (leaf 0x1722c454889) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13065927a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742681d) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19224444809) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x16bed029c)) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14be9028a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x111195) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 53 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 44 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11762726c)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1da3ac5686d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a869) (leaf 0x1f63ac6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x150e9a28c)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee19c23827) (leaf 0x2023fc7d8bf))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x134e624c2)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1962ac45883) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x173ee02a0)) (leaf 0x1d633c668cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x126645274)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b616c2981b) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x161ebc296)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d2394718a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x142e7e284)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea19431845) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23646a899)) (.fork (leaf 0x1a22c448889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x18ff1862e)) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d439865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 29 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 55 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11ee36270)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c855) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0xf61cc3585b) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15a6ad292)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d21a432849) (leaf 0x79072))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e26c4581b) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13b66f4dc)) (leaf 0x1822e45b899)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1548f8)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61ec39863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d22a453889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13d84a)) (leaf 0x10d1b3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1f63cc718b3))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18624c41803) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1696cb29a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16629451883) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x14968b514)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 48 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 39 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 52 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 43 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11ae2e26e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3945686d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1488e0)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x4e01c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee35c63897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1528f4)) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xda19426845))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12a64d276)) (leaf 0x1762dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043c841) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1656c3298)) (leaf 0x1ca35462845)) (.fork (leaf 0x1da1b43584d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x109147) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844f899) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x146685286)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1ca1a432845) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a626c49883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x63e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d432855) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 30 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 42 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(finish h)⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x122e3e272)) (leaf 0x1822c456891)) (.fork (leaf 0x1b61742d84b) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1181d1)) (.fork (leaf 0x102a03) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15e6b5294)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x15687c)) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13e8cc)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a81d) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x11e23445883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x14f8ee)) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x14ce92522)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1a433827) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc33837) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2c4578ab) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 44 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1368bc)) (leaf 0x1622bc4782f)) (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668ad))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b875) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x14fe9828c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce19c31827) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1346614c0)) (leaf 0x1722dc4b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x172ede2a0)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x125643484)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1616bb296)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x19222424809))) (.fork (.fork (leaf 0x105145) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be27c4781f) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x14267d284)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16228448889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x18bf102ae)) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d439855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 45 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 55 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 33 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 50 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 41 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 62 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11de34270)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1e23bc678af))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1498e2)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x6b056))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d88b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13ae6e4da)) (leaf 0x1722dc5a839)) (.fork (leaf 0xce19431843) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x104139) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x17e6f52a6)) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1622a453889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12d653278)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba35469855)) (.fork (leaf 0x18622c41803) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x168eca29a)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f821) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x148e8a512)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16a25449815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be3446784f)) (.fork (leaf 0xea1942a835) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2b44682d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(filled h 42 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 39 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 58 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 52 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 43 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1378be)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a845) (leaf 0x1da394668ad))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1546a128e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32849) (leaf 0x7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10c15f) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be35c63897)) (.fork (leaf 0x19a2b44888d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1776e75cc)) (leaf 0x1b63346588b)) (.fork (leaf 0xee1d439863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x12964b276)) (leaf 0x1e62d459893)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63d4798b3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b635c69853)) (.fork (leaf 0x2022043c871) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x164ec2298)) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1b43582d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x145e84286)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xda1a432825) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2bd)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 34 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 42 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(start h 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x121e3c272)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1101d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15deb4294)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c4d897) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e675282)) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1857032aa)) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e23a472869)) (.fork (leaf 0x1d22e454889) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3646a895)) (.fork (leaf 0x19226444809) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x16ced229c)) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2a4528a3) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14c691520)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 49 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 44 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x117e2826c)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0x1e23b4728ad))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e434839) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1478de)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13f8ce)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfe17c2781f) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2444688b) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1518f2)) (leaf 0x19e3346584b)) (.fork (leaf 0x10a16f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13b846)) (leaf 0x1762d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3d4798e3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e635469893)) (.fork (leaf 0x2022043f879) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1626bd296)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b435865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea394718a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x143856)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xca18c22825) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x12e25449883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2b5)) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 29 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11fe38270)) (leaf 0x1822c457831)) (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466891)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15b6af292)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3686b) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13be704de)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619431823) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x181efc2a8)) (leaf 0x1a2334658c5)) (.fork (leaf 0xe618c29833) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12f65727a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14e86c)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1662ac51883) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x149e8c516)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 48 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11be3026e)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c234467851)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x156ea6290)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x5b036))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x140850)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17aeee2a4)) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13c8c8)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x165ec4298)) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43282d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea39452865)) (.fork (leaf 0x1822844f891) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x144858)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda19422825) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b634c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1622b45282d) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 30 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13a844)) (leaf 0x1e22c456891)) (.fork (leaf 0xf617c2d853) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43d875) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15eeb6294)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d639c718a3)) (.fork (leaf 0x1be27c4d897) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1428d4)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1887092ac)) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1d239454869)) (.fork (leaf 0x15e2b45588b) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13365f4bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xfa1742681d) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x16fed829e)) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14d693524)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1a433847) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104177) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1622bc5388f) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 49 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 61 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13683c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4758ad))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x108177) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x14f69728c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13466127c)) (leaf 0x1722dc598a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1508f0)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x125643274)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d83f) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x160eba296)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x15222414809))) (.fork (.fork (leaf 0x103145) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x141e7c4f6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219431845) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1c23646a899)) (.fork (leaf 0x1a224446889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1578fe)) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762b4558a3) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 45 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 33 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 50 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 41 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1388c0)) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1e23bc738af))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x149862)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21a432829) (leaf 0x6a054))) (.fork (.fork (leaf 0xca12422843) (leaf 0x202384688a1)) (.fork (leaf 0x1b627c4d893) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x102139) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15e2444788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17def42a6)) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x15229c52889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12ce52278)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1686c929a)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x148e8a288)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xea19422825) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d42a835) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17a2b45282d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 58 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 52 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13783e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x1fa3b4728ad))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x153ea028e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0x85))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1376674cc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2344580d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1776e72a2)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021c428831) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x128e4a276)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63d4798d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043e841) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14c8e8)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x145683286)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xea1b434865) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2bb)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 38 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 56 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 34 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(start h 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12163b272)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1f61ec3585b) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x15d6b3294)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13de74282)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x184f022aa)) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22c454889) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235462895)) (.fork (leaf 0x15226444809) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x16c6d129c)) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14c69128a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x114195) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 49 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 40 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 53 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 44 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11762744c)) (leaf 0x15e29c4782f)) (.fork (leaf 0x101153) (leaf 0x1e23b4728cd))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43a859) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x14785e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13f84e)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x151872)) (leaf 0x19e3346588b)) (.fork (leaf 0x108a0f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1de39c53867)) (.fork (leaf 0x1131a5) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x126e46274)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63dc7a8f3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x161ebc576)) (leaf 0x1ca31461845)) (.fork (leaf 0xe21b43582d) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x142e7e4fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0x112a23))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2b3)) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1d62b45588b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 29 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 41 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x11f637270)) (leaf 0x1822c457891)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0xf61cc3583b) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15aeae292)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a432829) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13be70280)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619431843) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1816fb2a8)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61ec39853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x13d8ca)) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f63cc698b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18628c41803) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1696cb594)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16629c51883) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x149e8c288)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21dc39867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 52 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11b62f26e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4668ad))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1566a5290)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0x5602c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1386694d0)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f821) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10f18d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17a6ed2a4)) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13c848)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e635c69853)) (.fork (leaf 0x20220438861) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1656c3584)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43284d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14227c4c821) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x146685508)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d432835) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 30 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 51 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 42 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12363f272)) (leaf 0x1822c456831)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15e6b5568)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1568fc)) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1d239464869)) (.fork (leaf 0x1762bc568ab) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13365f27c)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x16f6d729e)) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d69328a)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x110a1f))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4784f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622bc5588f) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 44 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x116e2626c)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac6686d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b839) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x15069928c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x134e6227c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19626c45883) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1736df2a0)) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x125e44274)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c4748d1))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1616bb574)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b435865) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14267d4f8)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1b235464859)) (.fork (leaf 0x1a228448889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x18c7112ae)) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439835) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762b45588b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 29 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 45 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 55 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 50 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 41 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 62 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x11e635270)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642a849) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x159eac292)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21e434865) (leaf 0x72064))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x154878)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1722a453889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12de54278)) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1aa34c62895)) (.fork (leaf 0x14624c41803) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x168eca592)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14e29451883) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14968b288)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d432825) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1da2f45682d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 31 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 48 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 35 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 52 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11a62d26e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3946686d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x148860)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c32829) (leaf 0x87))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x137e684ce)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842f859) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19a2b44680d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x152874)) (leaf 0x1d63346588b)) (.fork (leaf 0xee1d439853) (leaf 0xba15426845))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x129e4c276)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043c861) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x164ec2582)) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2682d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x104147) (leaf 0x1d2394628a5)) (.fork (leaf 0x1822844f899) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x145e84506)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1b434865) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x16626c49883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2bf)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 30 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 51 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 42 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12263d272)) (leaf 0x1622b454831)) (.fork (leaf 0x1b61742d853) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1121d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15deb4566)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2844f89b) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x185703604)) (leaf 0x19a32c6284d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e84c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14f86e)) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc2782f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14ce9228a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622bc558a7) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 44 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11862926c)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1aa15429845) (leaf 0x1e23b4668ad))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x152e9e28e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644b889) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x136e6627e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2444688b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x176ee62a2)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c437851) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13b8c6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b635c698c3)) (.fork (leaf 0x2022043f861) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1626bd578)) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1438d6)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2b7)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 29 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 56 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 50 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x139842)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e234466851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14a864)) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac3182b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x141852)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619431843) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e23c4580f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15587a)) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22a452889) (leaf 0x1328b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12fe5827a)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21742a81d) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14e8ec)) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c71867)) (.fork (leaf 0x1c62cc51883) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1458da)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10e195) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de37c678cb)) (.fork (leaf 0xf21dc33837) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11c63126e)) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1e23bc758cf))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1576a7290)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x6604c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023846f8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1408d0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11718d) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x153876)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61d439863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12be50278)) (leaf 0x16e2cc51833)) (.fork (leaf 0xba16c2a84d) (leaf 0x1f63dc798d3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x165ec4586)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ca31452865)) (.fork (leaf 0x1c22844f891) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1448d8)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ca1b432845) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d432855) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da2c45688d) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 51 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a8c4)) (leaf 0x1622b448831)) (.fork (leaf 0x1b617c2d853) (leaf 0x114a27))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43d86d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x15eeb656a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d639c71863)) (.fork (leaf 0x1be27c4d88f) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14167b284)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe61ac31823) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x188f0a2ac)) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x133e6027c)) (leaf 0x16a2944a835)) (.fork (leaf 0xc217c2d84f) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1706d929e)) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2b4548a5) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x14685c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x105177) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de2c4578a7) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 49 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 61 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40d2243c359206506e60dc8f5288f306e47a8446f83723d3a230c1b91e99110e0dc8f4a86830d047a2444186823d0a21ec3411e8110e61a08f3e886b0d0479e434386863c9a20ac3431e49103e1a18f2288170d0c790440986863c7a1e5c35b1d8d0f061ad8ec4877b0d6c76143bb86b63b021dcc1b11d490d561aa8e9487630d54749435786ae3a1a1aec3571d090d1673b835d068a39a21d0c35d1cc90e7e68986ec82b734440ad40439a22010a19ac33512b2349a1ceccb7073725ac5c84399947e34921cbc45f089d0dbe40b8dc710290db63958cf511dd0dae68c804101e10da63ca881486cf1d743af8d3486cb253c5d1898286c7024c1844361a09a413c1afc96d1a490d66817800120610d4e5a28b4706150d3e6778be6809f347c1d2804f07590d1e3848d2486873c6c18a8f1c86833ce43d08f3a867f3ca46b78f2a867b3d547ab819d833a1f0468d41b99e8e0c647a440fd81fa3bc2005c00b1e023bc419e800b06960d6c78081b91d6e3b1c76c800b1e063b84775433d9d96359476641b99de23ab46ac8eae80170d7c0dc835b1d920d2c75d83591d560d5474d8341067e0d0c1a3834f067a002c8eb91d51c55002e0058e38867b0cf4723434f869e39421a3c3471cbd0d0e1a18e6e867f0cfc73f434186a63a320dcc35b069606c41aa83571dba3b7c7668ec71d6e3ae47578ea71d2a3a1c1b083450682399c7348e631cae06e472a43619cee1cec739435f9dc23bba1aec35d1ca60c4472a435d8682395a1adcebd062e3afa1a5c1b106b23aa20d8c35b06ba0d2c1a283411cf239ec7398e671cd2398c72b81b11ca90d761ab8e8886b70d5474b435986b20d5c1a98e8a86b30d5474c43579d02000c74143559d1e0c4c7484353867e0d2c73e433f86860cfc7364343868e0d0c72e4347869e0d1c727434f869e0d4c8ea91d31c510d4e0058e36869f0cf4722434b867e0d14735433f86860cfc72d4343868e0d0c7264347868e0d2c8e991d11c4d0d2e0058e34868f0cf47214345867e0d0472c433f86860cfc725434386860d148e891cf1c490d160058e3286870cf47204341867e39241a08343239a472c7104343801638ba1a0c33d1c790cfe19f8341239e47347114341801638c219fce3f067b345471d400b9a2238b2004c0091b7e002a19dc0091b7a002a19cc0091b76002a190c0091b72002a18dc0091b5e002a003c0091b2a002a002c0051a8a001a18cc0051a86001a18bc0051a82001a001c0051a7e001a000c0011a7a000a18ac0011a76000a189c0011a72000a188c0011a6e000a187cd171a2634c2186cd151a2234ba185cd131a2e34b2184cd111a2a34aa183cd0300150c16668800a8607311400543019886002a17ecb2100150bde4c0800685eb25fc00342f392fa001a177c97b000d0b8e4bc800685c325dc00342df92ea001a168c973000d0b3e4b88006859725bc00342c79276000a156c93100050a7e3d98006852b1ebc003427d8f56001a138c7a9000d09be3d2800684db1e8c003426b8eda000a134c76b0005099e3b4800284cb1d9c00142638e36001a130c719000d097e38b800684bb1c54003425b8e26001a12cc711000d094e387800684871c3400342418e16001a11ec6db000508e636c8002846b1b5c00142338daa000a118c6d3000508be3688002845b1b3c001422b8d92001a114c6c7000d0896362800683fb1b0c00341fb8d82001a0fcc6bf000d07b635e800683d71aec00341e98d72001a0f3c6b7000d0796344800283c71a1c00141d38d0a000a0e8c6830005073e33f8002838f19f400141b98cf6000a0d8c679000506ae00386770009068e00386750009062600386730009061e003867100090616003866f0009060e003866d00090606001866b000105fe0018669000105f60018667000105ee0018665000105e60018663000105de0018661000105d6004865f001505be004865d001505a6004865b0015059e00486590015058e00486570015058600486550015057e0048653001504fe0048651001504f6004864f001504ee004864d001504e63248008826f191c00441358c86002208dc63d001104663078008822f183400441158c160022089c609001104463038008821b164c00441078b1e0022082c49d001103fe24d800881db126400440eb86da0012074c36b0009039e1b4800481cb0d9c00240e386ca0012070c3630009037e1af800481bb0d7400240d586360002065c3190001031e18a8000815b0c4c00040ab861e0002054c30b0001029e1838008814b0c1400440a3830e0012050c1850009027e0c18004813b0604002409b82fe001204cc17d0009025e0bd8004812b05e40024093827a0002047c1370001022e09a800080ef02b4002407181560012037c0a9000901b6053800480d70294002406981460012033c0a10009019604f800480c7027400240618136001202fc06f00010176036800080b701ac000405980d2001202ac067000901460328004809f018c002404980c20012023c05f000900ae02e80048053016c002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1cd475740fd9d8e3ad47628edb1dd603f477e43b987723b547708ee887833b841e08eeb1dfe002c78c4797867a3d8219fcf751ee61e5c7b1833f1ec91e5e1aa8f33088211e420ac33d1ebd0d5620a8797077a3bfc1aa83c11dd91e5e78a83bd1df23bc47898f071ad23c121dec3551dc23ba21abc3451da10d561a283b91dad0d161de87970f320d541ab879306891e663bb8ea28f2f1dbc75947939ce61ad47384007a042001c811478fa0b6001482e478ba0d21e2c834837f20d51e2e68f878b20d20e2c835478b9a4226348354789a216187c88647878f121e1c693916f182e45b23c4cd1f0f121e1c693916d183245ba3c4cd1b22da15ac8b74787a2da159c8b745d78bae466464991968baf349c2eb477fa3720cec8dd43cba38200248e143c187723b6c1e5876f06963ada1dcc3c10efe1ddc1dc477f8ede3ad23bbce9d1a32021c74f427384e634723b7cead068e3aba3b6c07d00e51dae1878769862e0c323b3c79510251d7e57d8af91a691d1e00083770e8d1d5666c8c0317d11d1e193831c8e8b2fbc7038be88a4b454429291528e832cbc39ccbff17d91cde375871885c3349c17a82e116c91ca63d0834704e51c764c48bfd17d90fce1f98a131a3d1c6e287830a8e33267c4d2844e8e2f2044385822b061d1c56691870f1c1e2a02389cd2716ce37e45b4471184b2098c3a5470f94f2348a386c2071a651c2e406826f10211c261fa83eb061909e668e816b04f11c1e63b8e0f18fd1c165f48de717e11c066498d268dff1cac37dc90f0e911bde65b8b3918ed1bce68d819b0aae0762378cb3116660c2a376c7ed1a351bae4c484671a3d1b9e067848508a11b2668f827f05020a1418683e70d9234ca36ccd1f075a013c69384f509da03a436c46df823a00e407946db991e2ca464046d9813a0c3236bc0cf0c62114206ec0dd06191b562a485531a651b4e4b58aa48da3355412646cf8502053c12746cd8bba0a1412546c99a3e15241f483ac8d8f083403941458502082c0a2824e8d8b26744d1830a8a2f349c2a884ab09d9145628a8517061902ee05d80bf06111b0e25f84bd061115562a585551a651b06690861f07911afe5138a31061d1af6691895315de291c35dcc8f0d4d1ae66918a7f1bf22a02121c74d04861d2235bc49b074d1abe15982bd1b2623ba353ca7b1a451a8e2e784a90b811a7e5b18d2684f30a0413d409784e609e404b869d85060c3234dc08501e11a668a88ba722a51a3e5638acb061d1a264158d348d0f2ff44c88be88d0b09246a8824c8acf159c6038d1e8d071f840ed8d7903a91a0668e85b30b4e09ca33fc83d107234d22c7ca5f0b1d19f64c7830a8cf71e6c18545d7a32e46642eb8c971a4519e640a8dc3102519de55f8ab9061d19d64c88b4517d119ce2f2841a8ce31e045b6466f8b6e31da017c02f1a3119b65c2866b953e3492334cb3d16760c2a333cf8f1f4919967ec82871fb5198e58b8d248cc337143a9465f9a4a32dc52b865d92d2196e5528dcd153d19665418d2284cf08bc133830a8b2725ac61c85928caf176c12645278a4e34ca32ac77b0ee1194e120825b0e9d19468c083212305193e6c482b28c9b45448a98baf17620c3a302cd2512d632dc3024649861e253454146479a4a2c34283464598f637cc640464388a236a4226463f8f7e2fb231ed0b9219118ce3df8c33131217ea317d11706364462311cc3317e518868d186208b97172c8d646218b9646aa300c6011a45187e58d8d248adb1ee43cd856c8b77243c48f85bb1a39182e305874e8c23347c17782f5139d183e15a8d850561182e6e18750866f0cdc305460d99ce32cc4898d0c8c17255c69346098f9233c45f746078f020c3a302c5b71535180e4af8aa28c03107c6cd84208bff207440a45fd8f7e30cc2fdcbed1c3e2faa2f8c81d104234d228cd1510a32454a2ebd1970bce46622e9cabb1a69172e8d38339235117164328863061516de52c85b68b7f338c686423984720c2a2decb39073916ee11082b08b731efc5f945b794ae0c2a2dac80d1bbe203a2d6cd1b0fd6377c3f44599995a32d469a459792ca27f22cac2f7061d164e69089ff1c0227f22c8c953191e2d8a263c4c71a45163e52e830a878f30143df8c3313122faa1e1cd21078e36741e1458b8c6230ac2c3c63716722fba1e3c3c71a4115e619c86108aef1214690415982b21e1c69345759a420c3c27c895f1409022604486eb1a4515c669384ed09ea027428a830c86f30e041bc456f95360b44550456d862a214c3bc87708a7b214c297cc9518f1147668c82c500f203d228dc2c5042a0ada287c79b1019143610482ba8a1734944b48a9a8a130aec6c682b48a0f2a8c6ff8aa08a07349465b8a3f153513fe64a8c99083513f668c8085058a03d227dcb4116860c2a27cca1114160c3a27bcd21134a30a44fe44e39556138a273c467089e139620184050611131e2638a7f09c72abc187437986f20c2226fc79b16861dc208fc8171bb6204208ec11d023e0c3226ecd8f1101136e65b8d2489b328f4520830a89af119c68c448b891634945558aa4899f280c69044c79a4629ec1718a7e8983127425bc3fb07ee0c2225acd1908ea127e03d80f0893b0dec1cb43ff88020ffc184449b879a0f4c1864499a39247621acc3592075125e1ac9038892b0d6481b448d86b2) (ReplayFast.packedGroup 6 0x44143178789222118be317911c891b412c246446fa09211ba230d04708c11e2e821843c86c3001c3c5878f20820d84828478f8f1e417a3c5c78b20d90d6680883588873403c21c440ba01a102a243d0090775001e44d8487000e401c3d89016800f001c812489b9fe222667ee88979f8e22567d888939f4622467c684439ef210d619e8f6688133c2c1d0433d8f0e0cf422184351e5a3c24204433d867a3d623c3cef30eff3b3c771435d9cc60d7224cce6106b90f2e24c83cb0efe46fa1e5c3cb238d126624c87870efe46f23c3c3cb23891946328917f0f0e45d2328c65123111e4e3c9917d0f0e45ca3c9c651230d1dde3bb917b0f0e45c23bbc65123091dbe3b7878922291dbe3179120892f125c3c49112892f18bc88f4495892a1e2488744958c5e446a246c48d092a0d8482c44958f1e419a246c78b20e911be237848d06c2415a246c78f20c911be3c5907288c31184237836120a911be3c7906288c31e2c838443d887a11841b0905288c31e3c830443d8f1641ba1acc359087a1ec480f443d800e40b221cc49708721ec480e4439800e40aa205c49508161ec480d440b800e40a21ddc48d07761ec480c43bb800e409a1d8c3b108de02e4798843c87630cf47ae43a18742118421c840b1e5d0e8619e8f5a86bb0eec3b7877707620d741d08792911f00fc68c466d966e1df44298770875b440423490fe863b2e1c33640dd8002347c1d6804f01ba0c72363c1bf1a3e070404f86b68d132ab4554868909c515de4c98999131215dc22645f78bee1b4a04bc0971a39024618980910d8d223616181550499222e0cd83c48fc7118c3f147a788c6348c64787e28dbb0c4c37086dc8ecf206c3b34073862601e403944f59922349c64c8c950f4e13d2444c61f159a114a058c3130162024403946d18502053c36886ce8cab033c10e82e70c6206b415e45bf862a1952004c0090b7d164e2c98d208c1b002430645878c62161a308cbf9183a2fb217cc2eb05f113c6162850c86cb00141b244df862a137a020c2ef1a3e0bd4020861083b70acc6bd82b681c3349c07080e909e1076668d81d91ad6076a2b7c56f1a4915b65a1856c815f0c5c05747f38fe6346a20dc41b1a45221e000893e910b2d946934883800a260a320c9fd1a410cee19d864081eb03d468c471f862e1c7a43fca811a4521f65518d2490f72a746924879954a349243bca7d1a4521d6000831c90e729fc69146cb80061b2a438c9d91a3d21be4eb8d1e90db281c690486194023482276c4ed1a4d050618a814088331064691441d883a348a20fc41f1a45108e2118d2288431084691485f862601ca077c0ef1a3103e607c8d1881e303c468c40f381e6346207bc0f71a310e961d28d1e805b0c4401643a38746347a42ec4f51a4d13ae2758d2690b713c469344ef89de349a279c4f31a4d077e0ef8d1a90b3076468d41d583aa346a0eec1dd1a351dc618a877084ef09dc68e427584ea347213dc27b1a39215e1d68d1e87570eac68f43a7874e347a428cb671a4d21265b48d268fdf1fbc68d47f18fe2346a423c9cf1a3d1fae3f58d1a908b2dac693484393a2347a420c33b1a0920fe4ea8d1e87930f2469043bf877e348241ecaa11a491fd654d8d248d2f0024686464b96c2349a283c5071a49103e18986dc877b002432543579a361efc60287ee8083380c4ea403f808200fc68f86971a3502e620780b91e1e3c447838f051dc234640928ef11dea3b941ab80c59d96031476640b9877a3bc43fa8d191dc23b941ab8ecb01723b3241dc20910730b9c15e4677a1ba19dc86f41d783ae346a1c2c385071a0c22066c0cd01920c2241bc46d15de114241acd2512d6140a415cf8910463e2a2c8c5911a4d1ac625683088c4b0024312864a8d170c444c586b10d150da640d83689017047c385881f061d20265618ac91a69201e02a830c900330ac3ffcbef1c0a2f9a3c9c7931ce90ef61de8ef88baf175c8ce47fd8bae466a3fac3bd1df51dde3bb8ea08edf1dbc75847ed983a2fba3f4cd1f007601641d346c985060a0468f830d065a1b241d6479986f60dfc1b8879917cd1f9e691895315fa29ea3b6c0d104261db23f2c24b1ae2093a3f1cd2308ce11b468f87e192a62a0a3efd177185a45e23eec153014609323e5d09d07aa427a3b6c31307f61db23e2d0dd1562437a3e0cb0d1a491ede68f83a501c20e9a3dac90f0d4a205a3d9c831040a0c3c002830c8f63405417590128f5f3fa47e68fc48f5b4274509909e8f5711346af845687530ea468f45838b0630ec69044d79a3e0eb46a483a886d7135c68c80c306d51ea627285c08f4f0cc469147a597fe1d123d1cc8d190e34d2372c6e30dca348c68c846301e11e7e2298da108991e7661986c517cd1e666198d208f2f349c19885e509d91cd65568aa91a69160668c80f91a9203d22a5c581032215121f2c7c50f960c2a175c2eb1a390f1616482b28783346c2a5820703b10ee60cd82b286b730ac287434b81fa1a121a1cd1b01fa0b4c0eb43419a3e07e411489ce867f10b45588d2283730f1469041b18fb21f6c185415986221a2a0abc7d50f9e0c2a07ec15702b2346a06bd09d07ca427a005c33f0f2e06e41a083551e6e0d0c1e083b9001606c41a5835b1e2e3c1478c8ecb1dc203f47658f051d3a035c68c40fd9d4a3ae407e8ecd1e0e))) (q (ReplayFast.packedGroup 6 0x1c9c3558158824b3c1c0928f04940328045cc4a2388c6116250fc7230e4e0c2a4bccd1b103e1efc4bc405380a6286a50ec2f3059e21e250dc0310059285e0f582250e9528563a781e90e91256e16f895a9423348461986b302ae1c5a2bec57d0a89283e60285b8941b25ac5ce4a07982e28162b38d26935b348461986b30c811e3618581570f1a26b2501c035005903ae07584330619280616f8b908eb3170c2e047578eb21d5c69a49b38bbe26ca050c0a1061927fe5948c7a936b26d443849fd996e27b21edc3db061902362fa85c080eb023403a498385ca260a4fdc37b1a3d27e612982610e9527de40d830e93eb02144ef45df84b609043a545d98ac2177a288c5110bb215e22efc5df067527ce86990e2868b3b841a24499807e03c21aec499007e0d724f8d07f212127be68d818d03e5011e07a804701e107de7c481f71f1507ce68d830d03e600dc09749ed9a4a138c32d850712c61bf418749eb8e060c2a4d6c353135927a63ca8b99053e205232dc65b1a49279e69086b31a4a2c5c38b89e5955e1bf441e49e3a26a45124bbc9770fdd27867c488311f15277e0aa824693bb17442e049d3968a274a347d0dd0d1e437a4edc15509e527666028be893af196412f86a693ab349c597895317fa252a4e9c945110d0e0e1c483830611087e10e821f0611084e10882130611274669088611bf6133a319cc050c65273e7c488291f15271e81e8337207d270e87f847b2201144e81e8335207d14462898510938321e412c87f4937f349c5978bfd0f0616424dec2cd058234ca3b9c7730ee126ee63e8e1f18f526d66e0886e93671c444394089811203c24d8cf071e0a04ae094812b061926be3b8830a935b0c2c3ba8770934b4354873407580ea217a4ccd03d066640fa4c1c1a70561063e02b818e86a30d4443a498183f2079c3a5495f9a4213e4187895f10d925fe231844e92fb1fac0fd87f092f70f945f4497986ae25de6e986ec92eb12143d54973867e0c32288c5111a6525c60f682290e9525be60287bf18562faa4b6c4531b46113a3dcc7b90f7a0c2a4aecfb71f99256e17b887c8b271acc2c949598d220c2a4abcd2509c60c3c4af887892ab030c231845292971a7c14a884492870ac46bc82b68c931d4c6e6874c83fb210c0fe8870898f348c26384e30dd219224a0c4e3061e253443f493f8aa2152a49ec703081d24ee2b9854492731efc3eb83c51a351c0616082dd056d17a62f48700926f348c65387e6926b02f4060830886670cd41998d229267347c2ab803d074924c6185892902b124be5a2835303620562496c22111a9179e47a87bb11dd077e2e785e6825f346c42c8d6d03bd04b6097812d1a6524ae68d855702aa24ac0cf81d69257346c2ab8155064e249c0eb49298fa21f341854927832e0c22492c2e505791c5e3208861059e1c5a491c7c70f860c2a490c69102b1129625384a50611247e018869a92370bac1a387489233346405e88f6922f1f4c6198be6922b0e9c6cc83aa8b7f1f0c2df490d8f060c3a177c84905de1a7a485cb2b165a0c2a484c947110d235606188d4920b0b140618209057923fe5d18ba5061d1bd637a86dc8bcf179c63c48fd8f922ffc5f946b189561ac234dcd1905a61a6a0c7c0310182063c01648fb8442347247bcd1905a601e407844bb82da050225cc4bb09720c22475cd1b0aca05540ea8d7703ad07ce0f781f30619238e042841a91b7347c1988565074923663e48c050e89235617282c9031a0af22f3cc930bce349a3d2c7c90f49234668d82d30292075a466cc8f165e31e2465c721081d11ee23d8afd1a45226e1c783910611226659a8b370615225e4b2888688ef225c57984771a45225e57b8d1e866b0cd44aa8d1e912b348c57786a6912744cc8a34891a266450a24ad127220612523d9d0e121e11e2e85f90d08f0f4284859477fa0f6423a3b5d07b2125121e243878a8ddf3f7c7f946df9fbe3fe231cc6391f9119467d98fc888873ecc7e7443d88863e921ddcf691f010cf619e8f7a86c33da47bd400786c20eec21e800720890d861b0907c877719441dd889b2015194631d88991fe918ee31d88971fc118ee31c88951f9518e631c88931f6918e622188911f4d110e21a84431f2110d619e84351ef90cf6204833d1ed5123e00e801b1a3202dc36f43f58c3e123a1f5c3f5143228841f5876a892720a410087b2892333e437743a189261242099c493026501162498044854b18ec15242a38c720a8a0aec63902b90d161a28ef507421e1c7864409868a10243bf8ef68baf19442eb47b18ca21ec2464d14d22bd231e8a7915c918345348ae48bfa25a44fa45dd12d227922de87d876e916b436487648b3a1b643aa458d0d921d522be85c90ca915b426485548aba13642aa454d09b2159229e246908686b33ffc1ac48a5a0020d62451cfd51fd522867eb8fec913f3eb47df400b80163e7244ec00b1f350d1644e83451da522767678ee6879746c41e54479a35e0f2a220d1b1236910568d791b4817302e47c243b181723e0a005c0b900163e1a1aac3b11ed902e644e841508f2110405c83551e6922761d88f708ffb0ec47b743cba3660f2a2e5d1a50b95175e8ca85d68f63464c2eb4793a3221ff23c7d18f0ff919468b486508f1345943c94777a2c61dda3b7d1090edd125e88384968c5f) (q (ReplayFast.packedGroup 6 0x34ca604cd27191e0bba603cc9518f930064278c7897cb1dec68d4be192a6347a4ffca3f196e27fa5eed0f7092d2f6e3628d208a7b2d1c29e4bd98d6620325ebcc2b0e15015e6928a410e06141a016c05700592f562b4833a97a32cbc6478c8081a7034c1844bcd818603ea5e3cd19018603d25e1ca01061d2f060bd8a3d12d20fba5dfca6310ad284669089ad12ca28425dec2c504952eee25784b106112ee6242845887c7034442f43ad875a22ea1efc3df07c634ca21ac435087a199c0fb8f768867155c53183a880cb10cc69287c51a450186030806504952ede68c807f0b012b26871862f959243cc3174bb580da01dc125406980d201bc12549f7903e27da4d5cd1f1356267c42b8a631a412ece14f830e8867437421990de87c742741f1909e87df1bc44a4888687bf427c84e83df07de1ece69087ad1a3d0fce84e8da7213d0f8e1f983e31a4112563d984948cfb265433e4baf8d3245148989134975b348458886b310c12eae588874897531f6459e8be689ef34844b584f6974f117c691439b98520e6a4c6c19503320c221c5cc2b02ae2f9a1bfc38b06fe34844c68d1e972b039c1864b91848e01ac1264b8b9f9a3f8a128c5e5010a0942092cd191dc20492014c02901e5002648e80088d3b0a0434e48138f2a30e44078de51025247e68c84631a32030448f4b879a4e1e0434f4a8381862a0a5c2ca4f14a60c2a5c1c03307490ae615c8d5d05612e0610486cc8db732dc36d468b861202ec01645278f7a1a2a292d15122a6149429348b99fb222e47ed4b7f9a360b2442c43a99a3e0ea46cb83a6961f13ec5874b5796ae15e25bccd1f0a9e2d42364c6c90a9e347a5a6c529061a2ebc5a64b69992a2da23f4c7b70fd20c325bbc33722711af604286bc96eb365c20f4b738e661cc41854b71810a021c44a4b6f81fa192a5b5cb090fe90cd6411811e86670ccc19a8d1e96d3348c23a8085083d2d765ae8d268d931b2468f4b679736376c5ca4b659a4e323c5948b5c810f021c68c4b639a36155c5ac46c9922a00e43644b61909e32546414b5d910a37544224b59807a075a5abcab11a492d4668f83730d6d2d3e0a68246969b000c1874b4b9a3e349c19886d8969325a44434909966a242213dcd1d04f6355c13b4b4182922cce1698246964b05342764909931e2422578cd1f007211d45784b239326283a590cc0517e52c7e01c83a6873b30e41ce46d396121b4a58dc58f19052c563dd87f096272ca4587ccb719050b1e041841e8473078c16382389607422c69090a3214a1eb483c877e90e3118c1fe896c83fb21c40fe82f3061d2bfe391893c95ef03c403480f295e7151c49d42059f123e2c1008205061913fe64884ff0662349a578cd1f0662153c1d24aeb83ae026442c409b848e026c1254adf9a3e0cac42b41238d661d32090c121024634ca568cd1b0f0a2ffc3f545e7921e179a3cbcd270a9e1e5a4e1c06f00d20912204c0350332075a11dc23b046e13b2092c3450812049477849998ba20232490c4b712fd1f1e39287c70d5a248245bc5d508351ff61998d1e8fbf0cd44bd88868baf1f7c2eb43ad875a22da24ac9c3075a12523bbc7df0eed18be1d6862e890f26643fe435d8a26121a003c9990a260d74003909288c3144c230463b93320d7431d8ff888df144c23748a78a26229a1d8c99907610d564cc83548173266405c463993320d7431c433d86ba266419e4acb86ba266431d8ff2887b26641ae843c886b26641ae8434881326641ae8408868b26641ae8344913f002c44f47b18fbe1ec23c4c7df0f1122fe4e188be9177270c45d4497875a125a3b7c3ad21fa1dba564c9c322510cde4e1912a866b0cd419b8d2282e305c40a04ac785ce13c2024c1d70092077255fc1a1034a0c2255dcd1901863464233804695730ae46b382ba956706b40d78308954b19947f348bd97ea2fec69a48b9917a22e41874aa3861e23fc4b08b96954321dc6fa8872953f292c526830a93ff323c4ff4a9d81c60c3254dcd1b0fe6375437648eb9a3600f416988ea952f3464233803301e12a5668f803312292a4e69086b318721902548cd1f07a600e41d541db8c6e33c40ed4a8f86ee0df41844a879a4602142f2841895070b140ed4a81832a0f1248bccf1122d180669184630c0103160628d18893b18c424e4a7f81fa1e141274a7d965223fc4244a7b834e0b9415c4a7992a20c3a537c2e7016a0ada534c35d133210d4415866694cf298c1d34a6585a603c2531c3cf07a234ca4f2cb0915d11a8604280870d4d03de68c80f31aa203da346c9e51a490566350868d02b1298603f8283049d29560aa8a5494bf346401e84750d3527d62f289f494ab00f42b281e08447213c68e822305ca0aea524c7cb212241dc83f4a458ba20854342498583622f9a4bdc98513160c2a307cc0512f5142630785090c6e1c1a51cc0c3058a18b40ed4a3793122fb244ecbfd17e1002e4cc889d14723ddc4e38a37001528e61d8800a938f07dc7b149c3a2462cfc89249999e5203f4795435d86ba3462289c5131a4626644e38d1e875b34641d689c31a3d28de1aa80b892832504691406380c6018407a4a35833628ce2bd854494631c9c3558920945f20ac7b24a2d9a3600c42a88a2b82aa075a514c0c312fd012e0cc8a1a805f012c017802c944f346448f8212944b) (ReplayFast.packedGroup 6 0x30cc40846df8dbe102a0a5cd1b007a052a6c6cc911801362e6cf83a28297346c0a58d898aca075a667c14d199d361e5fe8b2f17d13616588812280e301c402a8b949b07126c48a4143828605026c0cd1f0aca0e8a6bcca47180d35de0aa8cce9aeb422c1f9908c9ae734948cf8cc52341290e8578d73215e349452190b09ae7348c1fe90b08f5f3f4c3d74d71980a18220efc5cf0bd2077c70e8c7c851f0a3c68e429d9a3e0d041148e0510dd0a6614e8299061912ee0a584ba9adf3e7c10b8fa0954b34747e28fd1154908f611e822f10ed35a60618467089d359e42e8d7110b5359634e87e49ac311ec68f4d5f80a20c32092c0c5024935762338d30807700ec1e983a89ab700ec5a84d598c6e18b46404d5795ba2b3c32c4d5596ee45224d0c99b13420c2a5c1c4751705354e602863e9aa333dc6a7c7d310012e8e6938ba31089249e0cf89269a9b1bbc1ae4b799a3e0c3401c8b789a930cc442b4d479a4e2e8c5ae428b9fb20a2c7ed4d458186063416482229a870b9c06789429a8317441264d3f85ce066c16480b50c560af269ec1551a7134ee25485d113b534e61698a60930718c44c147659e0e3c143b287631a6934de24280b708a134c624280b708a934be3168a289a5b0c2c5c2888697b72f6c4e84ba794b6294451f8ba708a934ae062812497673ee47e68bb294131acc58b8a089a53125c84a49db9a4e15444ed4d179322265c1854d159a4e2ff4422484d90962134185429389360a4c5314d139a4611442268afd14b619623dec9950f790486090812d0e993446043808510ed2a262718a89151a2852687cbef1c122fb2686cc2b164e2fb2685c4571ace1152684c62d1879341e3ec8770972f2e5c6ff8b989a0b1a941ad811f06161c0c50b4d0381fa055434f4d0188fe11742284cff833e065c2724c3f88b630fa384d09d0e12427a67ec40b1fc63fda67dc5b30b560aca286c2c30a1933e61048ab88847052c276406d883601b4211480f9052203a205c51308150d76289835c8873144c21c48a58a2622921acc51306b133ce6918c950d4d33a62f48c808acf281c2b38d1e99cb1f4c487881099c31ac42a7854499bf030c68c4cdd9312347c1fc845f0e310ac617282b099af3484588871699ab0b0c4924cd3962e20d2668cc95147e31ea297ca470a5d29ce67a8a5118ed29b63e290ce84bf097c5398a6d03f9333e2f28246999b17a4648824694f71e544128814930729ec6ae898299971acc487870a94434274510909e976719947f147f192fa2ecc3f845598b9a0cea1edc559140e347a06bd09d213e035c1ed4817991e2c4a2c1c817102a1ad42c183be8fe71fcc6e087f092af1a344ab46a98d52207c4084cc984fe0d2a663c47715de24ca661ccf51983213c2f34cbf80d22eda65dc281049932e604e885c99671c0c3a44cb199ea1714589427f850a09fc6994caf802e00442724cab994a320a36ec6f90db932a668e828102d609ea652c85310aa0c2a35fd09d0d7e427a651ca5b18ed327e2f485cf18fd159e2b3856b1a4e2ffc68d4513a00a0b6480140b98a2602e464e8f7e817302e47cb4c9d9f123e2c6c08f76993318a464bc3f912fd324e693878512a6192c70a869e990f0b0c067819b107531c62f48c8f083d31be3ad8761061d09ae11a826b061531b604282d3048e31ae6c1824498d32cbc6934c679a320b1457b4c5f88b211ac22e8d32893f34641848935093d316e68d88f515a1315e68f854f064e0e9262ac993164e30ac5fe8bf280a7067c0294c539a4e22146fb884883eb1c84392830a83e307d40f88d3298a32cbc2e28c8290f734943fa8e0b10f502be186869d010601860348bb500c202ba627cbf11bc62f9a626cd1f08be0cc402741f79eca0eec68d8f931f2a07dc7bb83608c9f030c16482b58c9e0ad2439c873154211a62348d1e98970b0c10982b2924b08244924c499a4a295c2854ab5986616e22e9cab50ba5206661589f70f7e2062623cb0d188b187c228409f849a2e4404f849a988702141234a5b94b63492620cd2509c60c3c4b18878987f11946994c3d858a030c1594a7d953e0fba53ccd27191e23fc53e8b650f0229e261dc24d1aaa093a617c083061930b669184211aaa108a612c5e30675307e61585b8914322847e88fc4983b349c648869e982f2bbc5238ae897830b14533c215057926ae1108a6e917f1c8439283529177347c36a8a668edf264c4d543378ede0cda230c76f1175102e205846087630ec47cb451381723e6219bc337117d123619b913a88df11bc289848d21112d162379084892f11bc84140d3a1f2125a068c0d101a50b6616c8d1887df05fc1f747fd82f605dc4d4838a8fbf06045a286c50fbe1ff44434a0f98562ce45074b69858a084c15b4a7d94fa349a57fc631058a030c0d3892494cb28ec3718afe94ab05fc5e048e39a461794471400998620022518c5e916d11ef63de8a3081670b4c52a40538166014a349cd190d221a4c5328d1a93a726444e949398fa624e2609c54f0aca159c68d87c90e8924b6316892c94bb213437188ca89fb346423184fc9213297448445278d22149a5a6c52b16992a865508d22809702fc02545d988e6176248ac9151a3d0e7e043839e8777121c1dd4c0b9326347c60589aa982321544298c0f9352269c1854c0d996e3202605c5610ab6)))) (q (q (ReplayFast.packedGroup 6 0x185625081910aa215f22b4c20915fd12ee10b886685ab185425d429d8ad20b520fcc1f90539292e69d8d268f8f262c3e349d39496274a0adc0fd02b51bbe72a8d1c84d72ecc68e41d383a609aa1aec6ef06b939263348e489cc72bbc4f24e31843601e412340b180f202c24d8cf071e0a38c44d84e6181fa21ba72fc5e90ba21f9c6934e5d87f2118c4b64265972e09943894875a1ce433486a4349869221d2048c07d012133560c68cd495972b2c1ae4d5d86e2119c6ae8dad1a6d396e39a85069cb333dc4cf8be694fb33c453e88168d2f32f434b4a199432220a72bcfe30dbd39567e28bb28b7b1e6c2de43e787ce1a72729d0cd21a5220e27188ff11060c3a728c5c5102d18ee48783f4872f0fe41cb440b8c76102a437cd2717fa254c34f484790de38144234d6d8bd235b267cc2c319f13686690896b1b41393e23184b712d924de58689369c9b27344dc85fa9c9720bc344466d8f3619b25c9c29f1725277e2e889de9c93345c4a2830a8ccf24740b244438cce110a723c3710dcd37660c48dd89c8b0b9c11089428ddf18e433286ee9c8733646458c809c8332946684e3f8d4a1d2a71ccd210d8a38e271ecb271a4d29564d38a549c771c0c305488392c625444414e399a4225ac4d641f783ee36a26d7d0a51b5d38de68c803d059203ca0a5cd1b059206540a5411b88ce0eba08ac11b022a34ca71ac49b075d2276597889c9adb349c42e8d6d09dd12ee2b185c908d60b6c19d418b831612ea715c6690ffd1da66788c008c9b18dc3168c79192914ae715835c8a5345448a9864d0a5614a43b44e3397fa3432718c00518dd38be4c682b2921b24343894e2d891a452215fc2bf057938ae3bb86ee8e8f2eec3a34e29a0f2347c690908d0f96144a510d09d213e288450c4bb186e234825a6cbb116992c0e68d82c91ae50fce6d783f31605389e06183c49b13424470a450d85ce14326b9cd1b007a362217ac2f51ae5102668d8565081111967fd843885ab185423282d49a8305546a04ca99a3e00f46ea416b995205aa5cac1b10de22fba02cc059172938967c98da89c2f2fac70b8be6840308043414e238de2055c5f74c698ace15946348bee95bf0f3456f4171829205c2710c4931f1538568518dae9c2700f45bf43e787ce09fa6f4c3610ccd086610c821b06112b1e05a8ac69ad72fb46f48bf0977f2ff45938bbf1bd22fb2124c2491ad6092a707c6671f711e4e104888c8eef199c32846218eee1e4c3104e0da102424238dc1570e35382e8698e09a14636bc8604db9991e36e255cc9531a29142655c82170a11381e2b48d329c073e247c58205062e20c2204c4091a3538068698ac89bff323c6414dfd9fee102a6fcc6671f723f326a5cd4b1a3d37de2f08d329beb08242ed828511192efe593889c8ab3347c1b88bbe85ab0b542ac4d4b90ae352c1d54df3977627726f8cd270ba205542b28bbb09d92f0e4f48bc29bdf349c2b283a09bd714a4295830c9bcf2c9c38e4de592a6323c4eb4de390361e043f748fd99e22cbc47e4de185ee19626efcb3919e236763e48b208eeb1dd43c88d06964b1bf42834a6985ae11f42ac483b816a0b1441d4a5d9a4e1744592493795de264c574425f88ce2ff465389370fc61b8c68b825e8b1b0c2c3818a5c8b131f2c83b43f59a4229a43598b1719650e866ce8d26826f11ac19d4107967233c465b8b6081db04dc08383b301da16241fa83a10b19144e3bf8512928b25145a44ddd85a20b2c32c4ddb8d4a27b26ecc1831a4a138c37e86469baf2abc5504dd59a3e119c1d24dd392a22db26e7ccef0a5d10d621a8d269803325460045f18be2047a6e5c4510c8621ca6d0c6c51b410a3e7ec828f1fb51a5e4888696998333c46604dc9841234726e3c14d02812c864c48b209acf359c69349579a4a2c5c4ab4dc58c3e2c343d5480b86d20c3c352880a9b83258c32d4dbf9a4e0c3c47f827d0e2528be7bb8a2e9b7b120422d8450945f0cf45174dbb85ba0af244bc949112d29a65348d20902f28fc40b4a2f8cce28bc062416596321a5a0a1c165028536e64a986a69747349c4a88ba29b6f25244b388869b6b1a941874a7d90c6219436285c512ce29f26b9c2df099d20c64148831061d0a667ec82991fb535be5868ae894d31b1453441e983d20894408443582aa10d2534cd210d662c5c1218a10948728fc692486d947e25a44e947598bda1d62267cd21099e37144364a1994320c3a3c7c78f0c4110d62f48c8f09d903166b780c508691e1e6b780c514d1144e5218786800f35bc0628513000d18ee0628d6f0c7522be52188ae8c7b290c31e4639818a35bc31c433d818a0cf2565c0c51ade2b2a21ec0c51ade10f21a2c0c50689199e6b78666913f35bc44f400b9ade002c7d68fc08b9735cc2e546219ae618826d7ca43216936ae6b78faa9b5335bc7d44da7948642da6d2c7d317fa33c459789890c451986330874e9b43348458b86ad0c81358e662887a88af113c6b18456987f1e545d28b96977f30fc5df4d9d82aa174427649ad962e26b242dc1650281044e276811310b5366e68f84671265246e10f88d482d734740b58d1d050209e448d827699cb1a944188ce4999b365c6664b5997fa347c2b38bff16b2346a6cbcc8f010a348a6caca4711991df63be8c1c9b271acc12187169b232ce44004d8f8d66) (q (ReplayFast.packedGroup 6 0x39be51d8e6e9ddb083c13f824c989f2ce46274e1b9c362faa367c217109e1b3c68e4eeb97fe2ff468d803d1a3d3ba668d85571c253b9e49a8a9706113526693878519220bba50cca191a4121263c28c9110912e1e68f854f1a9116565c385951089020e041824893b31f244ec4c4f99de30a44cf8c4e9833082416186d0940b30645024ee597fa1c126f4cf771a363d8c4158de898870b142ea821518852af610a85d501351b0641e86c10cd52ade55b8abd1a692dd65938b749647251c5a44a09818639723e1cc3914111dc63e187708da73474369801f00c12ad66158b3916451b4e68e869d061a1a1404a827a89bf218c26f459786a6301455a43f19612165a1f4c6d31a490b6616c824a87cf0a0414183e707d20fc41864d5b9a3e155c00c801b1ab50f5e1eb827e883b1e1460e406b80d61072211c4231a4d1b6603686d8962732445288b12922324044888734935f1e6c4d74ee385a61a74030814f0d093b7e4c38c169c37386c5f44edd9a3211d457b4edb8fae2dd66158d0e805b2afc016441d9a4601dc5ba841c9db31e84139441d80ee01ac20e4afd86fe264c32144698f563462229c61f161a114a02fcafd08d1017602e805f08992ae655c8d269daf0dfc1b88d871a3d1bbe69584871efe38943774ed597fe2fa2769c22701610966120825915412b2e7e28aca954f2c5c37e8aa69da301e45994a0f99e2283a236c46d1a310816102882b1a35357e0978aeb1abd3b3e6778a510ded3b3610b884f078929ce65b8a72945728ac68d4a2d9a360b4c5164d639a4a25ac6b14ecb8c3a189c6994ec987f2328a5b9c2c5041229ba4cdc99b16e53b1e2ab8a349d8b2acc41d43ef9a2e0fbc1854e63924e155c2a24c939926349a30cc9871cc515366208060826f153430c82d7026d2cce0aa8b329d4f13ec7534ec38c5225d2760c14d0d09392626c8e489adf28ec6b74cb9997213b226ac42b0849045e26a81170d091dc65a187708c4b120c2f986249d7f32dc6924ebd9a4e25446a34ebb8b8a31e275ccd1905a6377a75bc63d116123e647c8d1894d315241e8c3d109ad184e3098a689d6b349c3bd8b2d0d3d0a4e1e683d3052523e62b48d1c87bb1a741ee827e908323e44204eb39562196a758c935089d1e066938781174a1c4a149c29705251b061af86c09b372cac6cd4eaf992a131a10dcaad043519c64a986709b8334942718dc1061d324e6538c929d5b26f415e46079a4e23fc4248ba30c0d3aae53186d510ad14be4278cf50a5d324e6938c1519253aa64278c9518f9018634e806106193a9e65b87069d4b1d446e8874a966f349c60a877b166e1642751cd271d432ffc705cb2f0d3d210657d8840980f1cac5868c0684372aa427186950435301e33e8c16936b213c603488f8c5e382c87146db947e1b6a420ccdb19162102376c93508ce116233fc61f0a0d163626c858c853726d468f429785360a5c186421b8cfe1bb2021c88f008501ce10d807292eb0e1c4ba4e9f89061142030c07f00c105660ac830a9d3b1c0c3fa4e9b970e07f20dcc35f12d606e25c5cfb7171637f22a5c5570a9529a62a98a689d330eec4158e249d2f13ec5a442ed8c5602d41764c41850231023c8c7910ee51fc6693818903561e043f8864a9d2b187c4f64c4182a61a12176c1a705da2f02338cc4111fe19c2749ca3f1a4931f663e8e1d18f13a467f184389c5706c47154e8f91d223b45f34e8d97220c32745c03d08ce03ca744cbb5061935e667a8d7883e7006c00c801d03e53a1e85388ae913b262444e4e858f5a41e2741c953074139f668d82c31cf9384e7098d1a9d032f844214e7f9a360b4c5b14e7d82aa077273dc6ab09b139e623384568903117424084529cef035c18b86be9ceb25944d64e739a4242343e58d889757138c4178734886b323c21a4a2b85a628aa220c6b3175504de2f08136879711041e54e71932633dc5f54dfb907a37ec3354e6f99ee1cac49b45939a422c5c2c94a939a4225ac58b8a929cdb155c08d440b9f8a102a735c43908dd39a63598242823700f408d4dd78dd2375a733c7110bbe2a820fec9d703fa1962069d0e301a533e61728cf8977302dc5dc4e658336193a72ac61f182d38be5a290949c431a9447f447188e209fa6f2c19b114926be49489ae85a30b44187429587b6155c2a888450d3e0a540fe490b95d60c32398c7330e622dcc4858d9b92922d2223ccd1f06f6366a20ac41508f10a7e14f864a904f3c1c6378f04904b20944138d34912f2cc444b4361868a0d826f1d0a71b510346201840501a238ba6efc03d08ce03c26dcc5d5010a092a6d3d0d721cd080e7c482031f150fb6557887c87cf09fc1f683e685270a4c1488a629a1338847c44171832a05c2418cf8910623e2a59ec68910971a944084775967a212c3ba48a5842a3422237c8a508dd0d661ac846e914f229445345cb86b2229a220c5cb088110562e58414915f369c4574dab9b4e431a6d4cda721890ec61d88daa817302e46d544399ffa10e2689cf951b5132c63218d1298a32944658458399e231421b7c36f0b051e36652878c82e3082c0b84db79b72348a69fcc291bbd34ee5958db69987378c68d4c879bca348a44bca3d112d00ee01d8d1e97072e0c68f4bb3844234fa4d6c9ad1a412bfe3188c8690cf1cac66143ef82f60fba3efc17f0fbd) (ReplayFast.packedGroup 6 0x18dc6c34f2388c6126245cc33308f10a2e45c8d1d00060a2c1864c7d8bd217942e88d23148e31f2790c6a5103e047a312c2e90afe189278fca3f10e2348a78ecb1712d627043fa84f90e0625ec3e14b3b967625125f8c99317e102fe1bf899313121b9c690402d817e00cc0164e1b841e1a125f8c7c919ee386a1f2cbf107ca3c744d48e1a97e32cec4d38bf09e3b0f943348d0e8c7f153c615863e9473085451c4e9f86e23a7a78dc7bf1e332ce46158bee9e2f1efc2c54bed98521b145f64ef395ee201c48a43f187e2348219dc2cd067518fe2b285670c7e346a773c1990c9d3b4e5978ed29bf737ec6924edf98661aa24bbcd1b0f7e27dc4bb4edb8cee000c4b94ed78aae3b5a5c2cb8516453b5e1b98a3293f718c476b8d191a4a1cb43958c9713f628242c94ed79a4a32dc472872d11da2ce45398ca31de6346469288e50e5a23b45398c7710e2164a55ec08515793b4e6488c1a9cc70dec7314eab86f635a274dc4bf09c93a5e3188d1d0e5a33520f7c1ef02a20782745cd270652145a740cd1f15de3a02741c32f067e106272acd270f0a2ffc1774cdf90ee021c07844fd99be13f271ec34704ed188e4cf86229bff30ac1b44ded931a0f126bfc5671c362fcc2a78e3c99a7349c04380851b2e344414a8594998b02dc07b4c93967230a45f344f786e213da628c17b02ee261659c8c291309107620e8d26986b32dc6068ded18ed2c7616282130575299e10b884f0ce129865b98d7d158d28be6378130912f267444b49f5947e2cbc6ff488b98523482439c7d316e921b63df8b7490870b0c53347c186663a0a3c3c6b31872143a306cc350c191d465888ede8e67347c1bd8c4c8c1b2c74306467185a627d22bec1910af916c66958a2e8a7f08241628a60818b1e1c0628d1a88f73314692444d90e60ccc1d243419a3600d457542959a46060c0c484e3147e21da0ebc5d1042a223202ec4bf0b6212f42d7893500ba0e1c44d8d2100f2113442f405d83ae12a46938953191e167c2d88b3f068211ec0eb805d0682263c14a84bf097a24d42548d27191e16c4314888b18a2349223dcd1b1926305434f8b7101fa0b14123444d868e334c6924341868232dc69243418952349c0eb8c8f097e12f449a8c990c5216bc75887e7010e254c2cf85b1167e0d046498c150d3e03f41628246868312a414a81d71a4e12fc25e89350c5234942d88d1b111621b46478582852b075c2d78629052a0d040bb817912f626543e043418a7e017214ac1d70e6634841c3805d132a075c3998d21070e01740e881e30b5e16c425f84bd126a0c44361829510be0d1c2548d2712a62cfc64786291cba25b422684e708f6349430f89d7196e1d444218d1b182a0d0460a86708f8325d469047339a4a16bc2d884bf097a24d418886c3052a217c1a38b1710690a5618880790d85075e51f8d2480bb075c25f84bd126a12a469389530b3e16c459f8629052a346c445805d0e6616c425f84bd126a075c2548629167e167c14a8d1b19e2222a399cd251692394202ec5af0b6212fc25e893503ae12a46938629167e167c14a8d1b111635fc23d84631b6e021c42f805d19ea1ccc3e08ae880bb0174421c61f0b5e16c425f84bd126a217c1a386291116347476986fa852b349c4a98c8f1926305434f807901fa0b1412341d7897e12f449a85b10b5e18a40eb8a3f1a49075e72a846708f612a469389531086118c2548d27191e1f8c23384bd167e11ec4a989d71566075c6028e9a83af346c23d895305920a5401f81d701fa21ba421cbfd108539566bf8ab3058a0aca6bfc44f0e56113c22c8cf51ca924c618586ab126124fe0bc893e87630ec47c480b906aa3d947b18d7f1f1506ce0ce81b29cdb0dcc755421b8436346a12fc25f1a45165e4c48596935f05e44d7473194761cc24ccc20f13311bbe7738d18887b10f4377402d802200b23f8c7f11a3536b60bf8e9681a336b40684937947624da6d0c1771b41397e2548b3f1856354a424c8491a4d1dc6431877096570e1c76b4b2396562c8a269c19b1db5045e269811694d30dcc534461994761862708ce8b1a31152e1b9854a9bbf377c68c4dd786f639b263fcdd71a451a5e61b869698f3175472f4c698aae31a24a2ca3d128903b661580ec820f28fc0834c1b98fe384463c44df8f9a137a420cc1b1081063e1c4818e816308340584053871a014a444c46d111125ce4b990dc9d333a640fb466f82f6060465b866e9e2b007400c82049e27008c00f82049e2341e44e290769e1f00f44684f0d8ace386a785c72306a53c2601f80f083bb17a46488d9716810126279804903b93c1e60287bf0bf53c165978ee486c7032c013836280570f2401583be96cf258c5b34f03965e3632780c54f009d1aee19983250d76348a77fcb2918193bf65c487f499430c6433b4c9b9936328469a4a2f945e37a2303cbff0c0d136e26d88789df7329463c4e659a46021420d841f0136038c0304b559a32011c2a6493f8f3626bc5aa8b988b7b30cc2de42758c62399203bc629095224fa033c07700ce09d24b9d0df00ca25ca77cc6fd0ea11bee35587250df502863188a28809301240504ef79a460cc44714ef59a4e020428a8d6683970b2c167883e8393072c0e480f09de7127468f4eef9a46118c03d841a858f348c2ee842f058d36866908c291b41))) (q (q (ReplayFast.packedGroup 6 0x1cb40068013062618b44b38d23147e1cac20281ed06fe078c27387ab09f6347c30f80770436160c03b872b080a18b40f6837f0f56187c18981e309f634944b38d23147e06044318dd10e76141c11389230431089e0f689671a46218c6928f8d147e060418981e309f6346c1138d23020e3492113ccf11ca2320c69385e91f2d086e67881071c92264470287d91ca238ac43187ed1a4e309c39d8c830ba21fd42838c8b1f2e2e2439a8d1b0ee623cc10d407780260034395862d0e5a07b41bf84e71a3e259c6918f8d03c610143d5861f044e0c4c6e88583030206c418984fb1a4601dc1a3807280ef218c0c08d25147e20d42838d210432346c114807708d2349a2c1c72b080a18b40f6837f0f56187c3968f8d03ea312403c8347042a217a234ccf11ca1086647c8218844f0c4c27d84051a4a28fc67881071c9234744c88e051ca238ac43187d9044e1fb46938c270ce6320c2e88c8519163e5c1b38d1b0f2227b20f6c7251a4a259c6918a3f1f1a11a467881ec88d3349c6478d9b0b050a6e1bd84e6845330ac28742198f223c8427141ed862613ec39584051a4a259c6918a3f0c5a00540068f8d0e5a2d8403c821900e6174459983471a3607b46928c49128a187c7ab41ed8b8a0c2c4918b0f0f2211a441a85071a4229ac53884e312da119c68f829b13b207b41148ec31d4911a6692872d0c3e22243cf84691a3e27641c38d211bf62abc5388f9092cf0034009862d1a4a1cb47cc89670e5610844904f998c5a1cb41bf872b192d259e678800d00260ffc31683131a4a3e34396872b1cba118c6908453185226144b3873d18913e5e00a800d04323b42423c8471a3d3e565fc87ec983b349c5fe8c1c968302145a0473d8e7a1cec3204f939ba21c840fa89290f0d028e05186849f2313e414d4f8f8bf201222dac5b51a3524fe0c08863127e320a7c6ccb71a4917e607284ec877b17e41de4a3d80420064162869d00fe08243f2465d9a4a28f432e4f878666254c23c47518e5633d43a84dad830216dc6d6490b9a360cac2ab890a9ce700fc01e87ea84a3054c34e82509b9f0d4c6e74cc5998a34621f9ce7307e638527c2c2091a3907f64a581fc9f0717546d7c629096617025eac62b1d891dfe70a8daf1aea1dfa5dcc46717710b6e23e82db17a93bde69184751ded3e061078d1c9c3b346403c8eb89be3349c00a83271be11ce659387388ce701e442f80b1068e3a9203ecd2300fa19ca4a3cd270ef62d744a3830a9af314bc70e8d789efb18c461e46cd810a1b32210c37f070e2a4a08acd27182a1e02082c41b0842041408a46e7870e1b9a55accef15693dee51f89b48a0b14141394f79a11a348445488ad0b12125a772c37f06e23b9468f4f75865a0c32363c6c703a90f661ec83d69ceb1b1473a4f738d4a1b2a6dbcd210c3e0e1c22846a79a4636dc64786a69a6f119c1b88d368d770c9c35d8d269197219446548b98faa26a451246a791721a9a7b8cd1f007a155c233837b0f6d3dbe0cd82b49ea33ddc4158f509edb2a942324f6b93222c8a158cabf05613da60e381e50fdd2a9e5578aa69ecf11b44b64f618032008405745b18b6219427afc7d31ebb30ac5f9441188261044123453386fe159c2998704805700ac186477d8efa349a7adc81b023e23e27acc7d319ee3152696c9691a593286650897296d734944b58b6a915715943e48d1a915322a44558d7521291f0e4b587c292bf34844c4895e9eaf1e7c68f4f5591361eaa7a9ccf71e613d467bf8e249d63347c54784671d613b7668f8d19007a11d476e87e88bff241c2ff4ce9810a092c6dc8ce89e9f2ca45394f4d8bca310266fcd230cb2017c66f4ef381e61edc7794f4b9036047a35ec0870d793d261c383711a3e3d1e6788b391a9d3d1665b8a3f1905208e16e82e91a65081e10388231a353d0e10482c5056d3d0643b8aa11171357e0798af71abd3c067808d1e9e7f348c51d86589d3b3f447f3491d920e247469a477993263b922d6c7790b5936265fe8e9c8f5b348484587ad1b11275664789d49e7b3e247c5882d106634d2428c8511a4d2f865f088449c3330cc5ec4c2599e206c479a4b6f99e2238443288631e692c7e58f869c957317a46cb841a88e711cc612460997fe1822478cd27191e2ae2428c0fd16de3864428436d91e20db268acd27164e23fc187894f1a292c96592830e9e7720ac68d4f398186346274eceeb0ace3a7468f4f378ace155c68746d19a3e1b442ab8d5b15be0c3274ecd8b1b65294e5298e9c970b0c2c33e8b848853437421490de9cc3092c12785e91cc10d061e683409b67159c77583a4997b218c539491390ca3b3a36fc6390cca1b7a0b2ccbd1226309c0b24c3f879a0f4c05744c59b6613142ad8eec89a330ac61f44cb899613441234f358d8a324a65dc15319753cce6148e589ae7346c0aa8d729e631f4c786cc2b17cd2fc66028bf0970f347c1988857170e3c32797c5670a9e2fba796c0c31a313cae52c893c9e5317a42e78c1a9e1f347c23a803d11b53b5e19183489207345c507485b9672303242ccb9100910db6481836c828f051c42d471189663b5a220c90f0e561102147c2430e9a08a4187428b9a9a0a3c145434186560eaa01acd1b1a3e00d41a087e910b11c3e38885df0e1d280e7878d1a8703067c1c08a029e4f1acc3884f258c62) (ReplayFast.packedGroup 6 0x346c16480b508ce377c7088087021e160c68d82c9016a3844084810f08ce0e043e98cf11b21160e69185830d661d442d187d319e230cc4c487ff17d6393445f892f1392272c5268cf28b470dec36b458388ce346c4278d2119e2160c5d986311af21b9a2c1c7d31b210e061c086310caa0dec25b8458824b04947b2835501720e744538aa51eca0d5405c8fbd1a5607da0f7cd1d1f8a19944514125824a02e46958486824b002c2c181251f5e0e742e588a71fde12f47de8cf11a5607ba2c1cfbb1142229c5524581868a121a2a5cd23096e3bda0f7c487058a3d4474c8f63031a00f43dd884f0bce1cb474b87250e42143c1e3835308ce349c609879903de3bca2a2cfbd1f721eba28bcabf1249143e6788b2f0f4912fe2438e991ea223547b14125824a34ac74c83550172088c4538fbd154912f668e8fc50cca3a721edc1a1124907c619684d6824b34841b88f65024a121c05c800b07b607c447c43db9ea23ef445088a715490e767e28d1d00161994451422380163ef445041f19a3a0e746908f631e723354313861d125a119c678818d03e233c47b1818d1e720b247b282230bce22fc52f8d23192a306c692439d824a121c05c800b1ec63d947f785cb1a3a22847de8f51031a33e20f8cf650f7e3d8c01e8f191b2228145ff83a71a4e0f3c0598df503e10e5e692896b09b50d6e2f485d10c890c1e1b8838717e2347a181cb390ff90a5651f8d2483db0df40f642418f9a243c3c342398592377a118c3331d4507b62318377007a127a0f5c6031a4902461fd809083cf1fcc68d41cf9a3216046b080f480d701ac68c40ed8f360e7203bc50f0f3620540f58bc280d73494396806b0c52073c69081ed1a4e01dc3958e5d1a4633c440b4077839e348403580770e5a03b4395823081db218c0f68d27039e348403580771a4a1cb40f381f502f600044b4872b124e31d443188650c5239741c38d2307de347c2ab8d370a96115401e87111cc6119c07641e790c607d462e88df11a623140f68d27039e348403586291a4a3e34396896903ce08e472e83731212347a11ccf8d00d618a40f688c511a6237c62e81e70e5a1cac64b4231897e18a472e83071a4503b607683a683cf34944b48d1b1a4e2ca469188f91d7a25245ae8ba50482207c54d81e7023d07b60e78d2100d618a403b872d0e4a1cac6e88e5d070e348c68088f90fa607b442785c51a3a000409b82310ba212a40aa823905a615fc2b98eec8463346c790829483db01ac31481cf1a421cac3968e5d1a4623e46928f1f0e421c9427d8dd100ee3e340f68c2b0af608c4692865f15562abc0008c2b0af6202c4f48d1b1b8215444938ce51cf908c64f481f50a1e1cfc6ed41ed80d618a425481cf1a421cac1c3872d1cba348c6928d1d1e3e1c8439280771f1a07b40358629039e3484395872d1cba348c47c8d251e3e1c8439284fb1ba23e34790829503ea1e444f6873f06b507b668d8551185608c411c854519e20f6c0f6861f0d190a566e88d251f1a197c2718f5b0e761cfc62442398aa2249c2a241ed8aa213ec2548001061617144d7879b127e2c3c0f680fd17323a2c28b84f31a460c8c5a68c9500321a7470d42318aa212a43148a33124e32bc4cc4227841e31020e7cc29044e01ac14a81cf0a9e34fc68f41cf844e073c69f8d1e839f08c411c872d1a4a01ac314896b072e073c113829509523e34233837b0606136c4e08b3919e217446ce87c917e6300c10d8bf911f22aac488829a8607187c56d845484631cb4692806b0c5225ac1cb81cf044e3e344cd8d3f1a3e115430f87f504621b1211cc06b0c520c0c47e8226839f294478f82390b6e073c58b864088ab119c1bd8450844f0e5c692822714ae07d2113cd2512d601ac14a839719e2089c68d855109520e843ef81f487b7065c67f8f54872f01ac47c81811f250a566788294860f18a425e85af00ba3ac214dcc390d520da41874295844e349a120cd25147e0c3c2718295048219aa113c06b0c520c0c6148b291a4a3e343e98bf3044e369468f8d2512d601ac314872d17960a6c691872b1cba26b2181cd250e5a078c66e8a7d1a450a6e5ff8d1b1dd601ac5e583db0c5234943968a7d0e620c4414d819711a1089e3cd84df16a6283210dcd271a3e348c19883f90db108662588a5c83db17a464f8f451a4505b64ec8d1e80d733c459c8d251f1a1cb4392872b0e4237440f6830b0b6e25a432f82191a3e119c2c1837100d61cac10c872503da1c8418580771f1a1cb468f846706e208a430f8c49068e000410d8d1d1a3e119c0b684550c5a25b210dc02d061101ae11382290c3e3cc461587d31892270410a82ad17de1cec2b3811f0e1620343d0806b06061f4c6158cf102ca2aac344880b19160c1c68d86a11d7101ae69183f9072e168c2cd8e3d00d62d2c5ff821b1a35160e69289691a42267458b860518521cf2234c62d1411115668e82e50d0108a622a85ab08a1089e2d485af089d086e52f8d1e84331c9439081ed061634942db8e491a2e3dac6918dad1a4e0fe4231833311c507b60f68cf11672353a0f6c3150e561c9403b872d1a3e2a3c0f68d1f062a2a3c4318d251a3a06046788b39020e3e047288f451a4e17a46208d1f08ce18b427382c5147a2a54019849b1de6304c69041ed9a460fe469740dd864e037203bcd251f1a)) (q (ReplayFast.packedGroup 6 0x11947bc43d787ae0f72379c5f5041e3e0a32bcfc30eed15e6699827f0cad0a26144857882cf059c0b18a2e89df13cc6cc84ee8dcf3f347484345868a38946898c9d06c119362c08f7f1a263d447b283608447227c1114629890e19344508aa50c511b968548da88dbf42a46d546dda15222ba36ccb4511511b065a29096892f125c4544681892e425a21ccfe5087119ce7f28dfc87630ec47dd465187623ef2005c3b1001502e605c8fba8c9b02e47de44878172002a062c0c50ca10eee6958486868b0d141dd417d82f206040be8c2b0e3518d678e8d248c4739b468f425f88c6097a304c7e51cc110f621e86de8c0733d460345ad928e314a2d5ce831a4516a60fa8930881710f420545a39bf61b022c1c7bb120223cc47740ed968603b22a2c3871dc912fe1b88bb88947007c7b0449d97fa36ca225cc8f157110ee56f8d1e88032cbc304437594a23c7a016c37500590e7625189988193290436e4091819202421c0c0111be10d666928b0d14a5059667581648563264459d42af82f23682135ca691a3d07de4c78a4f164504be4c389e4823733c478140b59a3a049459c812f19de09ac08d812f024a41e459c80b51a360b2415880b51a360b2401e82af08ea066c2ab86f315d6030c0fb42b1818633bc4c98f53056a1f5c6c8426b84d61f4c3df8672816b046c097812520f22ce405a8ef1068a14bc43380c30c690abe08d812f024a41e459c80b51de20d1406182b108ce33bc6918aef1326291c061803d05920abc4e487051ebe09d2158cd1b0a5e219c31a411b825e049483c899319de2ce4318852f0e0a346c78889c9007a0b24158835919de264c38289cd117214bc3bc8d271a3615ac225811b00020e043e78d908703030c164803d194a287c18586e51e56349208dc0c308ea052c68d82c9007a0cc408d83cd1abe066424f43599a46325452388950876030c04442b19a4230cc5d642af811233ca135d0791326348431186b3162230cc7888860844722842c141f786e6346c2ab8e3715ee01444858e34825f02d47788345025e0abc20080c308ce121c05c81f70c5a08844b684bf195e1014111838105620e0405a8ef1068a04bc0929079167209ac2d642b19fde0ac41ac8de90b510e0606180b51de20d1409782af03ee18b42008e5d1a4608842338d25020e16aa157c4870172213c1ce8fef06b211941c08e991ea235147b141f7893a049483c8b39080204bc0fb80b51de20d142438d250c9a0abc691827513f63302157cb39080204bc0929079180a07dc15780b51de20d14243864d1a4615142b28c05055e00f43df83710186119c69183fb07ee0cc44c683af1e2e193c2288cf119820ed433a860303e915161fd83f71a4e2634769863719e2193a24ecd25016a3bc41a2848701723d8c74c8223024a41e459c8401025e07dc36c80b51de20d1424380b91ec63a64111812520f22ce409780c3093a02d47788345090e02e47b18e990446049483c8b39080204bc0fb837101860fec1fb85a30b5a3fbc1ac84650a8a37a4172802d157e2c7224ec49d0b5a3fbc34046d99a461da47f7868186b20e0423245ad980a23d46788cc113b21c844dc85ad1a2d168e06185a319e230d2326c0b90ed219347f7839d0c9e0d640c684651ea20e02301c3150d150abe06184671e2e25b20fbcc050186119c52d8f1712d904be2008b39016a3bc41a284870172049483c81f704461b6468d82c90186213c0978d1b059200f4061819b0aae1bcc5b18aeb01fa180a097c7d319e2377c04386e71a360dc40618467029604bc157819912da12dc2738680825f346c2b282c9007a030c581812f15d603f430146e79a4e3c145fe8687136e265c3be81f506163cac69246d99fde0d6423283808b570b2406186d90b562a0406846d98c5a25b2340ca5b0ed2348a301c03d06e2119c7088af700a2126c186811b065a0ccc60e44018186049483c8d210d66100469080c3016a3bc41a2812520f218cc340812520f22ce43dd8c330c051a0613a85a2880319cc6928da5131230cc3e98cf11a4e10044e84673816a3bc41a28487017207dc1118fef06b211941c0426b9f8a121c05c8f631d32088c2b4826a8c6b168c2f3c2c91edd168e7f7848701723d8c74c822306b211942a28de905ca069c278440188ce346c2b282c9007a41e47888a1317d6066c6eb832d1abd02d659c8401016a2dcc68e40b5816a219c2d1426b9bd23ef4552826b1cd510060929079016a168c29784010bce294469245e78c5635f431a8d8d158e34722d1c401192202d4092907908ce179c2d18a611a39179e31987bf1a42357469b83711a623c9431b8a5b1322179a314c46506b1168e23385a3090a348409290791b4a10022c1cf6d06b114be3df858a8803349c05a812520f2160c3dd862919ea162c200862b0a5e3bdc52d8c351a4910060929079016a160c3dd86290b16213c693840119ea213c64a8f451a4910066918ef71a4a29cc2008caf0ce5162e602858a8ce73b1468e46298f7618a467886311a9d18a669b8d211866180e6788b208b07160c5638d1c8b0702d40ce812520f2160c5308d1c8bcf265c77d45a98a8a11922c1c633180a34842c1858b99de264c5f445838b1634da084cc330e3902d6084812520f2347405a82e709e229843eb8f430c6e36421c0cfbd1549042668e812520f2) (ReplayFast.packedGroup 6 0x15c4372c519228114c689a85308dc7422c69088ad1d0a125a2bac2430ae916f64489156891b12348a5457196ee231a298cb772295145686b90e88a23435445a44f5a1aa43a2277c89f1145121e24388a08017002c45044dd913e2282252d18b0f6111a68c5878e881f021c207413b82761442211cd2d0615094600d825087b32aa438840bd802602f20f6c1ed1a310f5e3718d2287430e846934391895223f21c6c8b71a4508661ec83d683e71fd468f41b1880a20920c9c38d1111062e10c8d2682e713bc693402d801a00b2036c6e5135d019e1298d271a4a108c4278cf1020e2ce437b866f1a4629640d880670032006c00e8173167233c40368d3f1312346c0c981f282e734844a781731a360b244f7406d9a3e13743994067884634940838d2319e2213c37b8b3904a6349c033806d13323ce41ba86311a9d05ce0838d230e623ce4438406d80ce108c6928cf1109e1bdc68d8f3906ea1cc41298d271a4a041c6788b39109e32dc6518ef71a3d019e692842319e22ce468e8d21055e1cfc2de8d251a42213c67886f714b22ce433781071a46094c693818b02e634940838d2308c633c44278b3904a6349c69f806d05ca019c68f418b9a361afc4c2818b094218c41c8801508d101b62508d230f922cfc29888d91a3e0cc446984a480cf348c6938331109e3ca403684f5182611ec28a8ef500ce106227ac84f1836304c27a406d994601b2252cd23167e129479483fb1ddd01b66918d2706623ca4609806d0ae119a66148a368847108c69281068b9f2e345c7865a8afb08841728abf1d5913766148c131afe268c33444698aa2226c2be442384a6349c69183f919e211a468f8947104a108c68d87c91a5e2ce444544239a4e347c19885cf1e1e1594211446989ba11a469144dd9a42347469f892d1a35129e19782048847108c547425384a634944b4892d1a3909ee61587d317dd09861928d8884a7349449f82531a4a041a129cd2512d218b469289691a46282468d84a71a422ffc47a87850f9225f462d8d2512d21e945938c290c6e1ce440281c7133a21341298d2112d2030c66e42539a46329c68e820f0f5a1dd468387fd0f421ba444084dd04a6098413d8b171ac51eb668d87c918521ce462d81c7112d098658b82608c2b347c83b87ac84c31ba437e888104c23a92253c5691a3908765868cb283170874253818a8847108c69343918c6218541c8891a86cb2584505836483df002c0f741f3859207ca3d6d07f0f5924366938ca7174623fc486468796621a1a3d2cb270f49271e1648b5893730ddc4dc49afa116348471789ae937300f42b283271ba91afe1bf89891e1d0fce840909107e50db6427836c830b008c01080d68307060c0c286be8347068c0d586be936f006400d80d6935f378c74288ae92d3213c4b4499b9e2626c2402c99b1a3623d43c28d1b17fe20124cdcd19125a34724cccd1f007a11d41988f0f1b3e36024c7caef1e7d1b8e3718a411541261e272839c92f332dc668477f8efe43023a8cf7f0ea125a66788ed284df09bc5c9467f880e19fa484cfc5121234724b3cd250a0e17dc394439b92d630a45cd82710735253e68f837107a61fd2303cd27164e181a49fc84f19ea2c4a402cd1b100a2c52471c4fb0f211b7e70a86de9153348c51f88e28e67347c399888b189901ee4548d2308ea01ec49f46e59c5e1b92218d0dd0862437a457d07f115d252641f84e6928f349c2548d1f0a9e0dec10d49099c1e2422221ce0f088510b621682048dcf3edc3734897912e16320b6c38702d9064e0c98191192522be36088ae928b30a45d444238962108a2dfcb2d0b7d24fe69183310b9e106a27fc08709fd222e1bf837111162f9a498cb2711fe2db2497cb3f0fae15045f34531967e14c42b38744924b346c1848927145922ae2a78a0511562fa2091c90f0245248e14a8c828f6b207c3da462f8c5e433c4f9452b9a3a3f14332852a8dcb378c52486e4921719945c549099f9a24063328cfc8d2b1a544bc44c79476131a47ecb3f14e523ce3e290cf21a523be7908dc0916f021445b48e39d5e348a340d07f0d01237e23686b88f5f1ebc691421b9a3e349c69185cf08be086a3b5d0810ed504be0978d24874315441d045eb8bd6171c6d743418682347a11cc2391a311ece15d8d7d056d1c261bd8e788d7f1afc5108d1f0f96348206bc0d70e121eca05ec0bd1241166e2cd85a10f55235668f830d09361fd623387f491a70cc41be8b8291a320ac1b0877681070a0c04148c586b63b42326cf770c9922be6f186e51aea4242454c02d061107c668f83cd03e1229e0cd82c30579225648787bb101522260d7802e8d931b241f38d1e90c33464231869a90bf176c6fb416d86fe0dc40b6483f86e20dfc5498d24906b1efc39c48259a460cc42e78eee902f11ec2fa8b9a8fff17b42f98a628ffb0c3c47f8dd28feb00e448a427984f2126a3f9c0851e451fb652d8c0d1a491f7e693894f1a8d1cc631887308fb3199432b47af88c6238a3b9c41f008e2a723b4c5b718191d4671289c706891cfe2db8c348e7b0dfc4c98d0a8e772c045768ae88e63301431b8f1a818b1ddc4e380c48e5b063467c47258bca31b204ccee901322d8a1f6cd250dfa0fb2388caad104a2eaa179c2eb05350b8e17182f3107d0f8679c82bc87af0f5c1f0869c87bb))))) (q (q (q (ReplayFast.packedGroup 6 0x369c4798514818b0cf47788777133603121f0c2c303360f82328c85514b231ea2c6caa311fe205c76c4571924e051a298cab3056914a63df8c2b1caa202a005c3b10015110e3a886508533110c48086570ce503460688cfa830b06144db82988a3314a42de42e1934a203c3e282e08a0b33c45938cb709e630a44a28d6b18a226142db876916b62d22252cb0b0d2d11a619885651b16236a1c8c2410b190116022853122821ba428c8390885b30ac593850480cb18f475b88af21ba437c032842d12110f2e693912f0d3215c4298839083bf32dc59c82b11c81011671688c9094a0f2c2348045175e077a372c76b0efd1b764268e088c43269c6554511912229b4288448d891a1ba421c45bd9a4e44bc34c874688731b740ef843922aa1b942de45298bae38b489888c90d321c420c0c18102fe1d9a0d4d08b03510e462528045072110564d28bdd2176348c2948d551c121ba486984a5159210544f181df08d114a64db81830a51175e29886e9094a10542eb84688a531a3c29489a511822f742528d550c411d9e3628d3a8e8f15c42988711894a188602287108baf01140ef85192282278a1b4c7671b860da225cc4cf12860b94408428b86d2138a0b8c4b902e1068e0c281a30515133e175890f12850bd63e78e7502ad0b8685e8e0885970bd417088850596133a21cc5d70c421052205c4430871001e2058acb2102001a09dc163027e04ea2c2c011002a1d1a1dec58505d20ef205ec00d01791d4632685810ea1077e8ad81de808b45640ef4043808a010a36ed13511251b0684086c08c43458431044a5a2c212922ebd1610bad144636e85108c7b18f428848a19d0e22c244fc6dd1161225e74388b291231b74459486b9c2a430a3eecf091a3101de03b8d248f5b08243ee444d954211323c7cb2710d51cce3998d2484a3008c128462b8f5a2de22d8c62b0f1d031606285b08fdb0fe43f641c79632071a445c9b91a3d1b8e23786e28a670e8c2998d4a8f1f12cc445470d9f123e2c101870c88b70dc422d878e90ef01b4457908d021241e2226c44d10ed222e1b98ec691130ccc6b64881996e324433685b71375215e59c8856894315442508a3490db33bc76942e3965e0b8a435cbfd1ebd216623f88228fc332dc5948c8f147e191214bcd23191e1f82124c185136e0f7c14b85dd187609240a78c2e877318c41dc48579b221f3c3ea873e909b24244f844f989f21f0a336c7cf0cd90b8e677877883970b8c0e5865a904b060c33b439b96720e6a068c19501a10afe41182bf1a6509ee593827a8fb71f6c4cb8be8901f394c28a429f84fa0a7a402cce70ccd1f761618f39107119a669381550ba22e443ee8dee8a473014334445f896e117c22c4297936e0a5c1ef407d9a460cc403e44f390ca296463b40e59a4e157427684f301ca148c18647fd8b8a3a9a3fac3870c62190a107c217041e1bda3eecf751a4e054c3ee81728fb328fc60647b1903e3dca3d6cd1f0a9e0dcc19683cd10ad1e965a18cbc8f4701440ea450d8fae1f4c286407d88be01f2305c6fd0c15033624280cd0c851e3e23f84508743349c2548d1b0742292c072855102aa174410a819b058621623c4c743053501de4f4807709b23702357c6b50e3510e674887d9087106a60d490c08d3f2cbc28246158f2a203a2e4c6b30ece255a246d137091916e66198b2f133e33bc2becbff0b7114165ff87bf17dd14066c98d2087730b0c1dc407d9a460fec03e44f199e21bda219cd1f007a10ca258c6511549019e0ab8d90805b00b468e8067031a33e2215c5010a090ef6241862707790fce4698d1e86db14cc1d141c7996a00220d4c3f30c29019e01680c300ce347417284f0834f0ccc1988d270f0a32447504067967200b40338d25147e32dc64a8d59018635ec7a18d1c80cf34940d481a71a36019c0e38cef06da349c5978ed318223b52213ca5119de2ce461a436d86da06940d0854b1a3d071e6918d2500ce069c0d281a10352346c06184271c9e18dc0e3836d1a3e06840d2854a838f349c3c28c91165e2ffc769869f1daa215442982ad0616071c4358ad0884f348401681a1034a348c25b80c306da347c6bd81a9034e346c21381a1034a0db42a58d1e884f349c5978bff0e8a18dc6b4837716d10ffe50f8936872311a41e5436d9a361cc401680c31af63d0c68e43078b920cea129cbff10d9086e1b3830e83bf45843c441b180f60c320b4c16908fe317a0acca1f02b103ae64a8b39194a3d12040cd25155607aa03dc427085634ca033ca39005b00b46928106805b00b468d8d2500ce01ec4968d1c80f7213c767402d80ce094c6938d25109e01ec59f839114e62fc462784af0962347c0168d2080f7020403d8067034e349469182531a4e0c1c65b872b109e33d447a87c916723b3c796862d1d9223ec68e8a230d5e2bcc3ac862508fe26f203dcd2500ce094c6908d3f00f502066928cb7109e019c67a8a511672320c0b287c906da3e543d1831b191a094c6938d2317e2347c1988d1d1d9e23ec6278d211e5a2c341838ec9036218b410d8759144628c42ad8483156e15f41a884da80f729446918cf51a4e213c0ef8d1f066211d45848c4f0722153c42e8cb906f63c045a58081083203ac1cb402d805a348c1ff807a8eeb434c0c18e088e672c5c4f586048e2311a420a46e99192) (q (ReplayFast.packedGroup 6 0x8847738a8109ca1cdc5498d248277348c6908a471622069a087c90f0a01040e68e82091a4a078c01680c31272348461986b300ca133c40687a102b234741648467027633c471b81d110720b9c081810f032a0664139847b1ef6348c0f6845e8277348435980c31272056468e8c3300ca179c6a1813b131227444e285fa827700b40618065059224e46908c330d66133c385813b0aca00f42338d8f162e054454081ed1e1d05466918c95147e02244dd81b1089a337c1bf833313a20e8c1f581510bf5078e2c98d1e83a3348458b802d18660744678884f192a28fc60d853d117e0fd20e8cd230d7e14044fd88bf1d1d05460a882008363138c5468a16834f34843598c33133e1a6466b415982b234920d1c0c31b4a068c3eb864e83472cbc6198da50bce1c720accd2719222cbc3368cb70ca238e209dcd21162e1acc619885310aa1b145ed89ad0e2e384416789f90bbe1bf47938c6f0e3d0196032802d0d2a346a074c1f111a902fe271875d0e69019669288671a36030c1ba8cb700ca02fc6028657156a39740d140bf9a3a01941108d25196e030c4338375167200b468d87bf1a3e119c1b880bf1a46325408380e9027633bc4d48620827708a430f89ed1e420bac16282b681d3349405f8d231a3e0dc42338221196e030c1ba8b39005a30ac3df813b0186088469280bf1a46041c3808d1f06e2119c65b8375005a1efc0ac8c951a3e0dc423382211a4a32dc59c802d0ada30ac3df8cef190615f46bf88551a4e0c1c07441599ad208a420284030c3e2acc4f685bb1e4104ee5f38611069e1d546718d690452169c30f89ed0d1a061c7908729120e396a074cd1f1a4a2c346ec842313da1ffc0c381590e52142a05fcd1f06e2119c1108cb7167215b40618e5d07f2203c0d38cef0e0202fc4d489a715ca303c65280e909fe3caa05fccef1a3e088459c8c2b0f7e0d3c2be8d7f1a4e135c18387ff0d4501966928cb70186219c1ba8d1b00ca301432b81a31a4a00b468d8065180a195c33b8f6306aa3d447bb84b10186219c1ba8b39186a33c47f784650c52109c8778cb70ada3f1468e90cd1056118c0d88be3131226444cb8d1715fa02fc8468f7903be329430f8ef1217a22040e887030a2a3adc03691310ade3b844d283ad104e18e41ae8bdd1c1a04ec2eb41b19a4a109c43380c308c625b41fb83fb1a3601941ba8b39186a33c46158d1d1e0e2acc16282b48347348c64a8c7f1b8104ee56490d31c1216240d14065805a346c69280c310ce0dd459c8c3519e2109c65b8d1d0f7e347c233837108a2187c10d802d1a363d8c1aa8f511eee12c469280c310ce0dd459c8c3519e23fbc2329079084e347c69b8ef10a2a0d841b8846708a2187c31484970f9643bc65b856d1a3a1efc0d3833917c60744160806510ce347c1b88d1b034e00b469280c306ea109c69b846708a2187c19c81d105820b3459c8c35178a2f8c5488f6306aa3d447bb84b119e23fbc23290791de214543408629092e116c74f8d690f9643bc65b856d1a3a43343df8c911376194410b8bed0e02423469989f108621b7c45089a517ba0cdc09d84130d1a27b40c38977058a0daa09dcd1f059a34cc21890bd1c12434c5648519228217bc09d82c5150e09440d84065a262078c03290bd13da3c841758f4280cb41e484689f11a3e0b340168f7709623fbc2328d1d219a34940618065115e0eb470482e121a62f742eb8ac908523d0a10dcd2313da3c841758f4283c7268c4ce873283a32ce461a8bc519c6336465b8d1b1a4e10746a488490f0a32441568b9f174226ec652821b1ed207440f18ef913ed0ce668f837108ce346c0d38a911a4a109c6b483f7017a00b47b183551ea23ddc25880c306ea2ce461a8cf11fde119483c8d371de2145434084510c52125c74f87cb19c633648778c2b1a3a43343df83d10c7e0b3416083f3074a135c10f803f07aa0edc1d98701211a15644f883390862227c36f89a517ba0cdc21787410c2244c43b285d706ce1dfa217cab319c10f466788c2b1a361efc0618d270e722acc16282b48583347c2ad83d0851b0b046dd413b9a660a34217813a8bb329946e742cd859a1762433cd1b1a4a15b46908a9313462674399482594a22092426ceab1a3d212e30f8cb08d331acc34c8ad31365209652d897e903f18c40618e5d1a4a24fa40bc7bb121e23ba407c0c310ce3972263c4c71ece22a2170c9a5104a0b823dcc3b50d15108e26b83a7066600fc51284228f632bdc3f4472993ee202c33c82eb0e51086e3ab821a86cf0d9c3d8477fa0f23bc428a908d13e243347e28d1d1a3620ac7b18f7719422b24869886b1c523b841ae47778666275a348cb350d211dd668d82c915d63b745bf47698e062e1230bcd1b1ec62342183c47d0ac2185c18344d384421da2130cb2708ea263413084d28ed30b2401e84b51bd91d9e40f884a8e8f264c4b7471194f62cf418745159f8a347428a8900898f131c691437986f21fa227ad0bb115e27c485d8d23134a13d43ba868e85330d8414c46e99a4e15440aa8f8f13b50a461488d3281d3329458d402b81d200aa34ccb111cd11a5e0848d208d23305444c87b90d22330a263caef098d1a563df8c2b06d119ce43f88891541195e34a8d1a885310a42188822834738240d186e48a2b19347bb8d1b1ec620ac1b08df8867b) (ReplayFast.packedGroup 6 0x6c627d8644830f346c169803d1255060e0368d751bc505667bb861682071a940f4864881d733b4252405b80b618b4318863701d6215c69240eb82b2016c3168b390c6e03ac64a87d91a4903ae0758ef71a3d03ae02d862d0c6e349c0c18d1f01d60dc402d86370c5a30ac693866d08ce2ce4692873f0faa161c24e83250205060e69186db1a4903ae02d86370c6218b469380eb1a49056602d862d1672296c31b8c351a49040e061805b0c6218dc3168857167230d451f8d2314b2295c1c58c2b02ae161c2b3837f1a4e2ffc0818d1a82a3383408dc6e50b123822081cd1f007a0b2425a898d0ee903ae6908b2f1da6214c42a82f50f39019661583110d5e286a02dc05b00ca0fe46918d25002a041a068c6b5066900b6352802d0c9102d6352898112e21b2a032c0651a460054692810680cb347402d8221002a030c0818e5d19ee1f4c03282c9016a315469382d5167235441c3819b09522bcc51182bd0eb2216205acc2b002a030c081805b1cba33dc23187d300ca0b2468f8999007a0dc46938a23164e3cdc1d48ca9076a0c9440f804b085a127c0ca87748113347c4458467007a1bb44c687b9122900b63b08e10802b34940168015016a347200ac05b0206019469180151a3900b668e8d250186040c1ba805b00ca0b2406890cd1fde00b47bb82211c8a3b9c2f3893915020adc3808ef105d60ba40e385810c9a110c24380151a4642ec64a87c50112131c0c3818313c21a9441380eb05aa0544877896d1292117483b85250b9630ac65b8f211b2205f408f880d1f8a12c47b28cd904be18d4417846506c21a24898908d1ef224242e789f11d6e3b8427a91411c120eb41ae8bdd21a6230428981b081d7040c0618d2717fa2cbc4a982e30efa097c4b6408980ca040c02d80151a46325406182c904420adc17487010bce0dd40688d1f08ce00f41b88d69011203ac69382d51116253c48a856514c637b41e687ff195211342e1875900ea0c3455884c3051102d664a83190186016c03282c901a2040c01682210bce005449c82b705d6071c05a811b18561e541588bd71b2219e453d86ab19b20f641eb878c8237222c08d80751bd902d60328103192a0c6406182c9137e347c233803d06e202d457b849a82a3030c110893919de3642075ccef1a46295418180ea802b030c11089390bce39746778d911cba0b2415a8d1f1332134c693801504c1046e68f8467007a0dc46c1405b8186040c692837500b6213c278405b805a016c69280c31a3a056408d8d2300ca0b2415a87d703a2387c615815103bd074669280c3020634741ba81591a46325442d415192f21aac10b84cf0e15046e02d8d1d02b2348c64a80650186040c18c82c91a3e119c01e8371016a2bdc24d40b5922a352c1d38d270666159c3c18e0a80b7040c0618d2506ea016c42784f080b7347469280c30206046c02d8997132601943278ee7032a393c0ef8d2280b7347468f84670236030c03281031a4a00f40a8896d0c9e02d4445898d00b608e205ac1d11c3e347c7f7810300ca046c6928467007a05440618ee70c9e06547278d230bce25e485d8d251a461f1486690791a3e02d4016810300ca046c233803d02a234dc778864d1eee12c423284971d6e43bc89783ad178a387c64a837f0186114430f87cb06ea085c429885518c2133c362868d211a34a46f189a517ba16f44868529159227847b290d306c21b720e8c0c30206019408d8d251a3e119c01e81511dce193c0ca8e4f1a4632541ba885a82a3347c4d48cef134e32947698d2708d21764691411b9a3a349408180c306ea046c42784f08237109c877811b02b2030c0818375005a054483b80650bce193c3eb81d11a4e44c45b990cd1eee348c0f78fef0b963f1464a8c7f0f8a42ec77881c70c9a12c423284971d6e0eb46158cb703be2ce44bc85fb1e0e390c6e081790d56085c5fb8f65030e278431a8ee1099e12e4413908d06ba10f440686891c1a01b42e7914108290746032864f0fae046c06185e71c65056608180650592030c2318d2506ea05642138d2482b325b41fb83fb131a0ad476684f082a3349408d81511a4632540818e9300ca0b24233803d0186022455084271a6e05646788c01136a243c45f8a8882b3348c0168c951d2601941648467007a030c0448aa109c61a940e3864f0fae056406182eb1e85056665b8b39023e390c72541518206019416480c31a4a0dd40a883f707f6263415a8ecd09e1054606181031a4a119c213896c823734740328d1f007a119c081815119e2078c52d811b1a4e11a47548d2282a3347c03280c30c9e05640f68d1f00ca193c0ca8ee702b2349425b8d23005a040c0e88d3708ce0dc406184510c3e0b2401e8089192a296c3eb85e702a2080466c8c2b038e348c2fd856717ea113459e84e284032cbc0e38d231c2e2f445f48c210ace2fec226873509c62a343ae8e3e83db349c445898d00b608e20f1c1031a3e119c061896d084e34920e8c4271a49056606181031a3e119c4b684271a49054648782eb0206347c032846701863b9c4a18217043e222c6938c9102a2296c4dd8cb71a4905464b6886d1a49040e081815907f2348c692802d02a23484549899d13460e420d8c78b1aaa2b2424a843882b334840618737152634920a8c1511a3903462d980d082a3040c69080650186))) (q (q (ReplayFast.packedGroup 6 0xb1469181df0baa118c0428abd083e038c08e81e8816303b468f8089019e18b42bb82950126349c64780ed1a3e02c40858c1501120b14067862d01ca2ca412f40e59a3e254c60a80e508ad02c6044838f1a3a02c45ea410b9a36042a0a5c62d0b9a04be235833a82172bfc68e40ed81120854067862d08ce0dec22c80ed011218b40498d270e1212fc2dc8d2081db346c453803d02163312075c7d70f762292049c05b012628f468e40938126347206ecd1f00b60b1468d814b1ae63b440cc888b0611024e3168b7301d6022431680b1019e0374044862d16e620ec06780ed0336024c68d40ed819e15dc6158bbe81bb347c23384bf1a42037438c8c29106a346c44582d681d703ac044862d16e63bdc25f8d2102e61c2406e839900d62bbc67a812e81d7347c7a3808900b618b41ce80b116e620ec2e8821503362f5417681af074204dc0ce806b000237cc69282ad01d6016c3168b73108217cc692806b011208540678527162e03b4302830b0b6e1be42fb8aab13ee0a6c46e88c3122218640f3832109023322075cd2112ea03ac67a8aef1add05f60c68d1b03b627620b9c0890c5a12fc690846716e6033c59c8719122d037668f846700b617441138089016218b441d837b17aa06bc361854f01b9024e2bb8a0e8113100c2028089012634743168b7315663d1c68f40e596e2126474040c99a3e264c139409388ce016c162808901ca024c2728025080a0d8c2ce85a5167e100c4c68d1b033a2acc10a862d185605f4201840501122acc55f8c2b01ca024c272802506c6167459f8467131a346c0ce83f91a46101c02d8215058a033c316852302e6094c228861f085a2ffc692896b18562cfc10a8d1d16e60b9c46e88e711da37fc35484e310fa259c1a385bf08562fb4064858c82e7349c18389151a3a2dcc72c8dbd08a212241f381730ac213120b9c1730d0905f66908e4702fa34841298d271856119c19683cd152a0ebc5038e71135634720bec2531a1e349c602894f0da505ce26683a481cb34943168cb701ca34dc201840501122afc233898d1a36067406781731a4a34844b583f91a46101c30f848b10f627043a1829a82e711441bf8a9282072a3c1ca839303150396201840501122afc4c68d1b033a34941fc8d23080e32dc08183e915560392081c05b042a100c20280891566263468d82531a4e174408b810300fe1114615819d1a4205cc0be8403080a0224559898d1a360b143168bf1135634720bec1f10ace343c59c417388ce0b14247830c822f349c04e815302e5040e02d8403080a0224559898d1a36094c69385d1058a033c54b82fc81cb3494584896b16d627043c440898c5a20ec68e402d9a4a346402d82150592030c691837f020606640ca84e50e6e34840448d190186040c0cc819509ca1cdc6908215099e349449c8d2306fe323c07284e51a32085406184cf1a4a0b24691837f08ce139c2298acf15ca1a34016830f09c6377432d40e59a3e265c4c8899312a63d9c3d586590c3e341427140899a4e17446a089df02aa3b4416a89dd010e01fc4c6808902223b5c4c98d011ece1eac30f84830d1a250400180e505220c32081cd1900b6085406184cf1a4a24e41648d23114a040c1bf8d1900b6229406182151a4a0b24691811700060c143528d1900b6229410a80c3099e0b24691805f08ce347c4c8817d08ce347c235845d1a46016c0618bc10592021c03f8c7906721f9c64743398006349c0aa80e51a3a0ba4776417d93be349c4a981f90c9205f40fa4305860a346445280c3042a133c16483391a32229410a80c3099e24e41bf8e6f132e2644228861f1a090ce668f802d11ca23b44fa43059a4e19a42e88d4113be055416a8d1f00fe03947378d0108a2120c13f8d1c822f0dfc68c805b01862f0410a8d251a46138c08b8d231a4a138c4b1865a822f0c3c346861f15ae3404228805f08ce11ac68f8305010e21fc35c87c11a4e19cc2ae811710463472182c05b042a0b244ef8d270f4d040e6908c33134626244ce89571dbe040c6728d1f00061c844768ee91c2619a42b38b9481d7000456e8ad715ca2b8c6928cb71bb2205c0d589951a4a03ac3e985c5108222542c18c230e6a015c471867c83bb077477f42cd9a3a19947e28faf0b0202e425e82cc8247347431882c50caa06b448282eb0ad208447be83151652048c47288ed03ea19bc6924123835a08447be860d16521acc31883390186198c6928cb7084225ac41288790c8a0c140918c8903ba346c3dd85f0867306b41088f7d1a461f8469243359a36155c501432580b63462181c56717fa028e5ff8eeb01450bf61098b4f06110a661a28f7710560a6216bc2c51a3626346b940298032348424d803908ce00a41e142cd868a1b9a12fc46d08c6097c69142bd80b6348c3d786710652084a156cd2306521eba144c05b04222d02139cd2315de097a130c211199d097e6938d1f12a607f2114cfaf0b0202e43268aa51eee346c7b1882b06c2102a110c149126a03ea10fccf11199086e7088af7100d080668d82d3006e1e8c07b4123960e0bf409141ef95822b0c41841ed9a36154451541d99a360b4c68f803d0aae280c575837903b107a605b846301e9078e3eb8d868147347c68d83a70936053c57586c7049d027604e80a283bf348c231838c83a3021416b85e30495) (ReplayFast.packedGroup 6 0x114430f8d250a0e1bf468a408b853e252c5ef8bcf0cf209c4136864a80cb34642b48d1c80bb0e1c69289530186138c4c787a7089d014627187e2805f01dc69380811a420e1c68c8215018618b468e86250116346c0cd828d00a2347c017805d0102014468c8d1d0ad2022c03b8d271a3e34841c38d1b0c5a0854061819b051a3794312806500ee349c0178ba500a2347c68c808b1a363e1c0408d211a3a189402d82c502c204fc0b185c71dda349c5fe885080cb02347ac8d0080bb01740b48555029634cc49d8b3f09a23492017c0511a3e18b468c805b042a3474061808b1a36066c14680771a4e15a40408d21070e0404421862500d6042c162802f00a2347c57780771a4e34740408d21070e022c68d810100d634942718a3b052d00be6808d2509c60194203808d02c204fc2e382851dda092c0a4814f010e139435c802f106e018430f80051649019669283871a02113c6e2846b00ae01742aa8d3312762cfc15880650229023668d819b070e042c68c8215058a030c3168555029634cc49d8e9b1272286c01886b50782047a02ec5c70bda170402e40519a32016c0458d1b1bca066c68e8569010234841c3806b0216085416280c301120cd404c8e7f1dd230ac70e8eb9007a3844692805100fe08fc030849b000a375c18f868b0d6a1854271830f18de1bf47528b0d01d5022e0458077164e349a045c08b1a4a01dc03580b109c6025437e80eb1a3e023468c805c822b1b0c03c807304aa1822075cd19018618b4755867f08a902c66938bff0f01025669388ff061e25445b2408d8c5a34640408d21011634941c380c3193201dc693806b0216022404681ad035e13944a48f671b8a323c68f87df12a6305408a830f0e1e3ad473d89d6811b349465b80890c5a34640408d210116349403580771a3a15a445283871856023437e80eb06d2138c6938bff018604745cf8095080e27b4335861f16322c145bd84510bfe02c204acd251a4e3aac6e28c8f1a3e27b437d89530129047631680811a4234641c38c2b1a4a030c64c80771a4e01ac10a8b9704ca1c4c3d080fd0282047469284e30cba101c27289ed0622187c18584510dc2237a08eceab191e2f82058cc9b0fc5025675a84d8811b349c47f8cb716ce2252045c0771a4e2ca403b8d271a4a28ec6ec808b12a2351c647408b9a3234742b4806b016101de69280811a4218b41c384a901162bcc68c805b114a030c5e0806b00ee138c10a8a3f026e17441628cb71a3a0a3417489ed0cba37345868d011a6609fc6648eed0bda1f9426f814d0f52021c18888cb0615022e0358077095218b468c8215147e020469085d1070e06b40d784e50f52371423d89ec80ef18b40408d2111f20e1c03b84a10d2a346a03bcd19011a346402d8cb703560624035810b11f21f4c04586ab1856225403b8b27074102366f28a390d2a346a045cc2b0e1502060358d19023a1acc0458403080e10146928ab3162e229404a8d1900b6022c20184051566229420380810952174408e86b300d6042c10a82c5018618b461987d30e1620344ab87a118ca318c6e38d1d130e249444d82271b3a023204acc39196e25ac4f6826f1025023668f84670a9e00cc779408b810212a42e882150c5a022c0468d1c8117085404084a90c5a277423d806b052a34941cd89568103349469380810c5a346410a810b023a347404586b3012a030c0c54095914a0674619870a8117022458b86b300d6042c68c805b042a0b14061862d09c606341a386fd00e60c3c0028951011601ac0c686fd061e138c68c862d14763aac0ec408b8bee323c3f18d11008e03d434e8db91c7a093c32c808b012a226c186844f02522b4c3a641d986ca347a0c6c06b09c6022458b86b302163464061862d031a28ec7558d1f0842254c2c983651932323c7b3870f061d063604486b3162e042c3a5806b09c634643168c8f03d60c3c63785df09fa2a8434c884c8103347469380891a320854035811d080a100c559818d080e2c5c08e86b30216346402d8215058a030c002895101022aac1a385f702e61e9c02380f10d3a09dc12787a10116139461980310b690636452840707f2042c316818d0c5a3464061840508062acc10a806b023a349c452840718661e9c2718939199506360c680c30316138a0c6cc8f162e349c35980c303160c3c18b8e6707da27e412185df0dfa347c0ec89650e3e233c4748bff03ea31bc3bd8e7301ed062e6198939199505ce6888d96823b34642b48d1c80d7346403585691a3901ae68c8215018618b449c810b00d63c8468d406b8d4a042c08f8d191bca047404486a5021608943a6806a823b346402d861f0d4a042c061862d1a4a2c5c5868d2108aa0e1c72e8d1f08a2348c236811f1e4207ec11583a112a6211a085cd19018618b407241019a32030c64c805b08c617546f28215058a128c7ac86d081cb0bac487851a819f0a1c68e40b18d2a0c3a044c0891a31024e3dd8cf717fe3d72044c0b1019e085431689390126349c04480e50aee38ca076c9d51a4d039605880cf042a18b449c80931a4e022468f84bf1a4230cc39b80e51ad21e7c1bb80ed151e1ce46868d1b131a05244e340ed819e0224233807302021472072c0b1019e085431689390112347c25f8d210e6e024c6938c331c2e0b1467b89ab1a3902c6058808900b6)) (q (ReplayFast.packedGroup 6 0xb40eb82571a3900b668c82150c5a00bc01480c31272346c602802d19de162c33a8b4707fe3492016c0291a3228e410a862d00c6277423d802f052a030c49c851b05d630ac1b48f21005a3c1a031c02f052a34642e88029018608543168a391272146c17588a5167e12bc0138c2b1002346c7838cef18c60da4790802d86fe3a543d5402780b63b444c64023805e347c4a9802900863464061805b042a18b449c851b05d60b14044829505c6323c59781091a4225b47b387e30fce1a843048023005e347c4a98c8f1a32016c14a862d018600a451c82e3042a24e459781091a423d9c3508043190e25b43f18bfd0a360bac162808913be340c07681fd108a091c1bf82f70b3e166c692830f005a187c35281f9151a1d2a011cd1b0046132c4ee82571a39008e68f8c87165e323c4a98bfd03fa2cdc2ca8d170d4a07e4692822d0c91001602180291a32030c02d82150c5a28e449c851b05d6229401782c50112119c002883f08b2113c30f8139004635046ef803d1c220a740138d2700fe018c05380ff00ee1a140a781c5052a0b8c64786b7034d008e68c80c3107e001402d88a5042a0b1468d802300d6346468d862d0186119c41f844f0052094a035cd270ba2291465f8153011e18b468c80c308ce113c0218029042a28e449c851b05d60224040862d1a32030c233844f005233bc10a8939005e349403580688103348409d8719186631641a7407780fe00f42e3823f1a66157c0ea820103fe0434186831f075d01ae2c587bd1e1624da034c49b08ce235454a832d06122eec1a440639a3218b40618467089e00a412940238c5a34640618467107e113c22c80050052016c10a8a391272146c45282c501120034009831300f201cc28e81b30fca2ef412780f1008e1f7403180a701fe06ec69385e901fa3bac66188b902661bc409882ef18dd001668c84670052030c10a862d127222940028d2700460dfc1b88377004e348461987391a35008e0028d271a32119c01480c30c5a113c01182531a35009e01e88f71319008e68c862d0186146c23384590272187c22780051a4e010c0148215147224e417588a5005e0b140448ddf007a23dc4c6829d010e119c14a8cef0d7a323c59781a705260eac1d386bb0ace2b3c5f440059a32119c02d88a50052085416280c3011218b40348079004e113c0028ded11160e04677899303c500163168d190186119c02d8089058a0854014806900f2009c22785d10a36346c002803901e601540f989931cbe170412b8d1c800b346402d862d018602241628215005201a403c80270ba201dc68c8467018618b419680050046346c02d8089058a0854014806900f2174465f8307147200bc0358d1b1a32030c10a862d147224e428d82eb1e4101ae34a806a80ef153468e40279a32030c10a862d147224e428d82eb114a00bc1bf8371004e34846f98c3308f60a544f3406b8a36116409c844f014a28e449c88a5019e01ac22c861f089e229407f847f01ee3494690802509c628ec68e85f71be501ae03580a5050a302c59c8c2b069d01ae17c82ff05f604cc15182a10222059c6f9802501ed01a62e88cbf0a3602942338a3912720bac45282470136011c07a87dd1d722a5c07e808f061a346c0d98005037604cc032881b18de04c407f883f08b101966c787ef06ae34842b3805d86e207c2021cd1900b618b4061851b147222940148215058a0fe42ea8c4308c636e40428abd011e029427e80f1008e01a401281c3061a06cc0dd81b7036a010c152815d0656056c21284d501be161437780cf00e6095415040519a4230cc280402f9a32016c10a82c50186348c1fc85d508c6021455e81df083e2ed40718047061900a668c805b042a0b14061808d1a3a00a4017862d1a321bcc0408d2100a2347c6928eab00ee349c64785b11a362ffc032806b165e33bc02e83330116138c6ab8c1e80bb346406182c5042a0204690807700a2347c2338613005e16c468d80290bd618b46938c8f070e116423f848300ba17d4311828d05ba14d413c84d6811b348c1fc85d508c636e40428abd09fa077c037877280bb347c693807f05062edc0938a7f0462188a014c0811a4200bc0288d1f0b62346c68c8d2500b6184c2bd84b300ee0e1c0858215058a030c3168403080e101455988a51466152468e85f50c4a0a340148d270bea347c2a48bff0c26187c23f86d504fe171c02e402988aa2c34395808d14c60f241e1834d0d6a05ac0908029176e0c32046c5f51a4e2ffc2e3828500bb0d2c59787130a3e2d5c5be84da80a30204690805d00a2189468e405d80ee349c0408d21005e18b45fe806b1a32085406185eb080610146478ab300ca02344524051810234841c38d19018618b402881751a0205a420184051a4a2acc73788a480a301dc69380811a4218b45fe806b1a32030c0288403080a2acc4528065011a323a028cd2500a2057c68c816f0c5a01dc6938215005e323c0408d2117fa254c1c3806b058a030c0448dc5052a34743798701051a01743e9819b12961fc468d8691198631cc46787031c7600fc207812d01f1014668e862d00ee349c68c802f191e02046908bfd00d6030c379829500a2066c68d805d031229e2028c2950966349c1c38a330daa03b459780c9089e0144692408d9a4a39bc2038d2712a60e1c04584e30fc6) (ReplayFast.packedGroup 6 0x347c0168467042a24e40728023000a00bc162856717fe346c49680430ace30ac68f86a519ca13dc08f8683074e1edc0a7821a8087010c68e8d1900462ffc68d892d0ace2c9c6158035068e01d40348d1f08ce030c10a862d1272349400284d119961e542fa8d210cf20dc441483a70f6e384c1e982ab012d010e021804b074d01ae13d8cf080970dfc1b88a108087220c1ea8a18806b01cc68e862d011234640618d2500d2347c0168215127203940118005005e1bec03581651856141c0218aaf155a2aac01a8bff17ea2fec45e8d1b125a29ec18780bf0d1202d201ac62d01123464014802f000a030c0728215127201a46928d1f005a34740398023164e1bec0358507155e2aac0468c2b1a3e119c16280c300220df4040851700fe202c68d82d70096066435a8035023e159c50b8dbe811b30ac162887304f6252447683db142a202c2718d1b02e21342040c2c501862a5a03acd1900d2347c01e80231a3600a40028c2b080101ce68e862d011234640618d2500d2347c01684670052016c10a893900460014162800d00260c4c03c840500e601d441f84e7068e1bfc22086fb1a421bc404080230c5a34640618d2500d2347c009883f001a139c52a802e81030c2c0408d0f1006022c01f803d17ca1fba045c2c5018603c2040c567014501ae692802f1a3218b42038a3b09b235a418a8a8e80d300a40028f4680af28544ad8653061d008e03480571a4a00140408d19004600a402b86950c5a030c07280050f923c84017806b1a4a32da035c06b1a3e3d1a040cd21048238e2035cd2508ce00b44f68407147625b2034cd25196e00140148d1900d2119c68f8f4680d3015c011800500521f2403487b50c5a34640618d250e4200bc5208695102e27b437a802d188e239c68f837f12dd01a631680891a32030c02b80e51a4a00143908703005e290401180691a32015c31680c301ca00a46928005004600bc0168d1f0e4234943818a410f921a54790881709c61bd418e88e7100101a6346856f142a1a54187406592b216a202bcd1d0c5a34640618065178206840d284e5042a349c04083131be611ec014800519e234940bf81770b8a01ac390893d005e0b140348d1f167205f4491837f14ea371402b408180d618b468c805b018601945e081a1034a1394014800500461f2469385d11a4a00bc10a82c51a3a32dc59c80691a3e0ac42918d210102174459c87c90a4634846928cb700e638c41a380fd19e235c4307816d1a2e371477e877081032afc5dd817d07063b5c4cb8d171b8a15342e28791000627b2034cd1900b6349c2e8862d042a00a40618065178206840d284e51672089c51e800500461f24692802f058a119c183883f129211647378f331a4201a4241847f11aa01e40f887e50ab609fa035c02f052901961728d1c808734945548b050a0d00b623380628047349c68c82150ba2037400280291e8d001668c805b147200a406182150c5a24e428d82eb005e0b140028403080a37b468d8023005a019479080431a4a03f45ff840712a616845978cd3048d010e68f8467080e10b40218c6280cb0014201862d1a32085406184051bda346c51c89390a360bac7908005005e346451c84030c5a085406184051bda00b40118065164e01aa03bcd11008d01ae2038d1b08ce34940318bff181232dc3468695061d019668d8d1f17fe2c9c2c84063962e2ec4623404397fe30ac1b48f211a1a094c4f6837f188900b601180051a4a101468c80c300b6085445282c50ba2010c2338cbf00d6010c00284050806346445282c5005a023c11b86ee805b346402d8215058a17441238d190c5a030c28d821500860c1c0118005080610146f68d1b080e00a451c893905d600bc68e82e907ce018c171802c80c7119c68d8bff1a4a28e449c851b05d630ac3a0876700c62d7c4a88b2f08ce346c5ff87410d3e343c1bf8c6308a207cc48a861f0d3a00fc34689f700c9018e1bf817300c62452035ca4502a6023c27484e109ca2a3c0128dd5075e126c2c9406389c600fc661404380463464002802f1472100c3168215018610146f68d1b080e00a449c851b05d6347c021802d991e254c6928c2b1c660da4790802d06fe138c425404397fe2dd2011cd19000a100c3168215018610146f68d1b1a4a101c51c89390a360bac0178023161a00b2011c0050b5e346402d8d270ba2010c85d90cd005e34943e28fef1f5e02247788a39080618b410a80c3080a37b468d8f631dc200a416290ef004632fc08b80d700c6346410a800521de008c0618467005e28e4201862d080a37b468d84071272146c175810308a2187c0164063a0f2018c68c84030c5a085406184051bda346c6928407147224e428d82eb005e2c5c0164063a11a43bc2c080b9154a119414c806d134a2f7489882230db23adc1d68d2710563ddc4f88e0921a62b2424684950f16144c5658695136100b66928c2b196e0da479089ec804744c402190bb000a43340178d250f8a3fbc68c805b1f5e02247788581017228e455284650446100c3168215018610146f68d1b1ec60a6436c8eb7075a349c2e88f7710563b840148d1f20ee18cc457908d134a27c45ee8d1d147a089c06b8e0921a62b2424684950f16144c56586951361001668c805b01860854316851b000a347c0168005004500b6693806313ba)))) (q (q (ReplayFast.packedGroup 6 0x393c34b408d804633c468c882b1a3618dc3278d1c81130c5c1028d191056346c0118637191e365c691828908c6025425b805919e2193c68e407b958a3cf2037ccef004500a60148d2480cf18dc6788c3c805334640118637018633c4014821115023cea014cd1908ce00a468c8467018620ac68d803d0d3500a60148a8f1056346c01e89188053348c0338029147e008c6788ce319b2346423380c3058a016c31b8f8b1f12114403782091a3901be15b8139105620b41ec8d1b007a06f40e0806f1056346c7c58f89040e18dc2f48c8505b6093479e831b04fe3472037c44d010e08e2033c02319e2346406182c50c6e0ad468e405983323cea017c13102660a9a014ccef00473464692882b1a36008c693815500b60164161802900be00bc014805915f63e2c7c48833105a001457c8599147e2ce46408c850ebe30c4333402f9a3e00f46b98067005e01ec0378bcc80f720ac68d8d271a3e15947898f89040a1fa4196837f1b02367c0708d21186624ba033cd271a3e159401e81551e263e2403f8079040a1fa4196836301c23602017c7e51f0900a60028059147e216c41580231a4e17a403a85e91056346c0118d2702aa00bc02d82c31e2a3e2c033807b1056346c0118d2700b217a401489e1139e138c02d83330e2a021c59982091a3901ee27684eb167e36c40398b911856364465b8deb0fee2e6203acd1b02aa0b0c68f840901ba222c10940679056346c7c481c10186001402c8c8b190a28fc01782c31f1620cc4e789e100ea26244c88d2100ce20ac68d80231a4e158c02c8c8b190a17a402d8073111a347414283bd0e1a0c6c0e38f3c80cf1bdc6158b391e8e364465b80670a121fec3fb87f903a628041198d1d05ce1d4c187874916321d5a03ac56716721c12014c82b1a36008c693805b1b9219c2011c08d00ea001402c8f8b1f1220b44198bd100462bec57c85991a49008e017805900ea017c03d837f1056346c7898f891a3e00f404480591a3a01ec5978c8f00b620ac68d8bc90046008429f8e0312a2340a011cc9d00b63ebc1d88059000a00bc25e87d31fde119483c8d1d0cca3f144158d1b01861434778875112ba33f43408d1f024a125c4e78f1313620b0c3eb8d73225e00f403d8075159e43bc4f0868f01ae3b8443080292176353401186e5112e369c1d68bdd0db618bc1e54089811220ac68d8d1f007a016403a805f0186319a044c7e90ad63c6203ac07b005e00145978059191e016c4158d1b1f163e240448d21186622744ce89a31a3e02344668ebb1a3a01d42b581c1039a31a47118ac70a7e1fec3fc81d3046608bc249875304c61d6c27e86b880eb00bc044808d1a3a20ac68d8d211866227468f803d00f61bac1bf807300b63c4c7c487b700ea1fa2046c059147e3492044c0591d2601ec0028059165e01cc647805b1056346c4e789e11f163e244668d1d011226444a98bfd132e340c29f849313ae19c4692886f09c6099c542408980b2347403d837f165e01cc647805b1056346c68f803d08ce022468f882b1a363e2c7c48021079a023424987771a95022610280759a7a016468e807b06fe2cbc0398c8f00b620ac68d82c31e263c547c482051c06018429f80fd039a01d420b8ca880f70164017882b1a360b0c03d802f1e0a347c23380c3165e1c14775882b1a3615ac1618f891e2615143d8407b9e0a347c2338b2f0e0a3bac4158d1b0ad6323c6908c331c2e1f5c6b98a0306860b2c70187b7151e0c4c17a8d24805f0014318808900f634844158d1b0336273c4f0808f012e00bc3598f7d11ca218c432809912f634946908b170ae902664158d1b1a3e3dc401e8467040a01fc045409790763472047c82b1a36066c02c82c3011e025c03d85931a49025e68f8d73119a349a047c059147e3492044c2091a3901ee03980051f163e24103882b1a36080c02c807b0112023c02d8d1d17a2349c51e8dd90925023e02d82c3018618c41c38d0107c23474174808f17a2349a047c155026e15e2044c0591d2501ee65b8d2480eb349c4a88de11109016668c80590412347202cc005011e348c042805b1056346c16186711a4e349402c80750bd2118c6388095011101d677f8a510842028202ccd25196e20ac68d805b1a4619c46938b29011e021416189e11f16118c615807b00b2008418b8e0311fe258c5ce8d1d0fee0a0c6c88ce900ea347a04acc7101c6112a047cd2307fa021402d882b1a360b0c692808f010a20ac68d82c31f122c9c6e4846301861fb40e48ccc811f349c6bb8217042a1bda046cd1f06820cac1e6836c81132ed410240599a4620ac68d82031f163e241038b2f08c60164782877906fe262439e8a291a4211fc7654059840a348c4158d1b1e263e2468f803d065630b402c85328103082468e407b9a4617741258119083d01d66918a5108c6030c1fe80851056346c16182031f163e24103803d0f322f346b48ba70c4e187407f81050e1a0cac163820480e7082468e4043858a348c021854a80d728fc52d806a80bb2814602805d1a3d01ae69180850bca18043d78bb5094d01a6197807b0849012e5288efe808702141304035833a1eec159402f85d6243c15c402d883e011c5da8a9c804722bc0118de280533bc40624023830a395a002c029004600140358d25006a1c0c37e80751a3a18b468c80c300d2) (q (ReplayFast.packedGroup 6 0x2012049cd1f08ce18aa047cd1f08e21b22034cb0d0c1501866928b0d009727f469240318aa611ca000cd1d1a4a00c410b872b0042016c68d872f058a1ecc1748727046a2b9c0258069026e023c3978031042e1cac16287b30c62260c0108d1b006a0bac0258727046a01e40308001061609a46198bd8811f1f940478445086e165c364408f8e5e00c410b872b058a1ecc31880690096260c010805b1a360bac01a8727046a1f9412a83e300c2000418582691c3101a60108d1b009616e4693404b8e561cbc0188217058a1ecc7be81ad000a06bc318870100b62b9c025808f08ce347c01080928097348c2318085096e01a40238e650bd2012a047c031042e1cac010805b1a361cbc16287b30c621c047be81af011e349c51e81371a420e1c1748ae115a6025c043807900c21ac40498d1f0c56153c35d815304d6044c2ac409780b60ba416282170fca2ad43644093956a346a034cd27026e0ba4162805b08c6021425b85e516aa1f940348521065e09542a38d6707c61ac2047c00515ce1b6a046ca87067e21e2044c4fb181900c60188cb71a49018631882c50a6101661058ec0806300145708ae7167231da010c0211a3209d468e4021800a00840188061003e346468f84671ab6016c7b8800519ea008468e82171dc617a40258d2480633d3c69240219a32018402d82d31a3e155c0108467007a0e9c00f8d5b1ee2349c018888b0112085c68e8d6500b234f403c88d50ae20c22044c15505a633d40cd8c7d0166084c04f40619a32030c68c80050112349c0308a67167229cc6924061800a01846918d250e061e943014089800a02340028b291a321af403084631a4a32f43b487d10111023669187e11a4901ee34985a8803f018400f87031a49007e03d890f0e563484046808f011a007c69086b3121e1c2c3e6892913420fc4692408f933e34843598b11175a1904167828e811b30cc69040898e0632f45c2867d0d262892030c07b0112218c0308ad50df6163a030cd190112213c1698d1d10ca218c10b807b121e1cac010808d1a46023c3678281029e01e434285e900c23464044884f05a6023c3678087011a053c10b8d1d05021a142f48f410632348c432807b121e1cac7c386a7159e2b3437d8a150e9e171444c826305a2221a030cd27012634645668aef198e1d2444584c90d6a249c0a180610611024e350833308f2180c692408f811a348c6928d190112213c1698d1d10ca218c10b807b08823484487872b161a180c37d874f1a3e17142ab8467007a00045a8807f1a7204a4110408d9a4a022468c800514ce349c4278d1d042e0b4c231886500f611046908cf500422c3437d85c5113230340fb85e90107020c3684089800a34945288cf50ded01ee57f8d1c80df0554392406b964e024a030c19f0182286a010c38706f6347c2c98d24803f34742b48d188033006400f802100c10196693855102aa17e44ed40599a3209d46938b3f09521ac41068cf51a4a32dc5288c35118900c6693855102aa0b4c1c381af031e00c451680c103c21eec50d890f01a100be51f8d24805328fc692402780ca16a401f81ec804720ac68d8d190186008c31b8cf1005e118c01383f707f6289c6f64027804618dc68c80291a3e273c03780c3004e00bc692846313c225544b6861f1a4230cc4af402f8052346402d802319c633644158d1b004e342403f88310186347c1628f891a46253401781bf037a01642f489c301f1016602c81ef00f5016666f8a3f1a4900be68c802319e220ac68d86370c9e3472013cd191056346c011863719e201ac7c58f89105a008c66c8ce31066016469188090052347c0178d2712a6009c2f48d19018620ac68d82c5037e025c66f406b8c9e347202cc02f1a4e01ac4158d1b00b20654046406b804e3464061882b1a363e2c7c4882d040e20cc0118637033601ac71388a719b6339c68e82e9011217742f182bf06363cf40478d250ba632b437e8a5b1a3201bc061883d1bf6187c3fa8d20811f009c04485dd004618dc4158d1b033601ac7c58f89040e347468c806f0186229c17485e3057e118c04282c512aa03fc5e340899056346c0378d1d15fe008c0cd8d190c6e01ac7138ce719b623b446e802f1a4e009c2f480c31f163e2441688330052347c69188090112348c51f8d2481131e9c550825904b6194c3308db680d7082468e402f811234947c4882b1a36008c6788d190c6e389c0df82c501860adc7c5882d19b2009c2f28d231066338c4048e1f0bc2176c2f483170406081c0148d1f00b63c4c78a806b1542021c12d825d0c1203c407c845d104634cc15082f1005d02261048d1c804f0224693882b1a36055468c80c304063e2c7c482070052347c02d82c5004618dc678808f004633c44158d1b0112349c18b82051a3218dc19180271dce3472047cd25011e008c678882b1a36346431b8ee71a39023e0138d1d04120ad47a182e90f2637d412381c10476164c09780d5019605a42bc40279a32030c4158d1b004618dc6258213004d02267c58f89105a20cc0118089011e348c66c8ce31012348c68e80231c3e20ac68d80291a3e254c5fe8d031a320b1402d8209048e3a4c6884097947e3492047cd191056346c144805900463464061882b1a3618dc67885e71a3901660378d19018600a468f80230c6e387c04680590fae) (ReplayFast.packedGroup 6 0x348484680df08ca25b472783f70712349486680cd1de20a641b0806d0c7a0eb434a8d1d0412094476d852b134a38345ee8059021500ee68f8331008601f4547803308322a5407d805501ce02fc1048d1c806f346431b8a82804b2cbc00f8d1b17fe34643df805b006e00ec28787450bfa18dc1bf80c3219a34940128d1c8077016c68e803b006e34640618d25219a020431b8cf10049020600f842d1a35016673b8edb111d00ee690801f1a361efc6d18b2b1a46007c68d8bff006e1efc01d837f1a1900ee68c86370186190a01bc01f04a6346a012cfaf1fde007c7b18355017234645b98ef104463d0c17282291a360a6436c90bd000a2cbc3df88770c7a3ddc1b082c5056a43bc3328d23010a20ac0828bff1dc21f740788cc3004a24840818145225e26c476d83ad1f8a14ac00389a501ee2f748698ac90215007e0028d191a4600ec00f8d27123e0af200fc0370c6e00ec68c8d2319de28a400f89551b46348468c81a31a3900de6928d1900b200ec075803b014a3464691808508c631c42f482d300b6026401b8095017e0202075c2bd1a4d029668e801f1a32030c0528b2f1836085c03583c50c3a0b4c15d813500b6348c338912f01c23fbc04c803d20ee00dc7d790bd0cca03ac173872d05ba25cc77882490c9a0b8c7828aa521de2624232908d01be43346948eb71f8a378c1d6895d134a33f45ee89f1111e0f2a052c01f0fae364204ccd1901862184691406b965e2ff43ed88e10d0e171202cc91f1a4500ee69180991a4600ec52d805900d6085c0468d1903ba349204cc91f096d023668c863719e2019c5408199096d01ae6918d2507ee0fec52d8d1d1a3208244c680670ded01666938d191a46016c33882091a3900ee0618d188043347c23a803d0682032c16986cd004200ec1d4869d03a2298a010c55f1c0d007e6918d19010a347c06182388037349459c89130202303c00d80211ea5006e4898101181e346c0358ab51a320174691846319ee007c6908b3902da1f245288d1d10b617a44898101181e026468f801b170e3bdc19888ab079a111c21f844917061a7402c845e80d701ac693401f9a4a007c0528d3f1a35007e0468cf71a32347c065801f1a4e006c7678d1d042e2944162854d0bd2216a046c99f19ee346468f801f1a4e029468d8b0914a22ba423b832d00ba25ac65b808c814b267c67b80210fa6324a00fc99f0b72346c0108504803b0a0c122401b929e348400d801d1a3200e408d8467023a029402e801e814b348c04280a5025603ba00fc0051a42346408d811d133e33dc23380391a36007c08f8619123203fc431863b11d61414693411f9a46346408d8085157503fe68d80ff1a4e35cc445898c823b119c247411b858a3462004c0091a4a25ac37e8b170a0504660bb81790faa3cd2016c02d0835045e0ba813d02d10456002810a802b005468c411388ce097a088c05b05f901160028044812b365c04a404380b6010a086c2090519042e2eb85bc82130b145e6410588c63462081c05b04c104065a18cbc81ff33bc6ca40f980b62e0207bc11b035103d60a881a881e7016c51e40eb80b63062071c05b1be90026071800881cb32dc69240e39a4a32da004c0e30012346468e82091a4a2c5c16280eb03ca18c413a80c3147e0e5c68d80e5056d03ae68e82c50412349458b87c30c6209d47be80c31486346c0ce82b7143a0bca072caab05e500260bc81770d8a34943e18b1702f6055c61c8f35001217ec51f839719b20c045548aad123a2aac388873481c7001469280978d5a30e43e8890f0e1605ec68e817902ee309468c8cb7147e1f844b582af1a4e2a9c0718817012d038e4c584f881c3016c7d783bb0171037e552822307b903764c48c050bf503567b1829881a3187c56c8450819f2acc7be405b80b63462065c05b1a31032670480c18182349204bc94f1a3e0dec2a781f108ce016c68d82d31266061c03c820d1ac901ce6928735072d018668e8cf11672346465b8a3f041e0d6c620405d800a01846788b3900ba2dbc3838cb71a49017602e8a3f1a4901760028061167233c402e89d91322265c2e284f11a4901760028d1900b6018468e80971a4e34846788073058a253c78d805d0a9a17a442d8d24812f00143f08d2480c300a406580611a4223e46928dd90f76243c04b8cb7019101860148d19019634742b487bb121e30e43598f210e160182065c0050052032c2788d24819718c40148f2d1a32238446b8d1d0ad2349406884550c3e033c68c80d11a4a32dc46b88e10c6200a479680cb012d033e69080cf18720a2c1cb40d190c621944818d1e819f30e43548d1d0ad23462065c8f908aa187c34680c98d563d2c40b4097800a349404b872111da239475340979a4a28fc65b890f0f7623e47908005012e23e43dd8c2b06d1025e27188170cba3d242e280c90dea025c66d87fc8193349451f8cb70f76243c02584e3102e187c32e865b0b8a0d7c37a867b06dd025e6928097147e32dc002881b103a2084344804b102e197458285c51a6a1bd464281b0818b349437e8aaf0b45030686687c51c0102fe04d8e88816b2ce478640b39a321f5c3df8d728163346c0cb80a2814f34944b5865a805b026c01640a5921e3612041cd1f08ea0b4c04140a39a32346c16986e8813f09fc3f2409980b6346204bccb7186e))) (q (q (ReplayFast.packedGroup 6 0x214060805e8113267c04489931a3d017e68c8d1d04120b1402d805f1ac9022668e8d191a4a34841bf805b04120b144d4899301aa0d4c0498d27196e022403a80d30bd2348c00a8281187e037406fcd1d1a3211d421d8b1e81bb347468c801b041214d47be4093935203544c98d1d1a32349402d8209011217a46208d210012346468e80f3012503565728d1908ce34746928b391a4203541e983cd0d3a03746938cb701a5037668c8d1d079a0f4c02d8209058a15342f4809481ab347468c89931a4a348402d8209058a026c2f4801901aa3104315800881ab347468c837f1a4a32dc00d8209058a349c03a801514c20d640dc86b5043a0bac06187b281a7347468c8209058a016c674807f1a4500c600a861b0061033668c8d2717fa044a065ccf10b2d02fe68c847d017d005e3588309070a3b5a009cd190026005c10880ce8063346400a8d23058a00c2064c0c914a23492064cd19018621c4318802f0029031e6938b2f10dd007600e8d26802334640088017071e2482007cd191dc61a7416c87ea801b3464006800f0022017449240c195e2346205fc5e10675006e68c801b0002002200ec14d095a1e5a002c0050039007e002801e8037001400d4097800a025a044c005011102e60028122816b001410f40b3800a16f2054c00509e1029e00287e0814b001427940a3800a1ff204ec0051dfd026e002885a813300143224095800a3032046c0051d9d01fe0028bd080eb001436d4073800a2332038c00518f501b60028c80807b348c85d88af007900ee01d8d22807b00f4692402b80560f22031cd251476191a030c0d51a35017e68f854f03e100763f08d270012346c2a88a3f196e26d40aa8d1905a60074032819b009100de03f80368097213c69e8d1c807b1f1443a403782aa0b4c6358b32803b01fc00e401f9a420c241c183bf0152031c69284350fb100260028d1d003e0824004401f858a3462004c0091e8e347c68c8467003e005400487e11a49007e6938015001201747a38d1f1a32346c01e8cf10fa630ac63480cb02aa075459c8f3106fe347469e87e900c23492004cd1d1856005468c806d00e2323c039863700ce00dc04c8a6f05520bac025807301320bac01b807100da0054004807319de3464233805b1f5e3fbc04c80670552038401b8d1d0c6e29bc778864d044612f4232801f0db20bac7bb90ef00e201b40118b39185600541b8896d01a23494866807d0f8a346c7b2808d06c242ec2958eb710ee26945ee833700be347468c80f300c5017e2de80c10dca03d483c8de72119002669080090f0e2a7c0c087328097347c5fe89531c660dfc4c889971d2634944ff8cb7009600544a98bfd191e2ce4615805f020a1f9c643822f04ce1c6c7108b6c80970344682868d00961e54498827d0cf101ce03880150db63492038c0711a3a346469380f300da01cc31b8067006e026417582a900c501ce00a8d25147e01c404a8d1d1a4e01b402d8b3918563cbc60685e919762ce400a8d25147e30342f480b506fe347468c80f300ea3e5404d80151a4a28fc59c8cb71c86071c3598119133a2c5c053873300e61a34555879b120e206204dc0e91a41026668c863701860ada027c1f1009e135c160854d079e217a04ac0711a3a346469380f300da364431b803701863d0c17580639a32119c61580151a4a28fc65b80630d1a01f468d8155007a15940ea8493102220543528795009501f66928a3f1e420da402540719a4e01b402d8b391a3a30ac00a8d191a3e364431b803701863d0c17580710ce2118c68d8d531e420da41bf8e9301a2012a038cd1d1a3201b468f8d910c6e030c7a182e905d61c045378ef1006e41dc7f790bb00b63ebc7bb83b1097a11943a8801f0d02060c7e28d1d0cca13bc2e586d91a32364467780c321de18dc8988d2700462ce461580151a4a43343e28a3f196e18f44d283ad17ba045406086e50a5635341b081591eca038c06e8d531e420da4846837f13da27c46238e0908d60f7a036c05b1f5e008c7f78d1d002a34643df87d70f9e346c7b28067158e0d5477880b9068a0b34111801f0db201b468c87d7002a019c36d8d2480db349c89880b30ce2347c83b90bb0d02060c3968f7706c214ac3b586e50a220cf42308d25219a1f1415890d307fe034c87780c10089010e04e8e8c807742ec06440259a360644051401f9a3a3f1448540159a3a00ec6908015004a349c00f8d1b1a32348c1e38d1f019611d41988a87010a17941628209010201f404d8a8f008500ee06580251a4e3464691803b1a3a08247a6403b9a46346401d8d1f08ea00946938331150e02141b88042807700ec00a801f0e8e346a01dc01f1a3634640128d2700da3bdc68f8d2308c600ec398896c80db01b40128d271a46179468c8085002a007c68d83fb058a0204088838300e2301478d40719a320b1402d80251a4e348c2f2808508c6347c4a78a9506620f3454380bf04123472021cd1f1a46346423180251a4e010c54a803300e20422040c2c5020501b60128d271a32015669183f7055900ee0618d18802b001431b80251a4e34646918cf1002a0b1423180c3010a1794081803b1a3233c416280251a4e348c31b8015010a040c00f8f6306aa3ebc05c8cef0186118c01190ef1fde44c468d90bd00aa33c401b82091a3901567bb8633154a) (ReplayFast.packedGroup 6 0xc07684e2801f1e9c03b400b9a32030c00382c508c6021402340078002346468e80c3000e00543188209070e348c0088049017a00dc69280c9001e003469380670f1e3dac05489970b89001e692800f0036346c398800f003632dc68c80011a3a005c0208f7700b63ebc00583b100463d8c5528d1b00323bc4114846f06c243340068b370f8a349c64780c701fa00bc59788f101da254c33280c304120b14897809900fe01c47f780610db2001c68e8d19058a0824061800d1a4e2cbc647802f01320adc175807f00821efc07684e30ece2f4c00440078f4e344432d896d0c120b7c2088281104e42ec550823d1cee3f1429584bb1d6e3b843608869075a001c6f1849100b20b841cf8bdd0d1a02cc1c380d080370034693801b0c6e01d200dc01b0336002200dcd1d1a32003c0068d27191e00bc59788f101da254c0618209187a1eb4033890f016a02642a288e500d62a2400d80271542344462380291532015a00ccd1d1a3200645b9401f94c23bc4030401b800234643188387001a349c0618011017a34940538036801f000468c8d1d0012347c0618467003e3a7c1b88d0112da016c10482c5001a349c49c800f003633c40068d2700ea3492007cd230062021400880f90092043401086d51176188c5318d1b087600fc775840d01be29fc007401f8c62002200dcd1d1a3200040208d251a3e0dc423380c304120b140068d270012039400d86310f663df41dc8013033a06bc068837505d6346c79084c11a46323c3468606803734740008d19018608240068d27001201d43188f7d0026348c0d78e4e801b34740008d19008200241c3800d04ea004c1628209018603cc3188d1b1efa1ecc01a81af05d6393c6918e930a82006c0438079006e000468c8d25196e3c840048c2b0d2a14d429d807d0b92138c30f8c471b8a372c3d380ab015a17a465c802b10b9006e0008d191a3a01040048387001a016c1048f7d058a030c3d9827505d218c409b8d011a36004c0d78e4f1a46349465b8e9305d600d479087e5003608642b980c50d2a3702006cd19003e346c02d80251a46030c006401f803e0174691401f9a3200241c38463005a12ac1fb83291a4a0d4465b80850bca007c2128a3f1d6500b6021805b005901260008d1901420fec55940439a32000468e8009009224d4021838700b60b141048d191a4617947a68085002a333c0578193096e0282024cd19010a0202021c0431a32021404040439a4a34641978463010a17943d785ab14b612dc32f83110b8a02a2020cd191a3a15a4004401f80aa346200cc01f0032002200fcd23002a000468c80b7090a1fd200ccd191a4a28fc67884850082349c0278cb700ba02a404d8b39020e0ac40528d1b042e17a405180530aa20554169804b1da21ac44ed8065003202c40248043012e14ec026801e809f34640008387090a347c23386d68083029c692402999e201cc43288631a2e274c03d83ee804f34646788a3f00e621944318d1700fe323c59787a7019a2a2c4e98026801b000468e8d1900120e1c09b8209005218c402e8d251a02346c65b819b07c2038c0068b3910460d6c5798ed10d6100de68c8d1d0412033a016c02500ba346a012cd1900de347200dc09f1a39006668e8d191a4e0c9468d80370049005e877800199de002400b8d231a4a000403a8d268003347468c801b04120b1400b8d23148e29846928b0d00321ecc17482dd05d6018c2b4805b005a1efc7be80010a8614d45748c1700a211dc68f894f009e017c1938079019d00b668c8d1d04ea346a00bcd25002e018c54940198186346200bcd1d1a323494528801b058a016c10486cd010a018c00c8d1f0186118c0208d191a3a118c00d80191a3e030c02d808504120b142f281031aee1f9468d80170bca006468f8d251a3a346418984630036030c02d808500c608241628b0d0e46305c00a802d07ee033a00bc7bd16aa020c3d98f7d04aa06bc3b684b7002d01066938f0514c21ecc1c383b91efa004c318800105ba0ba468d819d035e311c60b873b15d21fcc60a8cc3096e2bd40e78117005a17a42f18d330642010471d876318de16640e540419a3a346468f8d27182a006c0318f0514c21ef4528873b0186082416287b305d6226403685ad0b3201043b180691b6a1922041c3530a5d006668c8d1d0032016c0428209058a020c68c8d1d0032006c061806304123c141dc8ab51a35020e6938d77156a346a00ccd1d1a3211d4104805b011a347468c847500b602140318209058a2cbc00c80631a4a29441b980828033022438280190a8a0c0a046cd2701e63d3431580088107347468c8b2f0412016c615809d0afa17a40418d1a8113346400a8705082e3622031c06314a23492031c00900c6348c0448d2700ea3492044c0891326347a044cd1d1a32006c0798089133e34842bf857306fe016c10482c50a9e14e44c9853b0a6e02fc04782b50fca036c06c862b18ae051c05d40638126346468e805b010a30ac1bf8209058a00544cf89931a42347c06085e51aee3d341988c3f1a36135c2b38d2507ca2ce404a808d046629dc03140c1802a349c75f807e8127347468c801b058a016c10486cd010a02241bf8539133e264c29d852d1a42347c04982b90afe11d42398d2705ba1dbc53184330666037c68d824b14fe17a475140939a32)) (q (ReplayFast.packedGroup 4 0x32dc02e8b39041e0d6c0028ed1095612b449240019a4600540098001003a0032000c05b000e000c00580110002348c0098d27004a346c3dd8d25162e347c3e38c331312032c390810e8027001c00580131b4a347a009c0150026348a008cd191a3a15a400a40018002347468c8017002a348c318801101223b1200bc0c31a31004e0038d1901720036318800c801f33c4005400d800234647558467010a12dc019808a8017346468e800d1fde002c004856904ea007a005c0090002347468c800b0412030c00986311efa06bc2a189208017347468c80191a3a34640038d251a46030c10482c50036003400580031a32016c68e80171a4a003c83c89f11a461f1451f90cd2176082407084dd1fde18dc31880751a4e44c404d84bd01e617a423286e3188200f475b80d717ba0eb401d804480372a0c15982b7033a0bac61c8b1700f9006668d82750011003e0018592801b016c7d7400b8006422a003cd210007347468c800d001e002c31b820901860b141598003000d003e678800a801b000468c8009070e02840008d19001618dc0048387017a0fdc6788036801700346938d25001601d469140079a3200241c380071a3e119c1e980390a6a0e9a001cd19001a349c6918c8f018600243188d2506ea0b140038953001e348c0068d25000e) (ReplayFast.packedGroup 1 0x34940058001014e34940048d270006002c000805d1a35000e0058d1d0002016c68c800f147e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8088000000000004080009000000000000000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8088000000000004080009000000000000000084000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8088000000000004080009000000000000000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 156, 159, 175, 182, 231, 235, 243] 0x8088000000000004080009000000000000000084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
