import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc5588f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e891) (leaf 0x139842))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x11b806)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e6354698c3)) (.fork (leaf 0x12622c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da39471865)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xc758730c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1a224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3646a855)) (.fork (leaf 0x15623c45883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45b899) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xcf597242)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2fc588af) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c63897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e635c69853)) (.fork (leaf 0x19224444809) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4578a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239462865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1a233c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ae2644b893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a899) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0xcb58f240)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3b86f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x13625c49883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xc3d802fe)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d459893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1c22844f899) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45a899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd2d9e33a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1762744d88b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16629451883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb956b236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c69893)) (.fork (leaf 0x18624c41803) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822c4578ad) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca38c62865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da394668c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6989b)) (.fork (leaf 0x16a2744a815) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x120890)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233464851)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x17a2844e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x340580a012223846010) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d452825) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11e88c)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x129822))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de39c71867)) (.fork (leaf 0x1822844f89d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xb155b2b4)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1722644b889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45a899) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd159b244)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e434859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11d80a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c457831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45b899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc568ab) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xcd593242)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043e841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d2394718a5)) (.fork (leaf 0x17a2844e895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646b859)) (.fork (leaf 0x16a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11f88e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744680d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c48821) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xb5563234)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce19431823) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2ec5589b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xd4da2246)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc5582f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1762744d893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e821) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb8569236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18622c41803) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea39471865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf61d439853) (leaf 0xc8589310)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2d452895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10c16d) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0x15626c45883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b454831) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14227c4e899) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ee3cc738e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45b839) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122894)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43b869) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1de33c5788f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x12223c46889) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d459895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c69893)) (.fork (leaf 0x19226444809) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc54831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea39452865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1be36c678cb)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc5a839) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x121812)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x13a26c4681d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45689d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xc4d82302)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44888d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb4561234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a839) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e638c59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x123896)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15629c51883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xba56d236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x13224444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13e2644b893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xca58d240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639471863)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13625449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xc357f23c)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4e821) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xb255d2b8)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422644a889) (leaf 0x131832))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2b45588d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd1d9c336)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14224446889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10d1fb)) (.fork (leaf 0x1622bc48831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xce595242)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x20220438861) (leaf 0x12781e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744681d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c69897)) (.fork (leaf 0x19a2b44680d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4e01c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e899) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xb6565234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xd5da4246)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619431843) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2444788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x5a034)) (.fork (leaf 0x1762dc598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227448821) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb7d68236)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1e635469893)) (.fork (leaf 0x14622c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1aa2744c895) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16228448889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x128649276))) (.fork (.fork (leaf 0x10a16d) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235462855)) (.fork (leaf 0x19623c45883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4c839) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762b45582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x122814)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c698c3)) (.fork (leaf 0x15226444809) (leaf 0x128820))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea39462865)) (.fork (leaf 0x13e26c4b81f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x16e27c4c897) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xcbd9031e)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17a2744d88d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45a89d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a625c49883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744888d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x14227c4c821) (leaf 0x138840))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11a804)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d44c839) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x140850))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x123816)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62744d88b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15e27c4788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c629451883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb9d6c236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc56891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca38c52865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c678c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc9d8c240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744d81d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0x12e25449883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15222414809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1622b448831) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1c22844f89d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644b889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x20230440841)) (.fork (leaf 0x1822e45a839) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd1d9c244)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2e45a895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11d88a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x109145) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1e22c457891) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45b839) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15e2b45588b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xcdd94242)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043c841) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239471865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16a2744a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc59897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xc658523e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2744680d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xb5d64234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2744d893) (leaf 0x107607262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xd55a3246)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1b62744d893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4888f) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6604c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14e29451883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb8d6a236)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc568a9) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba354668c5)) (.fork (leaf 0x10e1bd) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x120810)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16a2b452825) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11e80c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1822c456891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d239c71867)) (.fork (leaf 0x14227c4e891) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd0d9a244)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b859) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14224447889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2cc52895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2a4528a3) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbdd742e6)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c457891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x121892)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2d45689d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xba1540e815)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f80e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12a824))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f891) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b22e44c889) (leaf 0x106605262))) (.fork (.fork (leaf 0xce19431843) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xd45a1246)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d81b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x1c629c51883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x15224444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc56831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4d897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x16e2644b893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778ed)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0xcad8e240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e639c718c3)) (.fork (leaf 0x17a2744d895) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2ec5689d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1a625449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xc357f2fc)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844f899) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb2d5e2ba)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1722644a889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xde19c27847)) (.fork (leaf 0x1722d454839) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45688d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd259d338)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2ac5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13623c45883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c457831) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc54839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xced96242)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0x20220438841) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23bc678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13e2444788b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x4f01e)) (.fork (leaf 0x16a2cc51833) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744c821) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xb6d66234)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x132834))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec5983b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc558a7) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a042f98b350be1101e54689c50f5628cc13583fd909e2252195c7a310090ca61948aed06550f2e4dc83cb15fa0e120e0c1c103c50fc644e8b5d112d0f8e0e681e287c304841d7818287bf201c5a8880487bb29f439783d0879726c44dc83cb15150d2e1a58a8884d72a341cf826a87b7211c48088e087b31a1c38e43d790a6077a1eac68707810f4e1f48a9087a329f4476854487970bcc1c443c983c60e043ce880c80e701cc2658a88878f0ebc1d88638878b2a0423a864b0bf506e644a81b911350f0651b86be877f07cc33e85990b250ee6090833e874b16e431c43318bae0cc21d1c6e707010e864048b4d10190e7e497893103bd0e0640c881303c50dde543847510321fd21b9c54914f90db620683e486d723f44818a9c867b229419e4367951a28a43d0899112ed0d2e177886f067b22a40f143378a9a29f2198c5b91262164a18fc643166218f218ec40d081e1b1218dc0d301aa078218bc833106e077a187c301125a2a2a177ca8910d6070443742ed854e0a940ee42d99e723d2212ac2551b190b1612a8d8a858709546c442c184aa361a10ec21d19410afe10e8c9e857b087464e42b7843a326a15ac21d193108c61188c92856708c464842b18462323a157c23119190ab61188c8a846b08d463a4297846a31ca14ac23518e10a4e11a8c6e851308d4636428380163192121c243181909de1218c0a84eb090c60442738486301a119c23317d508ee11d8bda84e308ec5ec423d847a2f32117c23d179508865de8221045e2eba137c221175509b646c8b5511b909ae5468a330f5625d2134c8471202235a133c6470b3e17e212fc5750aee2a7212dca8b0f22261c4ae42598f22261c3e14257819629fa12acd810002360a126cc770b4e31e2123c6cd0d9e1b4436981e3105620b454e424580de01a211fcbe317ca08e62648a82846b31a40f98c6a8463321c2df8c88844b31dc5678c78843b32540fb8c96842731546298c27159230a2005cc13001609041218c4f04262ff46068c1f0016090c1198c4f0426314461a8c37184e30a460d8c0b048a2fea109cc3f187a2fcc55e8bf48017091c1268243181e0904600823f17e208ec5f08239043a089411882350426002c7a38f4516e1002e0058b7e8427084c5c64235846a2e5a118c231174908961128bb4843b08745e2423984722f4a126cc231825091e1218241046630e461d8c271852304c60f8c0d17fe09165f58be315722f92110c221173207945cd422184422e72121cc0303ea3012120c233047e2fba119c241048608cc1178221177e2f045dc8bad175e2ea45ce80b11735090e11e8bce848308ec5ee423f847e08f411c8bd0847f08ec5ef423d978e000c5e4423b97aa07c45eb4239843a08cc5e1421d844a08745d94225846208945d14231846a08c45ca4235846a08e47a28f4316dd08e60058b7c846b084c5c54233843a08bc5d8421d844a08745d04225846208945c94231846208cc7a18f4116d908ce0058b7a8463084c5c4422f843a08845cf421d844a08745c84225844a08bc7a08f3f16d508be0058b78844b084c5c34221843a2e3c11082251e7a3cec5b3422580162dd2110c2131705087610e82211e7e3cf45b4422180162dda10ecb85042729e45c0400b94ea2dca004c0091612002a108c009160e002a102c009160a002a0fdc0091606002a0fcc00915ee002a003c00915d6002a002c005155a001a0fbc0051556001a0fac0051552001a001c005154e001a000c001154a000a0f9c0011546000a0f8c0011542000a0f2c001153e000a0f1ca7b14ee2a620f0ca7914ea2a5a0efca7714f62a520eeca7514f22a4a0edc00b14da00220ecca6100150756521800a83a3275400541cf93a6002a0e6c7c1000d071e3df8006838b1ef400341c38f76001a0e0c7b9000d06fe3db8006837b1ed400341b98f66001a0dbc7b1000d069e3d78006834b1e0400141958efa000a0c8c7790005063e3bb800282e71dcc001416d8ba6001a0b3c5d1000d056e2e7800682ab1734003414f8b96001a0a4c5c9000d04fe2e28006826f170c003412d8b82001a095c58f000504a627b8006824f13d4003412589e6001a091c4f1000d04562778006822313b4003410d89d6001a085c4e9000d0416273800681f7139400340f98966000a07bc4af000503be253800681db129400340e78946001a070c4a1000d037624f8006818b127400340c18936001a05dc499000d02de24b8006816b118c00140b188b2000a051c00708ae0012050c00708aa001204fc00708a6001204ec00708a2001204dc007089e001204ac007089a0012047c00308920002042c003088a0002041c00308860002040c0030882000203fc275000901f6139800480f709c4002406d84de0012035c2450001019e121800080cb08fc00040638476000202fc12d00090176095800480b7049c002405981f6000202bc0830009015603f800480a701f4002405180ca0002021c0630001010602f800480630164002402f80ae0012016c031000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9401880cb09620f2c54388ed08710f2e3978a5707b1032e0148a87006a29f454783db1226032c01a803715020f6c53e872f07950f6e5478029006a0ff42158a8714fa23b41ed43fd804e0094018803514fa00dc54081c114fe034439785d90eb611021eac8bb116a078a1e5c5d90eae1102065c8ed093900e63708a9c805300dc5408a87006a29f401c8003005200ac0f280cb152210a4216845b14fa1044541414f99ba33ca065c035007200ac53e8a8711da00a401b8a81082a10f406583cb08bd032e01380250062032c0a780cf0006079448783fc819f033c53f414f806e00d401c80290056053c1ea44178bb21c7a1eaca8714fa23b41ea8461151d0f5654083dd150d0f065478307075a114a198c87315110c3e3d589c507bd0a6617a849884d72a3c18381a5875e114a0c7ca87031e06943f8422b913e2c7444e414f84d608ac0a7875f09be0a620a7c14f0ce62a0a0a7c22b04d628dc013802b005200e401b803514fa2a1c0188025019629fc068876305321374540814f0796112c397414f946e16c4014802b03ca2a341cf814f087e1e9c21b897513120f020a7ca8d146e16c40f2800f0d8e053c0b68331061d0f064e4838315150c3e21b87a703bd0a662d883d484d708ac13581e50006244c3af84df082d09ae11580cb006e2a045438031000600a40158025004e079453f80d10ec609ac4dc83cb151e0e141c38a8d061e27242de8a3512fa25d40de81e309ae11241e0426b845600a40188027004a00d453e8039019607940158003150e29fc0688763151e2444135841709ae078c1c0879d05321f1c22844498f4e10fa21dc8ed09410a66543829911da113a20bc4bd089210ea135c41709ba09aa25eca370372226c44a81e30f4604a421f86c488c729fc10f80d088972a0422584630d8d0e0e547838315f20e1a241ca8f075a120a229c383151d10de5468a33073e25e2203cef103f63bca1f1c9c30f42130c54e422b804e00a401a8a7d006e2a0420a80cb006200e4015802503ca0f8c5408a8714fa000c1158913080e0f2c1fe4407881e2a04203859f1505101e48983fd15022a3c264840708a60bcc54585a51505101e48983fd150e2a3c24884bd15fa101c227422b950229fc21b80d10456176422044c989822a0a261c8b3113d03ee07d81110ac512f60f1879d07be0a641c143fd87fa136c135443794fe086c06843e3806e2a04543803500720f721e5c3cb151d09ae54683fd138a1eac519839f04d625fc2dc85b3086e227c08683e2896f0bec1f744b38f8e237a257cec11d86265c4cc81e2895b089c06843d181a229fa1dfc1e30f1e21ca065c3d1006e00a40188027004a00d401c84e303822a0454380030056079425983d1006e2a045438039006a000c014802b03ca12b42148a911506009c01280310382032c248802b00522a1c01b8a8103ca000c01a803907a212b454783cb151a26e41c389cd13622a2c1c2830114fa004425d83bf03be1f1442987a50f0a242c25744b3896610a45478a91079612c420b44b394fa2a042168411150512c63af876304ad12be3ef8810819729fc55d80ca895b2a0453e841514fa2a0c208ca8711da1304208445f94fa2a1c4768a810e5e1764232845e87a300d401c8a87006e2a041e8442988522a3a20bca8d0b7a105a255ce171c5912a674281f91d0d127e789849e894f29fc10f80ca894b2bd41f644a385f60f9a250ca530f8e236a226c44d1e39127e2268f1a893b10ac42388dc87e30fc4544449b930a260c54e43bf8bae16e41df449987f20fba24bc97b1519125654381c3038e1fba208c4bb082111e654381a7036e1fba0d9c1b3092a2a0a129c25308f1125636786c8889f113c54381e30f222a2c241c2f3070511e63cb8a8a88cb2a042fa81490be5118e0ad814f0be1112e2258a80887710ec34483c088b729f4476842d0879070601b8035007200a4015800303ca070422d8a8f15222a1c53e8463084e23b448387c711b5118e5488a81150e29f421488ed085a103c54184bb098216642cf81e303be1e1c2274461950e2a04548842914fa1cbc2ec840f0bea052453e872f150e117e3e385470fe604441c0445d8cee164a22dc03715022a1c01a803907b9110e51f8442838300dc01480350072138c01581e508b62a3c5438a7d038223b452b83da838329f420381c088b700d401c8a87006e2a041ee443394a623721f8c2cd15da0b3a0e0ca87150224441fe83cb089e29f4001872f0bb2103c2fa814903820fc43ce81e30222151a0e0c1230381101e4768a8687fb2a3420387ab14660ff421944598c92193454e44579d820d5476144559e0e10047844453939a0e0a228c80f162a2032227ca870fe22d443f7444d9e2e081478c43d187a229f221dc437146e10ea225c12d026e17c2224c5b7086d111e4768430888b1f1c21844438b7a1afa21bc84f086d110638c8b450e3d10fe345868903bd10f62a28a7c88771afc44a868b0d121e8c0ef43d98bb20f6221cc42b07b71f1c1ed43d18e5e0f4221bc84d03bd10ce2dc8a330f56077c42688948863242c46d442d8e6e2a0a214c9b113722a2c17d8384884704940a781e28833205440b8a9c882f2a3451a89c50d7e1a2c344839f03be1e944ba44158e6e2a0a209c12703c510465408a87081e16642cf81df03c61f2c3c387f0881f)) (q (ReplayFast.packedGroup 6 0x138c26b803681fb07cc0a3811b01f9166e00087cf0f4a1e122cbc7570e290be60f982f9020603f2034c1f1011201e403444b795220fe425b427d95160d4c13e459583e6051408e80fc836706a40d9426784ce2a0212cc00504b10fbe54186b116321aba1f4ca9107de2b9c1f4432986522a2a043c1f5010d0fb61f68a9087cb0f94548459387de2a4219fc33f151916463568a828b1f1aac541458d8d622a0a2c5c0070ee116262fd8a8085930b24544458780021e120fdc1fb13b116164ad8a8a8b0725dc546457f92fe2a322bec979151915ee1028a468aef25d4546442f92fa2a32108c211085d02ae0558a7c8a8b151453e45478a8e29f22bac8711511159e4368a8884930004124456190de2a222afc1f9123d15763fc8a868ab71fdc5434325864a2a2a2acc1f301f90b1e1638a8885970b2c54442cd859a2a22168c2d115110bc60fc82f0859f0b3c544455783ee1752052c0a514f902be0578a7c814f029c53e40a9815229f2056c0ad14f900ce0f28032865b0cb45454327864e2a2a1a0c34115190d261a48a8c868f0d1c5464345868a2a321e1c1fb078505ee0bd8a8082eb05d45404555800601820bbc177150105e60bc8a8087170e2c5474385870a2a3a1c4c389151d0e1e1c38a8e8aa707cc2c94237800e08da1c6c38d151d15464ae8a8a8a9f257c545454d8bee2a022a5c5f1150115262fc8a808a8717cc540453f92c22a2a29ec7f1150d14e61088a648a6f1fd4543453593fe2a42004c00914d114ce4fb8a908a631aa4541452f92ae2a2a296c9fd152114ae4fc8a908193032453f40c7818e29fa1f3c3e7152112d62ae8a7e88fb07c425a44358ac229fa1aec55714fd0d5e2ad8a7e852b002421a427586ae0d7454d403f807e2a1c23e8a80847b0a5413a8c5d18be315462982130a5609d462e821318a6315462f856d187e310c616823d182514ae53e80db187a310c616823d182509d613a852b0a5a09d4609823d185e305413984e7047e09c411784f704de2e9c5588ba88a5b09d46148c2d182608f2295cc27185a304c11e43d59c8a0f5472345298e2e2ce438d452784f209ec0ee452594fa1ca426383728a47235c5a988dc8a032a3c1c5838914b214021f0ccd70c9e3362020c2ff03b900be020802f07c103360668a7e88cf07943e4848f08cd13de27b8bba87970f2c786452187963c2a13ac275189108fe11f8be689cf139c5fb451f95121e4c47b886a8a3b1fcc543451b95061b4435645199a521b546954517951e0e5c1d882f30715145672288ab1c8d144e69486db1a5514464828a7e8a1f1f4c46c450d8cba06840f1800503c1142e6b3875b1ac9142669b8d2915d234aa283cdf3103637d2282ca7d014e2afc05245038eae1c52280c7d311ad0ec64e383b1151913fe090834689930e0426481e289fb229c4518a9c86db0db454844fb88de1fc227cc1b1035e07721a1c4df0aad0a8e2de863885070b6c4558a8884830d0c546423583ca119a119ca830d622cb43564231907a20e40ef42259be60a8c6fa421d91b62d6446b400b844a13e410e82310476321411a800b182608cc60d8283042630c2005c2830426090461a8c4d0016319a27cc143195d08966618cc109f232c41128cb289f308ec64082b3057e0a5e0a18cac84770a5c27c8275189a08ec1208c3689f3318c13a8c47187a30fc6308c551596314a13ac23b1866304c11ec221182d08ee11082331839088613a84f909f608ec11e84f7044113ee11f8be889f3139c5fc44f7976e124c5dc44f59ae6001c6ba44f39b5a00146d744f19b761f4c6de44ef9cf6241c73c43fb950e0fec5458edf13663b721fdcedd07323b7a1e5c3cb1e12113c78343cb95160f2c78483fb1e0d0f2e1e58a9084ef3ca41088f2a84873cc40048f32848308cc610824309ce09045fe423384ee13bc11f823289df139c5fd423f97c62a0c5f2823f00e629f20a1cca30286328c2f18ca482872a046528143151d13b66cf87ad1b4113ae01381df0f9e235a274c5bd0ea21b1a273cbf309c62fd2272cc5318aa160c2bf81e289c337b47008e031be637d46f38af31bbd133654387cd11da11b43f844cb83ea07820deca8b037a069c4ab44c98f1e1fe2261c3fb13b60fba25ec6d10d9e0e02258c6af15050d6e760835b1d8503be31e849901de078a250c4610dd2106224ec8691511068e0d18a9a893318e409b863c88c31bb4378838087f70fec2278a8a87d70fac548445f94fe116e3ab855688ab17d4540412d825a052431d444f943e2a0a225ca7f0ab60414224c56703c511063d5889e887f152c53e443d864e0d461a8835303c110e6048809303b910de18a831303b910b61c9839b1535109e414882f03c5041653f855b020a155a20ac86b151110464ac8a8a87af3b044c58ec287330e64547427d820e0ca20e0c27d07110346547838b15e20e12065c8ff12122a7201bc0d103c6001418d403594a6215446b40298cd2199c54e402790aa0f5a012c0350052032c0128a91150e1054547402581962a440148037150200d453e802508222a3a012ca7f0062009401382570382034220aca7d084e23b448587c711b5104621384250e5e17643ad871887fb1f2c0ef43db90a60f6a0c7ca87031e0f6e3e588d887b3215446c43cb9e0e3c2422a8a111511032e547803514fa00dc5408029004e) (q (ReplayFast.packedGroup 6 0x1da673686671cdd0d3e6c786251b210d361a7834c8ecf227c08688948403081c1008a9a817702ec320474d8d9a1d323b2cb0f0ab51d8e2488a7e8b6b1b3c2da40f18b4a2a02075cc5518a603ac07881e08eab154c0ef415582aa12c23a7c74f14fd178e2f18a808e9f087c063474d8da62a723a3ce3d1ca51d167298e648e8713740ef4741875a0e32132c26504911cf63ce889f038a203a39cc33d11351cd61c081e30f3a203a06ec54301ba1522399cea70e633ae4764428385060782397c4ef058a113427b8297093e0afa1a6c34d153506ce0d486fb163a06ca392c6d103c5175e2eb85db03bd1c766848d1c85fb0bf454747138a3a2d1c29b44bf897e11f2387c491061d104e53f84df113606e420984b48e171b4436244c5898a21d2382c6d109ae1b1221fca7f121e29fc26f849106b903b653e8a8708e6147437080ed162e10fa380c4bb08f911a623482348df716c436786c6877f1e4c070c53d01c215721a5ca8906960cf426283be8df30cf40f1878f0ae91bde547813d0deb2a3c1cb80d089ab29fc2b284d509691bce5448793143a1052374c6e9151d1bbe5438477136214f2376c4db08f91bae53e88f508ee29f426387370a891ba60a583b708a506ce2d881b28dcf16f426f8a3f0d7d1006510840115111b8607680e10a8d1b76298811509611b6e53e856509820dca347ca8b0cfe1a3a28fca89143a147a36bc727082d1aee1d883b710091ade0ef86a504691ad636386c50b62134c1c046b38b4626a429745b58b6a1b1a358c7270d5f1764390417b950205d4566817a834b04d40d2465b87620eb440240f587021b7432d40f381ea03cc54d46ad8e2a2cdc38d46ab89a615942b146a9938a0a8a353c46d04691a962f385e503bd1a8e2f483848d4304e40ee40ef900a20240db80ee8d3f17842ef81de8d2f11bc11a4695823a1562311ca89097e2874311469394fa1ca42b284c111da0dca311ca890f26188a348c1e307021e7c407468f951614fc2a787910b46078a0e1c54f03861042346c8e511d6126a2c7c5a30b1d1a2e491892503bd1a263c58586899313245434681829604d454087270bc61c7a33fc9871312078a33ec30105e60c1c5458a0d0a5508e611c8a7c85fb0e1456d838c80830bf4020429985322a42339c1ad03560772335c203041e1c6a334c11b0ab1113e0c2818903c1086610c8203026207f2200c44f08022a2a333c2e711ee2a22332c9291256077a32dc4190dae0e0231fc9290c7b1e8c2c3463b91de2a1a312c795150d188e54488e7082918862ec87270e3918562f387148c1f29f40578ab70151182e03880aa8c13373c6f142af9b9e37a2138c271055d16e66978d448b5334bc6a5450d850e346227acd051a3113ce6828d1e80c3018467941438286333a278ccb7199d13b60a18cc889cf32dc664445d88ba13d46a3445d856a13cc69842b5850e13c468d4287850e13b4683428780c2139c67a4061855a0ad466f4049803600740018a7f06360124067828700c10ab60a182ad199509160f8801305da09120a1c289028632e2203c655033614321fdc5e70eae1c5216cc5e5124a07cc2dc859d08b9088611085a8847f0884621823f080e316a144c22105120b6462243cb87f60f2a285c3fb0a1513be277850a8bf73afc76745f99d7a3b3a2fbcebf1d9917d675e8ecc8be73a6c75645f19d363aaa2f7ce69058517b67218e588bd7390472c45dd9c86395a2eace411cad174e70b8e2e8ba3386471645cf9bde38122e6cdf11c09172e6f88e068b930af46ed42559aa209522e3cd5304a917166938d3a8b87349469d45c19a4e34f22ddccfb1a21002e0058cea8b5f002c67445a998860a22110c5a9044230622d4cc15185d090e7908242857f3c7c12142b39e423c9214bcf1f1e4908ee11d8cd284df08ec668400b8476002c66a423d84de32ea11dc5a9052e0afc159823d0476320a2d4c26f197d14861378cbc84873c8c121444d9e2a11321e5cf050795142e78183ca89ef3bfc29043fb9db60fea277ced907f50b1676a82c4858739dc16142c19cea0b02254ce73095213bc73f44a989523a2a15ecd9d05790ade6cd82b68563366415842af9b2a0aba12acd6304a90a4e6b0829284e7357c13942719ab609c227acd2d09e7345c278cd0309db33c4273ccdb056b331c156c14319690a2662c823e8287101c0a182b5055a31ec62b82888287050c653440798820b6660a8c2a845f2ea41174277974e08ba121c2d9048609dc797424384863cda16cc2d9080e09dc796440784863cd21fdc4071dde0fec7724407880e3be2162c2c51dda0fec77142c5880e3bda161c2c309de3a0a161c4a91d1d0b0616084ef1d010b062548e8c857b0af416084ed1b550b062798db8857b13c46e342b7856e0af42768da8857b13cc6db42b789e23712158c2b1056e13b46d342b789e636d2158c4f11b850abe15782b109da3692158c4f31b650abe2788dc084ab0954157850b1ae10abe27a8d7e85270b14149850b1add0a4e27a8d7c84e70b0c139850b1ad909ce27a8d7a84e30b04138850b1ad509c627a8d7884df09bc15e823d18fe0ac2137c143195508fe11f82b7055e0a4c63e423f828632a2117c27309ce08fc138822f04de13da186c5a915050c061868a8d0602249c54545ad9dce0ec477443e3937a0f8a01bc4df14fe) (ReplayFast.packedGroup 6 0x1e4c50e88748f331e4c543430986121e62160ce650581234e2db866f11a316742a948cd81ce02dc32148c9947e23245464399864e0cb408483990a850c0e181830503b923265208a3707d20bd454847b5812e02640ee45f18ae217c2099c08b02661ed2463c3d71519231615685f3029e1e0466248bf917e145454440cd94fe033455a83d0901b393c254c80d1cc212a2460c99f1d851cf6325873c8d071a1434181de917f39141708e4681bf008400f8c5518a603ac06f8a7d0ada29fa45ec84b1202148a3a2ce3d0e8a0b0245ac0c103c522be2838a86915737cc5798df4914b212c46b43fd8f9a0ff2404c90b09222022450ca7f12160d7244ec6c5165e1b0a200c40115051cbe3978c13042630fc61e856d011a309c144472f94fa30a4609872e913712ec33886e48ff71fec53e48939a2a146468e8d328fdf2a0423b87ee911f29f4614872e8e671894399488791ce2a1a036c33f00da0d1a442c70b027e104a441c8451092077a372c84909ba11f2289cd291a56144c3728a9c817329f404680b90c1d035e06b80d904ea0c6a284cd390a12345468e4873908e241429148719222211c291486f83ba10e4019436186c22a6a436c5db08cd21ae53e88ed08ee151a2d3c8ed150d042608485a7150120fe044808b03b90d561aa836f151a07844cb883e90d3394c7648e651d720b04433c6251d4d14e639589af0a71219608f877c90c72a341d7833e90c32a341d7834686c70d8c4c58a8c85972a2412882ca90bf031c55f80c890bb138c44a4695828e1a5242dc63b11ce0b3242cc9011129215e51b8a0284a7094c54342cb95120b4455b82ca90a707e454e48518ea61afa427c63b11b115f6546857f166215f2421c59f03c508e639484c70a8901ce039823890831efc00181e0907f000c0f1483b8f4e161a275c26912021f44275483992020c3a417c7cb0d1111064808440905b18ec47382c89057296454388471202148a414c5d90a910f7653e847707b91cb63a886148acb24845198a02861b1d4431041c58e4e1cb40ba4113822604e42ac410982120c3454541a18aba03840e281e28337335c66c819b03420782224c565089120863e388ed11b51fc62df85bd04811e1e06b80d915351db6089855889472a441fc84a285cf0b9c46f87c7150d1cbe10982890f7230f236fc5e1091a1a5a2fdc90b11ad13b64df88170ee909de5298528849b093413b86de849b2a2c13b8ebb0bf61fc43974061849a331453e8787185213b40a787c300c117be13b876c8b9309dc39745718ae217ba254c57109511486126852084e30d3c13842b1869e0ac215bc34f056d09be1a785c8847b0934137422f849a08f20a1c22f049a050a11dc24d04751436126822f0a190ad6126822f0569207e117824d09d91176126822f08b917ce126822f00c10ab6126822f05590a26126822f0511084e126822f04250a1e126822f050e347a2ddc00b0b7513be13b84ee879709dc1e5450b84ee142a162c277058911ee23d85f28be311ec2f842c18ae20b02161c5711cd60b0a406c47b1d2d189623d8e9884a718941298a88900f29f406a803d015d200e08f8558900305440a981dc889729fc04e848508951ff6541866d0da208ca3fdc0ad155e02aa2b0c567168e15823fcca810b122cac22a47f7951e0edc0a684528feb12444e2880480e701cc54147f395221a1c51b85328adb31542b68c528fe33b2476583d71d623ad2235ca8108d61fbe39b85428fd73b043df8ec28fbf08bc12682ad07c2053a3edc90111c51f5e22684f7093e1f6a3b5c6c116761afa3b4c7c50f92077a33ac675150516be4c583651519002e12685af0ed233142d687d700151da6137800a8b5b1e04658447b951e3a441808e92849b31dc23d8c7718f216b41268a828b5b0424540447b95160c3463c42778b5a2a3a117ca87045e1e1c53e847b04ed0d3e1a78a890ed62a1a2b8ce6f1cda15c43b48a868ae315c453e47db9e4e090a3ebc23d04751be637c8a888fab122c34b40a794fa024c101803b014d1f0e1f08cb28f830eb419f413b82761ed23dfc9a9134e078a3dec2e305ca2a6a359c6b315151eee24582348f73315406d8c52838f2a2c54387910aba071c297404d809a1ed23dbca371482164a3dac03b00651ece31d88de8e1712d405b835c8ad7134c38545698ad215ac54e458f8f622c5c54186cf0b1d1ec654186cf0b4612c23d4c9b30f511ebe54089b10b4a103a3d4c39915151e6e1278798837f14740df853c8f33098c124457191f62a1a2b7c5710ade2a723cbca8f027a0e5c1c24795950e0e040f187910ab91d963b2855c853b0a740f0478f9502191c2cf8267161e162239ec64703c5043644a873d113e04340f146df9d7617ec397823f9d923b2c22b8eaf1d69088669486df1a55084e1108213047d03c610180f115051e1e13b803f045d1e166e98de68f073b044d48ec2806302ac01880a68f03335c0c68cd88eff2a040f0844f007a05ea3beca8d04822bbc1a3477b9d463ad205dc2a30b7a02ea3bcccd70cba33623bbcd011a111b8e2d8864102b61b2220ac5b10d8e056c32041299a521b8c6954115825204542b0413f8d8a04fc35f41238662048c20a477590122d2c4054773890e20223b8cb1507911dbe66b865519b11db65468eb108ae17d475c8ec90e5d1dae6c782531b21)))) (q (q (ReplayFast.packedGroup 6 0x12043a049d18e4e2a0a4e7c7570a062cf438c466f8cde19c40ef485f90be29fa3c6cd290daa34aa3acc7590011154e2db855288e32a04325847108a910d6662843486e7242c46f40c5818a0dca21ac81f086918f63c6863c8de7131c3794435829e1f0c46242ef8caa19740f14209889208242428b1b0869045624081e2808b0bbc08a81e2804b00940224995931e265454e40c9892603224cdc48d0d4d265e4cb81e2903b20740f149918176078a27bc8311202237a1f9ca9107e6100c2c9449f89ee127a4c6c8e910622262496ca9107e610141f64899920a237a2f7c98d113113864c8899b09c109364cd82bd049a17bc49648c5931a304c46249cd93360932030cc13131a01823efc98d18261f7a4e5c99b0bdd17264cd85c88ba726442e944ab932212aa0a1cc1302851436609898d0a190ad6609898d0569207e609881e88bb304c4c6845c8be7304c4c685f28427304c109414f931a053a143c98d18260a1a2ddc98d0b75002e4c6800b19f6344a226c99b0899127e4cd849e9393264470949c7931a33e24e0c98d19ed26e64c88e148de723d437949b7830e08da2c8c2330b211286196832f0b250e8e25083a3083101160228032936b2a442c98ae507cd245654685b3131210ba392c6cf0e4916462c883ef080224523ebc99b0a161f5a3dfc93d03ea1efa4d9c56d0dad001e0038a9a935b34d468084f488ff11fc23449a989ea16a62d482729347242c48e499d8f262562455c8ab1bbd266e7878a411e212646704884b1c151426691850888471304211816c866f1a943ab872082db0dcc586833682ab05b40aa44238a62108c2c84669820619a24c6cced0cea33ba29dc3570a7608d2333c667150d262e72782d092ff219c75c497d8f9e1f440ef46a182821a824bdc5b904e125e647687cd11b525de4e2879f0fa2123c40549758fa61a9c543489998260f84540819b01be231244bc21b027a080c046842503f90ab66098a7f187e1ee4156488f91322d6c44b458783be220c2c3428998260a2444749738922243c4084967921620424b2c73b1bd5127654488f5098e12724b0c3f905f6128c572859292bf212c251456d8cee19e40ef4567951212745ac856685130a24109856d187d2576543846d0f9a23b42ad495b951e0bec21286f692b32a24473833092af07c40ef444b8f9a112a217c497169e10ba373c75f0dcd252653e80d512912556394852888f709cc6998d4885a312a475142c982060c9202bc2c900ae0b42139c47b04e509c623d8270852711ec14945c788f6171a12ac47b04a9254e3e38a868b5716ac2a981490c8925461fa83f70315253e48580ee929b0fdc108494994fa00f430749478bca165a4a1ca8f060e0e220e1c54f038605b40f14857908e215a49fca8f05e61cce1cb83888ba32a1c4938397037e11dc54044e19ba637b427085cb1c2a174471485d51c7a17c472985f505821ccc2e4477794fe013c3a745339522294c42385328e2734dc28485190eed13265438381099211d4389493d86c616bc0f0430186022a3a498c48b0d4d24be520840d0b051b8e2d986510c8110563718b1d0829126624887570931208e6f988231be924b674e8ea2908316bc420443f887e1d7c53f49298fa2123c40249278f522a1a48fca8d0aee2d842c1491d91ce1f1c46f491b8cda1d4436b43339d5e0ccc7584919920a24621aac75f0b7a1b2a14ecec11d8626641aa42259be637d4112829c8b0b2a3c2c28ad7078124660ef87cd11bd245e2c48b0f0a912456192810982122a0a489c8e711f524264738a8689d7294c041808109d51926324864d06d521061b18840920f016c1a4405d80ba0cb247fc4db06b91f063e08a8c90e7294c43948fb920212ca47cc0770199109e6f984271be9191e2cf86cf0c8e155a47bca8d077a0ee223dcd57041e355211dc47b047623cc666423b84763392479ccd719b22b8466243559d820d54761452f951616943c984118a5e2d8420840e781ce078a2bcc5730af2078a442c4df1109216e3a885e90e2901ee473863b10b601ec16448758f5a098c40243b9951a10341dc47418f9a11a22c2c3070e8101360a0804c8a9f2a2c2c28b490a9d062e0c58187153521b627c83030ab1213671e8eb91ca60b044334625996613c45408ce119c61e0466284e68b8b28ec00442a389220a8a2d0ca810c8e16842a445c1950e1e2c37742a38ebe0a8a2b8c847120a235a1ccc5c50b8234a46958d2115d23452088c547022215120eac41103aa15421a7c39915150b0e2b8834e85630b0c1a7427384e60ac211ec23d19c911ee11d8ce6869f189423d42bd8c4a3aa215bc2b7069e0af46ee473f856e376239dc2b71bad083e39d8a830e7e083c53e473b95021cec54147d594fa035441f80ac836719d40d9411391ea21d207fc0ff0225176e3ab871e8897176c3ea42098136112a026c08b009903c6101820901e2150a2c7c58f15050bde17b879a834b0694547463f909a18fa27fca8d081a13fa122c00d04890c2613c83088267012c09946ed90921bb21b0c46f10d90d6e7608ec306b60d821aac37106a91a5618586948ac31584544413b812604ea267c6710972133c23e47138e262a1a278c52109e1182e3058a7c819329fc0678ac5019123c6507852c91df28dc29648e38d4a1c8243ac4c710e92356239855a90eb) (q (ReplayFast.packedGroup 6 0x66e0cd83e115012abe5488a330a652ab6476884b11f5104e53f890514fe290426f84128ff311d43fc4739827e1ce2297c52f15152aae3a68827048d2aa620683d2938f0d44130834888cb11940f1407594fe0c6c0f080750199017602e832480bf20c44e3405b80be016c0c14033811600ca553c90508252a9625585d488271c2c2094aa3826a113c0c141dd809a07722a4c7270b4a1522288c04f0a21284e418890514e1229e4188a13114e2672443c7d3110e237a1dfc3bf150d039e0df80e68a5f2874297446b88d6077a297ca8b136214ba550c357020a2612477ca910d0e23ba361c4750d8523c6548867b11e113ee54387cd09f5043e080810f10d92a7e0c18a998212193c48b4a9790621312399c1350e652a564828522952729f426383dc950b2a1c41889c694f7249c1c6457586960cf42ba4a798cda1d4c3404a6b829a29aa3b2c92707110f0e3b28a8686d30da41e14a7781b20bc253aced10589218608b88608d8700a422a46c18d822d0436148c191823b024f7c4db112926164c1898513dd29ce249804f06b91c5e393856d0e2d29c647383fd11bd29be3a9834291f329fc06988f88efb2a3408b83530ef929b61db87f714d6114a4c7c98f1d8129ae0a381dc945b33fc6848a2d15050ce675783391d6129a6394871694cf34cc1494a65807a298e06a85548aff1a9450544978afe2ccc24b4a1b8e76286a1d8c3b1151d298653e8c2905591dfe00d877e893b2d5c24e477f803200743bf4a5f9c02174a52dca830a1a296a52ec5071b9510c61098c3f0861296e28c897a8f33222c3b5453d8f3214f252bc2fb0de9291e4188a4694ab10042c74427949229f45134225844a07d421348a184e61d8668488928013240c51e876100111d8e3e38a8685671d8c45042438566090a527ca87138d292e27c80e494931ca451148698bea38942e48e3f10d1291e4e38a86948b23a427b480b8702202a521c7510cda194a071c0e318a91c3e487870e94771eac48787f48b5314642d446a78eae1a9447f41a1891e1a9a091c12303420cc2104c09b0411039604680e492ef0e044bb81e2929b1cfc6f5437186e2109a034c1ad00d1202e244880a841b08344a646538b621b3c32948a988321142262c8a9098928e61c0873509121dd20adc15b03c5243616c81de8eab1a943aa45c594a224342e24a35963a1b22518c82f03bd28be27c820303f90afe3d5890105b20afa516c4f30b71289e107820314450afe49481de852f0a5c15f49b9951a16f44dc42778cf61ca413b4a258b66160a511c66d0ea21c7a47ac7a1123d194e3648b1d0df5194644982728af331542bc8c52867719443298a9c847329f447a846d04710ce619d833907c9288657f83e68bb7084c1448c3f185204c639485da81cb080c09880e4943f084c2734a1b9bd6285e700896081e731540798c52940b37244cd451f8d4a273a054c0af0152183c039851e938f240448e49b9951a28fc3d5891e833b335c0ce8cd893370abc28389f092b3239c4ac8575963215d2203c40719ad210676088411d850bbe66b82ef19b1155e2d1855685a3374c7008de712c227c471e82d090db005c009886c8b8f1f244cd42b78b8e0ada12ac255056d09be2e3826e889b095413742b3889a0aca14bc44d052d174e4dc85d2938326e47154961937238a211ec23d138d08ee11d89c68527353c149493199c627021a7c327069d20ce5028a908c7b20cc31e48978352225a379c961152111862f38930860b0c1423046df8de62a220b6c16d14f910be2178a8c86171f2436f40ff861603fa168ce531c4a0b0471c88671c9e0b423a5c03d01aa062402385548d0b1a1426e875108851b8e3a586e2890312042344995932a3b0a428c4df10a1097612e8248897f137425f49e993d23b024c7c98f1d85284669f827282f328fc3a88178941f1d4433687208eb328e43ac4a0b8ea219b438a4a099a6616a2503ce311c71082653f809d041108e611c8a7c940b0fe417689b494032064244881082cf059c2c147318bea1cc2089c33d022527fe0a784f293fb240449449cd947e137c3af81798b7a1daa0bbc179155e05da312c625138127266ff89c893971d4c4fa482390ce272a2dcc5191a65132e1c08808864f2a2c1968acd064d0b4616889cc81cb087c0fe40e398a6038c072437183ee0892138c5b904e10dbe7608ec3095e0dc41b784ca88c304bc23040c7844e031a3a7c9110e9d20763a9871482eb061c0ba45ef857a3ae20ffc1ff03f916e64f285b889cb309c65984e5029e00142f745459be637d4411881c818b03142a249fb9bce27c24fcc1ef0e29065e0cb8a9a93ef3534149493d9d8224f476149f58cda1ca438d49f399c22702272cc2714fa32cc540814f118a1dbc2724407880e33624f8cdfd139127be12f867e93db139c0a749eb807e14f24f4c9d51d85275e2f68e530be20b044eb49e7829e342a4f2c14f09e9278e71c89e19bfa272471249df8cfe125a4eeccd719b2066c0fa82ee935b342c4d647d790ce3bf43eb49ad9a2a224c68e89ac93b73a8c71c880c84e7352413949d9829e342c68e47d79d723b2416287d681cb039454d445d88ba09c24ebc5f510ce1cc639885c893ab0dbc1b881e093a711cc28e420b9d821efc7614175841605d2334c1df091a08d2230c1ab0cd10e8e23083a28e83) (ReplayFast.packedGroup 6 0x7bc0f681e9043a07bc0f4808d14fa0f94547421d94fe21cc4828a91151e087438886fd088a2a2425182ed0e1e256c06884a31096129454187a903e6290453f826712e51116473883111bd0876452821d09462a2205bc1ef03d22a3c05b8a7f011a29f41f2c8ed00be240447d8a890876257a05bc873151e2a3407387d303de07a405b8a8f01ce1f4c0f781e9088902de53e808d120a11941f2836d094629045418a890ea619b425a84df0eba20c405b873888cb2414548884b114a237c386870311ce2a242528a41081a2212222c98d11da2a244af8898820304043b6419383262a6a1eeca41146e0fb21afca810bbe1fba073c0e714fa023421f40e7950607b40f78a870f2e2b1c547835f151207a447680e7011a29fc22288ed14a61c3438884a30fde212c44c83fd031f12ec37640e7950e23b454084770e4e21ac1ee81110976039c3e5818f037e03b4388846481cf2a1c4768a8108ee1c9c2a1869f0b3e166422a83fd01cd0d7e0f7835f150e1e5c5408a931505268e5208a3707d90d7e0468a7f150e20c44d1435987622b5206bc0d706b20d7c3c34b1390362a1a3b4c1df0ed206822f1cad50bc6114a588cb490a39154e2eb8552886316942a14347851210c44768c28823304641a34b0f955e2a32586c67d1519152e59b854a8d5b109452c86ac84fb09f44778b0b804229b2584c3ad07620f1c35287cf0655042e363810b0d7d145e547813d0a2d2c1e54084770f5d2c1604083fd0bc1227e3d088ad113d2896242864b063d25ce48787ab0ece22541c084db0ed225ca4ccc99914492c0e54785270dd12bf6547852708a51086548840b152210840d483ec896b29fc26f89050ea612d224bc49715191d860d48211950633fc3b04207840e08422c3c1df0f46161a57dc5b70ea22be63928a3495ef0f54001828295eb249c1d8838a8a5714ac5484af38e0a0e02578c92701a12bbe5208a3709492bb65418cff135126064418836882b110c26b8a3f0b7a105405d81e30cfe1e844c04aeb8886135c48089c5082a28e21cfc39f155d26a668a851913512ba654884f9094514ae3328a0d0a552b8e1c0845091df09f44774ae194822d7425b4adf8b7e28d256eca9109f22882364c5bf0d912b2603982328ab72d242ad4825872e20f2017c189008e035401e802f0aa91dce54184c10ff91a5e40c87728a7b2a1c473853c81e32a441fc82f5104902b653e80ab015a00fc07845c99c4a38fc2f685f10bea2b242e445e18bc21a5a510ca9114420faa55cca8b05ea23be54581e106a223ba2a1ca810d3e150a3fbca8f04f61fda55aca8f075e0c1c1c543a5892227141d24aa9844e013c0c14a6f95160e5c13e4a6d94fa0c6c55c81e08e332a1c38c855c93872a04083818502ed26760d581ad0a4d10d614484348fbf1f7c4628a808af3028404f87b90af229fa2f9c1df09161ada11ec23d19ae08ec1178cb319622b7c66c42b5856a2a0a2bac57515110a1e2f9828690db17cc55a480b8136202a36cca6d151d1a9e3538a7e83b7076c36c459b8b3629fa41dcaa9151d1a264918688906f248c41d45a98b522a1a399c733151d043e007810e8ebb29bc53f41a18bce0682106c2e5041912fe41b84be8b8b1d742e2475993861d62401c99d151114d6007886c86230c440d58802894b2a4425283e48a572a4429a8b5d0a5501a61538068946b28d436348a7914e2a22026c27b009927e652c89f885070a0c7224adb803a00640cd4ad98046007c0cd485590aa1c02035c06500d60cfa411ca8b1d3e208a28bc9c50a2e2a324acc95915112b56547845315ae0e32261ca41098528165028a8689fb26f427e4ac183ee0f5221ac43515811c2e38581e295a720042294ad18f8e2a1a567c69f0e2d1aee3d586ba91df094419342839c8e22fc141445b94fe122c22d451b8a362a0a3f7ca810b321fba305c0d30c151c6658685368a37130428d426184c22a321aec719167a1c5206dc35d01b6158a3f9ca9114a6211c4778b630fe501a60378068959b0e3452c426184c223da565ce3f0bda17c42fa84ef0486127c1628ac99d923ae443382c1140e3952563c92707092b162008a0d13692b0e4f983e10c49132e3e384ca958333145408cb107c227b255fc5270781241e483833e957b22c445c8a9c90cb2a342068864923302140408083123120ee3c5883a92e727144b949c7951a271c0f04abb951a271448f4ab5850e09ca430ca8d03c20d44430485d90ba0f42195c901065523e64be85fa8b37089c47c426d91da09b22cbcab50b2d009e1cf81df004e166a55cc0710ff5077629381dc956b17a41c44aab95160e5c164c2c91515280e506866514052aa61db87328acb28342b249b989ba16f4372899f8d361b2a3aac67b03be19942ce87548acb211c2b249858d4a165a46ac983133e2a341d6834882ab1b740aa81e2904b2aa454844c994b2294c4da4247950e1f1c26440e99556209412340a594fa01c417180e901491c4e6848d230e2516e654689c513710a1e1448521199a27cc68582870b722a0a0bac1751501121e54085d90f1d11f633c847c86af29fc33f8985090e0d5a2d4c81911a90ad615a85a8932b265476040c794fe01e4063417782ee2a02559c251089d2ac653f8c3f0f72207a36cc6d901e920f654782f3075e0e2a311ca89107a188a344c7a50d11))) (q (ReplayFast.packedGroup 6 0x10462088a8a88b71d5c20b4331951220c4198444992021e8c44a444591d213da217c75f09be1daa209cd211a6d0fde2d8864687df377c28389fa87cf2a440d4825c868729fc3af8342874b24143af84df089212142b1438799ae336432c865f15390ce60408a830e5215b425d85a30a610cbe3a48720856710dc37441ef91da2a1a0f6c7c70f29072e5508a7e82db1294544413f89c6116a013c035004d04565298570822329fc482875714760acc24887d10f9e136c35383a503bd03be394816c800f391472382d7000e2af2016c02d1512017c54340e38b7e072c428402d822229f40168a87012f23b447d402d822229f404b89010aa2123409f802d03de07b40f488471092211442583e715061004394851b01de04fc04b811114fa07bc016884710962a0c394848d03d20f9c200851b15220fdc2a884a5108a2124613872f1cb6143c04c8e9d151607b421f8491187e045454185191a2a148411d8cff1a1a348469b800b0b861ca44238a911c62102420188311c3a3bf44258845109224041d88339065e3b0454783af074e331407186a5141e122466684351da2233c1ea8ac3135a2bb439a8444822b1ca43528a0f09120e2c46188cf022903be547812b075e0ec43a886a5141e233c077412b94fa2404229838b150e1f4c49388ed01da0f2208ac9270f290446046843e812f154428781e903de00b4577848d027e026454581ed02560e1c046809714fa14cc54780d107822afc49387d30ea22a1c47680910e221bf45268a5107de11b4088811487df2a1c47681f31106237c1f786c51506226c07481df0f161c621f7c88309ba224451843878a1e07a40f7802d15de123409f8a7f10a2151c42384a514fe16dc209412b8aa2143c0f481ef005a2bbc246813f03da0e1c428812b151e0eb42298a870fa621cc2528413011a177c53e4387951e1d442a883ad14fe02346138a7d012e30fc1c385510a1e07a40f7802d15de123409f8099151607b4490896f15220f0406888510fa6249c53f8751150e023435f810b14fa1374476868b012215a426643879d621cbc28781e903de00b4577848d027e026474e8a8b03da034422985c709ba135c1d68e5b0a4208ec0058d151da203442298afd124e2a1c6e487d303e610bc4768a911dfa1294048840308121c4437e8a4d14a238c408a81df11061e2c2e088df01c215745408cb30c4a23f41ea81e30fd6209c1cd83931a1e144c07183991a4234dc1c380e915050e1e462826f146a26b42df82930ab21cec08483ef15da0e1a2e3c927150e1f4c36288ed012229345288a8301da171c39245df91da11844418898882724143a984130eba122c44145c781d21e4438c4115950e13344ba87910229169e54683b1076e160c3d086a5132115a623687910e2214740f180c112e9154604c85b91515125e53f84df0ea6125a29fc0c1101d143e29f850e8a8f29fc3a984df154d14fe529876304d114ee26f89050371143e0f481ef005a097404c85b9151513563948772896b078c39284d70d95125e25a8905024a1c2a246c66d150504fe09f866d150504fe0f4848d03de00b424b8a8915de143c0f4848d03de00b424b8a8915de0264545870314a604fc26f8a7f011a29f426a8aad150d143e2708a7f011a29f44808821150d13863a984df027d135652a83e6892f017c543448d891a29f40468a7f092e21cc5434497805a07bc0f484970f562a3412e8a8900be2a1a24bc1e903de00b424b8a41094a2a2402f8a86892f00b404c81ef03d22a2c543805f15120974232448d81322a2c24b848d08762a1a24bca8d0f5628fc232443b920210ea246c1e903de00b412e8a890ec62912232ca8d0b662aea222c2930e7e372c15b84e0887321244f7425d95221034252424b84960972217c921151a0eb422988ed14a6211c28743879c3a1382016c02d15050d5e0ef83fd130102fe72282d71c8d02ce05f80b3187e314c3ef4337911615f2104cefd159500b60168a8e839f14fc59685508123236c5ad88d8805b00b433d8a910cf219dc38486ff0e1a0c5418987b5087229fc53e8905012225f446b8883091a14ea049c5a50bf902464be88da805b00b453e809301222a3c05bc43707c900b63948a8f07ca0c5418987b514fe063c0168711016e211419b40b78e2229fc54a8a86805b2a3c1f2831506261ed453f818f08720c1c016830101322a2c0f781ed016e08244768a86816f2344222846514fe241438184d514a2293454687291516230c44188cf016e2a341d88357085d02de1c38927150e03b4236867f016e151c28e842f142a073c2b4446594fe2a345458465150e23b448c446583be1e9c4178a86888b2a2c468818f120a23e44418979150d0f961808a91155e294c4238b0c84132a3c1838a8d16622a3c18a831308721ca43da8a7f0db60c1c5468099151608243d58a8c84130f94104867e87cb0c1c180849684131d5c10440b7924e1a3c543402d951e00b41838a9114a6211c33e402d951e00b41808a8d016e025c21b8aae816f02645438a7f120a2a343e98a8b11da226446d871105b2171c4414099816e026454882fb151d087655e8e4681330264048809714fa29fc5298847120a169c46e4099816e02644238a53152a2a1a04cca7f0132010454740b7816e2a1a0b6c4c102d9039e1d8838a816f02dc073802d0fa6) (q (ReplayFast.packedGroup 6 0x2a0c3948533000219d438f889b0d4902ce54787290ea219d454380b30ef21dbc05440b395160e5c059838482531d4452c8ae713e9049e13c8a8e81ef0fe454540f58cea02ce52c8ae70e3502a63e3872912021dcc39a402b8c4a12346598039198a139c0a78a810ef22b6c5418751033a336409585b10cea00ac07b890501e900ae248890b151e02a43e98809100a1eb40db89dd05de1c940108b1309a61aac07d817b063a158c53e8573024e05241bd83ab06ea2a1c015800102be16dc2ff87f1144e1bb409486b7041a00fc059827482532a2433a8751063a2c243f8835115162874094415f8ea219d431c86e50d4900ae5438a7d121612443a881330cea14cc41f81e50056057c53e85b70bfe08c451386da82bf1bb458440a9951e242c248875119ae336432c8a81033a1dbc659815f121612443a8867503d606a40eb81e90ec61e5c1c28809100a2a1c5458161070212f435a869309a61aac06d88890151057e0d28a5914a2293456a838507560e5c0b0815f150e2a2c3e384cb101207d434984d30d5603ec40d84190336036c2b18205142a049c21680b302522a220d2c7510cea18544a38883152a2a1a0a4c675063a0cfc0dd86c882531e4c2b340b39852183c16982e301660bc207bca8f04f209ec29940f58ea219d41e08a5915ce18544a38a871106148a01cc625091a32cc5408781029e04a453e8c29055a241454085b10c4a2a3c1d780f70fa632cc2468781029e04a453e8c29055a05243a88133025619d40ed8a5914a229341c58397150e03d45438a4d14a21f4c3a8867500ce09e44048815102e069452080390d6903d6299827b1012124440287ad01ea1ad4520897110c616fc51a41db8fa6235c0ed85e70bca220a0edca8f0ea219d440e81eb03622a0c55f8a871012124425e83df11121ad207ac817102a00e60ed803901e90696248880915162a1c5298a590ea219d42c98a830422100425e82731a7e1bf411987b101f628e2099c00f002e14ca07bccb30c4a12345408781029e04a453e8c29055a16c45438a7d026614cc00081a50cea29645738985152a03dc37241298c4a05243a88d150b622a0454783af02522a042d88a8f075e05243e98a8711da088452c809084430e2c1cb892715162ab41104129834a0e2449f8a5915ce249c5458d3f13ea09cc6808d091a3a34cc54388ed0f8e04a2110ca8711da1d4433a8a830e521dcc0ecc1d50df6130c3d841d58c8e2a1a0d9ca870a66000454787510cea0e2c1cb892715162a0c3948773031a08cc25d87690b6e167436384c30961063654386cf097a171a094ca87044204a4323417f86320c840bb417b92e20d520a4c1a90c4a2a0c2468a810f02053c09585b1196619d43a881b30ea22a3c1d78a8303522a0433a87d3133a2a1c0a4872913ea29641c5839715161dcc0bf858f155a2b120a4c751150606a46598a810cea29f461482ad101212444858815097a0f7c3d681bb0b7a1e942e2896d12e21b2c26984d909961a944c285ab1446109c32281d90cd206340a4833b0fce00fc3f0817b03a906ce0d28a59150e27d453e8c2902660ab4339881d0002241435288490a4505fe5438381151e23b44aa8a590716249c1cb851d151611cc3ca412b8b620ec43578347151e1bfc4e2855100ca06ec0318067162a1f4c3a88cb30cea2a1c39781eb150605fc52086fb12021c141c083c908a21de4384812b0c4a12340a784e7198a18c435f885111161c2c156417f950e141c6ef8dc9196608bc11d800b1a2a2a0c28c85c319fe34346908d3704de173c54085b1076207ac28b8e9d151607a40eb8e5b138a3ac458a8ed10ea219d4483833f0b7e0fa41e68efd00be24040d98af7146a387436886d5097a04ac1e484510ef21c242558625091a0a4c0a7873b09ce37ac6628e0112c217742f88003013a2a2448085bf0ea205fc7188e3d1ca60b044338731127a034c03882cf0576015405583a508c50b3e5448071010e0b3c27182e711121afa1f4c5b107d2294c134472f950634fc13985b107621abc1a389c50aa201940dd867508a6224c67f8d088e17025c6144709813a084c1448c3f074a30a20ddc40d03760cfa229ccb3045e114a2a8ccb3045e19d42a846ff996608bc33a82790aa313e42998a8308a718942a885da868f2a1c3a8834681c729040714347876216c4659867508a6296457387c7068e189424686030e291abe3578c2919662a0453e87b90512189424688c5187e00ec3a8808b162a2a1c37f81d70dd11bfe6148cb3150229f43dc82890c4a12344628c3f150e2c5430187510cea1c7c10786e9921629f426f805f01b61b6e3078a888d5f0ec42d88a810ea21abc3e986db150e07ac28b88ed15062bd43948a8b03661dcc32346db83ca2a1c04b88830bca292454146af88a6296454386a792022082301c6290c06331466c89ec801b003c0068527151d191e1c085c793a61e522e0ca8b0f22261c0e745b18b622a2c17d8a8e8b632a3c18385b88b5316a440c8473162115c619d81fa8ad3220c04b45518c52180c6628cd90a3514ce27c8a110ce6084228dcccd13e5144e5348512846308c448e429393ee0a4c3b08d3e8a2730fc03041cf839e2a2a287c1b1035a224c508448d950633fc5168273135206a469f448586020c1c2be446d8ea21aba00ec0210046007454583f91571) (ReplayFast.packedGroup 6 0xdfe3e58845106d0df63e387da86f72a04393843082930e640a4437593ee09520a4c14904a90dce109852086db343c685850886ab345428c8412868f294c393866d08d90cfe0058d0f07310cee53f8c3f0f72050a0f7c1ef15010cde52c87f710650be608e82f8865f3a7c2ee85f10e8a208a190c8ed0121056648b8a80815729f433380aa82af05640ab80ae8633106454e89bb101d0bf608483c485e317642f486f515010b3e3ec87e911bd0436139810c84af095c488885c85932a045458103025e0b24559817685770bf41c686a3076202ea156ca5304d10a8e48288de85372a0439e85d90e4e1e3c0f18475078a0a5622a8109124e0c920cac195152109d63368723065d09ce29f880484c71f1c51c424d99ae336456d865d041509260ef85990aa50906547842515a508c64f889c911561822110c2eb07760a5210eca8d04c623da108ca7f120a0d0a102ceb11c7a17b472a85f10582093443384a90e62393c3c183d483ff2a0408489d10b1107be2a5854c83d7283451041e987020e844e284890d21076e54781351569076648584b28083010437a41cd911a0cda0ddca81010a02044d8846f0a8506de5208a33094906ce14b842b0485069e0168714834b2a4441a88f0832b0c1c12e417d89221d7c01c402b892200aa0bdc7cd08c105863af849112161aaa0afc15d1551053e66283e10a35052638989f682670fac58083d2825b124c14d83de825719cc1b64129842a07fa093c3a707562a6a07bc43509e903d6560828281971eac4e289288153087472240618f56216202cc5cb0b9a22ac6f5400d887e2a0c0308a8100b230fc1098625091a32cc3c0814f14c21d4433a872915a22a1c07a8059187e084c312848d19662a040308781029e298454785b1025204d40548a8b150e0054568800d151a19d406540f591da294c1ed83d911c5032e0d088ed138a240427b87ab012e2a244078a011096220c40986f315f502a600685b8814733fc389406180b230fc1098625091a331465984e709ca1ee40308a8f029e2a0c094872919b22a0466b800d151a16c433a80a91516028c3e98a8711da068402f8a89155a0fe406587510cea179452481a912b62baa065c0910cbe19645298a4d099212dc52084e90da6032c44188de81672a3451f88f5096902a600685b881472a3c3cb83970d46288a02cc0a31506016461482890c4a33fc684850f091a1d5c0998a7d001a2a342d88cb3150219d405481a9151e149c0ee8001120a02cc48281330cea2a3c2938135107601f45438a8b14b2148c16c83fb110502ce66284e70b7a28fc26f814f06aa1dbc3bc86d10e4a06e43d08849111e07342d3898514b22b52054c00d151a19d437340a3801a2a345688a3a80c728fc33889b8802b04cc3fb807d002a14ca02cc00d151a19d402c800d151a19d40d686e680b301640d586e680b3016452c8ae713962a0a02cc00d00b219d43738a8c80b3003454685bd0b6232cc540867503522a0c09887290bd2179c5478059150619d40d481311502189414480a3184d016624680a9150619d40d481310512309c03180588153180c5438059133a1bd403e8ac7151633143b984e7029e0bbc2e0868b097608cc35c87a1123d028e02c806380c6077202cc7ab121e016203eca8f076e2bf2031c001031e1a9202cc491138a0f7c543400d801a32cc5408059184e0a24312848d00c6016433a800d03ce29f42f481311505018e61f84e509ce331409a8a8e80b3016400685b1150219d43dc8a8f028204f409a85e90ea2018c56a807d187e124435480a30c4a176c54140a39a7e09cc2d8853300ca06ec108407d84261894246806114922a0a033c28909cd018e540813d0cea296442d4059801a32cc02c8c3f0426189424681e70bd205f466284e709ca1ee40308a491505016600685b1150219d4547813d06fa2b5c1bf86a300b204c4541405980c600345408a8f026a16c41bf837d15ae1a8c662814100b232cc33a8c2905121894273848d0a66053c541890b0eae019c3e38a8680cf019c42582ed11be2424544406789be242c1d882a309220f1c2df865b129e21d43ce86d10492277418e807d0481018e0068a8100c604f45474063801a19d454180630c4a17a42ed40639a7e09cc108848d001a018c3dc8a830b6217a45408675151e0eb44ce813515ae2b342cb851280c72a0c53e85e9149100360068a828073137c015c90f0ac50036006812b0b622a041448c29151e04a43948213187e1d7c48584910d5619d454387c711da0dcc425802b00722a3c33a858501a21bd44ce892703b22a2a01cc69707be132c392819500722a2c1cb8ab5093204b435284bb0b1900e63d88ac509861bea015ca870f8e124405188130996259c06881a7124e1c62006c12b0b6232cc5408625091a00e466284e7029e1dbc3bc8a83005630fc27287b900c2018c03387d3001a2a1c05989010e6a02a40fa801d033502ce2228a8880cf04a4394876f151e2b1c1c28397150e2a2c3e388ed0ee60752031c625091a32cc01c8cc509ce2a0c0158c3f09ca1ee4030872915021d442998063024e161407a40638c4a14cc2468cb300723314273814f0ef22a0c0158c3f09ca1ee4030872915021d443b7812b0b622a3c05987d300ce018c54381ef01ea05240d481b306ea291c544843b015203dc25041498ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc51a41139062044a312c62b0c6602d4312840d151e0c1c39484a507ce19d4313871e8c572a2402f8a868c4b0df454340b5950e017c05a4615899e077a304c9ff095108c61188e248b6b333411a4433947e16d21f2c74d1469059e09b8166873f0ec41db880e828b21140a240b5950e2a343198729092623b454783e514b20c8405a87cb0ada1c6c016842515220e7c439884710aa10cc271874e87cb2a1c47683e5109223ea060c0c113a50f9654683e515162a1c04b88450c1108660d4802d0431057e08d815f0ab113ce03481dc87cb2a1c5478a89151a18cc30a866d147e1a041f287050b6a18943d587c712020e0440780e715ea0e5c2794625951e23b41db80d10dea0e0c3d48a810fa612fc2e888b48c4319ec5484615951e0df404b860b90961bca304c48f1219169e2d3897a8b770bec2dd45658cf6294c2b24603942a17fe37884e68bdb146453345e19502185c41445db80fe0c9a18bc3170f1215d21beca5306f9174e6e489648b9b09e417b45cb80ae23ba2e4c77d138d171e67f87128b63143450445118b620f5216fce4505be391a16bcdd30a21064e7228e4701ea0b7c16b81928b8b279c4ff446b95021a7c23545bb860a20ca2d8c6630151144621a85108b57167c0ac45a799fe27922d0ce1d0b910f4653f807701a60f42181ca8b06060cb21bec84706f916764aa87571852188465982888aa70bec18389df151505060a981410aa5165e48d8a82869720c41a540f1909603c22c4c90105cd161e2048403153515ee54089b10b421cf43fc81e288c30c041798b0e8083372454382af133611842e44013951e004c007813900810f9617d83e48ae72a041cb89c28acf0d5468087128ac72a3c1db8ad48827374c20940f9892603e226ac4d51505154e540891b150507be540873d03c611d40f7455194b2235a2a0c0730a8202aa1a7c253069d152e5408727090d152626b889c8a8706c440040fd801e19cc07e437d91da0df21a2cdd5055d0d06546834115fe0d1206fc3d913ca037c20341eb880207aa1b4c19906d114fe3c5863e8a731ee40a1823513ee299c1498d3f1a3a039465883d28a673b044d28ec28a43297c25684448a2f0a240a78cb2893b331424e4511942e1184256c8ab1bcd01e653f8079009e0c6c04484ac8a1f23b444c44f3897e2a021c7c42505f60e3a266c6c50c561b021d2ca8d0b060e944cb4289851227cc49888f300cd0fb62d783ec89532a0c28c847a88cf240408643ed89522bdc727423593e616b4109412b93ca16b41ec40c9846a1374064896d12d227f434540f9809e18e2064c0c915122a12064c4671506032433683ec81932a1c541892101f20c042528a910806102411a812b09c6144426e868b0a1e2a3c1d6896f12d625a4491875114861a941bd866d005a1d0409e84b502520e2c5788791085a13341748a7d0eee0364064863888cf2a0c5438467046a248454884dd0cea1a2c0f280f9151e161413c84f907d9119e11a84dd0d16248c1bd43ed8256248c492823509ba2a1c1fe868b12da25ac26e84e90e5a1a945288a4d0e8203a439282591102123c25d412b81f22a3c1d6823512422a44180812b15020fb427881950cea267454185e30e4e1af438f43ed95120c04490823501f204ac5408a8711ce1e4c279412b952210345478585150e09ec13c899d025609741f6884b151210044018881110d03e607c868b124a29642f38a8707fa0244480848f08ce1f9425d451380e2141207cc23514b22a1c07c89010a45144653f850f89be08d21bdca8113620dea27bc51114e513d62a48a8089e72a1c4d884fb0d16188c54144f1952210941f344e78af622dc45981e288df1cdc583423592d6249449184e700c21394418888312fa1a945448a831202123c25d823512420c040bc825d14b2236c3f28a8686f711bc1bd44e792422a444b5896f0cea134c54181ab035a248c4928a8f12d201844808849110625f435282bf091e149c25d8235150e17843f28a810b0a296404844e59092018226cc9011092235a131c90104c5134e3a886be897f2a1c23b88ed0a3912ee4e287ab102112ce1d78aa289631a1c38a44a19a3a299a109c21313e624c44798a1e893b0dcc6668931029e32cc50f448d891a2a2224cc3d313ce0f84659448d8f26287424e86de829316ec0a4437587d20fac1cc835506e9118e3a986e8831b1b440c6414386e6050a230ce0312c1112670189c0888b380c2e944399c02270202cc73f00b110d639f8dec88631cec02c44138e7637b211ec23d1a190fee11e8d0e801708f4005423b847634321f5c23b1a1d0fa611d800a87b71f7c27943d98fbe13d21e9c7df1a150a2614484f0879b0a242904213842613c21c2c9b1070904ae0958a90849319bc124404180822a3a1cfc39f15210f1e4be8586867319dc57d42b5957e2a3a143c287056907fe08381fe85ff295c547408f811e0ce2080c2ff02a204021ddc845089103be0778a7c8757182c53e43a7943214e21d2c9991519020e0418b0485f30254405412f825e0be2096c3b1025904ce0998a9086db241421c41458f8a1a22087c145021d06863e481a0867f19c425f418f831e0d5a12acd3f0512148411d8a7f187e0cec3dc8ac3067e095433689f706da1f7c1868cb2871b220c54a43858b4a19fc3c98a1d12c5024e2ec873d0125) (q (ReplayFast.packedGroup 6 0x2be3e3831b03c207d403881d5070202ac057803f0a390afe3368a7f0f7230fc54387c709da017c70e890103760abc72d8a2307861c8c7608ec30a660afc54e84510eea239431888fb09a7222444584d2878714641b983e91a2a170c2838ddf1a7e246c5118a49089a32cc3918c290b9e084c1e980a907d614241d486510785169e0418ace8abb109410c453f9ba60fbc712452d8d3e0c2c38b42b3809a109425680e504f20aca295c409045a0882290c1bb151e04d41db8afd00d22a14544416d94b2294c542816c83ab23b40ea45039c3a11ac16b435b94a62a4452c801482d72304299885306b5010677e8e5b19fe27944bd80411c3a20c448940fd951e0edc09a8563071601f413c816b01f90f0e6e9830f87de18520ddca8715021c9c2d28503061e1ebc2ec847502b2193c306864d0c32184c1e18a810e4e16940dd837f0ada1ac21e1c52b0bb22a3c5428a89150e0f0c54683070a4229fc43984f1139d0f0e157866d001228d43a680e90e4a1f1c1e1452b952219ec3584521951a0c1c10e8121076e01a45358aa8890f28dc5014033809e053413d8032861f140c5478a8715021c9c2d281bb136224043e384d90a421ebc24385d90bc20c3c23a815907922a3430c80a1075e0c1c402832b0f5a077c1dc83388a432a4433d852a8a072a3c5438a810e4e16940dd89b1055e294c5288a5915221ebc2ec85e1007e11d40ac864f0c1a193430c86130a4214b416c837f03be15b44d981f10d0a1a042818a8f076e013c554811b1606149c189886e8a5b2a1454482af09a219b451a87c701d21c941e1874c8a432a44480805f0f8e0c3c544832b0eea2a342b689b307460c1c2788a348a0729fc48288fe87871e4447283c289a32a445478a8d060e06543fb85c0897328ac38240c18d4a189c314832a802b030400a44ad884a292a250c4d90bf6211456740b595162a4405a8a8687ff1a9c02f809714b2182c54440b5920a0bec1cb813510421f1c52c82d107162a3405a86ba825f06bc09743a99a2a146425043958a0e377c4b28a5f1d622a2c22b8e9f1dfa374c1f782870b421454718832e85cb0e441d4838a840f0e541ff82e5040d113e3cf881304b1112618a80fc88731a9428143d9918214cc12f8624874f37245438ddf0a0e286a123ca8711ce091a1afc66d0ea61ab2168ca5915690afe40d88190e961efa157ca4d074d08361cd820c852719b43a9866a850f10e42568448846b33fc14341c3918214cc54e41ad996608bc1f485c304de173c25585d50be22a0453f8c3f0a7203944b2800d05a105be6ef894d016d058e04a809b0a8905165468a910a5a19f4520806c816f285c52e82d680c7169c6ea40158922005201ac5191a2a279c68e8a0919fe279200ac16f14fa00540d68a7f151e19d401a899d00c62a0439385a5150e26c42f04063951e013405b8562806b00d45408727002a05bc0d486750bb218cc38f40358b7224046ef816f187e30a453e83cd067608d41f5801519fe1c4c1498a7f1b922a1c28381c31c3a06a469f814908621f1c54782271da219d4249812103b613ac31b86330c5e189c2478489072e396c0c481630e3e3a7407a820b001a374c6f389f1006a3bf430a8eb1028a0afc0314035806a14fc3aa41c380be2a1a00aca87038600542dc41c395021c9c2d289b10bc100562278a8f026a0bfc53e8a7f009a30a41e68c3f067608d41f5835507d20e640b78293056e37242188a870a321ee47688675060e16140c68e5b002a09e46e984f919fe10d42908d3f07b225ec50282af089212e40e1816f151e29fc227858514fa013413c84f90cea294c2e88a3706be14a20e1cefd1d3a18cc3178627146a1c7c36886990d3a12243f581c30b42032475844b995a22a1c47387930ffe1572159ca8f03620aca227c16f150e19d431786330c6e194c51a86d104c5064e07a819314c50b36544818b12a2113c03882dd05990e9e47583a688fb134425c847c81470fac05182928c4b3b0476188c10fd626942b7461589560b5c2ee85f110d1170610e8672861b0f4c1868cb282df05bc54344eb875e04d40c1416f82de16e21eccd1507b2246c65944e5947e1374272446b99fe22820f5c8830c2905be02f816f150226c42d287270bc105be5478135031a07ac244816e840b0a2448d8cb283d704d41cb883c831b1ea455a416f95a22a24480816f032a13ac2e880350cc905be74e8a89060e2bbc33685191cb630a41e68a7d1a2a05bc4808ad1031a13ac29f892b006a077a0c6c0c91a2a2a2418385191cb630a41e68a7d094a100c20481db07260e6c24880f314fe30fc19d80e5046a34fc1f583550a72081448d8cb282df174425284030812076c1c9839b092203cc53f8c3f067603943c382351a7e0fac1aa8539031a07ac15285c1040a32cc0b7817102d611ac307418d9a7e3a74544830715de14640c68205123632ca2e0c66d0b821c94274418d8b821a3c392818c840b38741e683751b9210c42558ed11c623bf468a83d30ca20b5c6e982051c723894502897b19fe0f622e8c66d141a294c42b435f8cda294c1af872d0cc911ae34a883e86bf1374372869b1139063626b889c818318cc05a866d150e23b4547868104d61f4c55a87a90182226c312805f012e2a244258845031a1ea41cb85d115c22a041af846b0e0a210a0c6ca8b031a) (ReplayFast.packedGroup 6 0x1772055c3d50cc21442041c15901ba056a017c3a10c6e203a011c135044e00ba00dca91146e069200aca3f08662bca002ca8f150e001400d801506fe06ec2b28a910aba008a032c66d07c9016e1db83050a4e1cca011c66d0ea228fc2de857f0a521b9426e899e80370054543800506fe0b642b28a91037604d41578a5114b20d6c41c82ff0036016c48287570046117c0e584db07fa1adc0418301039a01941514083837600142b28a91002a008c54382d906b6016c482845f09b629645098a8907fa1d5c08281351072006c2b1899d036e1eac25d84650701019616787ed039d008e02d8a87000a0d6c41c801505b2159454881bb004601341898315086e13cc0f88a131511016e543800506b620e400a82d90aca2a440dd8a7f009a013c0118313062a10dc279883f03e22a240638831122229c2011ca87000a0d6c41c83b714b200542b28a91037604d429080d10356057a00dca59060e09ac206899d02d90056543800506fe0b642b28a91037604d452189cd0d0a05e43368751147e29fc35281df09ae13a43a0897703c619fc15987910f4212141ae871f14b21a7434c8af105fe1042002c1bb150e001400a801b004621cc54a8a91108a21242ae851e804706ec00280150046005453f8227000a013c54381bb00362a3409083af152219ec5068847028a12cc03b887110bd008e54683af024204d453f8aa9030a089c027804d060e23dc130821d096601e4339807703ba217c0af828b1285006e54683af026a294c52c8a91104a09ac0c684d1060e1f4c54484ff143a1e4c41888e70d66048a00ac00503762a1c3f9866d00360054543801b151a1fcc18387510cda00140dd8135055e294452c818d15a209ac01185e70c3e17943148605110628d442882a301d22904472874d03f60a3c46a4023950e006c54687f3037629640028dc906b608441598d3f0a32345448d8cb3045e0fa42e1844d0a5604d44128e9d05a20e6c1358ed114a21d4426f84f70cda0abc09884270e3e30a4391820500460fac1aa89f708620844568866d148604d402f82851c3a1d2c2558503051e09e426f89050ea2036c10884f710e63bf454683af1cb6016c7588e311c7a014c4eb405b83b201947588a8d017a20fc08e8e31068238f402d8af713ad01962a086e500be2a2414784df151a0c1c23180ab007e01bc29381f3023a19a403283ba802b2a5442288490872109400a82b30421019652087c080a7391c07a80a910f226fc50040419356048a00dc00514fe06ec3f98041000a29fc0dd8a8d0fe604d45298a5114b20b4476882b3104a09ac1cd8e9d00350106159866d0ea22a1c39687150bca220c480852280473b040b580d7042e061c11b84eb0daa2b7a00dcdc90a32345461f837307d2170c69f844d123632cc10983eb06aa27dc21887f314fe2a34295804f0f721d4433681bb0f022a1c157805f050a0a4470e874b0956008c2f3861f0bca28d42b488831852298447d83d311ca19443a68063118210d400d40239b92146468a8c3f06e60fa42e18d3f089a246c659821307d60d544fb8431095629fc3dc87510cda2a340dd8781150e0abc213871f14921c8c6148a6107a619440318435003605ac10b885f1d8224f40b580d700a626da00dceb10f020102002ca870f8e24040dd82af000a136413480c11522006c5468307075e15741dc835d0f5a18cc31a83de8037290c00d866d0ea214742488a3d0071006e54380050d4e30a41e683e903761e0419d89f307d60e6461f8a7f151a1f1c1348a91012218ec77e84d90182017c70e8a890a0e377c7588e5b1a2a0d5428c866d0ea2289c50586b1084a00b4072800d0a720eac4a482b702de253402c893d14be37246e983ef1c4a006c21281351049006e74e8ed115950016543805f15121f1c48085071bbe2a341d78eb1037604d41578e5b14a6294452c835b15223bf47688825060e3a746e480050eae00e40ca8219077233fc33a8d3f0dae1eb4659800d08a20f7c1178dd30c52114c11d83ef0e3e052405185d3050e1c8c2e78a5f0b4214cc20c4005951a294c5488307037604d452c826b150e017c54483af14fe00140908195081a089c0d5806d00d620fc339804b061d001653f81bb14a62a3409a8a591b92209474e8a870f8e0d6c2768ed11dfa294475882af148619b43a880051092133c47d826311ca18c41f240058182001410f82be800b146461f837307d234542e18a4314fe06ec5298a91151a04d452c8dc9104a3a74543818d1da23bf41ad8a5100be2a243e389010a0e377c75880c1144e00140dd8a270ea219b428c8a431a2a30fc1b98a7f0f72294c5488a8d026a29646e488251d3a076c1c98a870f8e0d6c276805f15120834135818d1da23bf45288e1d0a0e377c1d78eb1055e396c00d801f0046045c49e84b300960f0c01684ad19fe01ac032823b14821024201834106aa1c1406b8e31000e07543078c2902e206b2002c2bf0dfa00b40728cff04760d5413785cf000a000c4a48773079100165218af703762a1c3e380c1144e1d443368c3f14fe372402f8e1d1512396c0578021000a24f40fa80830f160cac1bb863115f1020e04181df0672025423a809280731d5c3e384ed1202290c33680390a3a28ac12f856f0791147621787050c62098a187c3d1096507d61b98cb3001a084c6e980a3061d))) (q (ReplayFast.packedGroup 6 0x137c3a9866d120a1c9c2ec89cd12362a3414784f910960bb457786950ad613340dc81090105003e3e3800106162414548800515162a3c17d8a8907f2003c017884b0aa200cc33a856d04ba1e8c3fa8a8c806700040028a8b15122a4454782fb0f8e003c3938a3b08b613c4546402f952226d426484250941003e5488a8b15120fe400788bd149a29442488038801f2a441af87530cda2a2c17d87b709c21472000ca870cda00045488a7f1512003c0348a8f005e0edc0028a8b05f61c9c01b85d900b600cc327861315521c7c08d8425160500de0028a8b15121c9c5488a8f14fe00bc0078069002e0bec1fc89b5084a14a2019c2a500d20edc0ac810908920bb42938765006600fc22a4001951e17a43938135000a2a245458a9114fe003c0348a6b049e0bec1fc814d028e20cc1bc83250212056401780010296005c01b86790c2e169a01bc6130d01005e113804f076e0bec0d2805b002e051c08d84490306176454c400f9202012c4258a8f001e00bc5488a89054e0a9453585230cda0edc53f8a91000a2a2c17d872714b214041c1807d124e1f4c46f88e5006e1d6c10f8416806f2a4448d80051516296417f8a51149a28fc336804f0e4e026438887030b7a043c13386bf146a00dc36986c280972a3c548804b084a246a03fc291050a29da02ec1ff047e0b140e5823b0485012e0178a89151e012c547814b1235012e0028a8b076e0e0c13c828f123500be5438a8f152229fc544812b04c20a94480884b001e001454582fb0f8e00bc02388d700ee034c544807114b206dc252844105c206d4043402f920209843e3884b005e235a023ca7f044e06ac339883f00960f42017ca7f025600145458261109624043e38a89044e003c3d5805d04a200bc06a804704ae165a02ec0051516003c3d58a7f02560984425822700ba035402382570b2d01765478a91000a2a2c007890114fe2a24095806904c20a9453587c7109629646e48ed1187e0dcc3dc83ff185202f41f581db0a0e38c40728eaf1bbe396c70e8e9f13d201741cb8cb1022e1424143826f0b9e146425585d50be217d40e7829703960b14764897f05821d1c1d38a6719fe04c202eca5914a224043e388df11d62a2417387ab152200145458a8f05f60fe4393805d065a0c9428080e703c22754084839f00fe1f943f183a3058e01cc2c686750e0e06dc2fe8467026e160a017c7ab03c207dc0178381147e1d9a12bc099147e095a143c7ab01ea20640174261951e2a44095800515162a241fc82fb136a10942cb420d86e60fac284866d061904ae543812a840316b428d412b801e19b4393891b08da254c33689010f561c0c00a845081cb2a440028a8b151e0bec54480e509e2246a08ec1cb048503960078a870f8e19b448087ab005e1d4400a400f8bb2003a06ec74709560b042ee897f0586081413040c183960a5a014c2790f35003e5468a91000a2a2c54782fb1512003c278891a801f2a34014800f018229fc0698a89151e2a4415282a70cda0014545872701ba109448d40dd94fe013c5358a9105f614ac3fb82e50ea21c7c04c821f09f2129c0fe84a505d2100c10040c1950e24046ef8a8f15222a2401482a5054e29ac4258d15187e0dcc28c81f3151a00145458a7f0f72396c55687c70a0e0a1c61483eb06aa372413785cf004a32c4530811701ca0ea410680c0804b0e5c16888d6801f2a3c5488a8900520a941538a6b0cda2a341d78a7f000a2a2c17d87270256013c543828b004a003c08e87510e3e087c27c8a9f0b29009615282a714d62a3417d82ed107e0ad429383cf004a0372095ca87187e0dcc0028a8b15222a3c53f87b9151a1f1c14383eb06aa00a45568c291a2a14640f98e5b051632c4530811707520adc10c80e50182109448d40c19da2030454640e59a2a347428c8a7f0f7230fc5048cff025500a60028a8b151e2a24543802901ca093c48d828f95220bec21287f715d109ae0fa8e390be207ec13540e595121c9c5478a8d150e00a4184866d1522001454580e5084a1d4438f40e595220bec25187f709f21d4438f40298a0e377c0028c3f06e61c9c5488a8f151a19b41458cb104263b4472d8dc908da2a345448e1d149a294452c802901c90836212891a80530834001802885172a2c0c3842512350a1e10980bd196230a409a839705a20c82072ce3101c902f610985ad017909ae2fa82c10fad09860e78ec9052e0b140e5425f8e8e0fbc1608e2513b63a7c54581ff047e0b140e5829704770f2c11bc5f9040a115c757421d9d4607fa10ccddf0b9e297421842179b9214fa106ca8107aa02ac2d54207857a17da102c8670bed07fe4338eba83f738fc72a41f59c7a17aa0f9c3e90b85002e00585c283b70fa41cc41d980160e620e7cefd09dd073677e850a83973bf424f41bb94a62a420d6c5cb151106965298336831b0c042a940938e4e024a0c3c135104906162d48a8682e30bec230416d81020dea0afc84b15c1056e20e8206828b106c1064143873a0da2098c3db022f0a241e94029950203d423a8a8115160bcc7228e47117e03d414188b106a2026c014845503fe249c19440e59dfa146468a83e90b860fac1aa826f0b9e12ac1978a1712ca0ea467f8d0881bb2a341de85c8818f176c16540c19b920e52014ce451c8e0f5445c8028817b050c4f940af8956) (q (ReplayFast.packedGroup 6 0x374040856881bb2a1c54682d906fe1da2063ca87151629f4541848d01fa2a3c52988ed0e5229641838195094a2904336810302422a0c5438a8b14fa123407e8a5914a62a3c18384a51482065433681030106146461383cd1a2a07cc7188ed114a229344768e5b0e5237242c287d3018e0f540f187eb0f221bbc659828907d60d5413781131c3a046c75880dd19fe342206ece9d151637241d4843101ba372454382d70ca234fc0ea813d15e1048613187c712022c5406383c88237226c3368a8705b20d5c27480e912b9045653e80950142108a087c311056904161838af4805f18241f0878d196600ba081c4d70da2227207eca8714fa1a9a078ca3f0b7a1d4425a40ed951219dc18b856c81cf27143d589150b660c040db8aba81cb27143d582f9034207a40f180e5089e248c345888110ee15b438040e5938a1eac17c81e90cfe078c2be887f089d031e5438a7d08e603b4370855a816b2a1c54084770e6e226c2f18a7b04ce1fbc23883fd037e1c942a481e281331d444fa408388de2a0203ec0471d3901e650381fa80ef05cc2bb40758ea20684035c1df0d0616dc51a406390560bfa00aca591d3e3b4400a8e5b13150176249864280b70a540ac405788f212542c140558d420092027c80d044a278a025c42d024e0e2a024c2050bf20f5c758404788ae231a021c161099500e61e685168067391472388bf05b6066c019400387aa000c72288bf055210f201bc3a70e8d00ce28c8270805f04c423d402984020a22011c5b71105006e4f5860e802f0fe41768a20802b3a7c02e8a8a8003000402f8a86800b2a44529801a800300145458001151e05c417d8620800300045408005151600540118a8f026a0e5c1db81c100522a3c0008a81026a00540028a8b150e009401180170aba2a5442488450d4a273a014c1151521008e00b800115022a240028a8b002a29fc5478135072e0edc02680250382008c53f8227009e2a1c03b885f10e22a441828028804700bc0118a91055900be00a800115022a3c09a8005151615cc00b807914fe0edc113804f1546046c293883a80530fe453f80710b36022c41f809105da093c4164017802e27340008a81000a2a2c00a8029151e04d41cb83b703820ab2014c001002a2a040028a8b151e04d41cb83b7038200940178019000229fc548800515162a045448a87064205141fc80910c76007c04488bd005100be5478015000a2a2c0008a8115220e5c53f804d004620ec13c81350ae60c6c54483f9009e005c0f082c90e9620fc14080cf09c605e2011ca8b15120fe4540802100460b241764029951201c45408397026a29fc027805707e2093c02a82dd05aa0774081817703160bac116885e804b296437a402395122a2c12880c6802b008c00b8a3b0046240400a8a53108e235a00ac001196608bc61f821307d629fc0028a8b15122a040118a8f002e1eac4808ddf0f02387474f8a91002a157472d8d3f150e38c428383ff19fe298468487130c1205244fb816f129a016452f81f50be200a452c802508a100a65488a8b151e2a1c0a28397026a3b443d58e9f05ca039c1c585bb1b9209cc40783b5025a00ec6e9881b0326097a00ac0170f5624042288a870cda005c3a88014804b3b4440d88190e960dbc07a8747058208140e7824303960b1476481ff1d46203410b8e3880471f1c5434017800a2a2c546801705e62a3a00bc017120a00145458a8d00022a045448023077a2a1c5478135072e0e240c3850110e609e452c884b10922114147857e8047005c4828a8d00022a040028a8b0046211c54783af026a0e5c2804023802e00045408005004602d454740239522005c5468001150200145458023151e04d41cb877f05a20a4a011c001196608bc614828907d6076c540800515122a34548801d15160fe400b890508ae3ac470e8e9f151e0ebc09a8397028a0b4447780711da20e240c385011cb61f4c212841f1096024469f85c70c7627dc5438dc9074e06b41f882b7043238c416a84ab04d60b34712817f07de13fc2358dd2802f2a340028a8b002e0bcc5474017951a005c0118a8e803f007c5854023908e24041d78001150204d40028a8b072e140200bca7f151a00045408a89000a2a2c54883f9002e0ef45478135072e0514026802300321d2c01e818905920a7c150817505da161c01484b7026620fc0ee841f00860d34024834880472a34544800500022a045458a7f1522005c5478a6f072e04d41de801d0046026410f812f071e01d42934023951a0014545800115022a4400b8a8f072e04d416883bd0382240426c88d7108a15fa00bca8715222a340008a81151e04d40028a8b072e0b4454483af1202377c00e8cb3187e084c53f87b908ae3ac43c08e1d1d3e141c3e38ed10712061c72d86a7084a30a45308d3f022e095410689f70b9e12ac00b8121081a008c0358861004a011c07840179a2a194428c806302de0fbc7128208800300041a3400f869e14da000ca87000224145478a91001e2964212852310922114296400f805e2a3c0078001120a2a440028a8b05f61c9c54486f310960a9c1528a9501fa1b645268a51034a005c3e9899d0892237c12e810911ca17640ac84590c26185c30c860d020a0d9c39e402f951e003c000800515162a2453c83b715220d7c1c1827905f6034449382ff0fee) (ReplayFast.packedGroup 6 0x119c44b854a80c3000c5448a8b02b610ac5298a910de60fe417d81a910960a9415383e7084212944968801151a29040688391005a1c0c0308a8b1522256c54380010a960bec1788a8114822894080406194fe086c3c380cd09c60182080c53b01e1003e45789e080072a1c00787c7120204047188a87001e141c6ef8a8b14a62a4417d8a8907f2000466285191a2a002c2158e1d1d3e372472d8457021223245778a3f1d6233fc11e835504de173c37e8a430e222ab461483cd0072028c1d3811502661d1c57b83d5000629bc17e41099516003c4808a870f8e294c54882fb15120fe421586fd14861d4433687110e0a01d4131838115022c54228836107921e743d184750c960f1414d84550b32093c09b8af482032a3451f87ab08a212f433684e8801f294c5458a9105f62a241fc842b001e23245778a3f054a0a9c0d78a8d0a860ad2007cdc90002331428c8d150016294c5488a8b12b632c41178a8107c2146c1f5856704de396c7188e1d15123a7c543810b1b92000466285191a2a002c5298a911516256c658822f15020f8428d83eb0ace09bc72d8e3105f62a241fc815b0856387474f8a8708ae054424180d10fa609ec13c892707222b7427c884b05da12940808403081203cc37e8a43149a19b4528854715ee040c3c3800f1d62054c071853b021214d20a9cc3f031217b42188aa502661d1c16b81531411042e5468eaf0b7a273453f8c3f031217b42188a430ea21764526866d14a205e408584e909c61b5436686d301d2062c552818d0e8e04cc4c7829d095e26541b5807101a62334472855f1162021a0c8cc290a1e30fa0c6c22f0a360fac2b38a1f0bda38746e4803505ad062e1ea80a9137a02ea0a9c50d155a30a2084c10903dd003e33685d90ea200b454389cd066a110c27484e301d2033400784bf03a600fc30741519522054c0a882ed0b9a2ba20c4c49d198a2a0465883e1143e27620c3c90111ad06162eb854c82eb2a9416b8174830738e40fd82c10562203410385ef02390606426812682ff072c10e812682eb1d1c099416d8be20b040b6407d80fa3a7a0b9c02903b105c61fd81d8805300a41fd413182620fea0b6c97f040a03020acc5c5095104d63a380790a2a04d20a6c9030eb1032e48080ca829707e404b408f811e29fa0a3c2f504b905061a28230825725fc2fc81210486072c093812d1d861e0c1f6877a823b049c095811c8183049c09580c0826f255c40041359c3a2782099c2c1056217d409081330365045e7188116826725fc09381ca80530f340148038826312741b985b4825f3b2c1e5412d9d9629d2095cec90399049e7648a74824b375421a41219da2073a08dca5f03e9045e22281f4822b12ac0fa40fd822e142202ec75b0302017203ac6f701f900be03a802e8097012c547400380062a2a073c0e7151903c633680f0803f10ec1ff400785be001a00bc0171521006600c801e810b02140b6407580ea1262077c2b7043103964fb8149043103163378102817b29642128098812f335c66c819d0345023e245834280eb02f401c405794fa2a1c02b8a590d4d015e54780c500ea025c02b8a7d15062a1c21d83ff138a1eac04f809b0b6606340d08a8b0b462624556811b158a2454047868a818b2a3c04b8a7d150e0314541807500ae10ec54383ff151a0c1c33a8a8715162ab4562858e812f29f4543843b1521015e543805700be2a2202bca8f150e1f1c541809714fa2a1c02b811502422ab4062807515ca049c25b8a8b0e5219d409580e5098208cc09280ee82572a1c0628075022a29f45418121155a2b9409384b71516025c4e28307158a04aa093ca7d150e10ea08aca8714fa10ec5484097950e025c02f8a88812f04b454680c500ea025c5728a7d00ae2a1c5568a8f0242049c14c8a8b060e164c2008a830e5219d43e988ed120204ac0c281150ee104b654380c500ea025c5468ae514fa2ab45478121024e0a6454183070b261004545808315aa0ec4095ca7d15061ca402b80c50cea2a1c08a8262824f29f4543843a812f29f4543843b152101d602b8a83150e29f40d087510f8e240444d80970ad221142db8075097a1144444879882432964353411b81920c1c562854e81fb2a3c1cb813d07160ec413140ed8762098a021c76f008502d654387c703a9015e02b805f150d01de547813d0569015e02b8a8e80b706640cb405780ae29f45418a871492179c2f2856880af03b45448a83018a19d45438a7d15ce06a40d881af0a4e03f454084770e6e046c54582fb07f2015c17d83ad0242090202bca8d147e16f408188ed113602d41d880570f5210a4351814110020bb412782650606016c32583a480af2a04543840f00ae167c2cc873d03c60ff422a80e10bae064403b4121854a0bda08dca8314fa020c54340fd81da256c07680c515ce06bc0d88527027a0f042dc8a8a81db2a1c53e8a91108e294c13640c594fa0314548837d150d03764578a16818f045c68e40c5950e03f452c80c514a62a3c53e805f15122ab425140c5818a29f454180fd14b22a1c545848d14a62a3c521819501ce2a32062c0fd14b22a0c5438a7d14a62a3c06380c5155a128a02ac055151d031617d8a7d11da1ca454484c704721bac2928831018a2a0437c80ed0aea0e5c09282530b21031e54580c7150e29f45418a8d05b2)))) (q (q (ReplayFast.packedGroup 6 0x24043e3837f019628fc06281e880372a3c0418307006a00ac5408145027a000466285191a2a002c1018cb3000629646e48a8705fe16140688af11d3a1f4c13d8279072613e42528e311482102420180f30dfa2934381870d0e22294401680770206234c5178a7f187e08543c3849d0262012c3de801b0ace07e417480311c3a09bc02e85bd1d6201fa041c5b9000500d6547802b1502051409e8001198a146468a800b196608bc101800314b2372454383010dfa2934386871114a2020c52887110e1a1c0c52686fd06022a3c0158a81028a04f40008cc50a32345400582031966000c52c8dc9150e0bfc0688af1005a3a741c9808d019216141d68eb10fa609ec13c8035145e12947188a410812100c08180f300ee29fc61f81290f0e1274098804b0f7a159c0fc82e904de01742db801b1c3a00c403f408d94a21c443868703149a000c5438a8d0b7a249451f8685146a040c34583fd01d212040f180b30f4209644de88ad00c9020e6ef85070b72010c1fd856704de173c016805f087e3874718809301923ac454387c70a0e377c5478cb3045e2a041018dc91cb60034051878502de259408b813501060234180894500ea252c36e408d9d3a04cc7608ec306c624e449b89350119024e0fe84a502522bbc11184030096040c0fc80d905c6098c57a89bf016a1d3456480ac811b0d944d38531063605542a080e080872a1c01c849d008630a461f8af502c202d203fc07f14ce33fc38e407f817e37245478e5b00c201fc05a82d505a630a40cd8234806323040b588410fd61d3432b858b0b020eaa00dca8711ce1e4c01881130035017653f876b00ca138c06780f903a2017203bc40308122904547813d0b0a09ec0168279145e0eb401a87d301a20e4c0a2820309be2144071831d0b6e008c3c380c3048a01dc2ac81690bbe183a011c905092e023c0114083951e25044998e9d1d8604ca01bc0bb016500ae5298037151e2a1c52c8a910352023401b8a9101062a1c2978a8914b206a4001802b151e0654073408d951a0654544805e810700dc54881a9000600ac54389b114b2020c54681471512188c47387930f8e13ec1fb893b0c7a0922041c09f01362a1c4d88083151e2a4417d81a904ba039a041ca890c46239c3c9838509f61a2a01bca430057294c015800314b22a1c01b80950142054c5448a8f152206a40ca8a8d01e101ce441847d06ad00de00180370055011e3d0836c806f2a1c01b809d008e29645478a91035206542dc404795122874473834a806f26c40f18475012500ae0158a5280632a1c47383bf067e0ff2015ca87000626c4055802b1d3a2a44547800314b2011c04a83d501062a341838031120a1d7c37e87fd092203ea018ca7f187e04046e48001198a146468a800b026212742b3826f06e602345488a8f151a0c1c7588a870006054c70e80950b4a296472d8675020638c437e81d709aa1ff401b86dd00e6082c26180a70061040657781030cd9011e54380031362011c04e84750125011e0008cc50a3234540238c3f026212742b3802b1d3a000c0f18101150e000c0f1802b1362169412d80c90b7104067588101150e26c42d28a1d11ce20c419e81bd038e232c11541019c3a2a1c1ea87eb13620f840f68e311b923314005826f187e127453f87b9151e2a1c72d88ed18522ac44ec8a6700c2282467f80f681572a240a98246814f212c2c4408381420254078403795222a3c6e481b1035e028c0f38431056a2a9401b4047950e000c4d88047013a11d40494047939a24145488a8f151a0c1c543844b14b2078c386802315de06c40d781e7056a1f1c24883c880472144011853a806b06c40d781e715f900ae5488a8f150e000c4d885a514b20bec08081091d622a3452c80031c622a3c54882fb008e169400083e1150e396c1fc8083012a15e436883d502a6387401a8a870006135c52c875f02a21f1c24884ed149a1c34528802b020628ac2b74035987e1bf4386810302be268c46481af05da33fc26a858d006a01cc48082e7014d020e0848eb114b2000c7188a8f15220bec0238001198a146468a800b150e26c42d283e11b92396c2a280751962020c1178c29029e00a4033856713b209bc53384310156000c5438a8f15220bec52c80751362169408888e511d6230c3888a5103de13d4085853a82232a3c54882fb14b22a1c03a89b10dfa1c441e281ec815729fc61f87b90a1a282420981111c3a0b5c37e8a4d0e22294427a811b078a02ac3a382c1056217d409082970396049c2f7880d026e38e2080ca890c462874080415195220fe454782fb075a05441c1838b04f609e41918add05da13e41ee85350b7e10ba0a9ca1d11ce1e4c54b4137828233fc22e4111950e26c4123410b94561162084ca8f15220bec0018a59150e042403a82d90d0a02141ab4109812a0284078410191ce1e4c4188575098a040423a864b00ea061201bc037026500d66e48cc50a323454005823d06aa09bc24e871d14ce10c45528a871962020c50f8c29006a117416b81410e8e38e4160880d0562030610385ef0181000e543800300bd040654388e70f961e2409140cd8072064424e4043998a00e424e851b1852010c61f4061886205d2001ca8f15122a2c54380010856000c03087c714a62a4437982fb0352212c1f384a5151a29043d58111138a) (q (ReplayFast.packedGroup 6 0x396c03480a70ea21ee454380030002331469f8ddf0a0e1f1c480805f1c3a022c3878093138a1eac61f8451093a05c405a8a5914a629341d1809b05f60e5c00f86f31852212c15286a11b9211342e7800f00062a1c41c84890f56271406589010f8e0b641bf80730ada07a433f871f0b66155c32a892f038a129401d8672801f3a7c0078675032a06dc08685b302ce1902007cdc90f8e24043d58451102e20543878c3f026227140498ddf1c6234fc38f86d70e4632cc18c80a901fa28a455289f7021a17c41d385b313261d1c2c182c1001d02d6001875106b9026e3e389010f56114440a89c50196024c54582d900e6220c0f488fb0dc6168c3f187dd06322854208408b950e000c02f8e1d0a0e377c72d8e31014e1d440008cc51a7e2a34758840d060e02d452c8a53149a29440ca8cff0cea06ac11e871f0dae083c3948723001a30a401c871301ca27dc4a6816f023637243c289e1026a38e4160809b08ae20cc03f808b129200b204dca8b1d3a17c402588c1013502d6001875106b902ce01d82ab0fa900b67228e47050622ec0fb80ed005902b633f855681570b641ab40a78006246c54040a3824a2a1c28387c7138a24043d580b7023628042f883d50e8e0b044bf8237024201840e5812d0ef6203471c8dc90281012602c8a87055e15941eb87c7138a24043d58a011b9201244e28e451c8e02a41ea88b11172260c4d588170ae1012616b8048813f004c419409d875a0c1c0ca899d15a9026e054880d00ef25fc3bd85f900ed0236114822080ff0b5c3c2874713c20b0471c807e810b0b045468eb108ae0232007c457001e081471c8121101a05fc030400f996633fc007407f901a0212024c0af0e8e023a01ac7470582345401a897f068a012452d8121049a01fa049ca510299024652984b0810b0ac42f782070109023e2f882c1011b17d44bf8085824201fa041c785009501de096812f00ed01fe09380778396018614b8a590485017610e823702420a5c0e58127025a3b04199877a801f287c0178785001d00d63a382c1006a38e445789e08097285c4f0811700f205b201bc0cb0d160f1a01ac12b12fe3b04024811c805b2a341a981188047032420a4019951a16f401b400594fe30fc3dc850c80070014544800300ba2a1a002c003150e001442389010a45002606a80d311dd00165478a91000a06a40018a87084a002425188bc801300140258a910032000c5438a8b05b2002444b8a7f120a023c1c6400986fe0b641578a81010a176439389b1110615b403984f50012148c358857b0c92181c1b34019800a2a340258a8e80132a0404284f50e4e15b43088720800b2a440018a87148600140bc84d70012006454784250069006600187510cda2a043584009947e19b427485bd029a1a143a88a4315160dfc15782d90d4a0ff41ab8a0f0122120434e869911ca03c4032879113561042002c7510cda290c5488003150e2a3c212800507f2002401a8705117a2322004c66d0ea2000c54086b0800b2a345488a8f060e109400087510cda14645218d15005a000c543807f040604f43588cb30f8e0c84048863b0012003457781fd0206020c54a84df10a22124422889d0b6e008c2f9803f000900267188dc90002331428c8d150016000c5438a8f00fe1f1c1908c29005200e42b3826f0122239c70e88e50cda1d443588cb315160abc74e8eb11486396c00c8a95109221143528cff04ea1c745338009152a211442486a51c8e0f5443d847f10a216dc1c6400980c2070c0048a3d10a2040c2db862d0fd611a41c64019998a002c1378a7f0f7230fc5478203005a396c19080911852252431d88e70086006470e8a67127a0b5c2188061022a0f5409981630ef201dc09a40839852331453f8c3f0f72006402184070b6101fe3a8866d00062a043584077868a33fc22e4075880e12e41c340318072331440f803080bb24043e388e710622382025ca91060e13c2021cc3f093a33145588031818e1f0c4ec402b998a287c07b857901bd00163e384470171000e543800300be2a22001ca53151e00140158a81000629645438a91006206a444b8a8d14fe1c3c381870d005a0b64021804b00ba10dc52c8005151e00ac5408a91040606a409e802d03fa0724252405d94fe24140f88245027e0d5a025c9050406079401d827b06ae183c09d84db0926036a021c2d902f6063a018ca910352065200dc1430f0d00160158a810006006c544800515122a1c4738793143a0cc4451883102a62a3c09e8a59148600c449389ab135e010c547813d14b203441838a8d0b7a28fc3a8870d0d8e1d34528404384c604142dc4035951e0bec03a4031950e2a243c988e7143a1f1c091401b80362a44529401b94a6290c547802b1502051409e8001198a146468a800b196608bc0018a591b922a1c01a8083060e006c6ef80430a0e1f1c1fd856704de173c48080311d622934381870d0e222944016843f11a638c40258a8700be387421f802d0a0e377c659822f1502080c6e48e5b001a028c3c2841302de278408b81351c720b04158805d012a13541ea8949101a082c060405d92022a1c3e38a8f027a080c72d826300ea2c5457a8e9d079202d409987411082220c3d983aa8097129457781290812100c081804b04c60e040fc8b15137e11443a683c90f460c743a087428063) (ReplayFast.packedGroup 6 0x1c7c3958723084e3ac472d8a43150e10fc00d8e9d00fa01541f984b700de0224204880700a61d1c16082c30bea048403081cb024e17bc4068e39028225ec016814b0041006e543850700060004003802714a6246c00b88311c62387469f8cc5149230a4014835513ee32cc117803906ea37242188eb11cb6146420980b7022a17c400d801f0bea25ec090802d00c22b6c56c81cb05060602017c47b19fe1c7200dce5b002e20c470e80031a7e001c0008cc5149230a4014835513ee246c659822f00720dd400880271b9210c45298e31022a17c4528866d0ea21c7c39587231d621464543824d118200b4054897b0e8e0d14160800c802f000c0038a4912362a040088a8d004e296418383ad15aa09ec13c8a53084e290c5438017151a0c1c00883ad0006001c48d8a81004e296456a87d30cda1d4438f872b0e46290c543801b1512229c4738793143a221c020836a802f2a2c02a8013005e2a345458a81060e007453783f9054e005c3db80510a8e25242c48a6c805f017c544401b80060004003891b1502051469f8cc5149230a4014835513ee32cc117803906ea0044546802714b237242188307075a2b5413c8a5114a6019c33687510e3e1cac39184271d62396c52185191a2a2a1c283890112260b9c21f88fb050a387447281c30042276423d802d12f6007c74e805507f20a9c044806f0b260fcc03d89490ff6102400d8a6c805b000c0008007123632cc6628a491852019c68a8cff13c900863bc8075070e008451586d3142a139c4d089dc804f000c3a8835c803f049450b83450282045c03c808e8023000c0038a870f8e290c3a8801f0bce1794008888308fa136447d8263149a294447289bf0c3a019200fc9010f8e290c3a8866d0e3e282c391872b14a2007c58a89bf005e007c4df8b1512021f1c521866d004e12041e48103145622244544027909224043e3866d004e220c40a85b7005900be47d88e50e9a2a745158103113a0f2426e8741004d00b62698450804f290c3a8866d0e9a2a740358a2b0f46040c571401f92021f1c521866d04c602540508103067228ac20c877508a2123c3d181ea802324043e387510cda1a943d18451097a28d430e861b0655001e547800714fe1244108400f893a167461f4007800e2a24543805e801b25fc2fc812100c2072c093812d1d823b0c3c1877b0b5e013a003c901150e003c2f285e70bd2001c03480a7009a10dc0068a8b004a220c291400d801e2a1c2f285e7001a13941ab400d814e001c00785e50bce220c2f48a8d001a027452c8901150e148a006c04d00d22a341d6840d086e051454380031056294c13b808d0b0a0ad4087838b0f8e2674432811f01fe05a40ae816501ae1f04036828d04fe1554427851303c1001e0018001001e176465985e50bce220c2f48e5b1c62029c0a287b9150e331469f8ddf0a0e1f1c480805f05ce033446f8e1d07f605c447588ed18520034387809310721eac61f84930c02122422880fd19b2205c40d87dd074627dc43680271b920e9c0778785022a278409a8e3905820ac40178011083e005400380f5033e2992008ca8b072e0fe417d8e9f0de60e2c152805d101a391407a82ab055200f455587d4801b2a1c0018001001e17942f388830f8e240466280cd07f6017c70e85d91cb634fc5468eb1003e003c54385e50bce220c3e389010aa2000c5438001001e17943e382ad151a0c1c2068eb10bce220c48088df11da3314066817107f6017c70e82e70a0e377c2ec8e5b1c62029c69f81951b9206ac006844d19fe1e142e7871313c227dc71c816f12ca07ec08a82c1056200dc7588a870a0e391472388bf117621040258e9d10661bcc0168011016500de03f880d00fa01da00fca8b1d3e33fc38980e513ee007c3e38a5304d1007e00f8a5911ad00be41c84890c02186c48087c70bca179c441803708fa02b40f4401f88ae2a1c2838ddf032a372400685d30105003e05380690ea22a1c001800f009a10dc00f8a5914a6027c04e8a8b151a0b641bf802f0e521c7c33c8768805f2404336800300023314614802900722a1c053800f003e2964529809d151a01340348437013e2a2c1bf82d91d5e3a745288e5b1c6205143a887b91a7e1c7c36b820f0e4632cc033804701021f340398e1d005e1d440018001014e003c00f8a5914a6027454680470f7201a40a28e311cb6013421b8a51013e2a2c74e8eaf0e3e1c8c36b8cb302722a1c57881ab094a102c2028a4d007602c418f803f198a30a40b98d3f1b9211340db87cd0902019c1078029007201c44258ac519fe1c4c4fb804902b2335c3b780970cbe07e40528a9d093617fc2034071800600046628c29005200e472d8a871a7e237c3d988e50d1a14140388cff0e2627dc02481590ede101c301838680772a1c3e687bb0a7a30fc70e803a805f13cc29382ed04962b544da83b307ea33fc389814913ee01240178159187e025c0cd85f3007e0292039c83114e1011e6148003000233143a8801f0dae32cc033871f0e4600a401c80a7001e2964529809d151a01340348437013e2a2c16c8eaf1d3a294472d8e310f722a1c69f807306ae220c5278cff1c3a1c4c0a489f7009200340178159036e30fc02382ee8077000c0008cc5185205cc69f8dc9089a019c01480fd13ee012467f802e803f1d44001835c801f))) (q (ReplayFast.packedGroup 5 0x396c0088a17015e17c4006800904fa23bc6e48ab70282021c71880791c720ae41608325002a055c17f400d800600040038005139a29fc48d8a811492146469f8c29196630fc68a875119fe00ac4bd822f093a0dd4662813106aa27dc3dc804308f601645218091150e002c5458e9f1cb63abc71880a280171d4433685bd146a1b343428179147e024c52182af05b20dfc05580e907fa1a9424080f10f42096443e88810016227c1f1400b80460062002ca8f150e00840018001198a001c28c8d151a7e246c5408011002e2a3418385e91b92179c2f28e5b148619b4543800f0002005c2f385e511062a1c3e380cd000a000c00385191a2a34fc0174005800a017c70e4005802e2a1c2f385e5000a15a4614400580060004003891b1502004400b8a8d060e17a46e48d3f198a2a1c2f385e51106006c3e380cd07f60d544fb82d70a323454005844d0862009474e8a5114a63ac472d8cb300ce007c05785f1003a396c0018d3f000e00046628a87019a0fec1aa89f705ae146468a800b089a10c405785f1055e0044521891b19663b0476185af044a00341268519000600046628d3f068a25ec00283d902f900364f08079058238c4006401d8bea048403081cb024e25fc1608e310e8d003e545801d14de0bc4012806301d62bdc05e800f071a30a41fd8c3f00860d54533802700be3872013cd15151a115c71880288043017c544401f9d62391472388bf117621041b8801f19fe00ca00dca870036017c70e401b800600040038017003634fc662891b0cda003c1fd835513ee2a1c2f385e5071a29fc3dc8c3f01322a040a28011151a0c1c2f48dc91cb6290c28c8d1500423a7403e839705e2107c0138e310051008654380030002005c2f385e5071a30fc69f8007198a246c336800f07f60d544fb8a810022372428c8099185229fc3dc8d15006211ec2098cb301ba006c005844d08623ac472d802d1c8a391c45f88bb10820dc4010402d815e17c47188034805330a4018847b0826331406e800b089a10c47588115030605044bd8cff01ed009e54080bf05be2bdc083805b02ed00862038a5b003d006e2f385e5110619b451b848709ba1b94294869b1139005e0018d3f000e00046628a49185200a41aa89f7123632cc117803906ea2a341838e5b14862a0428c8d15004e294c6e48431002e20c45448e1d1c6200bc16b811500362a2c74f8a6f0be22bdc3a380848037005c4188e1d000634fc0038001198a2924614802906aa27dc48d8cb3045e00e41ba8a8100222a340138a591b9210c45298307075a2b5413c8a891c62345428c884b005e0b5c08a814516b61f4c528866d0ea2) (q (ReplayFast.packedGroup 3 0x1c7c395869b0d3a01142b084fd017500260018001000e246c0028011150e002c54582fb001217a454086850bca0ff42f38883004a061a004c00300022a1c003800500162a2c1fc891b15020e5c17d89cd14fe0044026866d147e040c2de8751001202244fc81a7002601541768527049e09942c282bb06b20e941934009950e002402f8e1c8013000c0008007000a273453f866d12362a042138a491292146469f87b91a2a30a4021847b198a30fc098835513ee32cc3a885bd146a1c7c67f802b12f60494117849d06ea01643668a4301261cac0c58091150e002c54583f9072e0bec74f8a3f0206151436a817909c6) (ReplayFast.packedGroup 2 0x5150e00040014005837600060008a8280071f1c1348a908003015c0018001000e1d443368a87148600142de81790d0a28d40058a8f0011002e54488e71062002c2f286a507fa1e2446f888112b1002e544883111ce1b3404987510cda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008808000088080000400000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008808000088080000400000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008808000088080000400000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 154, 175, 183, 187, 207, 215, 219, 234] 0x40008808000088080000400000000000000044010000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
