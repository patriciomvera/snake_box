import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12581a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x1a224446889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10e615266)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xbc5712e0)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12964b276)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61ec39833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe6dc638a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17e2ec5b8b3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1378be)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0x13623445883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x102dfe260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xcb58f240)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x136e664ca)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x108a0f) (leaf 0x144858))) (.fork (.fork (leaf 0x107147) (leaf 0xe05b9370)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f44087d)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x113e2043e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc60881)) (.fork (leaf 0x2022043f841) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfcdf23e2)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc3d802fe)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13165b27a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1d439835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb355f2bc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x121e3c272)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e27c4788b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10960b264)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xd2d9e33a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13be70280)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1de1bc35867) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x110e1a432)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x112a23)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12e8ac)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc05792f0)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12d653278)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14785e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11de34270)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0x19a2b44888d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105603262)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcf597242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1408d0)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61dc39833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe3dc024e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c5b897)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1368bc)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x5702e)) (.fork (leaf 0x18628c41803) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xffdf825e)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc758730c)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13466127c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ea1d432855) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11b806)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643484)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x133836)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd65a5348)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13ee76282)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239464869)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x340580a012223846010) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10fe18268)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e434839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf85e925a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x11d80a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13c8c8)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1121ef)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x129822)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac668cb)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11be3026e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2444688b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x103e00260)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xcd593242)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x137e684ce)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c4f88f)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114e22442)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x7)) (.fork (leaf 0x14622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfedf625e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11f88e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x13365f27c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5563234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a844)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10a60d264)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd4da2246)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13d673282)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdf5b724c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x111e1c436)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x110a1f)) (.fork (leaf 0x102a03) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfbdf025c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11e88c)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d439855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12a8a4)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb155b2b4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19222424809)) (.fork (leaf 0x13e2444788b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106e06262)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd159b244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13ae6e280)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61dc39833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2dc578a7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x117e2826c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6a054)) (.fork (leaf 0x15226444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1308b0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x120890)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13f84e)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf21dc33837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf3de0258)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb956b236)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13b846)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x16224447889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd85a9248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x140e7a284)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4728c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1942a845)) (.fork (leaf 0x1a228448889) (leaf 0x15787e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x134838)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf75e725a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbd5732e4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12a64d276)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61cc31833) (leaf 0x14685c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc8250)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x19626c45883) (leaf 0x150870))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1035ff260)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x121812)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1376674cc)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12781e)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3345688d)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x114621440)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5)) (.fork (leaf 0x20220430841) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12f8ae)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc4d82302)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13e8cc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xea1cc32835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xeedd63aa)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4561234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e23c4580f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x109e0c264)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x123896)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x141852)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xde1ac2782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12689c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x20238440861)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b9))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11161b434)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfb5ef25c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc157b2f4)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13d84a)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeb5cf252)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc728e3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11ee36270)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1322240c809)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x105e04406)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x122894)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13a66d280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc29833) (leaf 0x1458da))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17a2d4568a5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11762726c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x6604c)) (.fork (leaf 0x15224444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc8589310)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134e6227c)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf21dc39867) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c828)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb8569236)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x126645274)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622b41882d)) (.fork (leaf 0x12223c46889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10ce12266)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x124898)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x142854)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3b47586b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x110619430)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf95eb25a)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbf57723a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda19422825) (leaf 0x12c651278)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a8d3)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x138840)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44688b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x131832)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xce595242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1386694d0)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe2dbe37a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3545a895)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x115623444)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xff5f725e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc6d8623e)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133e6027c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1d432835) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf0dda256)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xb6565234)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x124e42274)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10ae0e264)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xd5da4246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13de744e6)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x146685286))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xdfdb824c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11361f26a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023fc778df)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfc5f13e0)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc357f23c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13065927a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1398c2)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4888f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1328b4)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xd1d9c336)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13b66f280)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(finish h)⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 36 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61ec39863) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2ec5a8b3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x118e2a26c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x1922a444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1025fd260)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xca58d240)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13666527e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfe1dc39837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xba56d236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x128649276)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee1cc1b833)) (.fork (leaf 0x14224446889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14167b4f4)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21bc3584f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12589a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda19426845)) (.fork (leaf 0x16228448889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12d8aa)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbcd722e2)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x129e4c276)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e61cc31853) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe75c738c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x19623c45883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x102dfe3fa)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xcbd9031e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13766727e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021c434851) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba24c)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023fc4087f)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11462126a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c460881)) (.fork (leaf 0x20220438841) (leaf 0x14d86a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12f82e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc4581300)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13e84c)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xea1cc32855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xee5d53a8)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12263d272)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1540e815)) (.fork (leaf 0x19e27c4788b) (leaf 0x153876))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10960b414)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x123816)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13be704de)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf61cc2d853)) (.fork (leaf 0x1aa25449815) (leaf 0x2b7))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11161b268)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023e47a8b9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfadee25c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc0d7a2f2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12de54278)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1478de))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac728e3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11e635270)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x105e04262)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x139e6c280)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x116e2626c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x5d03a)) (.fork (leaf 0x13224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xffdf83ee)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc7d8830e)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1346614c0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ea1d432835) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf25dd256)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb7d68236)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x125e44274)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x620bc1682b)) (.fork (leaf 0x11018f) (leaf 0x15587a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10c611266)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x124818)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13f677282)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239454869)) (.fork (leaf 0xe21bc2782f) (leaf 0x143856))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdc5b124a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe16c2784b)) (.fork (leaf 0x13625c49883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x110619268)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x11d88a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12be50278)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1298a2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac678cb)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11c63126e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11620c05803)) (.fork (leaf 0x19a2444688b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x103e003fe)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcdd94242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13866927e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3ac728cd)) (.fork (leaf 0xea1cc29833) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe2dbe24e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de33c5788f)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11562326a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x87)) (.fork (leaf 0x18622c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfedf63ea)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc658523e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13365f4bc)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21d432835) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf05d9256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xb5d64234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a8c4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x154878))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10a60d418)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd55a3246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13de74282)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde19c2782f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdf5b736c)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee1cc33863)) (.fork (leaf 0x16e27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13583a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfbdf03de)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc2d7e23c)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12fe5827a)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d439835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xecdd2254)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb1d5c2b6)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x139842)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x107607262)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd1d9c244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13ae6e4da)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 21 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 36 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc31833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe5dc4250)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1722dc5a8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11862926c)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x6b056)) (.fork (leaf 0x19226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x101dfc260)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13f8ce)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xf45e1258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb9d6c236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13b8c6)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1a224447889) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10d613424)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14167b284)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdbdb024a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c27847)) (.fork (leaf 0x1a22c448889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1348b8)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e43b859) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xf7de825a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbdd742e6)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13c848)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1e61cc29833) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe7dc838e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x10815f) (leaf 0x11b62f26e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1035ff3fc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x121892)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x137e6827e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1d439853) (leaf 0x148689510))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12789e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x85)) (.fork (leaf 0x12622c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfe5f525e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11f80e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x132e5e27c)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12b826)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb4d62234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12363f272)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7a0d416825)) (.fork (leaf 0x19e2bc4788b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd45a1246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1418d2)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdedb624c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd219c32863)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2bb))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x111e1c268)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10ea1b)) (.fork (leaf 0xf61cc3585b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfb5ef3dc)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11e80c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13d8ca)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a824)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11f637270)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15222414809)) (.fork (leaf 0x10f18d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x106605262)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13a66d4d8)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x128820)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da394568a5)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11762744c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6704e)) (.fork (leaf 0x19224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x130830)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x120810)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134e624c2)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf21dc39837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12c8a8)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb8d6a236)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x126e46274)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1622bc1882f)) (.fork (leaf 0x14224447889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10ce12422)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd7da8248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1428d4)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3ac6586b)) (.fork (leaf 0xde1ac3382f) (leaf 0x144681286))) (.fork (.fork (leaf 0x103145) (leaf 0xdcdb2362)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1aa2644a893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x110e1a268)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12e82c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbfd782ee)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12ce52278)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc6a8d3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1388c0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0x19a2344580d) (leaf 0x151872))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1318b2)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xced96242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x140850)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61d439833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe35bf24e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13683c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xff5f73ec)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc758723e)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133e604be)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xea1942a835) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf15db256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb6d66234)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x125643274)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xde19c17827)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10ae0e41a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4346)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13e675282)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x146685508))) (.fork (.fork (leaf 0x101147) (leaf 0xe05b924c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e440879)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x113e2026a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfcdf225c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc357f2fc)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x130e5a27a)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d439855) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xeddd4254)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb2d5e2ba)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12163b272)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xda1341680d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x108e0a264)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0xd259d338)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13b66f4dc)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 36 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe65c5388)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13783e)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x11e23445883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1025fd3f8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcad8e240)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x136e6627e)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xbbd702de)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x128e4a276)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16224446889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x10de14426)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x141e7c284)) (leaf 0x1ea39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb418a8ef185a60b547224ee19dc21e2c777c7a71c953bb6458880d0b9d3bae1208e449dd311fc24086369dcf220443784509dcb1d543ac8e469dc71ca445b4ee191721e1c717878a9dbf22d476d83351c8a07dc1374edd85960b1c7224edb866a3b6603a80b89daf090c7494ed585a20b3c7224ed3853a0a8c7244ed19a1a3472737ce6f16cd3b3e7378b649d9b39bc5b14ecb9cde2d82764ce6f16bd3a1e7438a809d8f3a1c53f4ec59d0e29f2761ce8714f53b067438a789cdb39b45394ebf9cda29c275ece6d14dd3aee7368a6c9d7339b45354e719ce2295275bce7114a53ad67388a509d6739c45274eb19ce22932757ce7713f93ab673b89fa9d5739dc4fc4ea99cee27da753ce8313b539f673e89ca9d4b39f44e44e7f9cfe26f2739ce7f13753a264d68e891ce6267a751ce8913353a8645586b49d3f22ac2cc4e9d915613c274dc8ab09dd3a6645384d49d2f22a410e4e9591520132749c32706293a4645885d51256174a747c5d90b0e16ea746c5650ace2322737cb5b1ca62d72734c63f0c82190c3228e4b0e921d344644e6b827a22c273cc7f10fe6391a73ac8b504de352c13b4e71949239445254e6d94ce29a473dc59701fa22c2740ca5711d62962743ca751cb229da745ce8b144a28d2745ce8b1d0e39dc4ff8e8513e23a044f08e7d13a239ec7368e711cea39e47358e691a3634644b04e699cd225ba735ce6b12f939e673c89869ceb39d44ca4e719ce22692736ce6d136939ee73d89c29d0f39dc7428e831cfa39fc5088a13140627f44f689ef13ca27744e589bd1d0e39cc737899d133e26644c68dd513153a1e4d68e8713513a2e50a8a229d133a244c48e4d13153a26737898c9d0f153c4564e7793e6395c4fa4e859d063a044ef4e839d063a1473b8e731cde26bc4d889a9133a267c4cc898d1ba6262a742ce7f137d3a0e73e89cc9d033a0473f8e7b13813a0673e89ce9cff26dc72a89b89cfb271472789c69cf739b473b89b29cdb39c473689a29ce339d473889929ceb39e473a89849cf339e473d8d191a2e257a73dce6912d939e6735897a9cef39b473989a09cdb39c473689909ce339d473889829ceb39d473b8d171a2a257273bce6912d539d673589789ce739b4737898e9cdb39c473689809ce339c47398d151a26256a739ce6912d139c673589769cdf39b44bf8e6f1ce2344468789569ce339a44b24e6f9cd625ca736ce6d1cde344c68889589cdf39a44b34e6d92ea39ae45489709cd322944b14e678012248c0054e65801224840054e638012247c0054e61801224740054e5f801224540054e5d801224040054e5b800a23640034e59800a235c0034e57800a23540034e55800a234c0034e53800223440014e518002233c0014e4f800223340014e4d8002232c0014e4b9156229c4624e49915222944614e47914e22ac4604e45914a22a445f4e438016228c0044e41801622840044e3f913a002a71ec893001538ee426800a9c73212c0054e378fc6002a71ac7e1001538ce36280069c631b0c0034e2f8d82001a716c6bf000d38ae35e80069c531aec0034e278d72001a712c6990005388e34b80029c431a540014e1f8d26000a70ec68f0015386e346800a9c3316ac0034e178b52001a70ac5a7000d384e2d280069c23168c0034e0f8b42001a706c59f000d382e2ce80069c1315e40014e078aee000a702c5750005380e2b980029c0315c40014dff8a72001a6fec537000d37ee29a80069bf314cc0034df78a62001a6fac52f000d37ce29680069be314ac0034def8a16000a6f6c507000d37ae28280069bd3140c0034de78a02001a6f2c4ff000d378e27e80069bc313ec0034ddf89f2001a6eec4f7000d376e27a80069bb313140014dd78986000a6eac4c10005374e25f80029ba3001c25e80049b9f001c25d80049b9b001c25c80049b97001c25b80049b93001c25a80049b8f001c25980049b8b000c25880009b87000c25780009b83000c25680009b7f000c25580009b7b000c25480009b77000c25380009b730024252800a9b6f0024251800a9b6b0024250800a9b6712740044db1891200226d7c487001136b621180089b570d340044da9869600226d3c3490011369611a80049b4708cc0024da1846200126cfc22f0009367611680049b3708ac0024d99845200126cbc2270009365611280049b27088c0024d9183da00026c7c1eb000136360f480009b1707940044d8983c600226c3c1e10011361608880049b07043c0024d81821a00126bfc10b000935f608480049af7041c0024d79820a00126bbc103000935d608080049ae703fc0024d7181b600026b7c0d9000135b606b80009ad703540004d69813a00126b3c09b0009359604c80049ac7025c0024d61812a00126afc0930009357604880049ab7023c0024d59811a00126abc06d0001355603580009aa701a40004d5180ca00126a7c0630009353603080049a97017c0024d4980ba00126a3c05b0009351602c80049a87015c0024d4180aa001269fc053000934f601680009a7700ac0004d398052000269bc027000134d60028025000d34ce0028023000d34c60028021000d34be002801f000d34b6002801d000d34ae002801b000d34a600080170005349e00080150005349600080130005348e000801100053486000800f0005347e000800d0005) (ReplayFast.packedGroup 6 0x178455c506386ba3912830cd4f1c91417e40f8949102d402680489aa9cfb39f45174f3b9e76338282ecf3b19bd3fee7fd89d69feb3fd44f3505b916a00ec6a88270a043090c123823b2042205a82cc8b90d4e1f3c3c350578dfa22d282accbb083a32f2829c8b70436106c7d85051832623b40cb504f882e101c463504d91720cb419988b50d4e1e3a825c0eb1b0a0652824cbcf054a2f42823cb050c8e2c1a822cc210f52308a821cb050c9a2c1a820c7d5115940fe45a826f1b3609c281ec8b10d06136c2ea503b8bd605a47258e5b1c9140e65a0900f167d40de5898b0511fe2c1a81acbcf0e722f42819c31311ca0c72818c6830cb540be2a1865aa05b03ec1d9502b916a09dc46e8272a05313b44565027905a3f927f7cef71fde392a812c1431161408e43788731172080c1cc5021908622da80fc20308de0e6280ec7a50f42232280dc1ff077a0e7280cc0c111ba02f280bc85f0eae22e280ac321067e0c7277dc5271df5404e20a811907c5404636d84cd0df5403e459868511593a261a188ad1cef149c2a84e039c0622f2742c0ef1f393a0e45a8de31bd61be2745c2ed0f5222e2756c4e909d63abe14a88b69ce30d641f483989cdb39342634e87916a1b3441587029d032f3c15a8bd0a017402c7408e871cda3adc5328e711d5e3ab47458e831d0a39dc5228a47142a3a245008a37014e274a744c9db13de3a245018a3913ca15244564e8993fa27ac4fd8a0f143e28945184ead9d5a282c50a8a1c9d5f28547578a1f14663a2c5234e8195062a32805caa1153e402c5478e811521402e75b8a611d7e3b1c73fca8315153ade75b8e7f1cfa28cc8058eaf144139fe5218e7d144a28ba73ed00b142a2872806ceab140d402e7558ead14193aae755900b201a39f473f90091d1140367fd89d8a0173fd44f45009a01222b44d384ed1351402645b9009115a26a427589a6a01322c44d4804b134d401e5a68e5d169d40165c38e5b1711400e5ca9003172a091c5cb5003916a400c5ca8253172d400e45b86d1172d40064568c511eaa314a7ffccb11f3632ca79dcf3b19ba119c66d4f3b9e7622f2753ccfd1cca33fa7fecd051cce341a757cead141e3abc7fa8e8513d93ab67568ffd1ff63a9a7fecff513d53fee4e9807f13a93fe645d8ff916f6086c5bc4ff9916e2de43598b7a9fef2c140df8b069feb278c78489e49fe72f245ee8bdf179e2f445e1890f17713fc67258e571c913fbe35187029fdb1f343e588c89fd7190c3208ef69fcf394c11f8fe69fd322dc39687271c5a13747254fe783f207ba7f2c81f129620627f1c6cd1fc320ac40e4fdf85861ce445a4fdd915a146c2a98dfb0c6d37b645885cf1c1637b47254df5915a37d46fe85529fb71e1445c4e0b91623e5c70585ce9fb30b1415d8e489faf22c434385951f2d3f560b4812c9fa722f442d894f10c13f466b48d6303213f3e22788bc9f9b22b42a18fcb8d0615427e4c7e90fd6391a7e3c5b7115d3f16366832d11693f0e0b781711c893f0645a82771cea0e841cc8da31afe39227dfc673039e22ba7dec66b0cde22bc01e80ba9f7706a407381969f731b7c3728e469f6f0d541cd8fb5877a0efc7244fb386e20dbc7224fb1916e0a647aa88ac9f5f1d1c3a88e4a9be322b42aa8df10aa13eb66bb8d8507613eae76982709f531e1c45c4fa7835639227d2c673066a3e8e03e80b89f431ed43db8e4a9f3f20ac36a88189f3b064447081949f370ff441988b49f3303a478f4f978b9a22c27cac3bf01d20e7a7c9c3b511de0eba7c8cbf50ef22fda7c7c6d31c8d3cee66d8cdd1e7621c445c4f8d8c9e19244644f8b8f621eb47254f898daa1fc440c4f8788de0b7a7c2c65311913e0e3cb88ba9f030a4c45b4f7f957a2b4a7becb05035e2c1a7bdc51b0c6d3de6494855a9eef1e7449787969eeb19944594f738f1e22e27a9c3531ea53dc63ce89310f353dbe2c1857a9edb33147308cc69ed70d642294f699c961a8c3c74f6797e6301a7b2c8430d9a206a7b1cc5d1cbe317a7b0c84310453d5e6738f569ebf1f6c45d4f5d922211427adc35908953d6621082209e733ce46784f579e7233ba7a2cf4511713d563ef88ba9ea7118c2294e0388a623ec2244e259c4a380a7a8c557124e15627a7c8af0b6e38442da4f4d916e103414a4f4b916e105414a4f4988d2113a7a3c8bd08fe3c627a2c2e1120a0b8a7a1c84310353d062ed85df11913cf67308f3c9e7f324c1e08c949e7b0f941dc840108493cee66d847119b93ce66758e6319d93cde489831a9e6b20c4366881a9e67184c3088e469e571db47954f3191761d9477d888b1c5618dc7068e4a9e5f183c3068e469e5b00640454f2b8ed6391a794c7330e6a2322793cdfd1c953c962da88ae9c07380c7234f239106221c4644f218d5e1c8a78fc39d120a0e7a78cc8bd02e63c6278ec8b70e4a251c3914f1b8cc622ca770cee111713c6623284509e2f1a0c32f4f1590623c4e4218f118d9a206a787c8b71e1e241c1494f0f852e22da786c60911793c2e731848a9e1314a445d4f078c123bea782c44d11793c0e45b8e4b1dee1ab43954f018102145c45c4eff87320e846bf83bd1c913bf645880fb081e39aa775c2491dd538ae3c98e2b0f313bee44586309df303ec1d54ef78e6e1cc47254ef591761e64447835308a93bbe3d18eee9de7)) (q (ReplayFast.packedGroup 6 0x45768ac915d182545668ac915b17f9456681c915917d940e67fc903917ad3fe68018ff91781400e80191551d8a3b245b85003a0062eaa8aad1551d96455c59b5155a2a645545905153a2a2454c5865151a29a454457b514da29a453c571514d9d62453456a4eb19d723ac455f4eb99d823ae45554ec19d82452c54b51a39eaa0d127f8c2c50e761d0415d8ff0a077179c0b1903aa34322cc341853f0cb5399633a8e650f9a20e443e889aa33f22442cd519d913213ca8cdc8970add3cee21080509d4f12641064fff8932070a7fac49902d93ade75b8a2b1fea3ffc51f4ec19d6e3b047538a2c9edb3db479d5163a2c63cea8b3cf6d22cd46668b19166a32f32446505195991e32828c9cc91193d46466478c9ea31f31cc641518d98e632028c5cc411ce5462660f8c32a30f30746195185983e30c28c1cc1d186146065f98c08a2ff2f2c5f0517d979a2f828bdcbcb17c545e65e68be2a2ef3acc5da4e6f965639ba8bacb2d1cdd45ce5818b16a2e32c0458b516f96062c628b6cadb15d9402e8058aca9d57402c5644eb79d6e3aac5044eb7940a286a768ccf51da13ad66798ed09d7f33d467c4ec799e633e28b5d16b156539fe8b58ab0a01745ac8058ab49d873b0c54c516ba2d639fc7638ebf1d6a3adc531516b9d862a728b4cec315353b4667b8ed09e7333a479c4f3b99b23cea8b3ccd71e75417666a905ca2cb334c82e4f6d995e3db28b1ccad1ed940266559008a2c332a48044ea3994e3a8a800cca51d4539ce6278e729d4b31347524f6398963d8c8008c569ec73d8c631515f981e45765fc915b97d245665e99039977a3fe68018ba69d672ddc7594ebb96ea3aea75ecb731d7940165b78ec4a0073b24801900516da3fe45be5005a00a2e2a801d003173139be59e8e6e9d9f2cec7674ecd96723b32803cb351d953b268ab8ec9200e2ccc81c8b42a00f401c5a85157963a4556584915395e6454656f914f95a2453655d8eb1954e3ae68a58a929d8328f47fa514b9ffe452c7608eb914b628ec758514b95062a127ffca291d4f281450b4ea993323aa27fec9971d513b467688ffd1d4e340a7fecffd1a153b467688fff1d4e34027ffcffd1a113db67b68cc31ffe32e27b6cf6d199940268048cc11ffe32da804cf6d19953a8e7518cbf1ffe32d2751cf6d199139ce739900118b539ce7b18c669d4b3a948008c589d4b3d8c6324ffb9ff6400462a4ffb9ec63182759ceb31ff63fe45c24ffba00a2e4a759d00317413aee75d8eb31ff22e0a759d00517213aee8018b9e9d7b3af475d8ff917013aee8028b8e9d7b400c5ce4ec59d8a3af47fc8b7e9d7b40145c64ec5a0062e6a737ce6f1d8a40e45a54ec5a00e2d62767cecf1d8a40e45a44ec5a00e2d5a766cecd1d8a40e45a34ec5a00e2d52765cecb1d8a40e45a24ec5a00e2d4a761cec31d8a3ad452f8ebc9d872a0c5444ff59fea3b0c75d8eb314b93fd65418a869d533aa47fa8ffb1d4a39cc7519008a293311c1978c449eab3d54456501788ca11cc2379016a28f394408f80f501b94136194904ca28b393c287850ca287393c289850ca283393c039806ea27f20c4788513d91661a0c817513b9ca20d5c07180dca27340bc459502390da408a7b5c8bd08c63daa7eac8af00763f527b7ce511edd3e661df8f98a26f394c0fc835503dd44d672f87b30fc944ce3ed88ac9ccf399c44f5131892e206a747ce8f115d44be2f38163147228dc2b180c9207544b62098e670682125424f512b865639941f68491093544a66cd8da30739449e72c83bf01e205140748112a24b22bc09888e70265448e45e845112261132715ce2b1175448632f88b2a23f395c04f511d8b9e22c288dc5d51161446622888bca22f112445e511588a622f2889ce5d0d2144462e888b0a21f174c458510d8b7a22ba885c2df11714426729869a9cc7398c44a51079cb61b1a882c723116d440e732849aa203198445950ff8cba22ca87ece570a7543ee3c688b8a1f31e6c45d50f78f2a22ea87ac79d117543ce3c488b89d3f39ec74f50f19e1222a404350ef9e1222a404250ed9ca607ba875c78b117143a672a8508a1cf1c0c45a50e58e0222d2871c72d116d438639588b6a1bf1c9c45b50dd9ca2037286dc2dd1171436617088b8a1af0b9445c50d59cbe0d3a869ce4f00dd434613788b4a19f393401750cd828222c2865c26d1169432672d8236a18f39640894e619cc21092862c13f1161430e09b88aea18304c445750bf9caa019a85ec12d115d42ee09988aea17304d445750b79ca215ea85ace5d03cd42ce14888b6a16309dc45a50af84ea22d2856c271116942ae2dc88aea15316ec45750a78df222d2852c5b5115d428e37d88b4a143399444d509f8dfe22d284ec299116d426e14788b6a1331e6445d50978f2622ea84ac8611179424e733889ea123216c45e508f8cc622ca846c8631179422e42f88bca113217445e5087889622f2842c5571159420e727850ca103156c456507f8aa222b283ec559115941ee2a988aca0f3199445950778aaa22b283ac65f116541ce32d88b2a0e30f0c1e288c6a0df22bc41885b8a01b06a40dc863a9cfb010401f88b509a622ba75aceb51cfa290450a8a25145628648068a01014a280a73eca251cf941b66108f8b184541ae09788aea0d30ccc3e18316a0cf17c47775065956e) (q (ReplayFast.packedGroup 6 0x4d0e457803307d64d06076906aa67f22c42c985e7221d4cf616d82d901714cee0228031219d4ce65dd8bc2a66f202c4048e4aa66b107c207881aa667391c2a084e11cd94cc620f840f10414cbe0238fb4a65b38c471490f6a6571f9c43253299116223c88a53278066433a992cddf1bd241ea991cdd51ba641fa990d0851bba41fa98fc8bd1116422a927c51b249d4c760188043219d4c6e20783e2a59f20ac967531991124ad298bc84311613c9645788370b1a3c9298ac1fb26214c4e45b884309d24412942ce470b1e4a12988c21721d94c3e7188e291f054c362b0855f11914c2e45885d90b26446a984c8b10bb2164c7485293916a3bdc949530785563922982c47f08a93a3e45785d90b0e3a3c492910ca1a7020c869530387ca231a980c88725694bfe2ec8e4aa5fb22ec4458527212d4bee03e92c0a5f3322464c52f7956e056c55c52f5960a194458352f3a0ca2a948af52f197fe30546144f7b9dee3fac7bd4eb7942a3ada977c38907653aa673e80b89ffb3ff473e8ea8a5db3bdc92952eb97b24ba65d68bc2a5cf2adc2f68ab89a8f02f46a380b8a5cb2adc0a68ab8a5c722bc72491dd006e48626ffcdff1175494645b873724a14b8652c80ef14ad4a1673c9284a5bf39ec96d4f779eee22ea96ec48508fe422a96dc3af120e0eca96cc7a70a3a426296bcc7919114b5632a8e4aa5a722e48de88a504154b464288818a59f20c47cd92b7115d4b3603c81b320a14b2e3e888c8a5932b7457252c79162164c8878e150c754b1645885930c72385488752c380664862960c0ed031d4afe2328454a57b1cdc92a52bb8fe24aba95ccb050caa2c1a7d0cc211f42308a95bc0ed073d383631b8e0d0c614ad641f8e66a56720c440c52b19ee637e47d452af8d3a4422956c41f11614aae128824b1c894aa645b90df128a3b8a953c4dd21bd3d964188f64a54b2adc2f38ab8a4cb321479f91911916326c93252a396d208245b55271a4e222ea950c1fb1c894a7e7298e44a53b31148e58c46a5372da48de8b6a9bff147c84c8dff0c6d498e1dd9262a5331a9c40052978afa42da94ac88b0a4e3bec7068636a50318fc94052939c963fbc351892521c94a4627488ac9d0f22d43538e869e033c0405c528f947228dc946c0c9019e3922945d0b71c8d4a260ac8e60a50f10141f283e2a50b391c2bf90b6a507392c77786ad0f3d4a0632288c8a4ff306461650d380e2434a93ecc2d187949ee02491f0a4f3086487652779bc6376c83d5271a4e249d67779098a4e722dc77b8e4b0d5a438a938c8bb1262147c922526f86520c52936d0a51bca42a2928d251116d49ae49a8fc6a4d33a2c72452679976107c65e5265a332458479c91651d8e3d5c75a52638772231a930cde11bd641ea92fc6431c954976794909ea4b70c644858314a4af2b9457c5251a4a2251492b5255916a134492a52599062415a92bc8b709be210c77152559062494e82b8943213d494645b84df1086437a793c8bb115a149c84c8e2b1e4e4212927c6430c6d493645a8ef71c961a94743524b899a391a924c3b908120eca923c6430a3e18da921c8ad0fb6490a922c8bb1dde392c35690f4a48722b429384e920fd49062658e6c9d1b20bc746523f8b26190431c50779c32383c31c5081a10224bc83b523d916a20ac7b4c6a71bcf428c6f390e69dc322e47708eef0a2a3da291dceef1c961a8c87d523988d2421a91bc3eb202548d645c86a710fe3ea2919c523210548c620183e2a0b322e443f9058a45f19ac7ba522d8142028c722522ba37a081445c52299aca358405f5227916a0fbc01e90d0a44b028405191e2a44739b4723522182f605e48e4521f907e424a90ece6d1cf138ee71c8e3b1035486e01b80cf0175486645790c111d2430a90bc8af207e477486051c59dee193c8e2521581a60344463521382ee05d48e4521182363912907d10521be38a46f6520d899a39b2905c35706aa3912904c0331f45481e3fa836d1179481607080f721b947a605091e8a407038408a90dca403210c40b51ffa15a240c8574df39be637ec8424fef9fde22d28a2c519228947f64578149007644928fdc82d104547e612180a3239d418e1ad90629f47072c7d151f783ae076446351f581da0fec101901f122e0e5a8f9c67b0cd244828f8c0330146045c8674f539ea622f28f7c8bd08d205dc7e751ed82f605e472251eb917a11940ba9086a3d3072c03980b8a3cf403c83951e581ea43728f1c36b06d239128f0c8af07f603b48efd0bd11e641aa8eec145029239228edc07d2215476645a820307f643428ebc8311fc947562318454a3a722bc01d81492175474645781cb01c241aa8e7c0350242433a8e6c53d2105472e19d87cf1171472612a82571c89471e3f687ef1c8d471679486491ded470e3f691c18d5e44228dfd1bf0f8e0cdc45c51bf8f9222d28dec2070d5222d28ddc8b30cd6423a8dcc1bd031946de06088e3017546d606491b380f602f2751cc971d4546c663b8c869ff731b46248ffaa35f309461b51ada2b2305a8d5cbfb182d46a65fd8c10a34f2f545f551a5a0062efa8a5cba9177d40165d48bc4a00f401c802514f96162c7a8abcb0b16493b2e8a68af49d932b8457a4ec595c22bea758ceb115a53b067608aaea2ab2a54557515b9d822aa28afca95155145768ae915f184d) (ReplayFast.packedGroup 6 0x39e48485471a3c64c42a37c3f307720e8298fc8bd0eae21bc2fc931ea8db22ec3ab888b213151963ab9464a8d71d5c45e54698b0a42da888c5dd2221519e43e90a0a8cb39e4a31c86f0bf24f92a30c35f06c23912a2fce7d214551767e48818a8b745248c654598dae22d2a2bd4351fbe231aa2aceb91d623dfc9728aa2a883510445d9045117140a681484eb116135666ac8d5d0325514e03c9018a8a330a4a27d39f18723d8aa26d44520e5512e55b815d157151266b18d69032535966af8d6503254bfe2ee92fea88f055c85a5067956e2ae49739066a88b181c3028e46a887385c725544198420bbc611543f9a6634c494754279abe509aa1ec67f11593efe4598fbf287741d44a090fea4fb306493e8ea49fbf2f3c7ef8bd0a8732eec38e8bb8a86f3f243509108a86b2f445e782af057e50ce45b9035116950c65e7890f17a150be15782b3118d3f7e7ef82b3116d46be8d79266a85b22cca15c67d211d50a63b488ba9f1f1b647c754279aca064286fc4e921bd509645687d720fd430e45790c311be42e2a11c637127218d2a10c3bf01e64b6aa0fc253048e22dc36888b4a83b498c06380cd1f6936866d08e48a8373ed46b0c18f1ac20652a0ccaf1208e505e57c8b0ea82b11bc03e81989fe73fcc9ac5413806e052409c4e678d16399a7d3c1a91f4d5046164846908a9503e1d58d990765503619480a32411502e45885d90b26443aa04c83d10824072a03c8bd08fe05cc8915405a642383479354038ec61d9c7235043960a2c1c82186571191500616781f704724c429ffc03521a14c0e1f39302a06f2c5481b8af115f13d467a888aca7fb4bd495c8e4aa7f7038409c4f0b83a63c5e78b88b2a7b74f6c7854fab916a0fa47d553f987d222d26a5cd4b1a9e02da82dd03f20b639229fbcc3d19163a949fad39d18f94fce457811b27b94fc6336883521414fbe20783aaa7db103c1d953eb8a8e151472353e9a37e1f0c86c53e78c124f964458864a7c74d9c9e34d9b9b360ab472453e18cfe18c29eec8af07de4f729efc5ff10de21929eec03d20d54f6e3d488ba9f5722d411e8faaa7b303940c753d7916a080c7e053d590da21929e9c0e127a3072c0c753cf81ca0e629e6c039066a02fa9e5c6b107554f264188822a78f074c0c753c5807239229e1c8b30cfa46ea9e0c66b0cde22bc01b80baa77f03a41df83a29daf125c76b53bd977222dc5ec8bdb206a2e948a553bb86520b3492d53b9a1ce379c7188e4aa76f02e46af80baa4630f9491853b5956e2ae40b181691c9143068358d7b21814ece0c78d7d032536966d28e48a76322bc2c6882d21493d6e45e84631eb540a60259029116d47be6b28d5f03194ebe45e93af06e247bc7d953af917a11a488c911502ea3b528f7ced523dd4eb6359821b116d4eae5128eb6a753119498253a79dba49ba9d2c53f09c648327fdc46922153c5e2a18f16a31722c40788145219948ae91588b4a4cb46f480591089d874b8455288b1115e2a449728ec3155a2b0282ad05524c9458e82a9162a29345248c55267a4ce45247fd4ea3a0aa3a8a800d05520013d8e8a48f62a2d34b848b45007a536401a801d2e125363ff48018bc49d7b4a6c75e5153a5c23ff48a98b249d774a6c75d5177a53645da73fd2e11cfd4e8e9708ec29d833ff49708ec0a2d74b848b551599ffa4a6c970915918213fe6970929b1ffa3fe28d2cffd25c24a6c8d24ecba5c23ff47655151a5c23ff48a850399ffa4b8494d903917d5456e7fe92e122b54e867fe92e122a62c7a758d2e11ffa3ac275cd2e11ffa3ae275bd2e11ffa3ada8a6d2e11ffa453457d516d9d5645b28d6d2e125363ff48d65199a0aa46627b6d0551ed9459e82a9166a01341548045161a0aa45828c7d267231d4636933918c9d4b45247524e73a292310c739539fa4ce31ba9ced26718e146f68de820911714e6e07c90dca73322cc8d086831c8e14f483953979c923ed4100839aa06340c44595395865a351a7d4ce491f6a07fc1cd538d9172391c9c6869d1f514e4e4128829119143569b690d5118d4e4605f88db01794e3e879894321d54e363af87611c8d4e2e6ce8e48a71322bc88689371f8d4786457803d039647827f8cbcf1fe22f429c3c32d006a02e29c2c8b5006a47fa9c1cb05037a2c1a9c0c6091e3543d610d90f4a6ff08fc1228e44a6fb22e403e846f21b54dee45e8609111642429bcc51f1f054dde45c83291e894dd64598609116619fc32d537391621a0c88d533799264cdc64a53719ffa4b8475c8f7f1d624194552536f839602e29b6c29f0542231a9b5c7d30f7d4da6769821521394d9e03e807f1f514d9605d88e1017d4b6696c88baa6c713642648e6ca6c301e40d58196a6bb03b49ae535f807a0cd47d152fb88de4bea9aec03d07f604e29adc8b320ea423c29f8f32a6b32eec45b8bdd17be4d5e8248bc317462eb29aacab725ca17bc45753519e7245947ab9350a6a718cc49d8630a0171b243678e46a69f1814459529d863a496c125922c9d574b84755929d15464a8c9a7900aa53b39fc80552a3a5ca2a3a933cc69240e31aa82ad055116e32f49339316a5374a6c95188b8a293452494e88b4a6a333ec768534f9d8645aa91dd23b1171356e6ad8d5901794d3620683e2a697138490653499dee3ebc7875347a0ca2a429a2c40d0755)))) (q (q (ReplayFast.packedGroup 6 0x3d8641587e70d9a3d82ae2c0ed08ca0e8a7bccf792109570e45e911511fa421aae0c4e11f2d497e320925eab7f038c86e55bd81da11941cc50398fb64c4a913c8b5065a489a7fcd5832b1a557c7fc91a72b2240e29a8d58f22ce4d42addcf7d15e156e633f9072ab6f396c97f55b596222b7476455b3905a2062ad8c86b00fa22e2ad7c4e91be2483aad6c1b5118d56ae45884e9108644728abd1571d9956a673d8f96ab4b22bc01e95a4ab4f18443f994e4ab4b22bc07195a387f641aaad0c0e52a45567e41587e710315676845895529c9566e6b38d4f1b41566676991feab2f0e2c1c7910aa19722d41fd90caab2b03b4a915593a40e0eaaac8cbb928622eeaac7cce329323392ac6cbe52b1a2f9445d875b17cd563645c82cd17cd562e57f90369d434eb47118ea0ab1339eca4c92daab0f20c440f4e83916a3a0c6f5894921c956160de81b91c91479607191e4ab072b34abf8aceab0322f423182c9210d55fe30588b29eb722f424b82c91eb5555645e9555222d55f61d088ed0739472e8e588b4aaf7353472455798d064d6aabbd3f5191555d636e86e31c8d4ffe19a93fea42304749085573a29e401a7d5c8b51c9200e47d555718406118c1d0556f88ca0652ab5c0ed2ad555b61ac8465256d55ae0e59360aad30c6c4868318aacf391ca019108aacb0b5c189556381ca451aab0c8b7082a093c84d53aba756557e50080a5140554565738af92a29557627487db0e5d556e9cf8bc6a56f0fac95b55598daa1b6c723555780fe063aaaac9191f9d554e2fd85fd1c8d554676981b326d9553e03f807d21e5553608f81211de1552e19f8325062d552608e811b1de1551e45e8363280d55160ff901b11da0e82aa1c8af006e350c85e55419cfa00f4872553f9c92080477f4fd9979e3f645e8553d9d9a2c3c591508da11a4242a9dc0e30731358e8858d6321ad3b368b58ecca00f45ac8034ecfa2d63b3a8bad16b22e939be8b58e6e9ff345ac7fc51a5a2d6469281cd16b2071423649f908caa731a0c88e5537a0c60fa41f1553588b2117ca61553388be440a8dbc037236d4f963b293e4aa6339ec2ca93ef11613fce5e48ff2aa5f22f43b29090aa5b1faca34552b81d60efc1cf5529a08a3032964cb13206e411c96455278fd6409aa92c8b51dee3fbc26892529bf337e43be87772771548e237818eaa430f1c1e48e48a58b3e6c3fc92070731444645884df22214b1e96389312589547e33e94451c8e165431d551d956e17c455c551b91761ab43d18f70aa3322c427486831c15545e5e7874117a154567be8b0ea88749b4a2190a8a487490c34388acaa27118488155118bea4f0aa87cbcf17a23a04983550da236443c81484112135542e88689252151491696c9244aa1319a433888c8aa0f137c2ee911caa0b53d474255039cb6392aa80cd6528a553fe9a2840d1af335e41da54fd9afe0e82a7dc52320fd53e64598609299553de6de8dc10b061654a7054f5835a069c46354f39cf64fbaa78cd291a463bc2a77c6670cf2423aa76c6010c06391aa75cbcf1f5e2f42a74ce7b0b2a22c420d83aaa9cf106c77c54e5917a529c848516b9662074c597518fa31e45aca718aaca2d745ac56254e3956e2ae455288f7154553868e3928aa9bf125ca6ec2c924dd536e239886b21b153662b185691c9536260c78d8903214e6e0b783672735535e03e81cb29ab063ca69c8f9031953462939404a99f1abc2718e46a99b149c99054cb916619f483953e98f8646fc9f48d9d22153b66722922d1db1532610990eca98f22bc33593b09df311fc77c54c58a7a14fc72354c38296051c46354c18fce3ccc43254bf9176425c4a690f6a97b3594a248d59223d39d645a8327040639d2a5dcd411a9a4312a5ccc19191630b4a3e93f4a96f2a448aa88af15822b0c9728aa322bd52d6875938f29670cbc45a54a38476528aa58c843104552be45785d90b1242a2a56c7d529573d5418b5029a05222b29d6d3ad117552a603e818ea94f1dbc45d54a589ca138c84d54a3864e0c72a50cb0503722c1a8b7c67f20e5398e43b8e62a2e745cc8b78b05160e2bf447f8af0a93f1f0c3ae87bea93b14f429f8e789d7b138c954539d979e2f44824874f116945268a4939c9ce739cc9ce518d9ce64632766cecd1d7939fe73f8ac4a31f45ac563539da73a463a759d39d18fd3d8e7b18c2518753aee75d929b1d662edaa4dcebb17654e7e75d8bb09ec73d8c9cf4ea5987e3a92a4cc88f11754ab620e88b7108a4ab2a3bcfc928ed51c66939470a86f370ca1b541b86f20df4a0d522b9b8a1fc47dc92652456442298ac24b058e4c52a31c75728c5476e45c846f23b5399e4208e66a7034e04459535d83964d729b7c4cd099e4dbc457549786aa4c5295dc6d5257552561f48f9b1fc948be91788b2a3871dac8e154938bfa14448e65205822a48128f9d1f31165473e12491cea023404445a502d88fe40b2a3fc24d28fd50061b49400a71f4e3c45c53018fb24c02929d253116947fe8ff88b4a6ab4d5455c5155a2d24552a48c6e90dce391aa47c6a71056428aa46c3f707e2231aa45c86f21155226445908aa90f17fc8445485917a3ecc843548390d622f27b8cf711175520635388b4a8ff0d94988547d987a3a92a3dc4e91f2d51e602490cea8ef391c2ca85f728d151d601a80bea8e7) (ReplayFast.packedGroup 6 0x45de8ba91769d7f39bc8bb4f399e723afa763cf391d8d571eae39180ad73571c60255cbab8e300a73fce7f2b95463e8c795ca9d9f2ca476755c995865722a86ce912a1945be8b788b2a50b59f44595603ac0622ca999d491266553b6a769284a00f074c05e55b5ad3222ca817d02f1165591e3669646a34f469c45951c18eaa4702afcd5f91179569ead388bca7ff4ffc45a5039a07222daaced59d117954e6a9c88b0a86f36fca1b54719a4651c2915cdc3245549966e18dc524c93a0e1a8811907d64c6a8f2c36123c9440e2479102ac2f0ffcb0b55e18bee57826f1cde31d055446a8888b2a62b0d5498a53a58d9e4e9295dc75f25753a5e9d68e969d3740a474d5515aa2a56d28a7d14f200d5ade9bf8ef2a6d71f0c9b556b5aab2206ab59c46929ad5ac60bb8073031d5abe13e8281206559de51c8a372cee4a3ab56c2c90652496aa1ed43d22015aae03993c6a7c3149c9f056a988ca421ab53cc2d18163062b52c21121d95a8e44794bead4319fc990569f822e045472253a1a742401ab4ecf090c6d583eb078c92ad370b54778946123c95a6633e85f520e55a061649680ac7f58fc7d34ecd98163052749c2c91d25454e8a98eccad2f1194a309086ad2b1f546fc52c188ca4b02b49cf7f1d895a4676496231efd453e7658f7d229d528e16494a2ad1f136c83d568da9b24d92b45c5231ea15a2620d88b70d9a39b43789334a17742e446d90ba9d873b0cae454b7a96e5722ad2d08f126643faae6cbdb2b9935c6052922d20f235c4ad24fbd9f7a423aae7d3f52b9d41569319054a90f481c1a99486ad0f2eb4b325685a08e2c3ab41c32d04f15a06193831aab1f513c739958ea5e330b45e1947d17b239cc978958ea0ab4154b3f512f9efe44bc55c5641947228dcb20928eacff0e84474839aa2070fe422e833103aa440ab3ec5f522df53148b7567b90de22f2b3cce592a1d44be548912f115d59beb379006acef396ca6c51e5822a4792978d5cd25e2513ab3ac6e12c9556960e995a4a1d7188431190eaa05f19fc81756739d66322a74ed0291d3959c65e7873d17a159beb1a914e9fcf51847f3566d974a22d445b8bbb209257caa2acbcf17a2545ca2a566b847622dab34ca91115e22c455292e52c79599e99290e8a77b5734a1893bcaccb2f0cb2256639472034c51b5661a87a597e0529072acbb56d47be8b0eacb71104214818eacb302948394d759aea4b6aad1c8af007a568ab2bc0cb283959560dc90c6a25f3dfcac1912f156d594e5938eceaa43324ca908c94ac2f123c1959616aca3478ca0355c586a63ed4ae2556f81da55bab27c8b5007a57bab26cac12b91592e40d8953102d59261a995bca07740ec55c5647a83e57bab22cbd92b99590e03c8ed2ac833964a6c563f856e53d2b1ed15f1efd58ee0ba81771c8958e673e803d2145432614e90c8ac1f583c64a56379efe2b9a962d2c5103558d67bf8ec89eaf2f3c5e8939d0e962322800d00120bb41747ab5633a726207ab18cbaf178558be7649572ac5b3054b15cbd92b9a2ffab14cbcf05562f42b13d5d32c4b396c9fe5623956e2ae49da8e572bad56d657395b4ac433b345738b232b6b2bc4a0c8af92b69587e60a9450ac3b2c8c766561b9efe2b9c57c5619a2c24d42b0ad61511693a568148e94ac2f0734a8952eba5d65732b0ad0b111be42bab09c46501da0feca308398ac230fecade560f879a0f3c724560d916e3bbc9398e4b1dee25143519106ac1722c433e9308aa0f541c4584e6da98a391c2718e6cabeb1a9c41595f4a3cb05e48f25609a33a135aa23d4472155581e0e8833d2a255816abf9072a79f11949e74df98f861b5c3df5059865a20ac43f9059209a1444aac8df8ac0753148d350b5838e42d2b00ce472927148ca4951a78d0640c449e9074a34b46947fc91a72bff41245d155fd8b0a5562afdc331220557e623b95f788b64462afac58b100157ce8a591a6abe31e9c9c755ef916a0cb48685487917a21bca4355ed915a1f6c2939084abd7039486e53c98d9a4f22af4c60d2bcf165485b524591761f6c92255e59eaa1f5481955e38d4e3f6a9bcc8bb0f4e4de2aeccaa32bb222c2975cbbb116e22d45d2904925d557862ca952cabb3456caec55df8ea649c28e0c6a1238157766b38e48abb720ac3668822abb33dfc9a39582a1271f7484955d78bce17ac725539b81c24e6aaeac6a12385574e5829585160d57463ea87bea2bb038486e4de99bba37a488e5239917a0b2491c52e19cae392a7fec0f3218d4a6e8d291a6a4cf22c42748fd69dc722dc771892921c548d691a916b929a3f6aa2ac73b1c95557e45e845708ea4452895c45d225545968b28f56a0ab115c22e88c6ab1f563c7599054ab07560caaf9454ab1b5634aaf958322d6499c94d8ffd25c2457461b5371ab06557c9b855cfab1e41528d3d58d234d400eac1955f22d6400a8a9d55f2b06454a8c0d58d23013d9eac68f669d83557c7605159ab1a557cac1916b22b14696aaf958323493b2eaaf95831d954546aaf958322a1456eaaf915aa743557cac193a09d63557cac18eb09d73557c75c4eb7aabe3ada7bfd5831efd4536ac1955f229945b6ac1916c9d57560c7558adb15dd46b6ac695832abe45ac8d64f39ab1e3ce27abd58f1ead5736ac68beeab97560c56c55c9ab062b5aae3d58d17e1)) (q (ReplayFast.packedGroup 6 0x18d2ba8c1772281375e03c80c09d4f3a9c10f5773aee6375cba8867f2e9d3976ac28f9cae9f093c24b88bb0a4e10541ac954d07c60e341bd83e72e9e22d4418923105a60b5c23291bd205a5d8c778922d0092433caa58e7d1cba55341ac97631de2012412782d3245a433c99d8415092e0f8c1bd902d071a0b5c16a82c92e9e22d423291bd2afe10d49f683b52ebe39ec9d68d931c9218ec9698079037a083c7968fdd11761ea49ed90ef049e552c06280b11be64c0a877d0ef223d3f767b88f55062e41a405a8f7321f624b40c64e5dac32448c447847b118e39747ee8e7b07624eb4a5f8f831eaa1f6c3ee831720d23e0405990a70e9e3624732901c9fbb18cc9a99515836a3e726f9c341062d375e23283592ee6125c45d975119a2380c8f595c3210e223cabf817716361054127974f1746125c1ac9237151e40cc5128eb725e62bc49d1918f15d62bf49649653273e3aac8b98ebf1eaa22ec29394bf275a4f8473d867f0c6e383445a9045181630d48de8c8507623cfc6cf8387077e0dec63a928f07c620c40908dd71c8a37cc0fd8e0117ea5de450a93712a2a58745d68ff31792572c8bc8c191ece4624616945b28fa46449fa8c8b1936459c7639165201232646448c79289e30a460a8bff2e3a59145e18bbb0e321ab47ee8e4aaef349dc99290aaaeef51148b75775a0223f2299cc27f05162f3c99c54f3917652fc9f093ad29e554de45a84d124c24c849298e212989375e84c88b51176501470680a51dde496c26892610666429a6f9c755116a149c33f8ee5298a4e9426697652eda37cc6eb8eaf1f5e494aa5ec07929795dce1ac85432ea222ec3a9867f08ca5dcc24b824f082a5d54a9b960505aa421abb9d70711695dc67078e190c655dbe9668e48aedb40a483f576b83a602e2bb4c1c701855d9eabf867f20e5505e57294172c39404e1f79012ac0f0fb4b0352f3a2aa593497995c8aecb19fc73b5763823e05d407b95eaaec34eb484b575f81e20efc96d575983525d62baecd8d1c8954de0fc95372eb7047c7225751aea222b42a19374aeb303ac7ce5751849e1054ba8974f11695d5e916925aaeab01248fc574f892e0d6448183e30242047c0fc974eaea322ecba8974b2e0e22b2ba8d7510886093c24b84152a9a5d5430488bb11160f8c21b837b25b639ec9f088acaeab5d44221954d049e125c20a83e306f640b2ba8c497049e22ecba591bd20663d54456975111161824293867f1c1a4b6471594051c960294268926124b6098c3e790e5101e429aba9c14f02aa3922ba8c173092e0d6423f92beae9f48b4779574d8bfe19aca8b574b8eae22eaa8bd0ff1266423a8bdcbb9116e45fc8bd8bcf17a2545c5e3873b273e4ff4ba4cb0f1d9d5d1e32895032b095d1690388169d3b58e47d156d3a73e5b4ab04d6091d39431e0d890c6ae8716442c094e0ae8320ac3668820ae7f3d54a5f573d9ac23922b9dc7eb1f925b7e456867f2dbd5ce601e832d01755cde33b8638ae6b149c31b5733a8923922b98d0432a795cbe6968d2b1a5e4b8ab96cbdd2b8d5ca6ab9904727413b2e9d08ecb2e515cae81a8ba4ae53411cab957278d4e56f2962d2c5102d5206a4090a2ae4b1a9c3825723916e2ee481a95f2ae434ae49c1903aae3f58e4060571daa1e395ca754fd7916213a47eb916eae374eac8af57198d5e40e2b8bc52721315c5645b8bbb209259927f0d5591fc1509677785e920393aee1258ebaa683072c9a05291a5225092b89c03721795c469fe8e552ba55c3e336908eabf711b4afd4ed18a3618ea897c8ad144a44ba79ccf391da15c3636b881aae1716549f55709a13225147c157078a865a52b82d57f0bfe445ab81c67d0bea48fab80c8b1115a13a49218fd729895bfead69572adfb376c87256fb8a4241faa08c173282157c643f95f0adf3411c8ab4df189d237c2b41c03d2d0557c628a95f0adef4ac49dc8f72adeb029492156f398523a92b78d49b178d59e6b3c94eaaa670754a99523f8b26190491f52a9916e3bdc93984df25515bbe498863aa737046c9cd56ed977622dc5d796c117862e8c8249644a44f22d41219226add7150c45656e98bea497c3144eb588e621ac8434ec79d8e3ad2b73c8b30bea19f483c56e59bd2392a91fc63b126248faa0cd4192c395b8e51c94d9146d5b862f185e511915b7e45685270fb64c8c7365379928a4de287ec5150a3e43f27a4d23912363d22b6ec91b210d5b6e8f88ef2adb31fa48e056d7a6fe0c52b6aceb722bd5b4e5e396d197ba572ab67cc0b23513d261648f48ad0f5a1c5ff56cd807a0cb405c56cb88d201f40c956c99472485451b55f788ea57dab63c7eb0c0a16042c890b6acbb2b745728ec52cb93af635792baad1322dc36692ad20be1fc43f98e792d865a2475e56c5983630b2b61c8b711621a0c81c84e90d5e3e5c7039602a6734ce4b225093911a424ab60d0052c8a573481a8bbb2295501e1a98465280d4e8656e91512ae656ec9d056bf911a487ab5ec469280d5aee49690faac3311d422d9122ac7f53d415e963eaaa355440d8936cab5b2c145838ff72b5940ee81d8ab6a657222c9954edba8023b6c72255d7956e575c55c51979d66322c79f8c9b232e58628c0c4db22393aee16993109ae355fc6b855b9814a55fcadc54f79b8a1834a7b5175a2ea3aea737ce6f1d75) (q (ReplayFast.packedGroup 6 0x22d461a97b918ea321479f97631de2012499d90cf2aca3d543ed854b062e28945dd909b147202d4059821526e2574cb2e8ecf273e2f1c8bc8f672306516c8c88f47088e10dca0d93b3297a557a7a3cbbb1e7e32146058cd11e8e2bc47649157175a4d645e195cb183230b4a3e93f51916326c9a8900925f231e4a278c29182a2ffc58d96ecaacb119424b80a52a9610541ac979b07c60f9c9189565088e10dc93c912d29ea51fc8165279a4f222eaab2c3592ec63bc4052979b26765dcc29f84972a96559420a83e32606289445d849706b23d1c2938af119a25d8c77880a52f3601248678f3f190a10541f183e9174648dc54793a3231e3aac50a93ab25e62bac8b98add15ca2bfc81b917729be2fd4aa59045181622d41f38f9b246230d4bdc8c75086a2c6ca8b94f32ca619c4334888d110a4e7c7ab917d1ece460ca2d91912f064e8c8c793ab25e62bac56e8ae515fe40dcb29939f15f23cfc64283412b5a2c3cb0e8bad1fe6572c60c8c2d28fa4fd46458c9b26a2402497c8c79289e30a460a8bff2d824ce4ab983b51d920eecbd35783862e41a40588a3726e25974764961d175a3fccae58c19185a51f49fa8c8b19364d4480492f918f2513c6148c1517fe5914b608bc32ae62eec97a92b92f054c0e45d83591e8e149c23291192bee5d9c23d930327c2425c0e38e7b275a5452aafc3b31d6b39ec77d547f86fa3e72a8ad41b07615e0e3669524af57125c81983411eaa5dccbcd80a50a7e552cab28465126622ec20a835907c65eacbc188bb02e610e493c5783a57e4c1423a97832606149c1be95151dd15eae1ac9763092e40cc7aa84652a9622ec20a83e31f3648dc70195c32f565d9c02490cf0a4e51fc706909901de3ad293cc88b0a4e53caab2c465117610541ac849707c60b5c3ab8ee50eaa55948f58e03210e570c7aa83412ece05dcbce85270b2a39ec93c955f00924c0c6c38e6aaf37125cbb9979b2a9a074c33588ad20660d04232979f092e5dcc456914326ea125c418979b2a9a40cc7aa9140af3f22d41f4979f2256590a8a0c8ad1266029424b97730cd622ec8a1974b08ca55340908359246e51c4bad963b22825aac9828f0901de4a5477a8eb5aef23bbabdcc8ad2f7219aca8b579baa2e22b2bdcc4972f7222b278cc2172c755ee6bdc87f90fce3c64a8b57b9905a5ee29fcd3ad0e26426ab21c8b52056447c7ce905101d6590abdcd7b911595d9e44788baaf73125ca8b97b91e325d2c9f388ba9e3311941ac84151e32150cbb388bb210e55349fc4f1983a63c640e98465082a0d64bb988bb22860f8c1c896b106fe19fcb3085272a965d8c75d8e4500924cec867947f2f363ba423a847b086a4c0c0da8194a7f31d4c1f1970727f13c6623283591e315e6e20a975f076a4fb410a8e7b1c9218ec8dcc079237151fe23283592abe380ca3f8ee908f65e6c0da9302a2870d64090954d2f555ee6a8b849703a611941ac84152f720d6420a83e907c6450c2a197672a9a3ad28a1d79f2a9a3ad2bdcd7b90a7a5d9c45d8eb50eb2148c8a1954d031e0e441f157b9916a5ee445d87532e0d5ee61ac92370cd2074c43584652ee61054bb18ebb245a552cbdc931b07225ac472280491c9a22ec29388b50ffe21d48678e7d215647ec1bf83591ede579c73d83b3219a11d423d97baa3f73b94aac948123f61dd43ee888d21313c6678c95c2af77055c98157b986b20484aa697a0af6f1f5499057b59c4243e2babc1cb2d9951fea3f9756af6705cc5784f279ece460ab51c6531c95581e2469606a23f0a74151911eaf6319fcbd8527991763bc47228e0324f25a8abcfc49702ea56e4bcf5321a6423c9a83bcfa7055a53d270cce192dde41da850c67121415ec63039072af5f48b418a51fb916a20dc35391fb2902427c71c8fecaaa34b9ca8e8e4aa23f447caa84e818a2a5ba2b14d3ad1f615bb6b2296ed2c523a04ae99572af5b19dc80e57ab917a51c4bd057a9a7564bcabc6c1d32f195e9eb6493709e971c647a557a58bba42aabd1c86f1dc13da67b488b4af4358ecb54579f849e5d54779579da88a4f82a23d54d05a611941279237116a20c4bb18ef1245a012499d90cf20d239f48519253214a3d3c353934901de0e6c72b8fb4a3ef4eb41da55f9910a542278cc415049e55341f183e724620b4c23292372ac605cc78c95f908fa3bc49168049219e552c73e94f523ee4c0cbc48e85015e511a6c3cd8721995e6e05a979aa97b3e9ca5e8e48aac705bcab1507da0fa24cc83d579b81660632bccce451f86558aa44c8bd0c125222bcbc0fb27d95e560d1819d1f395e4e9d694beaf23054c724578f808e3e02850c7cd21414b4e06380cd1c913d2e9d68f4a9f1f150c3ea8f8f293d522e45e85ff291558b6a27962d18513a9e75392d2af1b534c9e3578ba45a0c6a850c86921415e2646394f5038e064a896c48303b244b2bc3cd7f03195dcebb988acaf0b447c0c6577391765dcc45e875726f652749ba57839176182444593e11cf61d5c7aa92fd275a0ec2bc0d01d1eed4be66428f3f25f15aee7708eef2d755dfe1c083b4ac033b94b00577d8bea19fc83c575b82425d6abbdc66b278d3996335908ea23f06ec0db8e48a1df0f2c7305773aee622b29edc3632bed48160ba92049fbb4bcc951964c9e5b19dc84756ff9fbe5bfaba7c6331282) (ReplayFast.packedGroup 6 0x254484457d9afb222ca89bc239226d5bbeb778638a14320e4850556386ba558a9fccf5527f141f683e88aca87750ec459527b84a249eaba3c6552e8d545ea8b88b2a1271a248495407a80e22f275dc3691d75524e3ac9492a4d349a4610558dab1a3f7286fd0df116d605e6978d2b2769605669a8d312769604e1a9902cadbf5b7c7235811974a1bcc5d1580fa76e4772ae7cc752b9d603673e80b8b017074c6a354efa9de22cac04c8311035601e84e8d452135477e8ef88ae9d4b3a946148c2b208a2fdc8d457e5afca22e2bb0d7611179601672c906cb00721d443c88c8ac7b4ab440f55d9abb258f2c00cd6b2459516645c82031f0d5ffebff941f20265162bffc6e1116d5ff645e963b24715fee45c807d221643649d98d9d297955e6abc88b2aff3210c9e457f78b1e160494557f5a37a59fabf9c3b511e20ec2bf8d1c929bd38a6a0e8e28afdf0d6491b57ed9c8e5564a62920cafd70804b3f57e9abba02f2acac1a9224d534e076846f29a65652a08c49708fe5042934cc23288249a27e5c8ad09c214fc7e557e79172080c8ed57e583ee442ab2bc0ef03195076a0e9657018a3ed2714d1b723663ed2713ce271c52427a78fc35124c63c7abf1c8b9065201d4bf0939121b2359c9c557e191720ca403a910aa52f164494b57dfa052426abeec8b908d20b2488557078ea65c1abedd0251a8639aabecd075127a41ca9a0c8af039603b49a088f321795f5e47990c4af9f5f3c45e57d5905a20ac457803d11695f4e91693871c895f463f395b29fbb3f74a5b57cfa91225549bd57cda38e22f289bc217226d5f2e60d918928b646448cc8f3922ca458464d8c8b27ea51f4be4cecd185d5f1e239846921295636b269065296d58f655188b1115e2a3c832963c9af335e41d55629a13258a47c15767aece222c88b5159a2b246bcac697c5a08a2fdabd5d7ab1c9153260f894c8af8739240ff8efe9d4722cc2ff91baa36346c475157c1a29a5872bdfce79106252c2bdec8bb0fa63dc2bddd383276947ee0fc8e709deb071c0da81929c273a2c7428e131dea5612a3ac1d30179566eacd9474a7ab17fc9ea4ef59caa3e2ab55cf47116d590e0e98192ac7f06a40d5963f05720b0472454f5854e53d2a54c1cb295144ae03a9390a28319fc9a95143a99622c2bcfc1c50329361e0e58fa7297a039c7ce549f8d96527aab0d561117939a6070911f03295596ab287431cd1579e2fb95e69fbb45a44588aa5155a3f72a8acae515fe4b22bd3c5e102a622c299cc20305cd52ce3e794b29ffb39247d38ffcad0b3ee473657439b7a5d0a6afd6cd1abe5ce290bc8af116a00f49db9216af0b11acbc2514da75645a4556964d15ce4534b428f7e9fe70d9c1b2922ca6a345849a85783905a2062a79c8bd08ca0d4c84353038cfe4a52b7bc7cf06525bda8e0d00b23814396a0f90e4adf34544b7c50bba17622ba896c07327a149e61a88fb5256d4d6629e9072af33418cbcc555f8c964712bc8cba32e4539861588e60a7df0d8c9f752f78bea41cab8bc8bb0faa5c5a9dacab715724ed4457906511624bdcbc8541b8f5222eabb0c6092121430690c90c12af54d069a088aea68722bc0e59342a2af482c7c955bb859253928a9c7571175465e6429196acbb55fca164f7fa75645a4556964d22be3dfcb2e8add22a2454cadd91569e9755fc839545f814a4482bc0d559286e391abb7d2f92011433e2689388af735284b3b533ba4220fbc1f152759176383493a4f47849e3d1a889c67722254d3e774975eaacb4a043a28e68a90322d441b9480aac311fc78257ab9f6a08541da4f8181d60efc1cd57739cf24f227a3cf4711594dae365936aaf375d64a5e55fb87ce12440e895fa9e8f3d1cbcd937511794f4607693d09e8f22b47a3979b0c1222f27a3d79b117a52747e9888b11755e6ebcd88aca60f0ad4983579baf3617d423283591e8e0b4c16a82d72f3655fc33f860922465d9cbb98f8100925eac7224f819f0250ec0e9956106825dcc1ac84652f3655fc30491232ece181c20a9565092e0f8c1f488b5269e556445d85270cfe3e6c7a382d305aa0b5c7aa833f05f60a0c9908e592ec64cec72282ab2f72433a99dc41506b2125c1f183e724625d8cb0c8e45118e4cecbb755618cd219c4bb9835908ca5e6cabf860922465d9c30384152aca125c1f183e9116a4d3caac8f9b11763d1c16982d505ae55843ee9781288a5eac34e8e45245a0124867906928bd558645d85270cfe5db484b9765275a1c64ab04f819176149c20a8f8111763d54744976d1e96425a7c0cf8105361f6cbb055378d5e5112bc0c8b51176133490694a524a64eb43a79780a88f0394722577386b21194bcd957f0c12448cbb38607082a559424b83e307d222d49a795591176149c33f8f9b246e3d1c16982d505ae5dcc05286592f563914a238049219e3d5473e90971c564b647a795371c953d1e232979b2afe0d6424b8609210d57463a995d0aacb0d6424b954d2f3655fc2328609210d53f6a7e8398af7339f4929503785d60b9abd5c3592ec55e6e456902f115a5e6c33f9072af375e6c3359516af375e6cbd54d959f02365484d52f3842a0edabcdd79b014a125c20a835907c60fa45d19237151e4e8c8c78eab142a4eac9798aeb22e62b745728aff206e45dc23294df17ea24cc45d90451816))))) (q (q (q (ReplayFast.packedGroup 6 0x5562aecd5d91d916016c029268acd308541de97f2a40b0dac9025655828a039cb2a517d86525eba88cc46506a644628bcd17922fa56445e352f58fb622eab10ca91115a289475b94b72c424bd45128eb7296e58844599669314a22b4341957f20e54bd656e817315ca2c6c5788af92c3a2c3c97a94a12cee28549b858a5b14a289475b8a91296e5884b3488af11662854897915f1546560c51c88ad0d0614f42a4853f24f658ec72988b32afe62ac84758a5944a3adc54894b72c4259a445783531166629450a912f22be2a8cac188ad0d0655fc84796592d32074c78e88b5007a5b3419683fb1aa6477c9bf80e9308d3c7645b86cd108613a451c8a3701a2598cc0e86832afe14f42a4853f0a963c7486f87311dee3fac88196410b2618f42eb863b1c220684c589499275a564c7c9841920e162c694586af117562be2ca979caf672c4cbd98afcb15b4eac8af58ab82e61864a8f58a98a4e629e3ed855ca38b123c24988c69f0b524c7dc8f20aabf1cd4399955f1f0a4712c52cd211a5258ea954c8b70d9a4aa2c51c3b5076222ecc40d499310162861648f52b13f2b740b98ae516362bc457c961d2c4e2c3ac4ed1c92065626e556964cadf722b4a6296fb1c8d62669bf832d2f5d625e58d9652ac4305cc58d9620afef36f46e08dc50c225fdac4ac24121d960ce45c8f73296660caaced499294e10dcace58939a6634d469784633059611e05d903f308d3b7e45791df217a058cad55217915e485c08a81171dbd5c4e0b497129e4322dc3ed8f212c016246aa28fa6a20322cc33f9100a647210c370881ab0db08f4c3653339b7e22b434393330faa4c8ab3ac8432ce94d4e343852726a5623e57e8b12b11b3f24bc1562fabb258bab32c8b7177240d4b32588b915a1a1c73b5889908651eac43d5592b3d4b86a8e92e0b10b182484a5883814e28da85cc4732b62442a6fec8ad0a3a42146fe90f69afb35f46c090b8b0e703ec81498731dfa592ac40ce7b034a4f82871cde121c55ede456867f0a4e5edac3fc5270faa38aac3ec67f0a4e3832c3dc0cf016d5f9676e97e4a40703d490156a583e65a929b4c14d0bda22babc7c8b71da6106cbc793689d373b4c10a8eaea33b467474d50af853a42bac3ccf9b2faa4342c3bc8b900fa11a4bf25875916e2eeca87917eb0e740a495685cb1cd5420684088acb07760ec45e5871915e03b4ad1547ba8f622c2c37c66b00fa5682c36c3e9269961ae1f4931aa4671db491958698fe639e47959232b06319fcc1851d9916a0cd401e91d8b0cf0fa420a83e2b0cb18249f0586383ea5a92c30d49911164462c2fc7570eb65aa29ecc46527b160f61b1983c9e4b22bc3358f24a32f22dc7249307042a3ec2a27c8bb1816411460a8c2d185251f4a278e73232d5b96a8c96e4b0bb22b434185432521616e2c690a4b0b303cc1d951b79166150c9ba50af83fa42ba71cd1051c724382860c8af1a5634bc01b90c1236d615e0728d292c7611946b05855915a1f6cbb2544d8cfa5132c29d8531b6a403c0ee5853a01e076ab47c35324c60e7a6f4cde92d1d53a69d694e8a3ab0b248ea585186523aa2a40c4cd290155eea8b88aca7771d5c9dd88b8a1fb497c77790fd1c95360e6c1957ab09f22cc33f8e658bea3992c26c8ad0a4e1f5433f854321094b8697392e12769612e45684e90fb61a1c293907ab09308ec6f952c58dc2210c9625847a76e41848ff55679c8e1abcab358458b2a19f492f96eeb0771f9cc1d584391761ab4a5f5709ae1222eac20c8b11086541a836d06d1caa49a28e3d1c7117960fe79593e6b07b0fbcc1e4f5da932222c7ae583d847a4d328e3d1c7307721b48445273a48e49caaedcfc92bb5418e12b825520c64722bf5cf992fd560e673c88bca0c703dc831583784864cea6bccd791c9156fe1f78eeb3041418e72290632b7d436e239842921294a9e45b8737254d3a2e1008e8b21b560d645e846306a65582c19d0f300fe02e2c18c8bb1e5e222ca02582f88fe0d4ca105369a6d23922957cf47202622ba805d00b255d5b3ea2796cf18554c8e29393229f9f55fc2ff92fa9d4f36347538e96a6f322ec28f87a711161d5c9bc946cadb31b7cb6c56dd917a5b747e7582d86a65fae7248fb52fd560ae73d80fb0c615c9e8de9726b0533d1c45755eba41657aac13c1d32241527e3eb949eb04b40a4274918aa5f7072c97d5823a63a3912c10c119263557669d595d8a6e34dc4ac188aeb03f54ac4818f80ad535aa445e54b5a96a46f4868581d9b9e3734b7188aca02f119480b88bcb03716244058800a447391c2709222ad135a244594e7f9cfe2adc8c793a315222a3c47a8ab8a29b22c445785e102d53a6673e8e98ad875b0c45956f7865a5bda82cd05911715cee3f4973aa5ef19fc97b57bf8d9a5efab7cd6f91efd5aeeb5d88b8a75305cc9d4541186c65042758ceb122995f0675897c0addb5bb445b57a1af4222f2bbac9532ee95a5eb4b88bcad2b1d4cb4a532b8eca4caaa1ec0a5287957d643f95f4aabf3904aaf4e199c1e3862ba6d74d11655ec6bd888b2a6d71d4c9b553dba7b622f2bb2d76511595d8e1b59762a02708f48095533867254ca7a4cf49117957deafb88bcae1f5c3c45955f1abe222e2b4cd69911655866b0c88bcad7b5af445e5819a55a211a7aec8bd1eba445a844c8bd212a) (ReplayFast.packedGroup 6 0x5f5c4585943848a3bc49d454c3a9864772ca0c5f5278564fe01c91feb0a301f4c28593dad2654f4b0e993b9efa64bac9cc32923b564deb2692a31d6d38c6b1a92a31d91542e8ee8e4902a6542abb6c8b923b611bc0fd978d01ca48b2a6bc46f29ad509620697f2a53320dc94c5481a90222d2b70c7a52dc25092c98c8af106e64c2820d0412ed938be7178e31213d53d6a7a82b11f4d41deb2998b8a9eb53d483b514b88fe05cc8a5593591761f6ca5f5933b15a58d2c98c4cd30b564be5789634b25b19f431850c983fe4322c95c39f12060e6ac94c60920e53696ab894fd1b494b2657c9748a38347047234eb79d6e5934ae494e32da944bec908aad2b923fac54896d4a77b4554b1b8a9120ca4ef454750dfa2da437ac92cec52df245ccc8c99249d83648476055cb97be572ab5ccbdf2d71571e5ef95c6a2f32f74b5c549ba93645e28afd49b17914e7e9cf9178a96f4e7c5e44ecf96223b3ab0ecb112c3939fe73f8ae8b22b39fc5754eab9cfe3aaa8c7d18f15d15be68c78aea9d8b463c7555371a6e23b12764d3711d9145569b88ae6a7574eac8aa5169a75645a275bceb722a961cec3988b0a0b30ca482c5111a22222b2bdbd7b71175418e08c9062a257349c89558c99eaa63226fecdfd117561ae1a8986a9d173a2c45c4e659cca22caab3d5752acd402e6e2900aa89b513445955eb9a4a57aac22c5fb3089488ea6292229d633ac4b7c5629ae1258a2ba1c60d2e85578eaf188b8a1db43b445d5507aa0e22c28aec11b22b9446688c88bcb0f320acc3c586f83a661bac3fd87f117542e643590b8a7e321ec9f853bb8eca4eea9d4c35327515bb6b7692eaa277045489d58fba83e63ea7bccf791159423684688bcac27348cb0957f78fde5fda8e6c5210c0e4732901c16f2405615e6909856b04f0294c134ea79b263a9aac6c8ad0bea56343359516ab1b478450a93ab22d2463c4588aa3155a5634c8a8b1b1cde17d4b2993c3296e2a448af912e9fbb22ec3d186ab1ee1616e457866b30b5643658d8aa51cfe2bc4c8693ab1cde3f7496450dfa2e6437ac93c6cd24016496b298e6ea1bf437c73752c9a592594a7f1c8431fc56226c4488b0b247477409c59219d6e45a2c8fc8b91dba5f9aa5bcaeb15ce562ac8ec7e7204d646e58d8ebf32363aacc8a917315d22b74c8e88b30cfe4eac73294b6b23b289c75b94b72a223f72c8dd18f275645a2c8ccaf1208e623ac8bc2171d5d40ae0ff902ab22b3aac5759172a5932bac57e92c8b2270c5cc88ce891175643e73f8add1d562ba48b9590d95e23aac8b89173208e2b74574590b91720b24bf359099a6634d469794992f55641e1a89668b20b4c5491659038eae22eac80c1d32a2d63fe4028fecb1fb05ccbcd513b81ee44ea8a8d1512e515e46bc888b4ab9f31d48c2945b24fa573ac7dd2ad07b2206aa85d50b115d472e80c91cb017963e61f5921107c563de0b99758b0cf08f4bad9866b1eb3d543de9829865a090c18b5237a46e60a2c79c07d08d24f4e0ba93d2b1e3556495958ef86c24f3ac76d2b3116963ae45a820327fd63a618d843f062d639e21e8443062963961218ef2a25b349c68f963b225939862058e60b1c749ec72258e18c2a18e285dc0e3217541766c28f9ca36346c482e58df9b3e0e62c6ec0ef00fe18849e356a1915a5314b5055e390fe578ac6dd1bd0d4e489aa4fc543293d37ce12784951be5636673e803d214943b629387d5212d44160758fa7282944ae916912aa1c7438c882577faefe43b29ded2e511615c56b8a93bd2c89496645a955924b1548e03e9522b1af529c45e58d5917a11941a981732ac1452e234849706c61152ae6d6452b9a56448a554e980fa4ecac5ad8b51171634eab99831b02e5474b1357e791720cd4bf358cf917262d4b1d4f07915a22cc783853d1b8636ecc678441088e507c8198f551176148c3b6817330613c1ec678439088a55fca0f88b31e0e22e4c6988b30882111cabf832d2cc20c52c69c8b52ab222b4c698f552e9605cc45d867f25fa53a477d4f079e0e22ccc6784412afe507cc6a8441088e507caac8e5122f9635645a8e93317e19fc4564f0791663c1c6948d23319e1104a0f88bb115a635421c84452afe1b6c73c905f255a085c1d58e7b02e619fc77d58d5916a56e477955318d0e165477d4f07915a633c45d941f31a63d54459844108721114abf81732b724eec293867f25fa41cc78393ad1c4254c4a6258d39166110422395b90625622ec4588bab1a3085ca7358cf8dce1ba4c6388acb19b22f43b697ceb11722b43ea988ab19701ccbab56139a4e07e4b0958c98a4e43da7c3c8b900ee3e1ab9bcf8b1175557eaaf97371e51530e17582e92985631e4599445205d6316121849707c545761b8915cad175a2c45658c3916618448185111a64a136c2eb5507aa0e24e488858c1915e20dc26690a4b17f029483958bda55a103cb254e6b917a1d5ca4557d7afae39aac5dc36310315c9e1f59726b1732eec45b917922fe57fc9cf58b783fe3922c5ac33530ed62ce15494f4a91f523c45a5071a37a428ac53c4e9314d5cd64459734ab271f9c7f258b18c264732708c8b5007a0fbc1968243207d3fae4588aa320ca626a86fd5152ca53c763358033115d62aea4c84332121560e199925aaf5b5bbc34097acae4f0d64b9358a59ca2)) (q (ReplayFast.packedGroup 6 0x650e45c88bb116a080c2318353066a00f48ec913b2196242445b8929328617d433f852730c2493cc3e8e4b0d5a38ac87b82cd2e6e435ac3bc8b905920cd4902807d30ee48b4bab4ddd881e0d8ca2a59ad81ee394481485f50cfe149c8808f5d0cd650149f088af1e56171408a95352db95ba6064984cb307150c97b5069a83e41a2c60c5f5287951a6c569636a65722ec41585f506a64cac43f86a727aa5604a3482d505ae57c4c60835311764cac9ea958110fe20ac3fe99830fd61fa4a3488bb265644ec7788e4d2c0222b2cc1c8af0cd6660cb7458c1b1820b5caf88353205244ec778927b335a22dcba08ddd255a57d4405902d1c1d6306457866b0b1a4a64cc1943d21526304a218e170f4638b4b5d8ddf1ee25e047aa8e5120d24aac8e48ddd116d5ba6c608fc90a22377c3d196e8a8d322ec99593d529e563ee2fa866b287a1a9c4158f4731f6496cac1832d2dee439ca34941f0c565cfc8194fe9916e17d433f99491252493c7bd87151fd14bc65d6917f1ece556cae5918318324bc2b7bc32d0d4e21fc4159559291e374c77296f71c1e57d2c7dc82b0dae20629eac7e728c54cae1a985f5117620ac81488b90592118cac083291eba4cac3f393d50eda1dacb3094dd24b6507cc7d88b710323d841f099311172537419484630592418c8c588ad00ea5f8cc808d46b26322bcc98985b0cd6163403e8e7d29c24ddc05f910b334e359c1008d4d2a15383e707880710061904353887f0bea386433b86811fda3dcc9f897ac9bbf14443ac938e9bbb20ac3668ef7104220ec41f87150e363dc43d087a51dde37746ef8ddb2e4a1f347f692810cce444aa9ad53521996616b6c9984a8ab0464a2a59ad84ae47c2c62c3532a9a6312cd5c51f1dd1631620783e9318966a677893a8aaab22bc54792e732b95a6eb4d9554b34f40a473d85c521996696b498e70b34757345ff5937955a64dacd0d57f0bfe5602ccfc5ff117964fe45a823b054664facced27b2d35666e2e090a8afdf093c24b97eea98722e419394c2b33322e423183fb04060c9c86b998b047653f47698da5007609e2ccbc6ad220d665686795352229664e366959eb3232fdcb68598fac8a5ae2bd1c8b90eae5e8acc6d22d2d5958564158fc91031358e6b197ea9b435d7cbd54e75916a0c9c101998b21ae39d46d09614a65721b4995598b8406118c6b1598991720cd403a997cb30f5bc4ae55959975a6562cc2c4e32c01660e6ef8ddb1f8d530e45c820308c6435c6b194c2b30358dcb4957d781f6106cbeb58ed849e63b2cacd15f32b165fe41d8827103554ee1b0953aa33b467426b50d79172080c23190d6b2fb22e4101846322155946b2888bcb2f719b4a3351c38d92470acbcd20707ba205acbbd20707a265d67cd8fe49e230fec7cd8f1111694d0e4578e4524224d0acb9c3e91f362062cb8c46f267146ee34191bb15224eaa6b5d90310c9572eb6893572b9539c67be953ca19f11ec23a88c6a95f22bc41b94af25fe433c7255907881a641a871d045181a30529f1d52b2a7d4f3e4598543234d3fee03e8ffaaf475e8c45c55118cd65e32868d559291d5dce6998d311a56074c33594bcadeb0c2461a55d5a87e4ed285fc149008e42fabded91915ba5452a5bcbad296d4f9645e963b1e91504e0e580ed07d60464a095265915e4bfc72584d121553af68e48e82aacf22dcab388b511763af43f888b72ace499445d876b27ce22ca932c8bb0ed61abc45c82c9116a21449329939b27222e2747c8af0cd63a3a915c8bb0fb64bf2ab3c8b72ace080c45c990311761abc9155567b216640c1f4824306c6125c45b8dbf1b86371419688b30c12559c9568843318a22c4b30954d1cf24f9418a5567916e559c4598609065a640c1f4824306c6125c45b8e531b7e370c6e297bd116e1b7c45b95d52dea22eaaeac243065a0fa445b8dbf1b86575401a977321a157567298497048622ccaea867d0c12347c6928ef3227222b2aeac32d32060fa41b188b71c8a575433e86093206394ca88908f20e61194b1d93cf01ca1eec350886b27c5575618a9829085a22ec7aa86af1116575487192711ce2582c6b5931aaf7b22c498d8e79023e55349f297aeaacf22bc9138ebd11754f9645d86af27ca559c3bd97bcb2df0ccc18b51479a4247b48a35005975e4012c35c8572a2d3bae775986aab7b0facade596d875a246c1d85433892e5eba857d0af11695e1e45687d50a86533633f94cc9b0b3614bc34fd99d9258d4a1f903aa1df058487751c38d3e470a8fec8af02320fbc8fe545587de6312be7c8bd1e565f3aa75d4eb28aa22d482488b6aa1f543c7ec9432b2d702849d35969a44a639acb3c8b51c923b4cc9f5965a7563fac548593f865a64fa9ffc203048a4ffa80fce452416039480f5963a0ca6576b6a9634ad834014b6095cb17fe6572cb0c6f50dee4d9acafc8b5039600f41fd9846a25f2a8c897595d990a5f2acadd2e12c696566b6895cb32af56445e150c5944a3b24ab950b39d5e242c8594d499a9234fc862595583964acc457502b916a0a748155953aca6556aca8c1d320a13f06c238fc1007262daca7ce79240165361948fa2b297353c787589183563ed4c4858eda83e08ecc7654e3aafe403c83953aba7565934ae494e33159652645d85273269651e0c2818b017165167ca97c2afaf) (q (ReplayFast.packedGroup 6 0x609619482c929ba0c740528e889ceb22ecc1d83290cfe093c45d82c929ba0c7405291c71d1137ae6f58e749ef722d44568527116e1f6c9278f7b1e0639d693b92529d0322b445b98550a7a02943ed852720fa19fc2fa924f1ef63c0c87092770ad21abc73693911ca201d4bf84dcf9b9e3a028e9d0292b1d354eb328bfeb317150c33f90729ea7478cc688e44a89f22e45fa8bff289d563e45685432ec9462645d97ef30754c063409300af932fdc6688bff18365f248c4947d2b1e19fc45d85270bea22f47a98c0b29323ba460a987d0c8e30a4893906ca77f22f445793bf32fb08fc45c88af07f6080c19388bd059222bc23183532b0265f4cc58d5326fe5a7c07191d307454b26578904725915a6eb4d88bca77f0b241fd846304060d4c9df8e74b0e722f498a91ed3069493658d9407283144d61e08800a61b4c3489a56d3974622d445b8bb9206a5b4acadd95b2ae543de5d69664a37746ec761566f95e259baaedd41932b1540e973951d2a0566569b691fea1875784b01906b8fd23e7acabd17932ae5ae26b6cdbd1b7e4a1280ad64528fa45e493f58bd86a662f41c1902ca947210cb25595daae62894cae55ef847e57baa99c4651c665f0a936cbb9116e5bc49364d719da642fc72455ef807a0fec0fc95eea5df0ddc97756fb8cfe5beac11d2ab304559f63f987f12cf94bc657c91551d3258dab8acbaf17865c52c7dc465303d38ce232952aa5375cac94d4f2d8cce3cb2bd9c03d065a07e4074922d308d5bde714902ca3a7474c7da5775960e19445824ddb9a6a34cca8752259b8e3724a754dd19b9e3744a75599b9a5634b4a87519d915e4b945488a152f82526c7b395cf32b247845d154d9a9b260ec45d526dada25caccac51c7a9b260ec45d58cd917a17fcc6691c6b07722f42ff983ab287640c4459274aa07540c9da56fdac6e2c6ca0c4de19bc25bf2c67c8b902ea3b54c6754d9a9b222bc33599432afe545c45654d9b286536445b927b24da05ec8ce526db28649b4a6c88b72afe22b433f999b117262fcb56599b915a650c33f957f317e22b4ca1926d29b222eca49999b116a1a9c82388b724f6106c97291692d5a489492d95831bb622d4353887f105655fcb10858d2eea0d4c40096f7078254b473d83b1042e58ea6edcddb31824eacb268a91155a5dd455295e12ded376e93694d9333622d435388b7244a560c4158ddb2fde49b4a6c88b7244a560c92d99432afe22ec456867f3336524cb5688b50d4e21fc293882b08365ecc548858d2eea0d4c40096f71c320f04a968e7b2b120ec49238637275a392c71998faaf67328c91294d9116e49b4b568bf5328622ec9ea8cd1208a22b4ccd8ba30cfe45a47628af1208e45c493d8bbb186a55fc9d596f92f6645dc0bb88fb23c64ca4605987d248e53ac9784fe19f923f82c60d6f92f66625a6edcde11bb6429a912d94329b222dc93d82d32c7535563558e4b2beb3864afa599bb0ee40a493694d9116e22ec11d803d2b1a22b4823927b328645a482293d519a2666c6aa92253182074c3358a9127565be4bd998971ae22fd416495332802528c8be90152d3e0d046b6906b21860fd4cca599b847605d47795995828e66526b8c8b7181641245dd96211bba328c33f8c3525e22e946b88d55116e08ec01e82d333360becb4f8d6d1e1e09848354d71a26e35c2a6cd94329b222e445684e92bb622d487b88fd249a0294c5086cd3326538c08c9872a49b5364aed994321ee05e40bd88fd116a49b445c97f13326628287bd0f7328655fcb3050f7a9b222b4aed994324da22e416488bb2d5a537487b83d5249a0464207982509c622e4164957f10da10bc3f3974d307e64048608e51330943deca1926d1176536445c88ad2bb622d4b5682c933264936293867f116a1b3449484dd2afe0d4c2318f5326523ba4c3e9273248e493438a883b107e43dc71a92810cda545aaedd4d930ed6616bf197f0aa670ffca9954d9b28605cc43f88bb328655fca6c88b510561b3435388ad09c66614a4985850fd65b1ca968353100239ec1e095db255a1c841d994991fd1536645d93d5328655fc81488ad330a19fc2938e513336060cbab92253182380c30c8ee8b3370b54778937f23e149cec3e92729da3190c768526db28622b4abf902eab7f0d8cadf519da3c663448f6532ba9923922ca1c8ad32864cac45a919d115e19ac2c6882d24da666c49488af0cd6163441698d924da0cb4c6094d927aa22eaa6cc8bb330a5b1cca393652dba0b5ca8d94d921f946768ce96db265622d490288b7047649ec1968ef1226e5eba91fca152daa3ae4552923f2ced5b6e99588b532864674456892909ba00f419690290bea19fc45d99850a4e4f5472896db23d24dfab6dd6db23e2489477891172ece3ba4c21925ea33b467445653c3ac6e45548ad8a9127862a928cec54325ed666e457866b0b1a20b4ccd919d298d5336a6688ac9d336054b3b519d9ba6467474c5983916a00f419a820323b224248655943b286376ca6388ad328622e499588b52052137426c84db116e106ca00998329465ab4164998d1eaa0cfc1a080a5244a22ec07b8115335a54d49825943a656650c9d888b9265622d4231820323b244ec16497e0a76322bc335882d0b1a4ec4ccd8dd32c123a62bf0d7e126fd650e45c932b06a6650c457974d2b01) (ReplayFast.packedGroup 6 0x5af4b4496f6a8d32fdc45b9035177245a4cd08b1b0bea22b48a391bb324a45fc7b396f93232594c45d85270cfe125c65184931d8663348818353190a22e423183292cc26404839853d243651a4219888b2d1260ac71483b2a437612c42191b524363c44bf5546995224b94552946924994a9e9539272a49b3cfc5fb8c3518ea3344926926d30ee354cbe559a191720b249d483531172118c45d82c926526684456867f0a4e18dc30c9516b19b22bcc2788ac9d833b04b2651478cd6545a761c8bb1d86451cc66983b20fe49ec20d9813116a20accce98d123da22b4a4991352d36244c40c959f240e62f4ab0569bb19a22ecc1d8ec320fe106cc0988b5333a22b4a4991352b3e22ecc1d907f333a451c93d98d123da11fcb4d51358db655647e48585226966767619813116a1a9cc66882b174641fc8b488bb208a21fc8a392e53076328c2fa93d519a222b4a4997070cfe30d4cce832917ea613c8618d6d163664345489993154a3f24c5696f92bea58dcc8c92c928324e7c5d699591ece461440c86cd2ab22eec2c290b717860d4c40083c12b12302c9238c1929d65914a27599d917622b4293867f302622d47619707292666742fa86a7105641fc20d887f3076471c4898d6d1f92403caac8585216e62fc1a988011cf60c6c1e08f5532da5624bc9500f91766334c0988b5115a3b0ca49900ea38f22b433f9813116a22ec7619707292666748a3907f24f660ec8e39825314a667445d983b20fe604c45a8ec3115a5c1c33f91c7228e49ec0528e892066481477858a5862a6294293867f116a5c1ca4985f5105660ec18b83152bc6644c7aa875b1de214fcc6d8e512c023f246f58d552f016296c528ef0b33b22b4c669813116a22ec7619493283e35b4b0a500f9ada5852c09d07f302622b4807999d0a8619fcbec500f9176451cc1d98d123ca48b2ccec8bb1d8663348a3907f065a00f411d9813307622b4cce89130636106ca49900f2bfa106cbeb827f23fd5f5e1a98ef8a01f22ecc1d92070fd21faca7394c52c060a24bec900f2fad57f641591352bfa2062ccec8bb3076451c196999d24b5604e45698130a8619fcbec58138bea598445d98cd3076604c489907f181608ec196831b163645a4456984f33265be4c8c96531d86524c6b68fc9186a149c33f93d519a217d48a3803d2092563493d904519466404ad28f01277e2eecc5c9235174a556cb96918333122fd4b688c19289e4bacb1091e90c32651c8f18ee922456626c80803d3312485c857980f243148d6a498fc910fe60ec3539235007a20ac7cf88192fb21b6ca6295531ca23b6a91ad6150dda48d29dfcfe5050a3e6c41590acb02722b433f9813014a5f62c09d07f047622ecc1d914724f64814779507f9d8622ecc6688b7115a524c33f85270fb641fc45691470bea3b0c45d98cd116e524cc80867f2cbe00f4b668189309e35b48ef8fc932e941fe45a86cd2c2a14fc271907ea26b1a9c415887f226a604a895cf6723093b0e76188ad0bea40bac3bcbad30ee2e8aa61c28b050e0c6a85dce2925b53b0e76187eb0fd24a1445658d186d26342761d147117660ec76188b905920ca49028ffb03f648b2761cec31172451ccc188bb319a60ec45c8ec32d5a17d445691471056124c24785270cfe49ec164832910323e7ca0f92851ca2161485b8e7b2176530c7228037244244aaa6ccbff1d9659146e89640a44322e4164846306a65074bf192db224e191c77450bb86d207ec98854c386523e7cc8092851ca23b62cc4c03d022a3b6ec808edab07f11fc20d927b05924794c17987306a63d4cbd5844121a53b0e45d98cd3076451c761848f092622dc813983f116a22e416491d907f66624a61823f26fe5a7c85d583fb19a22dc41586cd10313b0e45d983b228e3b0cc1f88b51172479491091d8b07f3b0c45a983f116e22ecc66983b11720b2419485f529b20c647aa88ad0cfe149c9df888b260218dc8e386450c7e636cac98fbd0ad64e4a9dfc8b5277e22e2cc9ca9127553b0e76188bb116e6334c1d999308fe628445c4ec3b07e633445b974110863b0ca6cd4d911753b0e45d98cd307622e423182c9116e664cb6e962117ee2a449d18ec32df26464c4b926d1d8a45cc8ba949b1ece30d48a38ca324de65f45d18bad2cca5f2445654d9814a5364c2a58db915a149c83e583fb19a409c45b5189a9323dda8a3c8af309e22b2735c333065a520287bc8b5174643da910c8b9059208fccc49898b19b22ecc6684973075603e094980e9ea749ec7a958cdb19a60ec45d58cd86b263342079813244239acaa6837f263539ae0b98e6aa443103c23f80fb2442095c12a8e6b1de24bbc8a34e6b881e604c23f838308a9633645d98cd092e60eac66d8cd1cd63d1c8c488aeabc71e9c28a95f12bc61d6cac14e6b917622dcc668e6b115a1f6ca49867f0a4e21fc2fa983f31b6377445a882b0d9a471c83d8deb1e0622b433f85f51176162c70c973b10013c0e7818f7b0abe3b44a4c888d110a39ec9f793ad21c238e47948fed32f539ae45e888b1cd5633645d88b9319a22b473a87d5238e563ac66c8b7117622b4c6688bb116e22b445c8329307e377445a86cd2182150c05294df238e095c12a93e5115a17d444593031d01430645d91c730a96336c6684e30a7e6152c1fc8ad0cfe17d4457866b211d)))) (q (q (ReplayFast.packedGroup 6 0x556440c55dba2ca3ce2a25cab71572512c9da81572bb545e66519178a5231a1c94853c5a6ca514c9e25999b3324eaa8b0cca322c1487675388b2accf0cb492d4de3a4c665b2b32d0092cc94cf676a80332679378693092771bc2378cb3355d5ac6a575471852bd916a1b3495e4f7ba6525012b32d4f52cc961ce45d87531192407444297169d1b51f4cc3927eabb70ba417588c6ab9f2c14ab9523fa3523d8ab5fc6812d7d4ce62319338a5ef119496752a990864aa2ca2c3fb32893a9e75388ad0a864bdabf7d20706a64deacccd2a3313562866e78f38accb373c763553b982a4894b154ec19d6e4a8c76051799c82326c76391611b9d4d4679f93f49d8731e47614ee9977222dc8bf972b273d464e35792fc9ec730a47b155c9955a5722759ceb323254fd69fa91929d874fd464651e5983630ba8c3cc19230d45c660c8c2e9d8b3b148b84eab9d5645c28b9cec522e535b67559172a2db45b48b95199999e46628b3cccf22cd459666791649c8333448cc54f599a2459a6e7ccd122c9420e03f90829ac7358c45c5943b28622eabb6c8e52ed9441669691049b8f371c6e756e18f425b82cb5cd2532d5451e8a388b29e5b17d47964ffb9ff622e2c59d8b329e9390e7218e410e96192c7c68faea66736ec6de9332b0db0d44c36500b9b86402aaf5cd212bd55d0e6e29742a1df0fcc8775941b28222ca9b8d15526e145760ba915cb30f661c9365155a7564552753c8bb115a3a9c45e8d6d115a3a9c8f288ba9adb52742ff8d6d22021894c3451e5917a17fc84486272a2d46eea4c8da0acfb39f4b4258cd95224eaa753c8bb115a3a9cc66967d280d519e336882f28cd5576421955c9d4f3a9c8b48b1b0bea22b4c2791bb324a47945d196f93232594c9cf88bb319a59f466884971946302c7618f3f06a632148228c3518ea3ba49a88ee91d860d4c45d98cd208a321479f91e5181622b4753984f092e328cb3e8b1b22d217d48dd96f93232594cc928ba3273e45e4a9d927b08c64c54b1d9122a6a32fd47b3918328b646449a88c9b19164fd4a3e8c2d18326564b108465224545e66688ba3116a30d463a88b7177240d4aad972d2306516c8c893511936322c9fa947d185a3064b69917917ea59942318bad2c42448a774c8bb115a149c2fa867f1dd21864ad24ea7981647945d18ec306a654ec97288ad0cfe17d445d98cd208a30d4753943d163645a4512866b1522664cb7c99253232594c9cf967d19a2628445d85270cfe17d430c8ee8b14362845fa8f6733325fbcbaf8ca3247e573cb1b95dab33362845fa8f6711764114b6999991d1a61cc6514ea7aa763a9c93d8f7b2a763a9c93d921d086a44ec778521d915a22ec2fa949930fa3a9cb5691e5116a6334ac1921d23ca3a9ca4c88bb115a17d433f987d2a763b0c92393ab152222b42fa9146a48f45a492394eb2d5a2fd4bf78ca318162e8cc669045186a33449538bbb208e2bc48b48ec522e23b0ca9d8ea7115a22ec2fa949930fa149c33f8ee90c8e449cb3b924727c25ab45fa97ef1946302c8f28ba3116a6334a499045186a1f6c3669935308649543578a9127565be4c8c8a252dbe45dc58d85952ca62a948ce4f7b9ef648147784f7bad5a479445a88ad319a22ecac18f7b06a6380ab3ed67d28c53dee2fa9303243b524ca3294632f4614fc26c84cb0db64872953ccd1208e2bc476291712df264648bb917f1ece573cb68955b318253ca753cc0b23ca2e8c45a953b25ca22ec45698cd186a3b0c45b87db1d4e479445a88b70d9a22ec45687db0a4e19fc2fa98cd29323ba4c3e94bf30864a9c322925f107e20ec38a8f7a9d4f3a9c36687db0a4e19fc2fa949328ca650c29f92409d4f62845fa8e8d0eb661cca8d8ca3116e1b3481a8bb9208a45a475393ab2c9a2a4455693a5154a13a44219251308a3c82746c3531c05490627192409ef722d445b86cd0fb6149c7bd8e8d20f547968f0984f115954ee456984f115d495645a86cd24aa392a753ccd1208e2bc476291712df264648bb917f1ece573cb68955b318244626d0c41b1b41495677b9254a0c709ac9b2587385aa0d4c1f59821081e61cc83180f7085610d41d58ea72a7561ce1f591c9304166666688c351816573ac66d8cd321622d2c66d8cd117222b4c2788af24f60b241948353262a6664c39847f23ca47b42ff91d51ea66414c1f80753016545acccc8ad1172633445d85270cfe17d41a9984f115e440c194966132025ab42499999111610ccc1590bab3333b0c45c88ad319a613c45785f50cfe22ec2939661144a5ab4249990117ee2a449d18b1b33266494164835333322e8cb7c99192ca64e7c7b38a1531263cfc64297ef19464b942318c3518ea3344a6c8a2527466494b7c99192ca64e7c7b38a1515e2106c79f8ca325ca0ca461a8c752986486c55296d52c6e50645d6915f2d8251a476554d99776536455297032f96285445d85270cfe17d445c931506a622bc93d910325ca2c6c23183292c42506489d91232786391476c9881146e00dc91057cbb2b22eb4be58bc317fe5914b8e8d3106a648946e8950f24be4d3aa6cd3a32df26464b29955b324a4e7c7b38af1190a5b54b1b941932b22eb4be596c117865362a34d28f33433eb489358cd91726334cd08497092651a4456867f0bea440c1a983291176598483999010a7a) (ReplayFast.packedGroup 6 0x63267c598c8a5e3289475b92f111593a6651288ad2c6a3a6471857f3a4c65fcac07c1511c9142be5dc96f12e55656e6ed8dd1300a656a90bcf3f193160c6a9e9831325d4496457803b02d244926b6d2eb1ad9651e73f8d6ca3d364546b652ebb3326452cc4d93732295bfecc794352dfd5e9e0758d311a5a3ed4bd3592fb30239c6738992f2c3960166ed999b2ba55bfecc796ff277d45e6a3e967322f1513e93f8ecd208a513a8acd1592352605ca8e9805235d5586a3e95609f0b3e1445b55619ce6558291ad2e125355cae5dc88b72d72460cb9592e8a77f2ee445b963130495f5e5789256abfb49cca9e5417a82e4ba2964d27f182a51f4a2892c8afb3516ca3e9198a007663cb96900f28b62fdc8c890452005576e5dd947d25d239ccb158c1528a255826aad0053345571e1bb8393210d562eac595292b8d4666abb93f523314d4676193511c82355479c571597725c528ccd199226a576a6aacdcf1e7e44d2773c3531dcd54664219518abc7514480299a31829629645b840705424272763cc3528fa302c76352c9aaee4b5c64c9160ac671e943d094092c6545868ca916125916096cc7972b2b995e4eb22972b1f5545e67399178a01f663cb15990d1d9a62828e3d62b2e56668aa27cbf72c554b2680091631e713b1eabb8c15226a51448b192d71d8e326480055f5a2c6400476356a39f925a8a804cc992011643660595c6a187501cbde56a3a88a5a8a879d0f31c9145e68ca9178b17b457cb68927f28fa39ccb18962b182a5144b3991951c8262f476358a1a8b651f4c50569b91622a94b4d5561ace646547208f39317b373c79f9134a00749fc720947d20063ce2b4dd2e527414ef656e93bd32796286abb93f529ea44d4c505003aaee44d46e74eb19d6245445d79002af6722d4071838d2f65390e9128dd11c855e9e6968d312f4d3f9e6918d271fcd486e90d88b2b2d7347ccb55999a2d26664cb25937a25e6484c9b4f6d993a3db28b0cc9d22c1402664e9008a9eb326ca7a5135993645828c3cc7b1911457e5d7915ea003328c8004e41994639028cccca32331458e6519162ae5b5cb48c355c7ab8e461a7b3cf67230d460eb969182ad73571c8c15185ae5a4612ac5d5c7230945568aa958aac6f58dcac555cdab9a5ae27d5d5cd18015916b228c00a483074c87f57ebb28a5faa8d2d1a525354ef69de92409fb33f64c9954b5a71e52d2882cd35220942c68588faaab87570c45e57438cfa22ca948d2911159662ecc588b29c6338c4aec4e678fba399a859d0b3116d3cb679688b2abdf57bc45a4dc19b825d0a9decec127795a4e7608aa522b64ef4b4988b09dd345d477452a3aca6437c7745693ad264a8c9b85665a42260f27c6cf8d28f94be66428c7b1912327497c9664b33b0d8c95756a3ad46391ac09d9030fce21ac9f3528988120b04944507f86a63682879c1ff2b8952c67dc94b0b12708ec1919892a96b52d4879514f82562a3ab11d6231d953b067609964a0f741ec8a751fda3fa3922b5fc7d92d7d64ce4588aa5326541c620698f8afd75fac7da8f9b20e259fac99d2e532655a8e2ca8f6eb07722f4c1d90909f1b601493f50d1a1a222d2721cbcf17a24e747218f8d2d462322c1dc955211538be7178e4a9aa7011c8595877a2d24eacb7c91552b16594ccac96d120f65f02939d15515f1389e8c08eeead9f4b9445757c5a8a25f14b674e2f9c5e389c7bb524d8fd62062c01d8031fb53c4636d8818ad9f46acb674ecd9d9a4792b7dd6fb11594b5632892d4a8334e0ca0c4e29951e22bc5d188b5234a57ccc0a92e72e39634e56e8a8f15e23b2445798d327415bde0ae8f3cac23093c9a656ed81da11946b096ed2c215a26a648e44a69f3b74193831ea32722ec3ed876b23253e1e45c82031f0d415e3869056ab87125c1ac95c2a4430fcc1cc839f1b3e0f2c72453c3a87e4dc2be5cd2b1a5a5e3aa34ce47288a1654b77528987720fc494456c1916e085c11c8eae9d3722dc74d8e489ffb47141f9968eaf4f34d4bd38ffca5e73ed49798e48b27b2b7454793ab15ca22bc9b88eb92a7a4e0c56e993d2a7a506695c9502a4371824817579faa1e515c0d8979eb2af4ff4a9e56edb16e03ac825992aa16322d41f4823d03fe0a7485859a591622b748b4918f32ca54545788ae515f222bc5518a91315a66945dd955b2e422eb45e196ed32ad53666a690bc9f0f0c9c7c35893867e0c5a85dd57f02e64f82c1fc80d1f8d64163288632aa631834a984ff995ba57cc6ed999b2a1e574c7fc5691ada2572c6ed999b2ba654f2790caa31e4222c27fcd43f1ff147d623791f4ae432b74cb28ae5154622c44578a91315a5c82b76d6ed2d2259128eac6cd29455a466ed8dd12d2141ee6ed8dd12c453b3ea839270b2775d24c9d8ece9e4322bc54790653265402e357900aae2b5c545ff564d9162210ca83516798f6459acd2d74927065dbeba48ecf257240ecb1a5167990a46546448c9d22ce3ce4bb79164a4835c8492099a5268e4dc294dcbb9116e4a6c7fc55af916222dcad788aca48339c4b90519d85924ea27c3c8b905963e1ab90caf115f254f4b90993cb2cb45a4cb25177917a222c3ab908aa11b22f44458f2b21194ffe9ff88b4a54f44fc3869252a1ef22d441887710ee64042733c8871ccd5c56b8a90f6a48f03242b6513b9062)) (q (ReplayFast.packedGroup 6 0x3a9c45893cf1159416691388b31d4e416273cc8b30bfe39e4a778f2327bd44e64598683227157feb1895feab23661cac896d0abff663caff95cca6af460c9ab96b8b2c72a8ccb188b0a9eb53d496b8f02a44f489c4598ea7116265f445a958d117a17fca53867d3282598484788af03a600f41fd99831abe22e4a459487293235d2ac6cc85116a489c824997d116656345d28ea7154622c458d891305ae0b5416982c91176302c45c8bf5208a22b451293cf331230d49338af132325c0c8239653142a4e7c7938f9f2cca518c45a803d17ea22e48228ba5116656349cf8f27115a28542fa90471d4e22c49e78c35144a489c11d8c8520922c6c43f93d531262eecaad96d107f63cfc93f964f22f246f4a288c152c564ba4a9e92732dc6072c3d19833296a1894a1e546398ea3cfca2d919128c6390479c8dcf226a55dca3e927f2da26564aad953d177649cc3ed951b2dc53e7ecbe8c0b05922fd445d88b9208a2e9445988b52b1a2c6c7538aa3144a662493399192ca64e7c79388ad142a17d482388b12e062bc49e78c350d060b5c489922704760cb464288af1f3e4194335974d1eea54f4a1e853f32b20c5c93f8f5528fa39ccbd288af117622b429394930d06531c43f947724ee371c7ee8e4aaf4b31d479f83532aee4fd4a7a8f391b9e44d480483e925ae5e94af15463916617d4818949d28c5624e45888432db25c02933c8b524ce00f44598ea7116222b49e7997d1226489c11d832d234e0294c498317309260bc1a9910323fe5fcc6af5267915a22bcba69406a44f489c4598ea732fa22b445888b71086499c7c25227916a22cc75388b1115a0cb4341922730ee00f445b88bd0bfe0fecba6903123426404b2f853d293a653c81097b32c8d489e4598ea7116219f42fa9877116e210ccbe88b5115a499c91382431f0a22f475195b49f0b22b445b82c9117622e4921853f1f093e56a7a8f03a0123c0aa15c5f5285561de4598ea7116265044575953952222cc7538aa3315a4baccb288af11622c6c952995330ed668eb798c0b182941eeb15907b334565f64598ea7116265f42fa88ad1f2a2c6ccbe88b31d4e2a8c45a8f011dbe2894cc499192ca62e9482388b115e222b47b18a91142a62b489792f12a7a52dcac6939f186a41242fa96af1176302cb198c85208a524c8c194651dbe22b47b19983115d51965fa995924fe51f47399465181622ec8229047163654f45d2995924fe22cc45688b5186a412445895e130264c7caed546598ea3cfcabb9191226a458c79c8dcf234251927cac8bd20624684a4e88bb2a624232b19cedf117222b47b19983115d5abe45a8edf1e0208ec19688ad1ec622bc01e83ef092e42b492d96af0142028c7d995ef306d3c064598ea711624f3c456562395e258accd18ddb1ba2588a76fc8b31d4e3b7ca0f971911755f2690087f127315f16be288ba9dbf22dc4598ea7116219f42fa88b5115a3d8c45783fb2c9e56d645a88af007a0cb4b3099012f654c7ea5186df2c053d8e45985f5228d65f6cbe8f63263e22ea7b1cf6311663a9cada88b0afe70a0413f81c92fe55ece45a83fb308e5ecc76f4f639ec663527c2c8b7108613a47c24f63916622b475388b1014a3d8c45a97c9065a65f4a4e9021062a65a421488bb116a5d34457803d1166029475388b10d0617fc84781d31e0253bcb87949d320621bc73391d907f6611ca5a96331f295b1689596c528b651f48c895771c8244d47814f6391663a9c4588f6322a63d8c4598ea71162125c1b1847f2e0a40c44565153917a17fc81888ac9ec7029445a97c9065a090c18a8f6332fa125c45e886f116617fc1eb83db22a64b74c2c995e9ec7125c45e88b30bfe3a9c45888af0cd650b2752c8bb1816411475291a91ec64d42781cdcf1e715f264598ea711624f3c456597dafce22d2ae0d5c111614666b1892259aaa57fcb155869a93a61a27c6d55b1e7e32149748f8d244a5f627c6d55b17ee3cfc64299871f1940569749014b1d73c9cb6898ea9f1b4ba47b38edb28b6666c7c691989abf22d46af95989e6322b42a197b6ab3322d4196803d0476566282cc8b12bc24162b8cc8b1116e210c45697192e0137d645b88b1115a13a445d87db241e14746fa9708b0b30efcc2c4dff9bfe3cc26e3c58d0cd6371a9c9ceef3065564e6d388c6a593516c9645371a9e207e4a384d7581d20efc6ba90bcb1d7516c93f98eaa68f516cc75d47d2333321479f91989db75b4476d57d9b31e6434a2797d8af4b289454797a51d95658e4578a8f32c54f5e23193d731d651829e1d53d27864d1ca9e55df8fa6577a8c0c8b10bba4602bd2ca39146e50fcbd25347b25e4d1c9b857a5819e54ca713c8b10d0e502c7135271a61249c27d0c5e1221d54ee45a8de72d7562865fa995922e23d9cc50517197ea65649748bf5117249fc8b8953b1f415fd67da97f4a4d722bc26885dd24d65e92980d6d5325d3b6ec86962b1db55eaea1097aa9db73b34bec57a5af4a22ba939d965154622c48ad9272a54b58dc8aa9815254a59da9a3d81d207549ce93993472c353f6655196d52bb260747ec52f1a5e24a94b0d4df1915a1f5c6f857a589a25e92aa9c8b10d0e4c227cfd12f154622c44578a8f20ca5b54b0d51e5a8fa438eb6290e323c94866bc896449d33456c74c5555944a2a3cb6a95551d31) (q (ReplayFast.packedGroup 6 0x5e1c458913d1159570e29188baa42348b46a35105a81a3f0c882595f916a0cb4caf54d781da535abffd7ff117a1824bc388b10cfa48443de9072a4235ffc45e88bb0eca4244b6790971c465e1c45886090fe64fac86357ffaffe046c08e978711623c8c24b912d2422394cae194f927d666a46ff55c3affe3c8c89692111ca60d64aa49787116219f424b96a92b86380cabf949920e65c2cc964dff8b2a37fa8fdc49707d60d641f192ad01da11940e588b123f64d74ad185e1223a443c8148e7b264e457472257ffaffe22ec24b949f2f0e22c4456985d0a861f5445b97651f9640a499393dd0c0a5114a018e53307a4f9445a8df911714f764569787227a22c2bffc6092f0e22c489e88ac9bff1824b67992ca64f04740519326a93f527c12788b72f0e6174458549fa93e22b2aafce7b2abd527e186825504ae5e1c458949f11724f947e7913ca93f3c2412788b7048622d4187830d0606095ca4f88bd24265d44b4b5787af0e22ea8eec0a326395e1ebc38ea703964774a148753117201f419488ad309a4184a068dff2afe40ba6ffc8bd117211a403e8497039652149d980a12fc54776bc388bd092e47746ff83631bba5ffc45a8f7b917a22b43ea867f0a4e1efc3e188b91e920b24234957f1ef537fe2a188acaf0f477430496cf115a5e1c3ea867f1bfd47f60e58119116a47f407393dca3fb22d470891fca3bb22b4753854301da535c8ee9695117152f66958d311a6652f28eec8b5007a384491381cb07de046409c91dd26c205cc8db88bcb1bf0fac07698df256d62ee90398baa7ab22f43f39090b2f32a44bab571b95465c6a894ce7f33325452c5acf5528db22ec2938eef28d93aa697288af2a3a2ae455b9369116a3fbca818ef7066601e475492529dab22e476a98b4a197419445780ed116a00f4c38832d20ca22bc45a83fb302a2adc9da905b03fe507c8658909225222dc4219978a8c75d1496750b9b1e63912a6dd4db1b3a42e27cfcd9d1ff56466a248ffaa4cf43e484c93ad29323ed41a98f92aa8b3e6c41895451169521e3ab9244ac3b3a9c56e8a25326e495ca0c961d25ca55529e1cadd27854e2eb0e953d2f723b226ffc8bb0eca149c6ff5449a1b2351ca24938aae932b74ba44e99944a3a62ae3c4652d2e571cb5855538a4e14f430390830171429e45688bb0a4e5a84a229274a6971b6c9a55069a4a641a48535589ad4636f492556e1a8125b84713529990d6160c7b7929906a60f04ac4524baab2492a911c2d70ea6496ac57cdc5315d492e9259222a5a30cb4b354e2f8d5e65226e9c8b510625fb4723955909b2374c7175809906260249689409271d665e77b9996acd71f6cb3594aca95722ec293971729564262cb1c46515462a3c56e88af260222c48328d5522a228e451b943f0ad2033cb13957332c62bc4c7b950f15464c0445890652c56355497491511776554cb3b4ec798ea321479f8ec6a78758accad91989efb2a8c54896d5225e22c456e97211efa4f0aad7c8b1116e210cad751f7a3ee43e294ac60925294d4e1ac824f246e22cac23c035308d446e45885930c76385488d52d5a5aa0702c17c7c32b0545ae8b59366a5db22d49bc92eca5274a4c6e595251c962034a83508da932222c88c58efa6fe097412c98eeacaf35fc075992a9d9f4d8cc46530991624464a4c867d26123b3a6f6c8bb0e621c2c384870f1ee21e9c6f655e9b20e5e6a848c8bd2d9e5d82c42d885117964eea8a92a2b2af655c9745885ad9e6212be3c8b32a5f22b4a9797c71162182433e807d33065b3c2378d85276635ccc9d9661218e4684a4e90912bd222eacbec24f2d9e125ccbe88baabd35b3c9dd8f2b21b654c4af48d5f0352595aa97d52f2f8e22c430487f10fe64e64456552faa5e4234be388b10cfa1824b67982f06a662fc1df96ad08664b6c45d8e7b26a622b2cbec52732f94236be388b10c1242348d088aca11b5f1c84688b0a91762041d8508dad9e182484a867d211e188caf3908d1175357e0e9942caa5f3c8c30497c7116254bc3f887f327d6431aa97c6092f8e22c433e998300fa5b3c304846f276636146b9993b2a5e22ea6b9cd771ae60632c9dc44508724b6abe3d7c7115965f618e8f5526415f1e33f8609330611bc304867f1d4e01f4be393b3034603ac0c681b92e6a22ea6bdcd7b32f95f1eb6788bb0a4e3a9c03e80f10cfe1824cc183bf25b6481cbe3951701d60634bc681b90c6d5b3e44588baa6033adc4588aa320ca4c02ba4d7492d9e64eacc1c1d31e35431e459867d20e55eee8c79515311e5eecc4d57539a6a34c4ba990c6ab1b22e40fd9938b2fb36040c65419944a22b456e992f2a7a456cbdcd7752f715d2656e9749283264ea781d41d26c94c7612b81212639564ea84943aab7b22cc818949d2ff15d5e9d592572c362b74bab98ac9d8b3b148b9904715ba463aafed43f270657f2a6cc8af039600dca6c9364a0c300dcc3d50ad916619c4a16527988de49e2babcea715456586cb09756a7872a449e188aeafab3e6cbea903f204e4d9485688af20c2477a82ec8b5303e611c01c905ca0c3039c830505da92a54ca896c465225935fe6bf905ca43b4874ca088b09b3f22e41948ffaaadb55b46cf95bcb01f0564c074ea79d4e22ca6d9cdaf1b66564a9efc3592d51570e23295c2a9eb55dca7a4f239166) (ReplayFast.packedGroup 6 0x49dac40d4a7092e42b2a6fc86b0fce35aaa02d1dd1166484ca0288b71166182424b96612d59501603e940508d247744598609115a5b3c24b94df310222cc8ee9212b1035ab419482c9049e22ec05290d9206661f43ed9855299a1c64c6452138c125b3c45d87652f6d537ea6f88ad116619fc3049072a9bf529c753807d280a11a445691dd116619fc3048497014a150ca6f825524260d8c20783290592115486c8f9f063222ec23d98811b4e468cb9a83471dea3d6474b95fb1bc5501645691dd116619fc30496cf320622ecbdb852730fa0b24a0291dd2d9e22cc30499032f6e0b2419488ad117661f433f84972d5a0294cbe5405916e4914b8487db24c249dc3bc877f280a029476b90e529bd3e7e7cf90d8a15b3a9cbb1912d1d79529ea5388b2af6f22ec45685432f6d529e45d91dd116219f43048359092e47cc05294a7215a22bc1f59237116237c48f95237ad5a48dc12788b9116a4d3445695490a4e54c429e91392b065794ca195590d3a3782856c8b123e637c430488b10cfa423c33490ad294e47cc05284972d5a22e494a824f11764eec45896cf065a22b4a558e672dc14a5645a8497294e1034127883123ba22c433e91f3014a5ab445d88b927765b3c4569865252a44e473d869d216222ec1ac843727964aea858d0332b065794c5a92fd1c42379aa53d1dd116222ec8f99567115a44e6a9894c4a57f3d543e99032a46f125c7d091dd1166182445d88ad2a6259947299398a8233484691825722f951269d99448a3fb47f445751f3916618249f3c67d20e5477624b91dd049e0d8c9f383eb269a55249d453e7915a22bcba693e7116647cc6428f3f092e4774a088bf5117222bc1278363246e22b450a88b108ca05ccbac840d2cd24a3c23f92bf227230d40528683294e214c427886b10d2423c63a9773216222ec8228c0b163628945478eb732425be456e95152ca622bc9808aa3116241948a8915f2b2249fca3e9577116622b4341908f0cd2437ca4d8f271ce64644ade8e671776466460a945125ae32648048f6d1e7246c48d791a931fa0cb4b7094aaa7cf22cc8f9849711760d8c456817308fe4afca53949d27cd47ce45988ad23ba093c1b18497282222e491b88b10d0647cc4299072a3e747cc8ee88b3115a093c1b18497282222e491b88b13186125c8ee94111172093c4598363246e22b4458903106c611fc0b98497257e0bc417a833323ba093c45784652eb222cc4569411117248dc458868322425dcc858883103a652c4a5388bb10a6184c9a58dbf20161a749c6936725623dccc6e978d0f46039497f8ef1215639f4060994b2bd14d2e45788b11166184c92588aca3e74774127849706c61034457846502e65d6445988ad282222e491b88b10d064484bb990b1106219c40e994b123e611fc95f88bb294e57a481898c326965fe43098f332ab24aec41193ad2812601c17d8d470d3a553aca5c045329542c645a832d216144e645d88b31be20bdc89c8f17293e184cbb98f8f216164a66fd8f78a3bb22cc8ee88b1116e64a405288ad0d0653eca9c945ea96321648185539916222cc27488432a7240c4c6185ad10b2184ca5854fbb252028c24b88af273666a2c94c173325222cc8ee88b1116e125c45684e929f622d49138243065a0c542168e11325253ec45a8243092e4774196831529e2504445c88bb115a22dc45988b11f4213a43419903108654e4a8c98411dde521c42b884f10aa61ac83999830b5a14f4a588e5131ca5f4c01a807f07d252d2708c8af1c220fbcaa488432a7244946c354fba3ba22b445988b1116e53ec30895bd28fe56bca7882d5268556be0b9847f06c6125c95f54fb916e477445888ad09d222cc45d87db2ace1a0ca7d94c50d9e56baa3fc8b723ba22c445684e911661a0c728939b115e4e9445d94fb915a22cc45b87db2ace5314a7d8e46b25347744588df1116619f4c9451dd892e47746918d2933514776bb1849723ba347ccd451dd9d4e05cc07d840f08fe0d8c24b975b239239141f191dd2f2e503c7d3846528fd3e8668f8d25014263929fdc36307d254ca8aec8b122ba4fec73d8fa0a6bb577c45d51d3a27a22bac67c8bd1172633c91c4d9f9b3e22d445e88b3092e22ec3e991d326ba3cc4b858f7b117a5c2c24b83631c0611fca4c88b3117637c43a994f32afe5eda7bdc8bd092e0d8c701847f293222cc45d88b91e9255fc7bd4f31917a125cb8583631c06526445988bb0ea63cc29aec8b9319e3d228e9d1d323f13deec3e88ac9b3f5c2c3658d9eaf6f22b4c3e97b69b3f22f424b88b31176367c1b18e0308fe37c47bd4d9f917a125c6f8913d115e1ee43a988b91b3e0ca403e8f49237a50ec7df957f2cc220c4c28976b04ce428ab85c8bd1be20b2445d88b926d622f4c6288b49bff5ec4b6f54f9a47e4b5a702cf33117955d61de941d278951ee2329328a41f11a41649328ab874ba49e158fd88ca2b7458d8ba32be6357c6ed999b300a38a4c7e8af0a47f22e45fa9045247d37c6459854311593eb6206836329fe037c7d684271f3951cea3988bca27b22ccbffd7ff117a1824bc388b1227a22b2a4fc61120615ffebc388b1115a1a0c2a197ff293e22dc6f895c3108622c445b84e90fae1a0c2a1920f28f655d47029072a93f125ca4f83eb08ca0d64a7c957f0c12421caa4934ca9f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c48d3949d0bfe545c341939931c2486c8ee88b30bfe3a9c45893991ca2469c29e91a129da60ac45a949d20be20f495686832e1e5d34457951721f622dca0f8f0732d222ec89c847f21a63a9c45891dd305622d445991a7293a417c41e8841255a17fc341970f0a7a545c8d094ef1d76085c0fd8fe2a1a7434cbd58e55006e3e8c45c97a332061f2c73c58e190323e6cc70847f117647744598ea7116260ac45a83530bfe4e64728974d234e527482f883d10824ab4a8b81d30d065c3c29e91a121f653bc45b8f1d03a622bc45993c13016353401b818921793c76bd593b71e3a567c778824b042e525c7f15021a43610cc21b925a9a9f22dc45983ab01f2567cbd593c11a82353c85958e19d4e22c4b6795e70b2a6382acfc8b303a64edc78e91ed21a7074c45993b71e3a3bc48698e449fc70eac45c8e7b3206407473c90b70f9643aa7ded139117560ae4598609305536a690d842d0852496ac15d82b2436477419688b31b523a9c91388b121f63ef43f38fe32b3e41ac81088b70dde63a4c738f25068222b401e96171176469c9cc80bb227254b4a0e847f25bd3ef66d48ea71162486c45990fb065a642c23283531f7a36a443799031d4e22c487d91dd244e3d947899961115d3ef645b823b115a63a4ba68683068222bc7de961701da5074c954da988ca36a48f0932b21ba5b5cc098fc10fe61fc48b788acb0274cac86e8da9321622cc45d981324360cb4c7388b7115a106cc748f5508ca5b5cc1595011c1a595c7699289086636840238eaf275a4bf2944d21b31d222dc456841b1eaa639c18a84371b42011c75793ad25f93f0690d91dd065a639cc159501323a475ca4a96571f814376b3088b2a6574cac552921b116647746d491e1305630d4a0f97d1190a22b4a8b96612547289411f8245294e2a3c1a998fb1e7e31d4b1d8a1533322c6c56e8e7f2a2a08ec9518bb92ca64784232990b065a22cca80950f21ba34bcc0b80391a8e4a2494793c51efe4e847d28073019a032cb7893bf2c622fd49bf98ef2c56562c0728ba521c6516c7ce992b2be651f48c88db1235655dc8e291352bea22ec60594f9193143761a998fb08ca0cb4a998fa904b6039405c807326fd4cae99590210fe21fcc9cc88aca65743ecb6b8da923c21194c15921b065a22ccc73932b3056615c0728e512436477419690fb31ce5b5c6d491e108ca642c07b90dd0276357482583bd1f6a4f1401c8d4f115a47fc9cc88311f113576c9583b32932537a995d32b1a3e01cc16a97511de6064c6ae84331a8e22b4818949d280a4bb2995d1dd24364cac77890fb065a36a48f0843729e2602403c807f1c9a22ecc748f5531ce22ccc858e0d285a19c433488ad30d2501445b975f08363b4c02493712166561c9d694091ee16026c1597d2a65743ecb6b84652656486c8ee832d21f6639c4598da923c2642c706807f00fa01e445690312a2e52743388669280a22dcc0488baa65760ac9d9921b065a43ecc7397d31a8e540499556d7a4360cb422381772dad36a645890fb06a647746d4807300f201f403f8f53116622c4c858e0d115a40c4a8b949d0ce219a48109405116e602445d56d782ea1104b6b50fb814a40c44565809a6e26024ac386ed0dd6502487d5371b21622ccc098353065a63ec9b85405a3ba4084232982b065a64747b2949520b936a68ee88b11b525014232982b088e0b540c780e52fa536a66d4941f0476408445b87f32f9222b26d4c353280a22c47a9921b23ba1194c15832d1b5205cc23f93a9031e064c247849301ca06acb1f922d2f1662443f3882d323a0e441ca963d116e09e401c97aab1230d4cc15832d312136a61a9921b11661194c85982b065a5b3c33e966129be02f46a3938731d20c54c7d8da92c76124cb2d81932a0203946c597c32fa65234ba881bf2d3962460d381ad017a351c6d4948d312150167a988b31162642c7069405116e22ec89996cf0cfa59349385405a9e244da7a9d82b115e3d4ca0288b1115e47748969193283e08ec9bf88b71ca25f2445651939ea622bc1fd80ed243622cc19680792cc2639ca6c9532a80b584cc40d12d08ca4f4cbe94f53b2161f9c4358d6aa407480c7a94e0db206642ac15c8b303a622b430495169ad722ccb6786091ad56556aac9954ac3f302c822961eae674eccb995919917201f4c8c52ed9b4222da97ac8af006e4d029e2c32d2789486e90d88aca94f44b49028e44a427106c5e7999b2a1e09ec7da80f132d9511ebcd8af0a6e33b4c232937123fe4e1401c94471f5147768ee88b324264774b6794a7115a22cc33f860925ea4bb4aa68ea701425d44784982b1c1a18c4c4088af280a22e47a388b7092e3e8445a93a502ee393c2079903117665248c992450fb64eb47238e5524ee4c94cb684651c023ed488681d31ab14bd6a5392ed2a9a22cca0288b9310222bc7a388b7320622b48ee86092d9e5d6c97a88bb32924de4293987d275a4a0c7f392bca9a322b4a6888baa5db4bb445994051172529cc4088af1e8e22dcc8188ad0cfe1824b6784972ace5d8c77592f5116a4e0495a88310d9a42849ba866922de527494b93c910ca20ec4338f292a123fb49869524a5db22cca0288b9294e62044578f47116e640c45691dd0cfe1824b67849701423e8416a9751116a3c243668e0d106222ec97692450fb6) (ReplayFast.packedGroup 6 0x4acc45780ed08ca1824b679205039659847f28f9b105e4bd49a096491c9200cc8de807923de529c778958d1b1a35ac8e583ab10ce557caa04e5fa59e2062cbace4932ea4bd290dd82b116a477482f502191764084232921b11661824b3088b71816397c82288b906520b24a9796ad316a1104cc199189cbf397c55290fb077e0ef4c158ba324362c6ca108af11d6a2a3c9d18ec51d7e408456e918f23ba22cc45799992f7a594c9cf8bbb2ab622dc92b98b5315a60c49ab92e90c122854642907333064a3c45a88312cc230d44568a25293a5cd498198d310325c74aff95f31e0e49fc7d5947d182a39cca289673242e46bc8d48bf5065201f4b658d472b0943ee1a988b71d6a22bc87d841b116650843049661115a19fc9ba949d1df663b473d92db32da10cc21b93ad2776579497e4e5fb056508475a88b523ba22bc41888b31f1218248639139115943ee45691dd305622d445988b128423ad44578609218e20c47c49139117562d633f88ac9d6b408489688b32842182445b8eb51caa62d475a80371caa22cca10860921f6653445c88ad117622cc33e91dd1cbe1824c1588b52962458498197351cce417c434886728da386c41e92cab16b22c493d92050836529c9558ef1042e563445d9807115a4c0cc5a4eb586a6408407691dd225a11940e588b328421824c1588b5115a3ad445890fb218e3ef445994210c123ad445890c7115a394c89c88ba9f7b3ef41a98465305622d48ee88b31ca2615ca628fb5259e3e227dece450066375c7da92cf1f123ef26ebd1ef1bad3ad64568353204244b445b927b240a106ca538ef12556085cc3188b3284219fc81080ed08ca072c30499a11c92358421c83ab1d6a22eaa10c8ad204205cca1088b906520b24234807d1e664084a1088b900fa05cc0e592c09e6722bc79981d32ff65db46a35421a84222cc33f8e5e9e6760ac45a91dd116620c47c4951710b23c447995421916e5084458847f204205cc0e999a9085210f4bcd921b3352124c24781d330562e8c58d902115ba508455299471d7e39fc4588173177622dc4598c3523ba34ac69698173336011cc3a9163116e508445899a9087a10a40e990212d6222cc8ee982b116a20ac3f38f110d4e21ac72a99a9087a074ca1088b101f622dc20d990320423e2445d98d1205a3ccca60981b25323bbca62904d2a9e479c6a3965b30025f6ab58c8af01da5ac4901516398ea3cfc8b188b7083605cc93d9205225a55bca5392ab3166645a8b1c8af151e5ea464288bb31a254548228c0b315a594cc97955b25d24d5ccc7945b24fe4644a3e9577226a458c79c900119324b5ca288c152c562fd4194807d30de4842bcdc0fb08365e6cbac8d3325e566a60e9982b17462c6c8108add28422a94ca38ebf1cfe22c407d88b70836640c5dd88b523ba22cccd488af151e20c47c49999315a5454b29939f2ab655e4c0b999b325e4ba4cc7958b233a1f9c4358f111e66530445d9299298a621c8f392332976352403f9668a33b477490d8c3518ea3cfc8ce945b17ea22ec605962b208a49fccd18c1527ea514476191352bea326464292d6aaf35084cd488af116203ec45b841b08fe40840b988b306a61194bac977325e559a606088e5016d66a645b88b124f64814cd4542188fe40840b98add177622dcc158ba3116a477490d88b3163630d43418c852962417c95688bb208a0d4c79f94212cd21194947957918ea397c0e9979b21ea34ac5fa97f7260a302c16a8ec724062a8cca38ebf30ea3c9ca2d9191142a2a8c73f999b302e6594a8a96532ab65b4493f947d2aee44d4afa8c9925ae514460a962b25d264bc512915a9d8f486c810846502e622cc8ee86831cbe074cc1588b52962417c9568353116e59a4bcd90f52fee302c5fa8d2b333655e463a847f28424a3c79f88bb208a321456e8bbb17462c6c61a88af151e4e8cbd48a15231e437ca8a98752ca63c9caad945b2da2464493f8ec72c564ba4512993ca1eb408445b8329262a548c03e80e52421397e4598609211d5fde5fa921b2af231d48108465305622d48ee94b120be4ab41a988b72cd211fca108f3f11764114642817315ba2eec5d18b1b186a074cbcd8d2b302e666c8b08853109e21a44339169231e45cc75f98752fee22cc818853d23ba4684249848f20421194c1588b506a652c445d905f107a2104956990308fe05cc45b88310cd254247c494091cbe1f4487a83b507560ee473d950525155fde4578a91225a4eac90195151546594cc56955b325e5b44974912b2c56516c871919128fa55dc89a91631e72400464c92d728a2302c60a5579a0421194c1588b523ba22cca58905f255a0d4c45b96691176640c0b9886b105641ac3538f112af23ccca6081d321f64e6494c979b2fee22bc72a803701da5acc9c954b191665274a58516191661824863949d1ad5485e8c3921722c140868108329117221bc4598ea7116217fc8638d6b293a22b2810c8ad116e22cc2ff8ea7116243ec81098e1116e353c8ee921b2e9a22bc4598ea7116260ac45a906b22060d4c7c48f9b0daa469ca4e85ff2a2e43ec6d493ad257622ec45c876b05925ab48848493237a358ca3793c10196033482a4d4fa3ba22cc75388b1305622d41a98e53234e527482f92ad0bfe545c34190fb0756353c73d8efb1175638645991dd1d4e)) (q (ReplayFast.packedGroup 6 0x19fc12191cf2e96431c7158f4705ae3bc42fa94df116222ec2ee85d91dde3ddcb1493ad05460a747d68e4920ea074cc2b54dfae96473c45d94df218e17d47a388b101463bc416b8ff30cfe090c84d93ad1f06389ca1d86690ce2502284dd6071162490c2068f551f62426cc0398a51f5a543414f8ed320523a5473d862f2102013c79d934501923fd40ef847b219e4534c29911f2169608645783ef29be6084abf94cb11615f7e0ba8ef0a6430b5cc6b4e2bae9622ec293840d31ea0b5ca6f88af239e3d1c458824325b238aca5f909925fe4eb4713871726420becbef9764a643473cba588bb0a4e52fc9d682d71c56537c4578f4711624b6497f93db081a63d4b03867d065a090c9908e592616164c756950d05423b4c1a080791ea248548039074a6435d2c45d852705ae473ca6f88af1e8e22c4c7a867d264163d6ba594df115e473c7a390c70bea181445d82d7116219f41968243014a63d46f88659309222b429394c51fba60fc45d88af1e8e22b42939607116219f42ec930b281610349bd94bf101a4eb48548ead01de447ca36583fa6f652ac96c8eef25fe49dcc1f9180a8db11947ce50c7a18e537c45791cf1e8e22c4a1686690ce251b4ba591cf1176537c4578f471162090c19690c7285a19c433488ad014a0b5c33e940b26f65024a55546dae96473c45d94df115e3d1c4588243065a22b405282d70cfa4deca558eef281246029bdd08d1175431e8e794df115e3d1c458867d20e55d2e8e794df2e963c344578f4711620294863574b9176473cba594df115e3d1c458867d26f6204c456940b11764b448c0946ca39f537c45c82c905960b3416388b3239e39141b3986711623c34b6788ad2ec2527486351cf8146473c458867d006a22bc7d29380a39f01248e754dfa9be481c45d88b31eba22ec3ad94df1b22565416a9664ab2b22ec90395952ec13d7645c82c9059a5654bb054df9176537c1f78f5d0eb6537c80988b12e8600f41f78243039603b47ad82d31de20b54aa4933b27e64ab48ae4f5b915a423480988b111663c3490d90309ebb22e497d8f5d1eb60b3476e8f4101c6408c84554dfa27a0cb41218d1f1a464c9c051933b051a0c5a90dd49d2ec1643e55288b11d4e643a6e7caa511623a9c56e8e7ea2cb4594c158dcea7bf60ac45e849727bd4c5ec159316ac9b60acb264f1bb0564f7a9bad375117944e689c88bca8db51b445e552faa5e22f27c4cf891179633ec1598ce9b3f60ac6cf54f5b05653d2a3ac8b30cfe51d478d51f3a3e622f2b85d82b2e155b3eb6788bcad8b60acb624f95b0563e52752d82b1d496286c1598a0a2f360ac8bc5561b0565582c5ed82b3179430ec1590c2a5f360ac97c4e41b05639029a8d82b26a1501ec159406ae6b5cd445e57d1afa222f29f2d82b27c95946c159650a45748ac45e51c3a38622f27e7cfcf11796476c8e88bcb16362c445e58abb15622f2c6ad82b31a95676ace88bca23360ac88c5865b0ca22f286dd0db11795b76c1596dcb06b60acc1a57fdb0565ff2b54d82b2d5165d630488bca6074c0c45e57bfaf7e22f2a79d82b29e55e86c1597a09b83370445e53dbb0564f6aba5d74b11795a5ec1596969e9360ac7a455f7b05657dab0cd82b2c3155aec159406ad7b60acb5e5239b05648e2ad8d5b111793d6ec158f5aab0360acac05547b056551aa7bd4f711795276a4e88bca90b60aca4253afb0564eba998d37511794d6e9ad88bca7034e0445e5319a63222f2811d0231179380ec158e029ed760ac7b55123b056448a795cf2b11793cbe79788bca22b60ac88a5595911622f297bc7f1117944063b588bca6131db445e4f418bf222f2aefc613117947463ae88bca3f71f9c45e52e38fde22f2843d82b210d3c16c158f049bbb1fcc45e52918c2222f2bffc8b3115e3d1c4589499115a579429397ff1be2563c9489029297e4eb47a657ff9e8e22c445695e50a4e19fc92d831d297e02949d68e89248640a47a65317917a125c121832d116622dc98b97ff07de00f46ee8f49117622c445c867d25c622cc6ee88b10cfa125cbff8fa104860474c4991faa5c74b8c45881cb2a923bc4421915d23a14b8e9718314ac9b22ec45996bf1be2367c3a986e111625934b0587bf0cfa577c3e287c120e622147a0862d1d214c5e45d88bd092e22dc6c988af262e22f423296dca62f22f416b84971e9222e445998c5262e4c22841c8b30c0e420c80391009cbf138ca229929204361f472553dfa7be22f28eec8af1162419454793a31fd62a8c58d98ad325d4b8e05292429b271f6c4564d8dac56587ab3fcea715b9587eb0f88ba9f6f07d47db539788de4e5ac94c8ad0a3664a431b582b915a60ac3f987f1116653149ba4f93915e3e4cb3f8d8d1b265a7c97152c3915e072c1df8f81028a3e4c6c694a72d3e4b0a964c8bb181649a4b9692c8b0570d4cc1588b523ba4084c9388b10d9a397c97b982b116a477481099271162397c0b986cd2566565297bd02d25ee4cc2acacea7115e5654ab583bd32e9397e8ee982b116a408436684651cbe0ef496788189cbf60ac45a91dd204211943668e5f305622d445991dd2042649c4588ea70d9a4acc45780ed08ca1824b6781cb077e65d403c8d61031a111c21c8d692436537c9bb521ba3ba408490d883f255a0efcc1588b51166649c4588ea70d9a) (q (ReplayFast.packedGroup 6 0x46668cc97149d1f3a3c9134f5f85ae635ab46c8ad0fb65a3483e55a9a4364cc2949d32111760d64459867d2c164a4c28f87a72e12526420695a91ebe22b2ad4cf71275a1c5c38c95a9075537b63868deca9ff53fca458427086a35fa888cd8d2ac150b61a98f15116a5d1436f86e5288a50b433486711abe513405288430cfa22ecb5f911108ca607a888c8ad309613a429387db0a7a53142ca91110bae55ac2ec85df2a3e64b46fd88851c96232472d856b27895d16421881710365d147f988acae8b22ec42188171c463c5445a9745047640e44565745a946210cba28f15116a63ec729881b1f360cb433e8e092afe58ec6af965f308d382642197451e2a22d440b8e2308ca642c8919499329222b27f9c4e910863fcc81897b1287638242d896849fe719f429f94c5288a1654a1685ad0bad6316a93964b2db25314bd88fb8ae175c2c61a8bb905922fd46058ea715ba31d464298c52ad63cfc8c888b517465b4c578903524fe495ca3e98312d0e53d283bd51521be41dab94c1d331b1658e36688311035415e3889056b0433554b0f521bad9e486aa45d48b0769355e6ab82d311663c34c104d579aae0b244598f0d3041355e8e788b31e1a6082b43d6872c3d473e18288bb115a149c459867f245a394445c80a3239e0294b7a82f50602355c17d932123c6658cb948ff3332a501c73480a5117222cc728940717763cfc642972920922894c9088bb115a149c33f904518162c6c5fa977d15ba57dc072908d08ca55ac88c918f1f3a11ecba58f0f20524204bb29513241a0fec1f88a8f242a5b2475b98832186437cb29917f330e3c9c93f947d22f24524b0f8e41233255dc63a943707e25b241fd81c721aa2854a0d98d32c52106c5515437831e01fc8e68a152ab25fb4c69943720a62a8a906c0a52e5222b4459977d01ca11947ce911908f65d2cab58af1144a648456e918f11723944a038bbb209222ec8228c0b16362fd490681cb015a02a45478279142a28dc75b98831d92455475c81ff21be594c8bf99871e4e49fc838963131a655cc55197cb2ba5483605288b3117622e47289407190a5ca4456977d01ca11947ce911908f65d2c78790292eca55ac5788a2532422b748c78bbb1e7e41248228c0b16362fd4c2b818f00fe029c05591cd142a28dc13c95592fda3b040ff920d2186437cb29917f1e4e5764be590532f0254caaeccaa32bb24ef48ad998724fe51f483891492c623904ab995772e2231d435594369cd322bc90288b11cd25b9c45985f5211a55ac30c86369cd322bc071910307f600f4232911903963e7423d98571cd242f478796831a863604c5b5995a642029418291cf1aae028c8f1972905ea0c04afb9994b2c732141828a25115a22e445d9045245a302c58d88b317ea0294b7a9321116a2e8ccb18305117622b429388b31172473c0528fbb30aa1c6484699349f770c1445691cf014a5bd41808d571f7622bc547977d310622cc18288ad0cfe0c046ab96f5239e3eec052922d17764a9483a5963916e2ee492187db30aa40d44588aa51b9e643ca6684e31d4e4814c9b8ebf15ba2a3c8bf95152daa3c9cb2996d324fe658c90288af1d4e2b7445c88bb0fb6546c6428e5117ea5b647239445228a554499b992f25d258acb0f976322f1658e63a97631e7e620ccb1551387ee544aba5c261223e544e0e89512ad332a3c9805995a44e039423291191f3a11eccca818f015647fc88f83f72a25665605681c703a26652b94c8bb115a149c459867f1ca222e445b87db30aa138c846956b2e51501e45d88ad30aa138c3ed85270cfe501c8469729b26a1abc8535963ad0e5b12c41cadd144a3adc4568b1b2ad62bc492b8a1527154a966058bf5117222ec8228ba316362894c908a8f1d6e5be48b98ebf014a22b4457977d15ba5454b29939f1e4e661c93f947d25d222cc0e98a15254a4194c418f47144a2a3c55196d518162fd445c88bb208a2e8c58d99211d6e5be48b98ebf014a22b4457977d15ba5454b29939f1e4e45246428f3f32c60394232956b2322587c0c78af12ce64be40539635235e28dcb9491a91c5252847fc5883942a074c60588b9117641145fa8b1b144a3adcc9096f915ba5454b29998724fe03942329071031e620c75c52a5981622e445d904517ea2c6c75b99212df22b74a8a9653330e49fc97491731d7e4e7c7938c85116622c45528f47254941c66428b1b17ea41c445c52a5adaa41c679f956b22f22bc49e1961eaefb22cc335977c9f77028c8f188b3115a19fc512922d11762c6c052920511622a8c89799891f7641c4b29951515ba17d49178a1515225b54952507197462c6c5129205225e2a8c8f48ebf117222ec8228c0b17ea526c7938bbb1746321445c88bb208a302c5fa998725d249fc838920511625a64ba55071ac56587c79f907122f13eee9169205154622c44568527116619fc58d80a51f7650640e5908d2ad6164cc82956e9f7722cc456867f144a2c6c82385f5245e54f450a8a912daa4bc4ab58af0a833072c56e8aa3116228944568a151efa4ef48328a372cee50640538fbb2fad4ef655188b122b64ef289ad5771c834644720913522ca3ce2ba5d1032bee03840e584652232615c23d979ea39f55fcc10d66111653fce7f98243304222b48e788ad0cfe55fc83951cf9176149c846840d0146) (ReplayFast.packedGroup 6 0x64bca5b8bf732b245b475f939f186a31d4b958a25274136ae45986db0daa22b4a2295a4b2333a9cc9388af11725f9c45a883100fa11bc19490d9327203bc075838d06e60e1478299191b5e074c0e390a51cfa4d947cf8dab1a9a398446357c7916622e4ad39939040201f4237832921b24a44be398b51e1a660cbf4cd472fd1569e45988b926420b24b678f0d2122569c97b916f115958b645c82c72b194a4645680a526624aa6c9388af116622b405288b9059256e4ac6922d30de50eabbad18f2f76623cbba92b9154a4aa445b5761917622dc36688b31d4e5c62be8d90b11693f5e7eb9927115e5f4445c976106521b5436d92912c5a22dc03e8fd723f65b3cbe38f2f2b76425486c95b1115a22ccc5a9661330637eca3a52919166649c7eb976108e647ec4579291211222ea948d7d12522577caac57619fae22d4bb098d72fcd5d867eb88b323f65d82bf2c16f2fc958b67eb9927323a22bab8ed71d20da58b2b02d60528913f5e7eb88b3324e22bc45c807d115a4faca5195270dbe1b94a229398a7d734fc7a488b900fa0b24194846921b24f14c9388af243a4fac05282ff06163efc6a59732a7d7649c457921d115a22e4234807d05920ca47eb88b3105a51247df8d5f0a7e14f4a22945d0daa642c45a4d3f8d0620b4abf817702ea5814b2e91a10a7a074ca2e96a31ca61b54be988b49a97352c7878d411a7e02da7ebcfd7117222c4753846900fa22cc19482c9278a43649f58fbf1a8e5cccb02867f11594fae45c88b11d4e01f423493eb06520b2486c93c51fae649c45788b329c6074c6a380bd2e663e7c6c28d73115a14fc29e988d1f92507c81394dd116e10c421d92daa9c7649c45788b3115a14fc29e95171f921814c78990b11694fae9f586e90dce631c45653ebb24e22bc4598fd7117201f4416964b1032493495692070fd24fac7df8329059202e46a380bd1af63e7e45c846900fa43647cf95dc9af722e44588ea708d201f46bd8d851ae64ecccb683b302ee05d4a718435204a3fec69c975c9faf3f5c45b88b3324e22bc45680a5204e549cbd88fb92e7622ea9a3c8b11d4e2b746e78a8f275654527ebc8b91fae05d498a922c9faf22e419488b9059202947df88b11d4e3fec45c807d08d20e540c752f1a1be41dc81a917ea6bf4becabf93e69db72fdc6428f3f1db54a86c79912d2541565e33e9468aa3f4ecc21d84311b0a35cc96d53f7a7ee3902c91d6591a8d649ec9399232a3e565c458935f2bc241acb0188acb247649c45c82c931e644b4ac6940d1c89565e45c846305920ca47539205225a01f40e593c501da5634b4f93772b2e06347228d690066648ab61cea724f658ec97d551f9636547cb61921d33262a449d199251d4e2a8cc8a97bd2ca622c450a98ad208e22cc2fa8af11e4630d463a935f17ee22b4978953d2936321479f8fd72a3e4d1cc9388b9116617d4a1581d32cc23fcc1a9849308c6440c1648329262a01f4076963b282a58649bb980b272235a46c58dab23d93f5e45b8bb90d9a40d47a1884324023f5cb788edb1c464ba4c088ee2a3db4884463572b97ee35548028ecd321a51f4b9556c39fe6649c45c82c92d8660d498a91ecad874d7ca8f8ea7116222dc3669201115a3a9c45888b710865b0c45d542b9d4e50ac45854b9a97239027f9d40d1171451e8a388acaa3f649c45c82c931e644b4ac6940d1c894d1ec9388b905925634a0693e4a44b31d45fb9225268d649e45c99272a3d55ee97b8ddd2af5649e97b8ddd11663f3c8b788acaa3f22e4a8f9939040201f49bb88b31f9e072c9af992711623fcc75394d29fe722e44598fcf1fe622b4459867f20e5649e19488b3324e22dcb3093911a8e5f1caee4ff39172547c0e580ed116222ccc9c820106523f3c45680a5117211bc03e8ea7031a19fc6a395852e6a22ea6fdcd472bb955ee9f58f94aa3f22ccc6b88b91f9e547c76e8e512ec24bdc8b788acb017602cabd551fa81a22e29afc8b926be489c97d88b8a6bf22d4459935f2b7222b2b95d18d22694f1645c807d08d20b241948f9e9f872c6ca9e5463a8c6206aac9d97f2b255f96bf28fc29f2b3c34c5a9072a7d35d54c8f5347b21a3b349a353f3915e072c07093f2a28722d48f09142a37f46fc7a293e92bb94e5e2378d47017a47bc9cb598bb27e662c7ca8f0cb317662c4564f959f2a34bc69688b70fa622b4bb2984d09c64a34c6393c51ca60c4418480a306a65e827cac1d32875461e8c38f3f1f296326c6490d8a9b7125ccb58497059211a4a089484aea30284ba8500fa4ae60c2885cd25059211a424b8175290941a683488b4a893512488556c39d4e5b0a9a9c49726a542b624b90acaa3354644584ed59a4634a476a54678f9a519a82dc1250246360482d596f8f8665ba801c1d30179588ea4c847f0c6d41ee83d9622afb35f64c1590029c5338a4bc84edb9db660ac80755538eb2554a6bacd75115d44a65529128a94f3a9ca535545905a5512911d22328d54bc69d592f09fb33f6479055bfa40a56fab5dd6bb244d3b867709226aa270cf4a8958af9b7a62baad8d5b129b622f29abd3572e553b9e773967aa64f095c99357c7af8e22f2935d26b244d513ea2788ba9fcf0b4c7f35761ad9e5d82751cea311795596ab29226abe357c491351eb86c260ac8f55225a44a5c52ba4cea72e91)))) (q (q (ReplayFast.packedGroup 6 0x30d475391e117462b7454893a3231e45cc58d8ebf27565454b29939f115e4b946b4956b15e25d5ca1a94131176411464290ad06a6119479f8c7529423e04a9e94b71816460ca2d8e412aee51f493f995917ea50349505435a6ee22bc6b491031d4e44b41a98465286a3f7ca8791270362433c9615639a3c222d4a0988bb11665c1c45657f5806e5fd4b1c53ff9d4e35a41a991e1116a11949bb901f282622ec8228c85115e42b49028ba315ba2a449d1918f22e62c6c75f88b31e7e31d41648ef117ea302c93d88b7177240d4789917f22523c9cb2996d324fe4634720957728fa30d4b8388aca6ef3a9c6b488af08ca072c0768d6126ee5f7c6ab80331bad4dde75388af039603b46b4846500f206346958d332b0a3584abf88bb11664ddcbf388aca6ef3a9c6b488af01da072c2328d612ad601e40c681b31a5634ccac2957f2f0a47bc45d83531166380cb3093770cfe22b2bf3c67f0a4e588a7fec49322063ff29bbd6ef1cf649248e28325017935a64598f0d28265b3c7e992f71bba45bc4565279a5d25f62a09c8af1d4e072c07688b91fae01f42378329282649e40c691ef1ad24ddc6ab91b2ae3f472cb8f501f9f364b3c97a8fb4a523587cab0599198ea3cfcb624d6d9d4e2a8c6b6572d8fd231d464291359e7e44d2a27d98f289d460e8c1972d208a66427c3d13d18695d86bb092269f1b3a9c4589227092e3c52ad3cbf718163d9a7ebd62d11723f5cad388b71f1a3e1c9488d21203e5f9ca4a5291a52222e41948fd71f1a080c9be8f872c5a11bc03e95a7116e48b4c8f937f27fe4e14cbb981f2b354a46ad388b72522649c45788310d9a3e347c3962d11725d24237807d11664acc7c488ad274a3814a4e88b3248243fcbe980e52a213e36ad388b7324e22bc45a86cd25665f9e4599291115a52749985749a522569c5dc88b71fae31d4c938a8f274622bc45c93ab2df25ef4ca08add08de5d2478a88b5174a080cbf38b1b1176302cc9d96531f1a649c45799412b4e22dcba48f15116a22ec94897e731ae2c6c45c833515e22a3c9d58add24ae11bc03e96cf115a54f491585270d5a5c2474597109f1b3e3461a96f526464b14181830705fa3e6c07293ff269d5d265789927151e4eac457994115ba495c7eb88b908de4e8cb7c97bd1d8a4a44ad38bb917ee22c455298ad2e923ba4c858b1b201e5bc49749631174a2e8cbf398d71176302c459994115e262b456e995b18ea3c3495497ef186a607cc75906d260622b2c85cb1b1166569c5dc88b1324e2a3c9d193ab2df25ef457888af32822b7492b8aa5315a5d2480796f11d8a3ba494888b71fae31d4c8592911e1a569c5dc88b1324e2a3c9d193ab2df25ef457888af32822b7492b8aa5315a5d2480796f117ee49b47628ee92d9e3f5c63a94e52af630d476d995b2449642ebf388b5206a4aa461a8edab2833a9cca088b0a523569c5dc88b71fae31d4c938a8f274622bc45c8b1b2522649c4578b1b2b4e2ee445b8fd718ea2a3c9d18bf711723c8c56e807d231e45b419482c932165f447a28ba3206a3c5479a8ebf06a62a949a38c85107e45fcc5696531e7e5af49d596d32ab62bc492b983125d26434b158ecd231a3904abb88bb2fba1b844598c230f561ebc45685432b255f76b798c0b18294a4661a97d1206a3c541a988b1154a643c7538add278a642cb5e8ba315e23afcbdd917f2ca6556c76d92e9201f2a3c45793ab315a403aad3d5a72fa24a44ad388b52fba5f9ca14909111655f76948957b1165569ec9388af2522569c45992a98dae55ec95955a7ab4e4a4445992a92fba150c45657ddb24e22bc36b88b92566481c418990b065201f4bee91bd2e1a4ab4164846f28763efcbb59851017a351c6bd91bf21453c2ea2d94b8acdf2b74ae98fa72cdd569e94895a711720ca445982c9255219f445688b91e4611bc03e8f0b0a865812ad3d2910dae649c4578831103255ec45952259fae58c4912529191720ca461a8fd718ea649c54793a3115e2fdc03e846f2522569cbf3993921b222d45d182012f8e2c6cc8c88b115463fac8328f1523d264545dd8ebf31aa55fc0b9965d15e25ef48a381d32ca662b4bab8add1a8e02f49cf955b325e58d4ae98d672d2255cc642960f2e556356be395a731aa22e403e8fd708de0ca4ad390d92f8e5f9c45a991911620d4c7828daf17462c6cc9388af151e4e8c7f58aa323d23afc78a8bbb322a4194948925b0926123c61a8c752f7a4874b298add273e556ca2498ad038e64bca2b92e91db56466be39927115e22e445992910652569c92d8493091e5f9c45a883100fa11bc86c8ea732323a9c45c97c71166569c948832924b611bc03e957f115a56940e98d47017a547c7cf5919b2323534bbd8aa506a63c14a4c8dab2566206c2e185c90b8e55ac8548fc7211e4dbc30394451c4a388c45688bb0a4e5d3c7098f769a9b3f5cad397e717465f1c58d9927151e4e8c7538add231e45b475f88b932720804237807d06524364948925b091e124cc8c8fd1276a626ca8a9653273e30d463a8bf7315a64bccac94b71e7e3534a5098f715e258d4ab98c852e55353645c83292522569c03e846f21b2496cbe3848f1d4e124cc8c993904023f449da8f3f190a3f5c45c95a73272080494797e717465f1c58d9927151e4e8c56e918f31365454b298a15315a) (ReplayFast.packedGroup 6 0x64b4458867d211e54a430c86d511663f5c45d9597292622b2a94c6cd116e22bc896952917ea4c54a0690b8aa532c6c54893a315ba463c23286cd325a2a8cc5695c92186594c83b956b2e422eec7eb99872a5222b4ab58b1b08ca1b34c968a152e422eec54893a315ba463c55198ad2b92430cb29998715e23f0c23298710d9a64b445886d52ad622cc6ec9445273232142ca853d17762c6cb9080a5334a22bc0e580ed116e413ca6c8ba325d265345fa8a9127462b748c78aa3315a57248619653330e5bac61a867d288a3f5c45d8c0b208a149cacb927f201a19448794fc3960a3f0c8cc9573144a3f627e1cc852dd630d47eb90e32c3e558281fc8b5174a489caf791d9065a478401e83fb32362b745fa8aa323fe42f481f9881315a3544bdd80792b92574cb2993b524ae3f0c9cf94b72c6a6564ab98d55200a438cac58c85252135d645783fb007a35d2a94cf672a5244aa879d71d2ac1536645780ed03960cb41fd90bd29b23604879504f814a375acd2c8af225a22ccc388dd90daa511436688b7014a03b40e5846522060d4c01999a500f2615c8f781bb03663bc47229391042e0c9482794710772628c45659a58d9a2eec457803d174655ac58d846530e200ccc9688b31bb21b54a2288b12e424ba456e8a912746463c55198ad2b9241dc86199a5006e44b4a0f8af11fae0d4c6be812702522adcbab976f2ab6562caf58bbb116e5bac61a8b1b1fae0b4c75d949703ea0e3c5fa966f18ea4664a2d90e328fa587c9a855eb9c8a58ecaf54d7d915e61c48968d7d02462adc01980372b8a4a845fa8fb506a600f45d18a9127462b748c7956b1166376436a94450d9a2eec45b8af116363f5c4588aa30cfa62b4c4d8c85330239c48619077334a5dbcb7892e92b16416c6bb81b925b6588c6f794691175416eb758c351fae543cb1590e32c3e55826bec8af006e5714019956b1166376436a9445039611941a98d7d1c9207d4a538e452c7657ac4585471a38a51c2c96c8b706a660aaaf5ce512bd6448caac8e7b293237bcc965871a83e1194459835322861b3436a86db116e51149f3982b1161450e45780ed0396119445a922722860cb4c38803d07f655fc85e8d6120b655bab75d6eb08f659d445b8f232e7a22bc88181cb2ad6584cab78d8311663f5c45d97071159360e45a832d007a08ec88f91feac2722cc7eb88bb0ea65264abf97b6add75cf423288b306a6448cabf96eb11663f5c45d970711595baeb759142a7cf4f9c4595675acea22d44598fd711765c1c45656759e465cf445780ed039611944598fd706a60cb48f0803d07f622c485e867d108659d499f992b2c26406cc4080791f6a360c72a8fd525ea3a44839862d26b95cf6b9e88b70dc20d4c7eb846532fe22b437088b30a8640bcbd8867f0fae50ec7a586050cd219c489194993292487c45d94cf30e6574471b98a8ae7b5cf479188b308ca3f5c1a988ad0a8640bcbd8867f1f7e50ec7a586050cd2448ca48949911761d4cb8387d521da61fccc592d9275a3f9c767964b318e0d4c7918465116655ac456867f0a863d2c89194991fae22ec3a997172f6240bc30294912ba23e4460590452e0e2e94b9e991b16362b748b4918f1f7e662ca1d866921da61fc3ea92d91d9e592cb768a8f2756430cb29939f1e4e31d4aa88af12eae1f043d293631166487cac953639776556cb48927f231a41249b193fd1fae22ec8228c0b174a2c6c7918add22d2463c54793ab2186594cab58af12eae54f4cac927f17764ba4b158c151d4a59b4ab99635315a4ccc55258c7b18e388ccb997c330ae48b4b74564b9fae150cae887c10a4e19fc11d964b2f066234956871726c63a8435b9041233661349238e9a9d9f3964c7d8ecf1c955cf64598fd7116a22ecb8388ac9e1749eca53506384d2418aa23c1cb1fae22ec8228c0b08ca2b7497d8bf51e4e516c720957728fa49fcb4896d124ae376cccd9446ab9b4e7ca5b92e92b9a5ae478552f5814a4d92a29d27f25215ba6b749452a8e3433c701582b916650d44578ea7225a106c90281cb305649ec9558913294e085ca389863071e0e1c97a973cab8f5f9c45d573d9d4e03b48ab99a108625cf2c15cea7286a22bc8969205039649ec95594a71de2085ca38982b070e35a2c15d82b2b8d35a6abf88bb0836522c45653f7a8b649fc64293f6a86b50d47538d6906a6478445a846526ee407ca0988bb208a3214ab58af1115e440c8568ba315ba2a449d1918f22e62c6c75f88b31e7e31d497293ab2eae5454b29939f2c7230d47ef912717ea48846db8db51b7256b4a9e99592d8a58ac6aa92e92ae62eec7899932a4433a9c45788b31ad211941a9956b26ee3f7c8938bf52c7230d48f08ba315ba2a449d1918f22e62c6c75f8a1527565454b29939f25ca2bc4bab9435116a407c6429103215a44b40e580ed1e7e31d49108fdf27fe4ddc45d88af1ad2440c753912d06a6119445991e1116a072c0768d2f25ea5cbc01b83f32d3e4b4c7298ea7039600dc881835308ca5984abf86050c0e448c96090872ab25b7c86780a7061622dc85f8d9b28e14b4e96990cf1c063e4c1dd8ffca4433ed49108e491f263edc23a847b294e5b2493d88b717725b4c4568a251e26556c964938b2d363552969c32525a602ea893c1cb01da01f497d8329272e55fcb304fdfac72)) (q (ReplayFast.packedGroup 6 0x302ca1f944124ae54f4c5e8e992ae56226974971caa3322c4293867f0d9a5464c4488431dee1654aae86af0d5a5314b7298a6a97b11940e580791176149c33f8d331a5652f49e98353220644b4076978527a246e40c691ef2afe5bbcb1181b31cf6375c924867f039652f48dc96ef0b2a5314839524991624924b2c80c1272200cca384dd78396394c9168e450066375aba8cef12ea239129e7c17703965f4aa5ec17329795a9e82296a6a257656489554539176302c8c1558bb31e562a9e1cfd7117641146058b1b065a0ca45d18bf525d25a449e19452a167391c45b97ed099a40a484f930721655a5e7789696b22719f48875911b222644c6ab9032b33f22b4293867d0a7e13847e599131aae579272ecd351a5a18c4319957f1cb952a623494a8a8e30c947789470a67b651c58d8ebf181655ac2938fd7208a2bc479f8c35077a3ed4bdd93b51caa594cc4d939f24ae3c9ca2d8e412aee51f493f96d132b2556ca9e8bbb27fa1f6cc215523b1e6072c7eb80ed225a548c45995b9267a4aaca0694972c75469e45791a711660294ccf93cf08ca0d4c5fa8329262a4824a1585f52c761864ae39122a79f22cc2328353285617d430c95c7224605dc0ba92ab244e22cc1a993cf08ca469c29e853f2ad617d4a1586192b8e448cb10903f2c2a31d458d8a9127466334c9296f92186594c79f8c85014a30d445781cb2b92510403c96cd17464e7ccac912b28b63904abb947d181649faccfc8b3234e3f5cccf967b293a422445d4d61ab9201e455188b3207e22bc0e588ad1ac2469ca1585f50c320294b66971f17462fd454893a32ad62bc47628b1b1d7e22cc81f8f4317765bac61a91a7332614f429f8a152df2430ca2e9653273e2894a1f9441152222bcca99990ae3f1194459835306524c5490488bb2c765f9c8914d6180f222cc07681cb08ca44b4c2b8d6123de56e4060971f006646f475d8e44b32357f4cc892e920f55726ae49881065a2e8caf788af01da072c232835310563e6c96797131c663ed401b90bd115a22cc33e88af01da072c232910306a656accbc839f1f6a550c6a881651e1e0d0419f968eab9322b4c40832d17462a449d1956b15e23b1458d8ebf1546119445780ed315a5724b7c90c32ca64e7c7eb903f1e8622ec822832917ea302c7938bbb2ab6206464294b32bde072cb758c351e7e450455c961b2d2249fca3e8e732e5a3904abb8c750d4e65e492687fb247a39649cc92851dde55fcaab8fdab1032a8caf78a91274655ac5788ec508ca2c6c1a988ad144a5b54c408eb73312430cb2991752e264502c40d6eb115a55ac459867d2bde40fc45781cb08ca3f5c1a998812b56387473e803700663ed496794631032494c9569087115a22ec29388b30cfa3d7c4898d572fbe3bc4a5698611ca23f2c8538e23212d421e8438f1929324dcc7aa91970636029405591a72a3d3876c408ba316362a449d18aa31572626cb7c90c32ca622ccab5867d2dd622b4ad58bbb2ab62bc451296d52c363b148ba939f2bde40fc45781cb08ca30d47eb83531e7e387472c94a1077e54f496788bb0a4e5ae44898d5727ee52b4aa98c751f965852b5ccfd711764114aad939f25d2302cb5c88b3190a03b423291032dd630d41a990870926628463a906b249a45bca6292852afe4d7cb0c979f17ea45c488858a1aab64e7cb758c351e7e6284b8d994c9c3b62045d18b1b15224e8c5518ab931365be48619653116655ac33e96eb115a56ac5dd955b15e23b148ba939f115e30d47eb8f3f2a1e65e463a971b1176302c822918328b63214720957728fa49fcb68994d17e95c4e45780ed03963e6c96797131f694506642956b116619f4af7903f08ca22bcb758c3516363f5c1a98f3f1e86206c40c8bbb3172210441e85bf1176302c822914129322214891957f2c4256e49f3908f23425bc49ab853d1c3a58547f68c752fea516cca68e4117ea3a34abb51419176149c33e8af101da072c2328fd7217645043198add25f6063cab7864d0cae195492b807f1fda40ec73896f1288e31d435387fb22d53c668918f1907694dce45688bb0a4e3f2c33e98af297e3b9471190a6ae3722ccb758c3516363cfc05295b9234e3214a235087a10e56e492d53f796363f5c16488bb18162fd48228f272d224fdacbccb1b15224e8c5518ab931365be48619653116655ac33e95ab1776556c5788ec522ea4e7caf7903f115e5bac61a8fd7105641ac9268c8522de5314942944526be2b7445d8c0b32f25c6c2708bf51ce2411479393732d224ba42c9927f21e56206459867d2bde40fc45780ed039611948818353007a0fec85e88ad2b5662040e5835331f63604415906b249a45bc942957f2add6206769827903fe3924aa1816502ce3c3c1a0833f219e498cb479123259e41acabf924d273157be45780ed0396440c1a988b5244e57bc196803d07f642f4c4080792946566411d816102be47fc6ba829f219d528e45795ef0396489c45a91e11162620403c807d2ad622cc33e8a9127462b748c7803d01da0fec85e8aa3174a40fc57884652dd630d458d83531e7e22dc5dc884329464cfc63a90cb328a406cc4d8fd52f76495cc9d95ab2ca6289c6058c852daa39c4c50503faad62bc445780ed03962a449d196eb186a2c6c7eb941f207e61c46ec88b32ad6119436686d5288a) (q (ReplayFast.packedGroup 6 0x22ec2938c0b16364e0cab58af1297a2a3c9d188af309e2b748c7988f2ca628549d590df24ae54f4a4d84652dd630d41a98f3f190a50fca208fd71dd2540445d85271226123c2498ea908ca01e433f8d2b06a65bac7eb832d06365dac9b293b71eaa569483a80c52afe181c3029619224653149b6949923fe52fc71199549dd322d45d18ee9296e1334c2894bd115e20c46058b1b151e50fca208fd72afe181c302944522465564c78906b293244c4711913f287252fac28d5a503a661445fa8a252b223c9c75c8e3124fe55ccc109560aa0322ec2938c0b297a22bc50a984f15ba244c754956b15e211949c18d2b16360d4cb758f3f190a2a3ca1f94411fae39f4774832d226e00d418d963b1eaa448ca80949903a63efca5f95a50a7a14fca228e210d5e388cc468bbb25662e9489f4ee99d5252f44578fd7116a20c47748bbb0d9a4a9a774cba3116a302ca5e88af142a613c56e956b15e24e0c33f8b1b2dd63cfc6428a8f287e510489f906b1dd222d4a5e88af288250fc5478c851e7e5bac58d93832ad62bc4754984f15ba28546058ba3227e41ac61a93a3231e623cb2993ab24ae54f445d9093255a119403c8fd703a63dbcabf86070c0a51146b295591cd6400a7b7c8b5297a22bca20943f151e321479f96eb16364e0cab58af11d52613c56e8a1518162e8c89f906b2746463cc4796532756495ca9e94b721be526c9ab846500f219fc61a90730a7a14fc7e495892eee2a947b798ad1cf64f0c05e8d6523de10c4977509397464ba4a5b88af116a20c4c278add16362a3c9d1918f2756437ca4d905f2262424c36a86db2eee51143f58e072b4a31d49f086710cd222147ab97d89dd3569483a853f288944fe9d1918f311e594c9d592572a7a437c61a8c752b9a55cc5128ec8a0af22d44189057227d3aa6ab58af12dd630d46428ea9297a123c2498b1b151e22ec6058ee927065d8456e8a152756495ca9e8bb9287e58c4ab98a251d913ba69c194bd151e4e8cbb08add231e623c7628b1b2ca63ba4a2088af142a4eac92b953d215e2ee4b7888b7287e3f5c5128eb91c625bfc93f947d229244d4b6c98c49d533aa49c1956b15e252f454793a32ec22b748c7988f1d8a2c6cb298ee9177222dc69583532dd63cfc64288af287e5104605972324ae54f48578a151a625bc45d29035274a3a4cb189573144a3b22749c8bb0fb6149c6058c352882395c7eb998f24fe51f48bc91492c3e44d4b1596d917ea5114749920f014a5334c2190209a6352f445788b7142a4e0cab58af1151e4e8cbb08add231e623c7628b1b2ca63ba4a208c0b2e46495ca9e90af11765afc7548bb92dd63cfc642943f1a624ba46c6957f218a2f3c5e896711fe21cfcc3e88852a12545a862d3a3231e623cb29955b181630d47eb998f24fe45e4b0f9645218a57ca6c6c3531816544c23296eb186a3cfca208fd72c32448cac096a908f62fd46ab99592a0249fc0e3917928ae3632c62d027318a549c40894c51bfd5c8e54793aa9d5322dca5e88af116a4e943668ba32ec22b745dc956b15e2119433f96eb186a2c6c1a98c85151e3f5c78a92b3154a403cc5692e91d5255fca2291231c463a62754cfd717722c6c9c194bd151e4e8cbb08add231e623cb298ba32ab622dc45a90351d8a3ba4ac5998f115e3c5445886cd25664e944188e572cb2569483981d30a7a3aa47e4963518ea55cca2d9723226a59148f24e99a9326522695d6eb186a0d4c79f8c85297a2a3c9d188af1a563f5c74c957f2ad62bc476293ab2df25ef4c4b807902ee05d49bf92ab116a2e8c45b8bb92ec23ba495e90352ab6627c974998f2b164954249848f08620c2c17c95a51e2a074cbb588b1017a356c69d941d2ea2363c8ab5255916a40d4a5e88af2882395c7eb88bb1816149c3ed927f22f2587cb158bf5241e610cc3e92549d333f5c74c88bb0a4e54dc7af82d51aae0bccc9a823b26fe4b4445b97611ca2615c4708465211a0394a5f8191284e1abca629229210659f2c9ad53705e6355c7af8e99117652f44578e57116a20c403c908d326a41e46de8dbb1b7e39349b78dd31de23d3c0e99856a0f30d4c74c958117ea302ca208ba3163652f454793a3190a3cfc45d8fd72a6e0b54ab58af11d8a3afc9c188b522324234c9a8add231e623cb29939f1e4e11ecb0c80790a4e19fca0f96eb186a405483c86070c0a51149d592572a7a656493f947d22f24524b0f91352e5a470445b8bbb25564ba4c2b962b038e0744a2b50798c6e41e40de9950a02b302ca208ba3297a2a3c9d18af11d8a3afc8c7988f2ca64e7c79388af0a7a4eac92b953d32b249fca3e9149311a44d2c9ad4bd243a22baa9bd4f31d33507cb758c3516360d4c64294bd151e22bcc27830b05f22b749c1807908ca55acb0c93ab22462bc492b94992a7a3a6445d94bd115e613c1858fd70476540445b81d31f7e6524ad2853f2a6d3a6645a8ba325663a6458d94bd151e4e8c457984f15ba463c9d595152ca652dc86f949b1176149c605848f092651047eb81d3038e3efcad294570a7a14fca298fc9288a31d4711945b326a44d45dd90149d33359405e57358cfe5cd2ad4c67f1fae5b64a6295eca97b52f4456513598ea44d2a5ecfd7117652f4a3595a8a97b19fca5e8ea72ec222c473291a6a4f35bc493c54eb9cae53acccc8b1b186a) (ReplayFast.packedGroup 6 0x65c4937831b1b4e124c24794952afa3694a0e926300725da2a7ec49711765b6419a8463040653f424b88bb2db2118c366882b249a0d4ccbb54fda9fa4764c3c9133115e3f94a939207299d65de45d9133299d525624b96eb05920cd423183fb292a65dc457995d2a4e1fa4a258f1504ba22c4905831b1eaa533aa25d4fd23b2125c45794950fd2549ccbb8463117644cca67595db2ee657460588bb16360fec4578f8d15ba2a3c9d1918f0926123c24b94bd066a01f41649971289655aca168aa531365454b298af124ae437c4588c7532ee0fc4b758c3508c640d479a825d190a4ab48998f3f303e482c18d8da72b5a62b4a9e9635293655cc8af97d92c622ee438b8721115a6524c6d9909251a418acaecba529fa22ec16483351816125c1fd88af1f1a55aca168aa5116231d4249848f297a01f4cb8944b15e22b7454783f12dd62c6c2318f3f303e482ca87831b1b4e56b464293a3231e626ca8a965324ae54f4a5b90df273e30d4bec995d2009533e45d88ad0cfe53148b794cf1ced512e832944b116153f69138497283e08fc18582452c764bec4579745116253f412d8fa528765e3cb7588bb06a611948f0832d297a3f5cabf86070c0a448ca4c90971a4a349c16a97511e1222b429f94c51dca38bc45b841b04765e2c7aa94bf21324eb471194890f5263c407883a92192659abc7d517115953f611d8bb91636489c56e941f092e55ac11f82452c764bec45797451b9e2a9454793a3066a01f41649971091e124ca5e88b12896626ca8a965332762bc492b830b08c6080c64283531176302ca7e9027105a1ff4bc780e530de0e8cc6c8f02af1f22eca0f937f1c9e5ceaa7ec3531e7e489c56e8ba52dd630d4a5e8b1b08c6080c63a94fd2a1e49e4c569830a72b22d41f4902aab872b74c9795c2a8ab0dbc20a94551e8e22caa2ad455115d4c460c0817f01715f4e6918d211a3e06040bf97d2ad1305d40bb96b6afcf5bac1a984652416478419694bd2a2e074cbf3817502ee5f7cb1d937f2d6e5a2472981f92622124c247916f116e549cc0f8e492aea4e540c0992aafcf22ec1a984651d4e52f47eb912329325f9cbc788bb2dd655ac9f0951703a60d4c232920b23c20cb47538c35297a3f5c7178c8522de381cc579527292a475c55292a320b95e3ebc780eb03723e72bc7c8bb0a4e22dc20d823b1da65e3c7aa94bf275a522c9978eaea12f11941a9957f2246526430286072416478445688bb06a65bac1968fd70a4e14fca628ee51ca6391407b8e2f116e106c11d9489212e3d5479b92d0a91352f49d68e23076263c4c9f8fb49c5f38bc45d520ba3c252f47eb80a30142482ca4488ad0146028490580a52f96028c050920b1fae3a64cba57cb916e106c11d804705465f2cb6082ff05f65e849ba54899f6a522420d88b71d326474cb15489915a028c050920b1fae52247dc97af01e20ec499a83b2af5f22b405180a124160294a5e8fd71c9265d445d8d5730aa138caa28e5101ca3ea4b6c97769f73522405180a1241652f445b8fb92f5e03ac078975326da085c1d8536d81d622dc11d88ad0146028490580a523c20cb4753922d1ca265d4b1d91232c32510433f847b091e0bfc83a97b126da3c3c9e39029015647fc83597ecaf5f5bac45b823b01460284905832d297a5e3c72482ff05f6085489b97af01ee0ec27dcc8b70476028c050920b303e64acbc780e505f644dc9164e99915a029423288bb30aa19fcb2c94cf917655fc30386052246533c74c5335a75a3a62aa2d37f2d11522645680a508ca4dd280bd47d2f26438acb1c8bb2d9e3f5c7868fd31bba50d49569963116a52f4a3590172912607c7249545266a3ee42928fd72e121e04c5888acb2eb65d44568ddd25ee531499859759fae65d4b678fd2add73f5cb75957b23a24242a74c46929d15a268f19688a97b22b4a5e984f9fae3c34b679331293a3f4a754c8b1243647caa5ed6eb297a22bc03c8ea9309e22ecca0832d1a562e94a2092d124b6615c45d85270cfe3f5ca8b90752afe181c302908d31e2531471194bea8830d4c0518d57226e5e82c2bc2d305aa074c33598572fa534aeab594bd151e4e8c75496eb3282289475b96f92f7a2bc47628b1b2ca645d48248d2b309e525c5fa8c0b186a3cfc6429441273e3c9c50a8a25181622ec9c194bd151e50fca208fd72bfa52dcac8927f28fa45e48a4961f226a3554b15957325d23b245dd8add1d4e624aa4bc2c90652525c8f597aeb2832c6ca5e8a8f274655ac5788ec517463afc45a96eb1a56613c9c18c3506a63214457994115ba463c9d5988f24ae594ca9e939f296e62fcabf86070c0a5aa4ac095591f7e2fd480a56a9a97a22bcca09857309e3aa423280791a560d4cabf86070c0a586489196a9259a359423d8d571de203048e580bd1a6e39f482b925906620bc4a178f0eb17f2c6ca5e88af32822b745478a152756495ca9e93a3231e623cb298c0b0cfe30d4a2098bf20e6537429e853f17ea5644793927f28fa452489a906b2c2a5624a6286cd154a5b1c5dd94eaa02b14fc80a584f9d5255ac578846500f24e0c33f8d2b16360d4cb758f3f190a52f44578a8f287e5104489984f15ba28546058ee9014a028c47295b92cc241d47df97b12ef635946ac860530ae02dcba88e7d1ca644dc988968517460e545dd913e9dd3))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c127840d299260dcbff4f4da4a222dc4568d351a663b4c1278ef91162125c4598f4d2fbe103410a8ead1f6263d4bb24f4d892e494445b8d35049e34cc76982151e9a34f4c36511b916622c40b9867d2afe0cb445692430a4e13a4052911b2d1200d4b4652519df222cc8fa98931171461658d8ba31df22a8c8f48ebf273e47d45fa88b9116265c461a8d2f1a6a49a46ed8bb92ec25b4caad8add230a495ca2d8c0b232249fca3e8bb9174622d46ed8e5b29ea587cb1586cd24a2655a77cc363081e3be4cce825504ae0d8c24b97631de25e8277ccef91b3240b2cced99d2b1e0d8c6429971186a34bc69a92691a662bc4b13999d2b1e47d49e28e5b11663a0c45792bf05a6473c45685271ebe372495e84dd065a4c5cb4680352fbd4afe74188af2b1e103c1b193c532e2125c4598e03293222b495f8e5b0cfe38bca669949275a38bc19688b5274a51141de948aa99b0c5405294cd1cbe5d92b13cc752ada50d49fd960f151e302c8fa8bf51bb62ee458d8ba327463b1475f917f1e4e516c8c88ea715ba463c9e28d2f257a589cc4796532da649fca3e94f52c3e58ac974953d2756495a7afcea72b1e302c6978d3524d247d45fa8add151e4e8c8c78b1b333a4f14b6c88ad275664ec79395152ca62bc492b88b30a4e1f6c16991cf1ebe34cca908c8532e230d472d84972c4e54f4936927f28fa39cc8c89267065a4c5cbef8e4d23f200d481496faa4cf302c6978d3524d22c6c7538add151e4e8c8c788af142a4eaca8a965323ea2fd457892572c4e54f4936927f28fa22cc33f85270fb62ee464293c51bb634cc45a8ba3274a1b3497494452c5649d4b0f967325f246bc8d492672f221e44ab99313154a5552b7dd6fb2d8e5a32741c4971d056676ac78363278a34cc24b88b3049e3d1ccce88af23fa50d493d92051de24afc70188ad2932149ca5f87190e12615474380a5305d563e9e29353116d65c6459913d115e4f14cb88d9f2d5565c6cb88df1092e22cc4588363115a1f54921958f116e40a412782151b2a3ab417e8da3291655fca795971a78a593420688b6ac9b44f445787d32c994dae6f8936aa3eb0d4c8fa88af039601f419488b332e222b433f96bd014a418429388baa0c341847bc56bd865201f48fa88af0396351ccb8d1f5115e072c9d79971116a1b3403e8469116652f419496bd117622b405c8e7d2fd622ec3ed8527116a1b347eb882b291e494c3b887790f0643e48e687072e765d02bf5d4352fd622c4a8c91cb0ac6612ac16c469305a4a847c056bdad7a2c6ccb88ba323ea2a449d18af11d8a3afc5128eb72df25ef4b29939f115a029445788b5206a321445993af2dd630d4a5e8fd71176302c3ed94cd2486589c4588aa51d4e481497296d515ba54849169635325e55cca5b900528a6513ca3e8e731c8259ccb0f9315243147d69d79971116a11a47eb88b306a622b433f93a523ea59649d78fd708d265c445a88b3115a4e941a98d2323ea4af403e974511623a9c9fe88b3275e65c445a98350d9a0d4c69188ad2ad640d458d8ba315e22894c908ec51d7e3f5c95e96272e8a373cc479653273e2a944588469142a5874a5b94531d4e2b7445d87db0a4e302c4188c8500fa5bac61a94bd05920ca4b1d8e9d11664ebcb7594bd05920ca492d841b2986092cb5284311af13a765dc92e9289e51f473991350d4e5484720967303f6587c17396450f525e4493395730ee23a74aaa53fda2465694ae381d32e8e064aba2c8b3275e65c445a86cd2e89348e1a98b1b32e22e8c45993af2ad62bc451299211d8a3afc45a8d2d1a5e4a3cc0b88311fae4af43669035190a5bac61a8d231cfa00dc9298a8f0e623adc9fe96f92f7a594c9cf8f131e6a4874552870d142a2b7480793a11d624a6c5dc94b7304a562cbc990e3235a5f14ab04d23b2e222d445988ad274a4ebc33f807d08d23f5c1948d23014a22ec8fa95ed287a074cc3d4d2380fa0ca4459976b32e222d445693a5275e11a47eb91f52b4960d6c1a88b3115a0d4c0518e4d00fa11a49d78fd706525dacad291f5916655fca229123293238bac1acb1b32e22e8cc1a8af1144a64847628ebf23ea31d46918d21275e22d43669035190a22ccb758c351fae0b2473e80331a7600c44578a8f22fa3e3495e88311d6e3c548988add2c4e494cb7c951524ae2a94386965322f654f450a8bb92ab64ba4aaa998f2b165ee4a2d9791202e44d28fad3af32e222d44158e4d0d9a49344568d1f916641acbbb5835859205ccc1a597191664ebcb7582c932e2347c6908d2323ea6262cb8d97123eb4ebc45991f529fa3f5acb8c8b332e2369c458884327ca394cb8088baa3eb22cc9d799711b4e22c48fa942d115d65c603e846911664ebca5e8fd705920ca411f824527ca124c247830b32e208fc12293e5275e3f5ca7e88b2b2e3080ccb88353292a55f46d2941d27995ee651288ad2ae65ee4c6953afa75e367c45888ad09d237c4c4553af915a0b2424b9411065222cc234807d22164ebca4c914b2dba22ecabf81770cfe44cc293987d313a5fc405294cd3252392cc2186ad3191369e1648da71b3e125c1b19411319e4abc69497fc9b4f369cb758fd70592482ca7e926e9a5307e445b836f1a52348c24b8ef1312a380c45693ad293265226d3d6eb297a3f5c03e846905920cb410183532416) (ReplayFast.packedGroup 6 0x302c58d92b711663e1c5dd8fcd17ea2b74578920f144a44bc92b8aa331be6484bdd9653065a2e8caad969124fe39fc83b8f272bca4c84bdb8c3528fa39cc1988333092e355c127954b27c239ec293942330fa62bc20683630cfa4b647bb8ba3116a2c6c6e58f691bce5c448de953d08ca3cfc7c092e92e3a4fd27bbceef1eee58a49d693f91a8a53fca4593451c9236b4213843500f23bd486752d9916a22ecc3e852725b2426493a93b90d3a5a82930d4ab295a3bbca5f96a1264a498493b84db1c424f2c8748eed086a38ac6f555499f3620c4b089549115d579645d88b3315e149c95b824f092e3e2c907867d2bca52fc85384972afe3c6a853cfcb1dca429c93a97b729a2387c71084db264a498493b80a51dda599c84f4fcd9f164adc12788bb116619f424b82c9115a149caf28fcb1f9a136ca0182c9092e52647b55403b15e3b9493a957f1e913e2e24b88b905923e2ca4c8f6a9f174adc45c88ad117622ccc578497049e149c16495e51f9a136c7e5832908d201f486c8f492afe61f47c590992806525a907d2b7049e22ec24b88b3241e4d4c95b520f91720b2445685272bca3f342e2920f21763d22907c49706c6483a7e6c8b30cfa3f34c8894dca56f5d8456e92b7151e4e8c8c788af116e617c6cf8c3506c622ec8fa88b9208a2fd45dc8c0b15e2637c24b8b1b116622b451292431f0e1f6c29f853d1d6e2854a4c97bd24ae64ec701965327163c9c99099872a3649fcb20947d1d7239ccb8596d92d454ade856985e9f0f22ec4569243315e38bca62585f917622dc8fa88b930be4c5c24b8d9304860cb48c68f871be20c54990951b22353e1ec2f93172afe22cc33e9072a31b0294921585fb0be22ec45b91f51172624c459585faec2617c47d957f117622dc8fa88b9208a2fd46058bb9116a40d458d8add1546651c5d18ebf22fe3c9c1b18c85116619f457898df18ea3cfc8c68f87256e5c9c421945b07824b1c8c896f3116a5d8456e8aa31cfe22ec82288b718162bc4a838eef2c1a51f493f96d32ca6623c95c99972e21583679f8c85117641146058bb9116e22d481a976115ba2a8cca38ba31d7e45fc7938c7528b64644a7a86cd2c3e5834b1592b932ca505ab79ca912c424e8c97497bb2c56594cb0f8c1522e25bcca7a518d9e7e31d4bb088bb116e47d445c904517ea302c5dc88b5206a2c6c56e8aa3328e2e8c75f917f1e4e321457898df151e4e8cbdd96532da649fc8c6919123ba22ec8fa88b926d622d28eecc3528fa53d4b0f962b23ba4ba2c2fc8b5117622cc33e8497211a125c1b188bb116e47d445c985f0d9a210c6fa58df91762c6cc6f976115ba3be45518e7f1e9a0d64ab688af151e4e8c7f595152ca6119445b8d2f1a66583c63a8c852a8e4fec5789184b1bf1194c6f55c191621a0cae09600b1bf3d341ac98df320e65c47a688af278a5bc477c88b1116622b43418e8917ea2a8c54793a31fd647a458d90652df22894b6a96372ca645d460583591a5e34ccb078c75186a34d49348ddb15e24c2cb3b8a152f823b2ca4d915f1e4e5b44a2d927f28fa4fd4b0f8d5517460fa40ff8efea7eb31d49fa8c8529e9644605288e532213a2612784970592537481980a51d115bc6127835932e2125cb7882c928225a94bd056f19df22a8c4578a8f27463fac8f48b1b11624194b7c96f1205222b451296d52c6e594c8ba98b909b63a3cc0e8f4d049e4e5450a97c11b9a2eeccb88c0b1a5e34ccb078c75186a34d49348bf5330e3c9c93f945b28fa4fd4642840d1d3653d45d19888ade33be445884e911593a3e77c8aa3115e2a3c9d18feb23d22c6c45890652df22894b6a96372ca645d4c5c88b317763d341ac849732e2093c6978d332c1e31d461a8d3524d2376c72d8e4b1d1e103456e93c526025bc4a29945b190a46447d98bf50592504488596a533193ece5dd8c0b330e49f45dd8ddb1a6634d469794f52c3e58ac9748e9b17453d367a688b51f660b2445c86a724a23be44588e5b116622b43418fa110563654cb8849724a222dc6058d2f1a6a49a46ed8fb305922fd45dd8f4d17462c6c77c8a25225e2a8ccc495f115ba5454b29955b2da249fc69991e91d7e61d47938c3528fa39cc16982d5116a093ca908dcd303a4ae450a93bd25d23214b8e8363081a4644b39956b25f22bc48d798f92352634c7144d959b2a3d3445a882b11663be47d08f55115a3ecc16488b90d4e0b4c92888b7049e34cc69a8d2f092e103410a9197213a368ccb68e7b239e379481e4d959c963d5416488b905a622d445b824f1a6634d46978497081a465c6ca90291c1620548e7996f21cd37966f29068abe33d3445a88b31df222c472d8fb305924c84af8974705a60b5492888b7049e125c1b1840d31f13e8624b9251116e3ecc1648f4d1df222d416982d52642093c4588e5b11663e84af8974706c61034c7c5747915e19aca575699ad3222ba7d0d56b24a222dc1b18ef9081a3d3445a8fb31056085416488b90d4e0ef445888ad0a4e22cc34182c911724c846978e5b076a65b4a4c8435084e39ec9b992d921325d3c7d097471c963a14bb88e150c922004887887928113e8645888ad0d063e827d9c49724a222dc45988ad06c6103410a83bd291655fca794fa1a64a40f27a6cf4d092e65c47d0832d24a222dc92d80a31f66380c9e28d351a66)) (q (ReplayFast.packedGroup 6 0x49b4a5c55e5aad657929d7d89311655796af288b1275e23eca6d88b306c63b5445b8f4730553b56a6d95e5116222cc45d904523ea2fd47538c0b1636643c76a8ba31d7e2b7457891292ca64e7c7938c852d7e22d481a86cd06c64ebc0ba817711f644f461a8aa531be125c9a98ebd1e7e2ee4b6988af151e49fc95e883128fa39cc8c88d9f25d258acb0f967325f253d48d78c7523521a9cbc89635156e2ae49739067276a4d5497085f31cae1ab43988fef31fe441ab1ad8ad15ba22b4b1a87db0a4e55cca8d97109b3f2c6c80753afabca22c4a6d913d186a2c6cc878ed517463afc45a8ea715ba2a9457893af17ea367c45b8bb9206a44a4642917f2ca622ecb698c0b208a3d9c93f947d1ce642b479f91912d5657944588ea731be367c45b849716362a9476a94db227a30d49d78bf51772321445988bb208a302c56e8af12252594cb69927f28fa643c5d18ebf116a40d48bf8f671ce642b44578a8f29e6355cbb18ef1263a574c88c847b27b657ec1b182d52392553494396c92636393479f919108ca0e44b6c8f9d288a2854ac2900f2b8e4ba4513962b31a638a4b0f91592ce64be2b55cc7529ea587cb15900f25d142b6af290ad1161367eaf288b126a6536a89ec8b3227a367cb5588aea75f125c45993af247222dc1b8836f1e8e474ccc654dbabca22c47538497116622e419482c908d201f4456867f29b6028ca088df11e965152a6dc8b90592536cac6963aa9b722e49d788b72bca22c41278ea700fa11a41648329092e536ca428df1014251567df94489dab57944588ed52bca22c460588bb1d4e2b746e78aa515e2637c24b8b1b208a515445b931723ea367c6c988fb02ee2fd46428c352b7e0d8c4568a25115e2a3c2939921326e5b5450a97bb3276495caea98312ca63c9cbdc926d2e2a49fca3e8e732c3e59cc8ca92f9235e46a4a8d97112c8248d276ac8b91daa0b249d788b72eaa58ec9ef551b9176546cc21932126515156121849711663d1ca2a88af27e648b4bc3927b1de5579624b88bb2bca380cabf908c9c0757941b184972932380c16982d5256e093c20698f91f2e30d445d92b7241e3e2caf29499208e59345dd849715462b7473f8c851f9a2fd48228c0b15e2637c58d88af151e41949d198ad31365eecb1a992f20ee594ccc38f2724fe51f473993e71746570cb0f9673232a4be48d791a9151e2b745788b1b115a289450a97b91ff257cca508dd12349581e4598671211d4696b2091a4a7cf22ec7c590451f9a2fd46058b1b241e2a8c8238add1cfe4adcaf294992c9a2a3c9d188af20ca626c83b8f2731be2bc4bdd965317764f9c45998ad325e661c93f8f97186a51f47399635092e0d8c7018d57049e4c842068c85065a581c8639849333e23ecbef88ad006a14f49b29311142a5ee48cc961f2ce6465497c91af235259b4a0e83b532564eb4bc08dc52d453e5e6f893e6ac9b0d8c24b8e031aae4c8412788b3117619f4b2688431f2e39ec9a2828b30520c5c45a83331f8a55246f690e72e4e4a4c4574f978cfa3e5c27488aca08f2c6c578920f1546411c75594ab1e46125c95b824f2066355cc148ba31d7e3e2c913996f062e22ecaf2954905a60b549908c3511665c0c2fa8363081a3214a4c8fcd17ea4114605867d20b231d479f98f9115e2a3c9359065245e4e8cc568ee12d763fac4968ee70d461a7491d98c12dfa6114c0e939f32b244aca628a1524fe516c513947d23223b2cc1094f4a95757941b18497293252ac9908e02a95752ac4598f8b244e519c2fa92b7117657941b1840d115a524c4988f551f960d04b818885111a52647e6867d1bd2203441e8813102a50acb2f8f2d32023fb480e90eb1ee247dcaf38e472206507470f97392a7537a64598f8b11764adc45695e512623d54b8185f51e46489c1278363092e1034a4c8fcd241e19f46f48eef1ee24eb49a28e7b2dde3e5c92f90290d461aac99396bb2b8252cc7288ef1222a5dfca1954aba43a22ba6f4cde911595796af288aca0b35c0c82c55e5a56e093c20688b3092e0d8c7e68f8b117619f429395e526420b5416994ab244e17d4b81924f2a92508c30e861b0c3e4e3c3d198f924c952aeaf282d305aa4adc127840d092e0d8cc7c95e529560bdc61a8333256e22cc24b88bb30fa55fcb3588b52a922c6c9078aa315ba651c5d18ebf0c0e4c84c578527190a3f345fa8f8b208a302c57898df115e2a3c83293a31fd65eec92b9653273e3c9caac924b1c5e1a745dd90e72ab6285498796911e4262b4b20971124fe55ccae1947d2c3e39ccb399195230e46bc8d48a251c5152ae95b95e51166125c45d987d2afe59ac9078aa31aae0b4c16a93210a4e32141278fcd1f16302c57898df295652b43d387a30f421e94a5f971125fe125c95b824f081a0d8cc7c52ff915e2a3c97f93a31c4e3fac822871717762fd458d8add1cfe623cb298ba32ab6495ca9e95cb24fe2a3c45799471d7e4e7c79395d731be590445a88b32e0e20f44208c352a1251f45128a15295e39ccb6a91a518ea570c8d591a9247e3cfcabb91af1d66461aaa4c363092e5522b35cd57065a59ac715587d916622ec9f08e7b30fa57946ab9321315e149c95b824f081a125c1b18f8b241e19f493095e5256e0d8c24b832d116a5edc45988bb116a62bc36a916eaf6f552445d8f8b208a) (q (ReplayFast.packedGroup 6 0x66646968e3f0a9a6064a848a39109222148ad919f33023a7c9a486532ad65d3a696d5e5116a20ac45986db317652f46968e591b7a36ec6df88ad2fda40a4a5c8fd70d4e5134458841b1cda531451284cd24a639ac5528a153332393484294a51cb252e4af288b308365bacc56915b151e28dcb31981d240a03447d78ef1253a43bc8e254a5b30252949a493ad237637f2a87d50f2166460c9d68215251e5a4c8ad983125d2663c93f98bb2ac2587cb158bf51f2211a487b9189224539b645a84cd1b7636f436d8dbf1cda60549da82152165660658d8ba3289a643c75f8dcf11623a9c56e95152ca64e7c60595e51fae22ec8228bf51e4e64bccc092e92425492e6df8dbd22de22b2909cb1b289a373c4588ea715ba5454b298ba32ab657947eb88bb208a302c4598c8529725bac61a94bd17ea5a4493f95612c3e484cb15544d916a22cca268dbd1b7636fc92595e5116622d4a91944d11765264b5a92ad2e421b6c41e88410cfa20ac7eb90d10f9a1f2c3bc999f086241cc8478f111baa494c97d87f72aca199c7318fecb33f0ca4a5c88b32bca5bac456999f2b8e242c9409602a1a34ab4af2944d1b7636f4459867d1fae43446ea9072a49722bc92588aca55b5c8419495e5289a36ec45a86db1c9a36f4b5a92ad23aa22cca91847f29323f5c353882b297252f4abf85f51e9201f478894812bca22cc45a952308fe2bc42fa8add289a36fcb9893ab115a5ec45485731a4ae5ad441e88411fae2c6c3e687cb2e622c6c5d195e5116622d4a91847f15e251348b48ec51d7e47542fa8add231e5ad441e88411fae1f343e59043311e594cc5c8bbb2ab65c8423d84752afe3d24247945700fa11a445d904518163214b758c3525d24d5ca2795612c3e5914af9957320de074c0e58fbf1e4237542e19388a0df063c07780ed115e3c8426685c320dd5206a4090d121ce22bc73e936f295263cc0e58ed90616039c9b98217260e3ec2a2bc8b32bca52f4a879457038e53a2b90d44d1b7636fc6de88b3116a5c84bcf924b11595c86af296b5107a22cc45a952308fe21047eb97210f9a1f2c8218bf516362e8c57891691d8a3afc8ea8bbb0cfa526445d904518163214b758c3527c25be4bde96532ab662e479396792da249fca3e8e731c8654f4974962b2c3e3cfcb398e409c8711fc57888b324ae2b7494095c7115959e6af28fd70f961f3445994b9297a59e472199aaae43579445a944d0db63f5ca4088ad23425e7e5fa8c0b2bca3f5c45d904516362e8c459952308fe2bc48b48ec51d7e475454893ab2df25ef4b2998b91e4e2eecaad88af08ea11ec48d8c8529725bac61a94bd2afe17d456e92572d2249fca3e8e731e7e440c23280ed1c8260acbcf96732e425a1a9f0d965115a171c9f0544dabca22cc45a906b289a5a8c459853d11595a8eb51903f2c2937166e28dc31fc15ad6af288b52d6a417ab01d4b911665794b758329059263cc94e56b5ad6a579445a8dbb0fd6347c45656b5abca22d4415881ea0bf20ac82f87eb2d694756af291d51169548eaf288b523aa548aaf0c8ad298a490a8bcc8b32bca5bac61a8f3f22f1548ea9188b52bc25794456906b2c05548e1a984652246548caf288b3116a2c6cb3f965317464bac8b68ebf273e0d4c23291232afe55ac33e8f3f17763f5c45d904518161a9c64294b92dd630d4a5e8bf51e4e666c58d835308ca448cab58af115ba34fcaf288b306a61194891962122d252e4a5e8feb1b425d7c697928f142a28947604d3fa4ae54f4582817d1a7d666e974995924fe51f47398e412ce6587cb158bcf17a2666c9ce96792a1e1d2c7da87a70a3e03ac96d8e7b2dde39746fb864b0ca622347f698029a7f5884af288b31a7e22b28b6d16d1ada2b72bd8d7b11165469e75391a69d3322ccbdc944caa4722b403e88b32bca52e469f9523115d59fe97588b511665794b3f8ea732ca430ab3fcadd2a2a4eac548906b115a5ec6ac497b92f614bae8b492eb231e59fc55154b9917622b4af28fd7297222dcb6c8e99115e072c45994bd206a029429f853d298a3f247288fe5105622d419698cb26fe5f54c495035916e3a6481a941f0d9a450a81ac8b3116e52e4af2867f1fae5b6483986050c0e5b7a74cd4b9116e5794c6288baaf7314fc29e96a2aaab2bc456e95552f7152e645995e51e7e0d4c642976108ca31d4ab58af115ba22dc7eb8b1b144a64848c794b91d3240d2a5cd12329323e1c4588aa5297249b450a961ca06b2ee445b88b5206a2c6cab58af1144a64847628ba31d7e45fcaf286cd2ec22b748c788ad190a31d48fa8bf511665bac61a8fd71176302c82287db2e323c9ca1a945b257a44d4a3e927f2da6594cc4796252ee93a664598353116e57947eb8e99115a5d8445988bb0a4e22dc3ed95e51fae4114605817502ee4dfc1a998fb065a289423291f517ea5bac61a94bd16365adc1a998fb11665794196957f08ca22dc249848f2b4a074caba992b01da5f4c45797e7285a22c2b5bd6b72a3600d488d8a152fa64d947d48d2f019e3504947984b23e22a9463a8add22d2463c54793ab2a2a594c86f993d29363c9ca2d8c852ad63cfcc698e4122be55dcac8927ca9732a94ccc58c59fae5b6445698c5116549b6af28fd71176411460588b723ea2fd4bb08add11665bac61a8b1b32765454793965328b6) (ReplayFast.packedGroup 6 0xcb492d82d330923f5c11d88bb244622b4a56904518162fd45129921243a2b748c7916d209230d458d8e6f29363c9cc5e83532ad61194a898af12eca371401e83fb039603b47859553116228549b2941d074607fca6c95891fba5904b88962ea9b3285490e956b15e22b7445995e5289a2894a5e8b1b152253647ec95ce9b8b4874ab58b1b1b8945fe5d2917f116657947eb88bb312657947eb94b9289a22ccb7588bb2db22e94c8d832d24b641146058a253242487456e918f115a30d458d956b15e23214bce98e32a2a495c4578a8f2ca64e7c50a8f2727166564b5391792c3e3554aaa8aa52f72490a8bfcbbb2f3a5454b29955b2da25a9cab58af124ae3214af28fd71176411460594b9289a41245d2991b22fe3c9c45996eb186a08eca5e8b1b22f2587cb1592e92a7a2c1458394a11fee06d4cb3948d2055481e45995e52dd652e4a26832d04760c5c1458fd711765b6491188ad295a52f490387eb1f92539cad494c50c0e149433f94d1210652640678da0b1c70b4c16a98e329715e7616982d5297228948978eb7151e638e90298e29b8b2854aaa4f0b9e1652e2bb2d5e5116655ac1a9944d29720cb47eb823b1176488c45694ad154a2a8c8f097651166106c45685271f96172c2e28dc52f3a5624bdc94993212420cb45975f25195d96bb2906b2f71440ea2683fb22060d4c1968465039603b4719957532554876af294b9289a08ec4598ea7116252f490e95c8a89b52e445995e5115a19fca268ea7116239948d3544d915a5134af288b32ad6659456e8e7f151e4e8c8c78a151fae22ec8228c0b1636430cb298ec520ee2bc492b8bbb1e7e31d46428ba32dd630d4512938b24f2376c6e898052c8244fa73fce7f32ca2b74b618bf5144a64848c796909cff659456e88b3115a19fc7628bbb2bca51341a98f3f18ea32145d194b92dd630d4a5e8b1b154639fc86190772ca6556c98081cb2d22511c5fa957f065201f4a06992330594c065128b1b15ba2a8c4578a8f26025b5458d95e511665134cb28add1cfe430cb298ec520ee2e8cca38ebf2ad62bc45dd8f3f18ea3214b758c351fae22ec60590452b9a656c93c5965b2ca2894a5c841b06a63adc547912d240a49ec9558ef11c8a085cc3199a1251e28547605691abca3f5c45d9045181655ac5788ec51776513463a88b3190a2e8ca5c96eb186a2c6c861907724ae594c793955b28b65a449d54f13ad4e51f29d5d3ab2d4f5a9c45d4ec591765794a2688b3116a3b14a1a88b110861b341a994b9297a3f5c232867d1e26518c90097131f6a4474c898e550e32139c38f85931c0e3bbc7728f709d8b3b14af288b50d9a22cca5c8fd710624af445d96f91162582c421867d1dde3c549908ded24a616bc88e87190e3e3dc278ad5e5116655ac45d96f911623c541a98fd728f63e1ab7ccf1511765134af288b32df255ac762912d15ba47d45fa94b928620d4c63a8c8517465baca5e8fd7240a49eca538ef12d2e085c456947b1ad245a499e8f8715493c56af288b3116a3b1441886cd29723f5c78a913111621c3493d94a724a6394c26685b3288a62d484756f9abca22d44188ea71e2622c2762c8bb2ad62bc476253aba8fa44d2762cb1b17462a3c9d18ec51d7e5794459944d1fae4eacb7c90c32ca64e7c82291f517ea31d464296eb186a302c793945b226a51f493f9959201f22bcaf28b1b116650b490e8aa515ba403aa26d5e51fae22eca268bbb2db222cc45a882b0d9a4934c2a94b92bca22cc45a8fd7117651345dd96d9321e20ac366924d1c8e3b9438c871f0e1e3dc47438777239a22b2c2ac8ad298a6152a26d44d03a622cc68f8605316a423a68fd5e5116a643c68f88aca89b51344588ea7305622cc4578dcf2972106c9788e510fd618142c190b71cf64c5403e8469065252e49f2922d1a8e6634a748d85086210ec96d52f1abca22d4c878d1f11596636a5c88b32bca52f47248215077a65b29f2d4b911665794b7593e51a426632c15d44d1162373cb61d4b9262a5b0a6e7cba3163651346e788b11d4e2b74af28fd7116a22ecc1595152ca6556c978990f297222cc20d8aa5208a302c64296eb186a52f45fa8f271e7e0d4cab58af124ae5a4493f947d1ce63904b39961f2b862e8c45a8ab71572605497293b526d222bc72d971d2a3a655aae1d5c324f6529c7298ebb042e51141c3948b1159570e5d188af151e62b4ae1582b954a6662c87d44d1162643ca5c835308ca60aac87cb1b17465134c878ebf1b9e22c47538add154a57946dd8a1533325454b29939f116a1b6c4598dbf1b7a52e420d8fd71176411460586a710563214b758c35297a4044925957f115a2894b6f8bbb2ab6543c72c88b31b7e579445a86db117636f46dd96df177652f4a5c882b1fae1a9ca2688b1083622b473694c50a4e2894925957f099a494c80887cb154a2854ccc8ea71c763efca1d94e931763d548b8915b2dc64cb444695f8a2e32c6c5d1944d321e3afc6e788b11d4e2b74a8a9653273e302caf28fd7117641145fa8f271166396464294b92dd630d4c9791712ac255acb0f8af12b8562eea2688b11d4e492cabf95e5116636fc6de88ad298a3efca7488b510561b6cc5d96191b765fb44a0943b1fae13349298e3b103652f472c902911765b7c5dd94b90d4e106c7368527144a40443e58aa5142a)))) (q (q (ReplayFast.packedGroup 6 0x57947ca5139abca44e26eed5e51bb94bdeaf292f6a437579490d5331abca4cc2bdfd5e52f7d54beaf2952eb10b5794c4255b1abca56c28f9d5e523e551ceaf29472a7ab57949ea54b9abca5b3ac1dd5e53075459eaf29166a2ef57948bb51c3abca470abe7d5e52f9d3f3eaf28fceb1575794c55559dabca5672c32d5e530c9436eaf290daa11357948444ea3abca3a8a6e0d5e51b8153deaf294f6a93b5794a4e58d7abca635ab75d5e526614d6eaf2935aa70357949c05319abca4c62be6d5e52f993f4eaf28fd29e5757947955101abca4402c1cd5e530714c26af293089e1b579478655dfabca577aa35d5e528d547eeaf291faa5c757949715483abca520a845d08b2bcb22ccaf296eb2972513411d88ad28c250049f28493091e61bcb40833f2d9a0d4c90e81d3038e5694931957f2ae25864a46521d91665794b7594b9289a518490e96cd28024f941a9823b30de5a0419f849300fa0cb4a5e93871a8e4064b1d95332c3241446c5948cad9b5134a30986f00fa5b34a30944d2972500490e91f51e0a5d44784963b11665794b75823b30de5a047aa807d08d20b24456832d297a20b4a1d8039007a5b2cab590f10cfe02247ff94e911665794b7594b9289a22b433f943b007a39f44169461280247d478297511e123914727823b30de5a047aa88bb1fae074c7df95a51f8e3d3c29f8605264a6234a228ee51dde5ed2a74d4e9031e406472480ef1b16396c0fe90372ef24b52b66c8af03965b32b65d21d28c211a4a2696cb1d0a5ca2a1dc8b32bca5baca5c944d28c222b4a00986f1f4a56948fa8f051c8a393c11d96811eaa22ec03e82c9065a3f5c302943b0a7e5314c468ee51c423dc43d493389e0b47d4c379461289a52e4a00807d116622b401a8f052afe4f3c4578fa52b493c161a9944d28c222ccaf296eb297208ecc3796811eaa22ec03e8469059222b47eb8f052932149ca5f93ad289a00d4726986f28c222ccaf288ad1f4a569430394451c4262329d6c8af03965b328fad4b9289a518445995e52dd608ecc3796811eaa22ec90e91f508d20b2445694bd1fae05d41b58f052932149ca5f93ad32da4874a30846905920dac0ba8f05293257947eb944d11665baca5c823b30de5a047aa88bb115a348469296510a4e52fcc7988af1ca20cb4a5e8fcb26e65ddc6e18e2122762064ad98f9b27ad65b6458841b01ee65b46bf8ed31aa66632c37d461243a5134a5c9401116622b405280a3245a58ecc7988af0cfe61bc83a5461a8c24784052921d11665794a5c944d115a08ec19694bd08ca51044898493091e56e49059137116257249168fbf01ca4f647ce80ab223e47fc83597b0a8835134a2094b8a8c3478405180a128c21194a5c944d047622ccaf294bd241663ec45888bb231a355ca20913705fe48b4b1d80e51e0a64ac7d483a7074a601a8f0d4b9289a08ec45995e5297a478492d8bf5309147868f095c8b093612463a95e51fae52e4a2688b32dd622ec8228c0b144a648490e8add231e412461a8b1b142a3214ab58af122062a3c75b90772a2a437c807942d2ca6526c5528f272aaa516c8af91352da23c4ac24d44d065a52e445995e52dd6124cc24507797764874ab58af118ea57947eb88bb208a302c45996eb144a648456e918f115a30d458d8eb72a2a41dc92b96531e4e4e2ca2d99872755496e5fa925b2bca646c41594b9289a08ec19688b32dd6244c18d8f55190a22ec4568527225e358458d921d15ba22ccaf296eb297251345129921231e5454b298c851fae22ec8228c0b115a30d4c62906b177641dc50a97b11e4e22c455296a72bca22b483597b1154a22c450a8b1b2c3a55ac57856a7b30e5a9cab0961f233255ac89b8f0b2aa9358645781cb2d9a358403988af0396513401e88b32bca52e4a5e8fd7083649ec90291e32a8a391475d826504be477c0c0818701ce3c147248d712932011c06794bf2d821c6483e4d619ac222c2ae4d5c91161646ea5c944d04760cb445995e52dd6244c18d8f55225e57947eb94b9289a08ec45996eb117641146058ba532362c6c90e8add144a64848c795152ca64e7c79388ad0a4e32148248c35142a624c50a944d1636487456e8a253242463ca8a9653326e4782c49c8b131263f2c5dd955b2da25a9cab0961f2c564ba4b4c93bd1efa072cb9c8a39303a3a642b487551fba392c72c995eb26f57947eb88bb208a302ca268ba532364e7c7938c8511665baca5c9049186a2c6cc628bbb2ab65b44b5395612c3e58ac97499371166579445d94b9115a149ca5e8fd71f963a646e1988d1c4252fca4c993f20fd64de552961d2ad62bc2897d4b9289a08ec45995e52dd622ec4568527065a244c18d8f55144a44bcc9b8eb7154a2a3c5488fcb24f6481474c98cb253d496ea5c944d047622ccaf296eb17ea2894c90921d15ba463c824832d1fae2c6c92d954b309245fcaf294b9289a22ccb7588bb065a22b492d8a253242487456e918f16365e74a8a9653244622ccaf2944d065a3f5c45d88ad243a2b745128b1b2aa62854a5c88b32bca5baca26832d24b6638c4578a8f243a2b7458d979d144a52f4c9e981d2a0664bcbb296d4aaa75a6401e81cb2aa64ebc45688b120d656229d7ca151ef9488e9118bbb275e638c45793a5240e409a9d7d5e5275e3f5a911d5e511663214b7594b9289a) (q (ReplayFast.packedGroup 5 0x22d4237807d1062641c7d38e84a4df37c46ee984f06a24d6445788b31e8e22e4ab1962d245a093c937832900fa3d146d9846f115a65ac1e9952b2f1655fc0b895173046074ca9f8d6723655e2e6f88ddd309e4d6445788b31e8e22e475395632c5a48b4127926f07a64fa445a883106a20ca4bc5833f327236cc6f9846f2bf601f46c480ef070a5094bcb944904fe11e40e997892dee42a26c4c07d1b123c7a6d9cdf11bba3a9cc27956326b222bc4598f472c5a22e423795fb00fa0ca4456824f1b6658446ee984f049e4d6445788b31e8e22e4753962d32d6558c9168edd28f239f4165982331ae47ec9f488b5106e11bc03e88ad082a641c07d8fa7315655fc74258ab9bba22ccc55951725de5442b08cdf11bba3a9cc27956326b222bc4598f472c5a48b412788b906520c5ccb5846f2bf601f407d83512c2248c41c7837f07224df46c393ec9b6764e47a2978b04020dd41c38395284a5e5ca6a951104fe071ca8b8db32afe3cf47e8980e9b0f53540e38db29d0b3a146c3596b9be20f7ccb5975aa11337748fd88b31d4e22e403e83292112545c23981d32a225f94bfd977327663b74ace8e4901ea35bca075331916622b429e9330b09f22ccc2788aca6b34d6445c88bb28d6590c45653599d4e535aaefd5df26b1486e90d91f2a9ab53546ee54d7a9ae3772bc6d78d017a351c07595dca11730d46f8cdf1116537766ee88ad2116520c45d94b91166619473d8f0d2e6a60ec88093090cfe22e403e832928b222bc0e5966120e614fc89c846f11625f346c29654a90722cc7868ddd290645dc45d4ddd9bba0d44a2c88af211603b41f581cb11663c34b308f9911665164a1a88b123e622b478694b9293a3f4a7ccc8b906523e6403e93969bbb52e44598f0d1fae37747e992f722de22b2845c8b31e1a52e4456908b2062440445d5031915a22cc75388b11e1a40c489c88baa117422c45d88b31e1a5cd430b942aa8b351644565673ace6459abe6c8b31e1a52e4c1d97cd31ae621486c95172b62074cbf45459a8b242947ca88b500fa22ccb75853d0a7e02946f88329309e19fc78694b9270211bcb219839330651d4b0388310cd2635c7e998851a8e6034ab491db21b238f47aa91bd1ace3674724952f116e1b3498c925ca8b322ccb7590a5065201f429e853f1e1a52e4b21983931ae3f4ca2c4f9591663c34b9a88baa14b22e445d946b2c8537766ee8fd2ac8722cc90d96ea9b0f361c7d3964321495686916965f2afe56826cbc8b904020ef49be8d9707614fa67a393e89be337c47ca51c7a38e457cac88eccabcb5794b67584fabca613a754d5e51d515cd6af297349f2b) (ReplayFast.packedGroup 4 0x4a3c50a93a0af2b3774bb080eb2f2a6162c25d84f2ec222cc7eb8351115a22e4a6b88af08de3c34c13807d0652612c6af91b5301a351c05e94d527c6158c07780eb1f3642acadb928c9be322cc6f88e7d115a19fc4578f0d2972609c7eb88b9274a090c01c8fcb1ca24b8c9d390db2cbd3f2e45988ad0a4e3f2c4598fd71e1a103c8444fcb91623f2cbe753a5b09e22cc45688af116a4e9479597611bba613c45791c329ee2a9441b88ad144a2a3c6e08583215628549d097a72ced3cae79593d4a9ef613c45994f72bc158b6bb094d71171609e45988ad304e1a0c4588ddd014602847eb962d2f31609ebb09827117201f4b1695a0acbf22cc6ee9761117201f4196965f2a2e3e940e980352fca3b74a24590795ba5d8690d97609d53486c5dc584f916e486e459921b309e22ec4568fd728d63aa290dc8ad1bba486c45c846f00fa0ca4b1688b3320e072c9cd8fcf281a4414916980b1c8a3b74bf159079bba641c90d88b9065201f423788b3309e22c434188bb115e3a8cb2198d7220243649ad81d32eda5e3290dc8bb309e22cc45888ad28d6486ac27cddd309e558c9ac88af11663d1c45c926f1dba3934c6b8ea72afe4cc4af294729d4f3774753984f26b222bc4598f472c5a22e493782cb2eb6093cab1922d1dba51e473e982327d2))) (q (ReplayFast.packedGroup 3 0x3054b1888b929ae2a3c9d1918f2a2a64ecb299987238e569ca3e8e73115a5d8490d88b3211622e46058f0d304e01f41948bf70cfe660c6a394d501d603949349451270e5e448d48c85235e59ca9c3d827117201f49c3991eb3335d844598f0d117201f4ccc867d1abe5354847976129ae22baccccaa53331423ec1388b900fa0ca484797a9229e5daab16c46f1171612e45d984b309e22b43ed88b32c5a3c34456867f3306613c6ee97611fae22bcc1388b900fa0ca405c8df1006a34e469b88b5238653dc77e819f033611bc0c9584baec2377445c94d7151e11bc1948fd7144a0d44c2588b1154a03ec2078d972f2a) (q (ReplayFast.packedGroup 2 0x3c34a5c982700fa0ca433f96eb2bbe14fca8b81d3017a51cc1a880fb081e635c6cb95dd1e89613ebb088b3309e3c3445c807d320e11bca6b88af315a19f46af94d501ca22b49c391a12bbe5efc45a5907b20e612c45d962d333264bc90d58ad951e2a94c56521baec2641c90d8ea92116613c5fb97151816) (ReplayFast.packedGroup 1 0x117622b4bb0946b2c855d8658d97611172535cc2788af115a22cc6ee9817302a3f5c83288b11172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000000000080040010000000000000a0084000000420000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000000000080040010000000000000a0084000000420000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000000000080040010000000000000a0084000000420000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 58, 86, 91, 101, 103, 156, 170, 183, 230, 235, 250] 0x4000840000000000080040010000000000000a0084000000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
