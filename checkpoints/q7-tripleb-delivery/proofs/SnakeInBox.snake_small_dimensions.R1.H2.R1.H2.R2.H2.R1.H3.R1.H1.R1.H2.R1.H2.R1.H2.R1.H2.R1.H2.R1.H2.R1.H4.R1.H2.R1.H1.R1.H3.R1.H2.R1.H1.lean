import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe95cb252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xcdd94242)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf8dea25a)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a626c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdcdb2362)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1cc2a853)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x10fe18268)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5d64234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf0dda256)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4246)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b45288d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc658523e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xff5f725e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe35bf37c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17a2d4568a5)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114e22442)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 10 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x148860))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xed5d3254)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11718d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda19416825)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x132834)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfc5f13e0)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10e195) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe05b9370)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc4087f)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c436)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb9d6c236)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615f) (leaf 0xf4de2258)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a228448889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd9dac248)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10d613266)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a4728a9)) (.fork (leaf 0x11e23445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1025fd260)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5388)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394668c5)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x117e2826c)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21d439855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728e3)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122814)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x105e04406)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023c460881)) (.fork (leaf 0x1c629c51883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x16a25449815) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdf5b724c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee1cc33863)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x110e1a432)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb7d68236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x10f1fb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12c828)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd7da8248)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b44682d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1338b6)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c72869)) (.fork (leaf 0x19224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc7d8830e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1005f93f0)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14968b514))) (.fork (.fork (leaf 0x108159) (leaf 0x128820)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac5d8ab)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x1368bc)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x139842))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11a804)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11519b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123896)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce38c53867)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc4581300)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5a034)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12f8ae)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2dc4f897)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2043e)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbcd722e2)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12d8aa)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10e615266)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239464869)) (.fork (leaf 0x15623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcbd9031e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1622a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1035ff260)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17627c4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1f63b47586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xced96242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105603262)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023f478881)) (.fork (leaf 0x1c629451883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e82c)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12689c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20238440861)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x110619430)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb6d66234)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x10d1fb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf1ddc256)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16224447889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x124818)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b45288d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x13224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc758723e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf825e)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe45c124e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x108a0f) (leaf 0x115623444)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10f19b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d5254)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd2d9e33a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f871) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc357f2fc)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x111195) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12781e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be33c4f88f)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11361f26a)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdb5af24a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bd))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10de14266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x1161a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc638a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x11862926c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb0d5a2b2)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f63bc758ab)) (.fork (leaf 0x11218d) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x106e06262)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x102a03) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x85)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfbdf025c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdfdb824c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e440879)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x11161b434)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea39471865)) (.fork (leaf 0x1021e43b875) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1161fb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10ce12266)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1308b0)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe5dc4250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2ec5b8b3)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4d62234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2844f81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12b8a6)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee39c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11f80e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x6604c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfedf625e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe37a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee35c5b897)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc3585b) (leaf 0x128649276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbdd742e6)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c48821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1a233c2884f)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x134838)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x121892)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x1d22a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e00260)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129822)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac668cb)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13783e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xce595242)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1318b2)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1f61ec3985b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf95eb25a)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdd5b324a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf61cc2d853)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x110619268)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6565234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf15db256)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd65a5348)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xc6d8623e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xff5f73ec)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe3dc037e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11562326a)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb255d2b8)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d19b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd259d338)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1328b4)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f23c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4e01c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfcdf225c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10f195) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3345688d)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1358ba)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844f899) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10c15f) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a22c448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12581a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xa213c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10d613424)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a472869)) (.fork (leaf 0x13623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x1101a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x1025fd3f8)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc6250)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x117e2844e)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac738e3)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a824)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10f18d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x122894)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x106605262)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfb5ef3dc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdf5b736c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023c440871)) (leaf 0x1131b1)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11161b268)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea394718c5)) (.fork (leaf 0x106a0b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8569236)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16224446889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10c611266)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x130830)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x116e2626c)) (leaf 0x3b83f0700dd1b43504e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 3 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb4561234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4d81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd45a1246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de39c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfe5f525e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe2dbe24e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be35c4f897)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11462126a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbd5732e4)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a625449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xf61ac2d84b)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10e615428)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239454869)) (.fork (leaf 0x15626c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x121812)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1722a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff3fc)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1a233c668cb)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a452)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c728e3)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xcf597242)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x154878))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x105e04262)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13c848))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023e478881)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfadee25c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdedb624c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc32863)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a268)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf25dd256)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0x124898)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2944682d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x133836)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728a9)) (.fork (leaf 0x15224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc758730c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf83ee)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288))) (.fork (.fork (leaf 0x105159) (leaf 0xe45c1380)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac568ab)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13683c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x11219b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x123816)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x20220430841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12f82e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x114195) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3545a895)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x113e2026a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12d82a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13625449883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdbdb024a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10de14426)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23a472869)) (.fork (leaf 0x13623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcb58f240)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x15229c52889) (leaf 0x152874))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x102dfe3fa)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722644a889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe75c7250)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1de39c678c7)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x118629450)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc32855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb155b2b4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023e4748b9)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f63bc7586b)) (.fork (leaf 0x11318d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd159b244)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x107607262)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf03de)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b924c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f44087d)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10716d) (leaf 0x111e1c268)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e43a869) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb956b236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf45e1258)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16228448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd95ab248)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10ce12422)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1922a444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x120890)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1518f2))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x101dfc260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe65c5250)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x11762744c)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5563234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e25c4781f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf05d9256)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x11018f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd55a3246)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b45588d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11f88e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x6b056)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfedf63ea)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17e2ec4f89b)) (leaf 0x1171b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x114e2226a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f821) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf85e925a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16626c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xba16c2a853)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1348b8)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1101e9)) (.fork (leaf 0x15a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xcd593242)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x1622a452889) (leaf 0x153876))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e003fe)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1378be)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6e7a98b2e9f333d4c5964f3f9e7e2c9a7cbcf3f16493e5679f8b229f273cfc5904f919e7e2c7a7a1cf4316113e3e7a18b069f1b3d0c5824f8b9e862c0a7c4cf4316013d067a08aae9f0f3d045564f859e822aaa7c1cf4115513d367a68a909e8f3d1c5404f819e8e29fa7a4cf4914e53cf67a48a709e73298c79c8f3d14a93dfe79c8a509efb25343504f7b92a215c27bcc94d099d3dde4a8849c9eeb25342444f73929e021a7b8c94b00793dbe2668f689edb086434f89609ed70c1c17c4f6992a600ec0544f678a7214ec4b74f6592c21a5443288429ec71a5443286d69c0338047874f619e32131c3af84c29ebf032c4aa4f5d98323c7460d4f5b961615945864f598c36187430f86211e2a1d443a9896e9eaf058c4ab4f5580ea01c2799c1530b6937864ae826f1bc209da79ac4e912bd3d0e57e8f1b15fd3cfe58d8b1d1e77043c4ab4f379616264c5864f45966e2ce47a5c13b12ad3d4e5948f2316553d465598f511e9e3d045728f5315422abc55f8f5115ce2b145674f5395ae2b5454b898d15313d467a88f531e822ac47a78aa31e962a547a38a871e8a3cdc79d8f3f1e863cd47998db71b6a285a799cf3314493cd679a8a329e873d0c51e4f3f9e7e292a79dcf3b14b53cde79b8a6a9e8b3d1453c4f5395662b0a7a8cac515a53ce679c8a3f1e2e290279ccf3914853d065528f21154d3d3e7a68f4b15253d367a68f4f1e823cf479c8a6514ce297c5298a55149e290c72c8a409e9f3d2453a4f4d9e8e2a0a7a5cf4b1e923d1453b4f4b9e8e2a127a4ca6d1e3e29ba7a3ca7b1e3229f27a2cf371e8229a279bcf3b1e6e296279dcf3f1e76292279fcf431e7e28ea7a1cf431e8a36d46d98a149e8b3ccc5114f439e6a28c27a0cf371e7a295a79bcf3b1e6e291a79dcf3f1e7628e279fcf3f1e8236cc6d88a129e833ccc5104f3f9e6a28ba79ecf371e72291279bcf3b1e6e28da79dcf3b1e7a36c46d78a109e7b3ccc50f4f3b9e6a28b279ccf37146a3ce479d8dad1b56283279dcf3314353ce679a8a289e6f3cdc79c8daf1b5a283a79ccf3314393cde5158f35929e289a799c94b14313cc600489d100153cbe00489cf00153cb600489cd00153cae00489cb00153ca600489c500153c9e00489ab00153c96002897f000d3c8e002897d000d3c86002897b000d3c7e0028979000d3c76000897700053c6e000897500053c66000897300053c5e000897100053c564a8894d12d53c4e4a7894b12d13c464a6895112cd3c3e4a5894f12c93c36005894900113c2e005894700113c26005894500113c1e005894300113c1649f800a9e0724f40054f019276002a77fc93700153bf649a800a9df724cc0054ef99262002a77bc92f00153bd6488800a9de7243c0054ef1921a002a777c90b00153bb6473800a9dd723940054ee991c6002a773c8e100153b9646f800a9dc720440054ee1901e002a76fc80d00153b76405800a9db720240054ed9900e002a76bc6d5000d3b5636980069da71b440034ed18d9e001a767c6cd000d3b3636580069d971b240034ec98d8e001a763c6c5000d3b1636180069d871a140014ec18d06000a75fc68100053af633f80029d7719f40014eb98cf2002a75bc67700153ad62c480069d67161c0034eb18b0a001a757c583000d3ab62c080069d5715fc0034ea98afa001a753c57b000d3a962bc80069d4715dc0034ea18a9a000a74fc54b00053a762a480029d37151c0014e998a8a000a74bc54300053a5627e80069d2713ec0034e9189f2001a747c4f7000d3a3627a80069d1713cc0034e8989e2001a743c4ef000d3a1627680069d0713040014e81897e000a73fc4bd000539f625d80029cf712e40014e79896e000a73bc4b3000d39d625880069ce712bc0034e71895a001a737c4ab000d39b625480069cd7129c0034e69894a001a733c4a3000d399625080069cc711ec0014e6188f2000a72fc4770005397623a80029cb711cc0014e5988e2000a72bc00708de001272ac00708da0012729c00708d60012728c00708d20012727c00708ce0012726c00708ca0012725c00308c60002724c00308c20002723c00308be0002722c00308ba0002721c00308b60002720c00308b2000271fc00908ae002a71ec00908aa002a71dc451001138e621780089c6f10b40044e3587d60022719c3e9001138c61f380089c5f0ce40044e2d866e0022715c335001138a611a80049c4f08cc0024e2584620012711c22f0009388611680049c3f08ac0024e1d8452001270dc227000938660fe80009c2f07ec0004e1583f20002709c1f7000138460fa80009c1f04740024e0d82360012705c1190009382608b80049c0f04540024e0582260012701c1110009380607a80009bff03cc0004dfd813a00126fdc09b000937e604c80049bef025c0024df5812a00126f9c093000937c604880049bdf01bc0004ded80da00026f5c06b000137a603480009bcf01940024de580c600126f1c0610009378602f80049bbf01740024ddd80b600126edc0590009376602b80049baf00a40004dd5804e00026e9c025000137460028023000d373e0028021000d3736002801f000d372e002801d000d3726002801b000d371e0028019000d371600080170005370e0008015000537060008013000536fe0008011000536f6000800f000536ee000800d0005) (ReplayFast.packedGroup 6 0x7340df9123832a064c7875121864a0c9c4aa911f89ce149288ec95d1cda39d43814f398b2e16647884f5192c20d141da83649f0f3c5c23e4f4192ba1b7445b870c9e8725642fb89e30be53cfe2ad85ee9ea7256c2b5861d0c253cde3af875d1e21446688c8f371ea63cfc7c78b191e863d045598f8715762b145664f41958a3d045678ae31ea22bea79bcf45168544665aa8b5322323cdc5a251199f1e2c547cb8f9f1e933d145a04f8f9f1e3d247a38ae322323d045684f4995f23d1c56f8ad515ae2bdc575898f15d13d1e88c8ac51599446e7c28ab6a2333e147c38abc9f0b3e1488c911b1e8e3d2488b8f38a23744345475119a2022a7288bd11712aa297424d8a5ea22f29748598a5ea22b302c7938c0ca227311c7928c48a22331548888c55048e315a888c95d0dc2315a822d04512aa341c1958d08a08b341c8228d089e9b3d344b08d57119a35627a6cd57213e3562815d02b1af242ec6bb502ba0562582887cd991e5e366a7a7cda11e62368a7a0cf8715823d048808f4f15413e1e7c3910f221a3d32887d101153d44365448a8b00f6254a885c95f18721b0461d51098336256a883c5630bdd4416081817102d5440e4ab8175008a3fb2880ca97200e2a62702c95702c638140b350ff9e2a3c8478950fd8d261c3287dc95d0e0e1c342428ec51e2943e68628402a1ef187c30e8fe2a1d73c7411f90eaa1eb1d244b750f38e521ccc24b90e11e2a1d0c4b750f1898e13244a9840f0612082c16650ef8e661cb476584971e2943863a090e0a1db234c45988a6a1d708240ff50e9915227fc45150e7a18a43962fa8958a1c7158c2fa50e18e8e3c5286fc8b9114d437685f90d6a1b71b7445b88a6a1b30a7c39f895ca1af1bc437b82f8a1ab34fc1ca8d40a1a725647538ea30be143464b0884313e62112867c9551d163a5429350cda19218bc80c50cb8bda2562864c6330c6e3f8a863c2a105363c4a862c41121762582861c3ff12c5430640d881d1e2142fe36e830b12b942ee47b89589c4f257413b8de112c20db41b28e27217542f67e08037015542ee7068f12a1730ebc1dc896ca16f1afc3cc50b58dde1bd478850b380aa255a858c96106820d9c857c38b071a3c4a77fcedd1d6e3bfc4b750ad86ba0d6c78750ab87620eec4b650a9a08a2552743c9550a523a1c29250a7837e07244d48656a14b20fc4b0500f92be1e64807878ea14722fc45c88c312c2085413750a19a7e21a46a0509f879623044ae501381fa404a84ec1e52137048c7f8509987ea0fc40de5097870a265c1bf509581a23c54849cf251f8142462e185bf12dd423e2e085c712dd42363718f10a117189c312896ea1131ed43d78f14a10f26540b4508590d621b44b75083805a254a840c79312bd41fe410881f1e2141f65b88b86a0f71fec3eb507989b6185283bc9d50a5d41d63cc89db0f2541ce0678954a0830cfc82050718f3227743cb4ebf92be1aec75f8796a037255c80d89971fd941be80c87069d2f3a6c74b506d92aa07940684ead92b640847568616a0d715642a750699d0a3a3429550679ace3cac6b4500f9d16403a832c1df2039418e1a28402a0c3255482fc1eb01a141760688954a0b7257c3fc8feea0b325544c580ca9e6b0bec4df82f6a00f401c79a8954a0af32c466150559a223ca468950499b064122829c95503ca032a81ed03d12b941461a783f8a09f2704200504d8c32256a825c34507f5408e8118d8ca093408c6c550479e5a25ba822c80312bd410e3738704a083103c2014e999d863a6281fc95b032e40fc4ac503b843640ea81fc61d0c3140f638e87190e0d40ee34e89609d5716bc75585aca05340a44ae4ead9d623ab42d550399d663abc2d550378abe3c5281ac6b50f2d40ce47d896ea0630b444d782d2a0233a44808502f92ae0f6c7f6502d9a7e0e3c6a0502b9aee105c6bc50298e2a1c6c383502792ba1c144fd8702a04b1ec44b750239b0e3cb46c450219d463a942d5501f92be1fd43cb501d831606f274bce970b59406e0b68956a0331ce439d896ea02f3a5478a4e999d323c4280ac6bb0e51404e1b489af06d540467678f14a01f3b5c78a500d8e5627ec394500b8dba2292804c9210dce2292803c08312b613ac4af5005847a08dc78750039e2a3f8c35a8730a00325841b2836d1c1a0e2c7894fff92ae04341eb8f569f9709247e54ffd8f1e3b243ca4ffb821a0dea7fcc95b020206827fbc5b90b7e3f327facf1b0aae163c2a74ff392be1af43c74ff1838e26940e04fef8f2e27e43ca4fed82ce255a7f5c62d1fc53fa632f8fe78cc225ba7f2c72d13ee1cc27f1c73d0e6e3c527f0c43f032604fc0de4fdf8dee23643944fdd92ba121439e87089fb70d3c7ecc42107f13f5e3f787f712dd3f56212890712b53f363cf8fcc9fa71f7c3ec896e9fa30c2c17c8fcf855e0ac47874fcd8f463c527e5c2411e1d3f2603b85ee9f8f256c210808103353f1621084230c293f0e4ad896307f237bc0cd4fc181a63efe06a8f129f7b1d5c3ac8f109edf3dbc7ddc30b12a53ee620985ee9f6f0a9c1518f0e9f6b254c18a8fb380ea02a27d8c2431ed53ebe4a9831500f602a27d6c2ad05563c3a7d5c28b05223c4a7d4cda91b713d767ae8c249f4f3d746114fa59eba30827d1cf5d183d3e867ae8c1c9ea73d4c59a4f9f9ea62cca7cecf531661)) (q (ReplayFast.packedGroup 6 0x34ba93accf91f0149ce66c8ceca4e3335c676526f99b233aa936ccd719d549ae6588cc4a4d3322464f52679916327a932cc891941498e6458ca0a4c33e2c63a4f5d97c63d7292fcbe51eb949065f29240a4bb2eec5e7525b97722f3a92ccbbb17a1495e5c78ba2a23344645bf4f85a2322df27c7cf8f1f0a2ae27c7cab515953ea66c88fa89f1b363c7d44f979b2236527cfcd8f1b29495692a8b669e9349545b25119a4aa44645b44f9b9f362d3292ad2551e923e7c7cb8f8d1f1e2c5a92acf9b16a1494e7cd8b4e9f53364c7d450239b0a408a815cd75205549466b9902aa2db35c48b650679aaa419a927cd5320cd3cf66a88f3ca08b353c79e4f819a0a3e02886cd03221941566809055208a342a82ad0551a294936664924b996a492665392479922491663d9243a222319a7c5cc371f153e4e61a8f929f2b30cc7ca510b98623e52889cc2d1f3944467d09111222630ac8858c3ca227444c6255111a22231627aecbf91eb949065fd8f5c9f4f2fdc7d3523f97ea3e9a7d2cbf31f49454e5f88fa4a22b2fb47d14fa1a47a3e8488a8beb22a6300288ad115181d48f65ea923b978248e65d59237972a445e5c28f7f96de3e265ad8f919e8a2d1a7cccaef22013d167a68f451f323e445878aed1f113d167a28b3a9e9b2b64887cab5158d3e0e5278f829e9f29347c14fa99f523d3c8878d9e9e9f3d3c6d34fa99f523d348878d9c9e9b3d3c6d25067a0ce35947a68d5ca0cf419c6b64f3d9e7a358c7a68d5a9e7b419c6b54f819f0241146874f81a0aa3462886d10d208a3432886d0551a2d3e2e7c5910d22163112886d11318a53e2e8888c609f273e4c7c5910b18853e2e8898c509f27444462f4f959f2a3e4c8858c409f27444c6274f95a22231727cecf9d1f2a442c61f4f95a22631327ced11118b53d767ae8f9d22a630227ced115182d3e9e7d38f9d22a6301a7ced11518293e967d28f9d22a630127ced11518253e8e7d18f9d22a6300a7ced11518213e6e7cd8f9d1f1a2c4c7ca4f9b9e8a2cfa880d1011f363e4c7c58b10a2033d1459e4f839f0644048868f811e7a3dfc88b52359e8e254a854c7ff12bd43d630d861f0c42187487986b71e2a125c39690e121e942562738955200e137c84a500b917e402a919d233065642a2919c7b905f948c678d834301f603da878c2af21e148be78c808100e1418e4b1840f20c541ae78d906aa02725841c69012a45b1fd43ff82fea07f062c81f522b916623444534f639e4a3d8a7edcfdb12c53d8628585d71ec13cc61ec8f31064610ec229522992aa378c6ed80d0a44f06fc4cf81c2a44b25642fb89d70be93dce6f790071ee5488e791838d020605c407e811ea443132c79086370f6e13fa90fc9630802270c1fe521d92c6100c4d283fca0b341648395069a0d225527fecffd12bd486e2008962a4330fe44b152178806258a90ac61712b5484e309895aa42317cc4ac520f8be22562906c5f712b1482e30a895aa41318444ad52079e4e19ea902cf1d0d0d480e79588e8a40321044b051ff9e5a244a8fecf250dad47ee797844ea3f302b44a951f79e4213fa8fac79712bd47ce3c8895ea3e31e644af4f7b9e763dea8f7d007129e02128f6cf1d03fd47ae78f84b4a3d33ca440951e78e1a25728f2c70b12b9478e1b28960a3c33c6c07b51df9e520cea8eecf230b15476e78c8070a3b302c44a951d78152254a8eac0ab12a5474e0578952a3a309bc4ae51cf9e2e00aa8e6c16912ad472e136895ca3930db44b051c786d225828e2c36712c1470e1b58960a3833c8c08f51bf9e560fb28dec16512ad46ee78f8066a3733cec4a8856ea36f3c6c2a751b5833a256a8d9cf2703e546c60cf895aa35f09dc4ae51ad84ea25728d5c27112b946a64218960a34f21144b051a5908e25828d1c70512b946867978938a33f1c244ae519d8f2a257a8cdc78f12bd46667988940a32f17bc4ac5195907a25828c9c0c912a946461fd8962a31f14ac4aa4fef9fde257a8c6cf190985462e2978954a31314944aa51878a5a25528c2c52712a9460e2948954a3033cc4229517f87220e5c4b6511b92c2232485d90a49e8f00ec243895c9f1b3e347a38af315ea2bac5748ac512a6036c56a8adb15922acc88d4f479e8e2b145648ab3223545f666d908919b945ee12682531e1d45e618887dd05f545de4ab8135020e3d5a8bac17d02c945ce1a48f0ea2e303344aa516f915227f44505117a22e2982815d02b1af945b68158d7a9e8f3d1c570510da21a2a32880d101153545ae46888a8a2d325642659164a2cf1c1c4ae516592b2187c2f95163991a0a4c6475161977a188c5df515f92b218742ae85f6a2bb25644ad861d0bee3a8c30b4f7d92c2086c75d8ec51ef9456e66d87a519b945663fc8954a2af232438651559e4a3c4a8a9cbff22522ff28a8cbcb179a2ef45df8bb1134e2ea28a7cc8d0e7e323a8a6c60f12b5452e0548952a29304341c1514792ba09dc4c18272a16742cc24d8954a28b22e487451438e623f941c086c112bd43f67f190fd1e2945060b58956a27f13244a98309015144f617e89b505ed44ee3d0879d12dd44e63ad8fd99fb2258a89bc96104220e2c1b45135899a44ce4a980b1130602b2898c3db024e0eaa897c6eb225b120c382512b8b1e1654788512983c607a44ad867312a9449e0e681bea24b) (ReplayFast.packedGroup 6 0xc7c9b28f150ac640a29afc95d12c222dc4af935f1e2a1ad434a91f51dae158c8ca5369a43246449b78fd526e242ec975896126d215849ab8fd912b54da64b0895f1e2a1ad434a900f1192158c8ca53539bae3d2c9a9503d890616c284ac18b12b6139c4aa84df1fc63c5480186b521661ccc46c895703ca0f8484a81031c0a46f46eb8e0f224638541c053619c52425a814c6b50d2a46549baced723e94dce854830912be258c9b990a9061225744af8963032606540c592bf12b64dd44b1818b12b642a4184895d12be240c48389dd242e43e4820840d0812258445b895720520ca418f81e526ca4d7430e903f0ac23a9486990e525ca074484e8ff123ae3d1c9b1502992ba258c0c5895b12be241c8208961116e43e44ee9189231e4d7c9ae8f230c3a40fc2b08ea921a643948ca92e503a21a6434e91d7257247e41698f471bba40a49b08f12a6eb4ccc26f84e709ca2554194831f26ea22fc81e841926d940f60c5895b0c3a48542b38f3b12ae079481e81d1039a06c40e781cb22ba3ab44b692e51e8e0f4c9b491d2a07b07947f88dd720794dd64ae895f1fc63c5435a91f11d9e22fc8f35373a432464485d92eb12c24dbc9b8935d0ac24d5c7ec895aa6af139c30e895521ca483c0e892e526ae070a9b8c4df0842256a9b7c95f12c648647ea8fd92665405e4af895509ce46747fe9017231d4db62049216a6d7073484e536981723d5a999c95b26664d9e30f920aa6c73d2c2d8536592b6257c30f904d1e764d949728e9123ea1b041bd83d326c54d9630f8563241d4d8e4b680d7039647e29b0c2df23e94d7e4aa91890932463c4af90691d2a4cbc8fa90c10e3e22aa9aec95d1fc63c5434a8f40a6b7257434c8fcd21fa4d662658780a6af02f48fc53559d4648929a9d1230b623c742418f10a6a30e1c1e98382a69f187c26f920aa07b4cac891903d1e3a3c4281ec95d117e120c2ca903d26014d364af8fcd1e2a1ad48f8534b86120bf29a4d0a51d5e46929a3c1bd133a070a9a2c48522ce4d0e73b85aea68312047c3533f91763d9a99eceb51d52485299dc55d244a1874758895b0b663d2c832533992ba22dc99bc699266b468c73891e6a647257c4ad84e726454cce4ad8ffd2416187478a5331876e44c2997c4e323194cb61e883aaa65704e47a588a4a647256c4af919d2646482a994c1cb03b23fc2993c1391e96228a992c1cb03ae070a991c61d1f994c8678a8ed51d9a465298fd1971d1e439298ec96125ce4be298dc9610ac623348d352efa5de256a98cc8d3115e22aa98bce730b554c564ae83bd00724742989c56110f64652988c56b24294c3e46d9198a61b062c962530b916222aa984c953006a039c8ea530781d603a44b653058d121ac490253038b221634788530189063e1a97fc35912c54bf608491e0a35746ac4d691aca5f73c547f186b70e654be64b091a5234e1a542b08f149da3469c76890a4a5ef158490752f5a5ca3de2979c81710323c42978c65b0b26195a87ed0fd12b94bbe26d861f25db41344f2920aa5d7103c4b152e99bbe378c8e952e790ca219c78a52e580f6254a843c957210e3fb2971c593117222b2970c243258545ce1a39172a5bf076c0f6896ca5bb081c8f652db805e04948e75041a082258a96cc657031619ac4ad52d78322063c78752d592ba00cc96552d3841647b2968c10723c14b3e1ab83551e1d4b360b881751e254b2e4ae821507924742964c593117e43a2963c40f08094b160ef81cd0246072285dd0bb082e25828a2c59322894b0e018813d239d4b06280918ca57f095412b8f0ea57b1aec90252bb862e1f8c4ae4f6d9eda1a6c4ae511592a647644c491d49f4b48f492d8bc9222e3d745ed8fa5222649845da911518de4abc9348bcb1f2a3264958905717be32b465e923f1f2631c46428c9b195e32fc9378cd524ea339c93b8cf524f644349278d21204634ac7cb8d371f523514824904522d94ae64a980e1256f01e48fc52b5996e3342959ccb719954ac66498ca8a223444463e52af98d231f27cacc691905445688a8f94a2274454889511797862f5a91ccbc317b948f65cb8bac9f432e5c5d94f899f122e1a7a2cf4516c53e765a48b629f473d145ae524996922d72926d24b249a3382925d24724963332923d247249232e2923d245248e32aa922d243248a3252921d111248631fa888d1111f463e747d08c2ea22344446354fa3a4763e8c91e8beea47748dc91d8bd8a46f48dc91c8bc4a46f3dfc91b8bae9eff3dfc88b8b989eff3e247bf8b889f133e447c48b729f233d147c88b5e9eab3c646e08fad1ea93d167cc8f45169542f66e58dc9217a254a956cdbd1b763c5c027900500554aae854832ea5533c6403a818900e143fe15087450e960a6c87f52a78cc23cbc3f388cf11e624e2952c6750bbd4a8e33a8490a5432014356529f900a146294ec8dd0b954a6e46e848ea5332374355529792121aa294ac90909a94a4e495887ea52324ac2b9528f9256127a946c9270d494a2e49384d0a513249c3f6528783e2023a942c3e5079d4a0e1f2803ea05710ac173510f8856022a7a6c44d0359440622680ee9f1f3e3c56d91011e9a2bc27cccf8f1f32443c56e5067a0ce40aa928d06724a1493e9279250a50334f46a5527f9a76352a93ecd3d1a9149ee69d8d48a4f3348c69852779a46))) (q (q (ReplayFast.packedGroup 6 0x1a74613926124d2415c7d3895703ca42a44ad8f1f092e146c05f80c50e5a1cc48f583e10d8217141bd838520363cec08181b1209a47e4311807923664e327d3cad71f1e49245bb8b8b17362ec45e38bdb1f4e3e4c6388c85193632bc65f8cd324e249d493b9391272a49ec9c98d451a6e34ac690910d19ea339c66d8cdd05c60b7c3c38f130e661cc408183e1216646f470783829dff22fc7ee9167233a466c8a6920b261e3b6435f86c11e761884311861b1dfe0fbc20c903b27323dec79781cf12de3fc4469939a9ef7255c9c7895703ca0e047078393228246f44b681b1017246ca77fc963242e0dec204840d271d3a5e4ae873d12ae258c0c5895b1e3e393c4aa84970e5a1cc47f2918511a6236c3608e6d1ce614ec29e853907c23a5c8c28e731cda255429c853d0a76258c0c5895b12ba241c47d90f920824e1c4b789611dfe22ec7bd81cd27153dee8fc807b0ac6465a74bd14d24163cec3108381270e25bc77f88bb1dfa467c74b81cd257247e4857807b12c2158c8cb4e978b563a5c2b18f7b25423df29d0c32505ed4e7e35f88d90e654e7666e8fa4a7373d2c8055399859a0b5403c939785be3c4a9c7c3e107a6402c9c7896ca72b357c1f08d60a727493c822902322da3e7c8248f8ca723350486a882312da228c9c7cf4b26514e368bf8f12a5434a842ba538b8ac616aa972c38712d94c9e7358e7523094e1e4ae8955230a39b48b388b1267d42760e6909ca713257439e915ca6c74da44ae895f12c64d8c9a5830921524e244ab896303260c2417c8195257e062c4ad934b21524d8c9b4895d12be4e1c4b1819306120be40ca92bf0316256c9a590a926c64da44ae895f039a048c84e93291fe225540f384e72666240c483921721f24104204840d12c222dc99590d30ac64c9c34a8f150c3e4b94907532792c2158c4ae88b712aa139c88d881b103a4c9c907919721ee16a48cf5387917e4e1c45f89630316256c854830912be240c48389dd242e43e48208409081a25842b1938b12c2158c45f818b12b6187481f937f241e159c752868d1cf23c4472d937aa7174e148148f150c3e483c9c58329063e4d929c5ce79117e4c9c895881d21d14e1e9998e7f09be139c84a89550aba18740f292150ace3a949a98ff103a24cec90692f5270e14429c4d21923224dbc85d92eb1cfe4dc44b08fd912b6139c9c4856126ad4e2680190b31cbe143c28a928f1eed4e1e94a8516a0532584814895ea70b1aec346881b24094d6e4af8fcd26b647d43be86b52707483c9c0c61f1e294c9e73c8f111cbe400c7469184a5cb255473c90111d1a47d48c2871f0932430445550d392c222dc7298f23207e4dfc79d8ea921a61a7497c8e7925ca0b4c86091d723f238ac6fe8f171bba25b4789912307a6087c1bd532b92c2257c0c5895b09ce2574164869926fe3f349ad91f50efa1ad48fc8f150a6e187c8fb537f92c240fc2b08ea923294df67f892150ace3a949a95379a032234c901534183ce25b29b1c3091d594dae128824b22453ab617e89b905f14da64ae93691d5a46449a592eb215225844ab922703a2073424288c90ac616b42d58f4b1cd239cc0de81e523053ab69b48f1f12ba257c6b789631566346c6778ca5032606540c58b9112b64d2c18490a919fa0be44dc92bf18f21cf44ab8b591d5a401c4ee84e709ca4c3c4aa81e526d6121445f915d233e4d8c5c18f5b1e922d147cd8b6116f62e345cf911924ae257439e915d1966121445f919f22ce3e0c4ad84e715ae27746c084e5229e35348b08ba718c62f4c35f86bb0f1234cc8958cdd114a43a41f088d30e3e357c9a08f1121823a742ab89611a4e48542d685b1205a086c31081d11dfe17146138be7158a2bac5b58f8916ea4de47d253638e6242cc734905d01a64dec4b0840f043642bc16691c5014215949b18ff09d5b42a44ae873d1c9e257c4b18ead26e61214194831f117e467c9be89630e7a255c9b9936b117e0794242895b1206241c90b90f92082103420489610ac64dfc39e895726e64dac4b08563117e079424286c1212e4cac39683e106f63cec826932726523fc44b681d1072a16b444491a6a6ff1cc4734903ca6fb466c8a6920b0d7e3cec9be873d12ae4dcc9b588bf03ca12142b1932b0e5a4c9c1f08ff1228207449b0537d9efa1a9c9488f7b1d3a3a6c451537b917e158c346912b0b614de65c5937797362ec29b0c5c50b5540f62d585b103a23d2c7f853278ac622fc7a59327268216b486085e723194cae734871f0b564cac0e88ff0a2bb2574242915c9d5b257439e848522bb22fc70ad16713de467a9afc4c723194dce4aa849723114da64ae895f12c64d2c18490a905f24da49b989b921520c244ae895f12c6062c4ad935f13ba139c2728955212a3c8c30e8957242a07949b585671d4a3a8c45f8e1526a63fc40e8915d1d5a4b947a391d3081e4cec16682131f81385645f895b0c3a48547518ea51d52255c4b08e15117e4c9c7a5903d218138567f881d11d5a1bf424190c123514d7e4b1819503264afc0c5895b26e642a4184895d12be4ccc4818907242e43e4820840d0812258445b895726be3c8c81f85610c3a3aa486990e5232a4b943be81d10d3a47e48eb82d31ba637746fe91231e2638549b0535f92be0c244ad896112ba22dc4ab90a92666241c481935f0652) (ReplayFast.packedGroup 6 0xf84945928d253e3b6427384e51efa062c4ad84e509ce12144ac8e4d2176103c4b093850ac64dec734851125ea3e1c9078f110c023fd27bed217059a0b5420c807926d239a42e287310d763df43c485631f9207447f88511026e3e1c7888ff51e76450c8de8e2901720b9488a928305d14bae02892daa05308948f653339cda39948c24ef586160be4122823f22453dc6854934aa5074a0c7b85369a6d240f276cc95b233a482c76c8ef50c3625ba9b2cf1f0e5a39a481e85630aca258420782cd238a01e4857535792ba1cf44ad895f12aa125c273872d233a482c7808ef5270f257439e8955092e461439693870a7214ec46993a19df225ba991d32306123ab2991d32306160bf417c90a9048a08fc9d08956a6e3257c35a91f11da61cca995d32b26df3f348ce5323a64642a49a55323a64646444ac90bb12be258c90c895d1d2e4dbc9b888bf26960c2420789610ac63f644ad93571e2a4e644438ed0a647255c99190a926954c8e4b1818b12b625644ae8e9712be4c8c18482f926ca4c8c4b1818b12b625644ae8e9712be42744aa84e72666240c48388fb120243e48208961116e158c81492eb208225844b189590ac6257445b9217081210340e681231fe2079c994909d06124d2c0c5895b1df6197c2d4892320322494496916725124a7c3f58edd231e3e948698e7927054d9645f936513ba1394273909512aa18742ae81e5242a159c75293531fe2074490690e50b6601ec85d912b112a0b3435d937ea6cb22fc9a589630316256c4ac895f2666241c90b90f92082103420489610ac64bac45f896312b225842b190290316256c4af93331202241c481830903a23bec4918925125a4a2c94f936512b225842b188bf0316256c729861d207e483c7548ea500f63de489f92f91e8e22542d853659e2a187c907807b098a3a348fc8fa51c5a0ca49b253999fc63c5435a8732a657257c4ee84df26994d6e18482f8a6ff1a3c90252eba5d64dfa9bec695233d4dfe98f90291e294c8e4b1818b12b625644ae895f06120be499188bf26fe074499d8fcd212a47d499986b5120e3c5487c9168a6ff257499188bf06120be44b1818b12b625644af937f13ba1394273909512aa18742ae81e526f94dfe4b1818b12b625644ae895f2666241c90b90f9081e25842b1869926fe4d6a991c30912c6062c4ad895912be073484e89552646241c90b90f912ba103c4b088b7081e25549958958a5d7062c4ad89590c3a40fc75190e49f4b25548c2918f0932143a74bce9706160bf417c895721523e9478f895f12c6091411f912324323f548c8922703a207344ac90bb25d6258445c85632732465c8cd86bb1f923d2c89581bd1cf207949b94e979d2e25627e4c5ad1cde16ca9ccc9632246464485d92191c6e38ec9cc9007244e25640e581cf03a2139c4aa81e5063e06f44b681331e1e476c03d807301423f24908905d0ac61594311815b02ba25841e090af226e47029cccfd912b547068e08f12a73b22cc45e896e9cff44ac4514fa5848a08fc4ab93a192c6448c4af895926de401c7aa8f0f02664e829b4c9e10b5d4d8e2d781e51e9606f274bce9723224d8c9b48fa51cfe257c4ae8957244e07440e68485117e4bac4b093850ac64e727d2d3631d2e4da47d290a926953e964af896324323f548c8919b0d7625744ab922725d607440e68961116e158c2428fb90b5a39e48954f2f9a564e3e69b8d44a74341940de895b03ca139c4aa539da25616b274bd36326d2257c4b1818b12b63a5c2738955273a4dac9d0539da73a42a49a5539d92ba1cf44af89630316256c2738e7f1c9a4574288851325124a2c94692f5273e258c0c58ba717222e0c4ae873d16b2257c4ad84e712aa255c84e8b451eb63e6c5b084851f062b5c5598ac51f1e49245bb8b8b17362ec40ca819322ba22fc8b3831b05f24afc6a68f4916f62e345cf934b063e0ca467e911924ae3f7481d8c27196607948a78c7913ba36048b08c631ade346c6778ca517a634cc9ca939d07de10649c78f2f039e1fac5f38ff11db23b747a58cdd23e22bac8748f7d1f1220c44118d251a823e929c7c95d0e7a2d645a28f5b1f362d845bb8b8b17362ec47a48b7b171a2e7c88c925722ba22fc242916706363f7481d89571b023c7c4af896319de32949c79399272a35344ae873d22ba22fc2429167063633f47ee903b184e32cc8a78c7918c635bc4b18bd30d761e247be912b19ba158c9c8937b0b5a43a42e281d110622dac5f38d2520fa3e929ccc73123e242cc7348ed9273238143f58f4b0cc216ba9cec95d0e7a255c9ca8d3317062d645a28f5b1f362d845bb8b8b17362ec46a68f4916f62e345cf915d117e12148b3831b19fa446492b8fdd2076309c659914f18f2318c6b789631a362f4c90b9041081210344b08d250ac64e449bd8fb91cd217140e8873116d62f9c3c4907d27393a5e4b1818b12b606540c993631e3e4da44ae895f19de329474b938926c53a5e659934b061242a417c8ead257e1cf44ab8e9706520c7c0f284851dfe258c0c5895b22c22e9c5c88b832152257439e8b5912ae42747ad8f49168a3e6c5b08b7b171a2e7c5da8bcb2232495c92d8bd317be49042428f8303ca453c6a68c7919fa3c7c6318cc712be35bc5598d1b1206241c6998d7f242e4104204840d12c2349445b8ac51fba)) (q (ReplayFast.packedGroup 6 0x3d3c7cc4f8f9eb63d3c7c74f7f9eb63d3c7bf8bb2a4af3e1492b524fa72a493a833d39520cd49469ca92509e7b4e5479e5045a72a41127bccf7924f149de7bc9276a21b4d4c8864f81a6a633ec7c054759ef2347aa39cf791a4151c609981371e1d37764a9830b1bb951be4b08f13215e08448e2546d821a46c2a35d15117222e6aa34c6390c6a3c52a33c3a91a9951964ac85cd0c3e3d0aa31d44d23be25b2a30d1d3130247e287fcc8d21fe323aa2fc95d052200dc8d6545d847e0914787545b89be4202a2cc3092061515e2228fb0a8ab077c0e250a19a8a351c8508d331a69514e69f941f1a8151460f081c2a89f3d3c7ad8b591f115136146828f12d9512e37994498fea1f5a9d3d3a712bd511e249847f1f0d458e8b18c8118c631b2a22c5c116d5510e811916d209250baa20d20913d64532a1fc6d90dbe3c42a1ec5d312b150ee45f8e7ea873187c26d9212a86f1b74453543587b60f8c3739119916e22aaa16c65b12b150ce34890a49e6b42a43fa8f349f0b3d6c7c2943316ae50c4a169118a8673d2488c5431a75e2d127bccd1b25fe34727adcf5b12b14e569ca89569e9f3d3c4a94f019e023de44ae5353a6a6254aa17cd971f5150b67cd9254a857140c270918ca85337cc6f891f8a84f2574241912f1d9a459aa12c1d11f06465aa11cec71da647d2841c0432106473aa10cecf1d8a47d2a0fc87b10f23c52a0ec3e107ae2292a0dc1830096406a8b2c95912b6187c8b28e852415506609c813b11454c4e9898960a82f2bac06d8ae8a82b01343fd8954a82725844ae869523ce3b548ca541186120c0a72dc9610ac21a348524e799cf2396c788540f92aa503628185071e21502e7698ec723e55026788907f0ada3fd27b6c95d0fba3db2a03c0a501420b329a7d34f12b5501602793fea807241c90b54019e2244ac2ab8fc8a7ff00bc8e753fd9cd239cc8c253fb8aae16b29fcce5b1cb246229fbd18f1cce46229bacecb26e94be64b0895d1e2a4be434a8ed523cd4d9e4ad84db26cd4fd68418041239d4fce1eb83aaa7e305840af8382a5ef256430e92f6a7df256430e856121c94fb646593eba13e25829f4c20b27c94f9e8b38ecd23454f9611191eca7c722dc4b053e18066473a9efce2905c63c4a9eec40708094f6e29a853312dd4df64ae8fe326fa3c5276ec95d1fc63b729ecc95d1fc63c5434a91e6a5134a248f353d78842101274bc07d1d2d3a2e1d6896ca6af077c9ab4e899d123a4c8c25371a3364dc48f88e8b1e294f56273919aa7a734e4940939327a340b46a253cf8ac621229e6ce8d1d0a46129e5cd351a854f265b5818316d94f1e79d9214a78b2ef43148bbea7872d6492453bd878a4ef29e0c9590c3e132c9dc53bf92b2197c30d9224a77b10548fd53bb9976333c67153b992b2483c4f09210a0f3256c7f190f720f13e3e5628f8ea76f3d1c8eb4f838ac625627a7cf4f1e8e3e0a9dacf471fc638529d9cb6b0b7a2db29d8cd3f10f635026eed1f91bba475a9d7cb6b02f22db29d6d2e5239141d64af8fcd20ea3fbc35c84dd1e2941d683a895ea7570dfc4d88382a68712149a1915ca75315742de85b2a74f1e8c26e919ca74b2e4c5cd53a38e7a4572950c1e503813e968958fa4a7172ef43158bbea737482c753914c9ef70f844ab4f6d9eda4cd29c6c25104963c3a7d3c18703123c3a920cdeb1e1d3bfe39689f50e5d4e2624b872ca723155c78851c1839a048c0e04f7d92b218747be53739a6640b493d8d371a8a4e4a7bccc27207630a2995d32b12bd4dfe8578380a6a733f418d8cfea5cb0e249725095a3e23a2c8cd53838d322122869c1cf039625b27d2c551236d4d8e30d93629dbb3c5487e86932513274c8f2531192b61874988528392ba1a647a04efb91b625ba871c1d121c6256275bceb71df625ba9bdc07b23ad3df64ac81d10aba439276ccaeb15d203840738f12a53f3abc8725365a6ca255277cc1e707ba460281ed0c121b538ee78a8fcd0d6a1e6a9b2c1e523253dc67b883091d594d8e310896ea51b334c6734e9780e6476a991cce719e93dc67b893231d2e257c946895706160be411f824505fa42a44b19191244e07440e681cf039625649b190a91cee39ac73893651ce239dc3a592191c76464471b89631faa1afc35d86c11fb2256c81e84e709ca2554895831f03ca16bc4b681bd11720f0c1e98961070e3be48df503d9ce239dc8549327229a0c7c0f28f3b12da06f41e98f4b070216bc1c3903ca6cb1ca4440888d0b5d4d8e9b18881111a3f242b1840f12c14d8e3968733092e3994734849526c61aec4aa888303ca16d40de855702664d94788528da51a42a49a5528da646258c7b891911d2e255c91381d1039a25644ae84850e7a22fc20789610ac616ac7e48e69111a1cb2780cc27042e30a29b2cf191e1d3be60ac8380a07b22e44b05363892e39a49b18954a70f07949abc13903793dc64b18ef51ee20c247564f719ee2255c991895d0e7a258c0c5895b12b23c7c74b895f26ae257439e915ca6af4d2c18493570612257439e89630316256c4ac8f1f1206241c47d890113ba43e48208961116e4e1c0f2909d090a158c81e8e690e5a1cc4443888d0d82469c7e49097073a0e7c0e88fc1256e3c4a9abd35703ca427418f8485117e3f748b3903b1df24d944438f0111a622344918925125a) (q (ReplayFast.packedGroup 6 0x454c8854f499e922de292ad25516f551cea398f78aadb51cc6964f8ba0aa337c6794f939f263c047c58c76aad73e4c63954759f2631c282ad05528e9443667b910c9e6748d4799556992be241c214895aaacf198c4ac540fa96a07040f2940ea64325644b08563119a4c7c2d990e51cee3ac499055658bb2164c32d92d8aa6f370ca9b556392a603548e9532f8eaa131c997556184960a8c9f4555f8842258aaaec1cd03a23e0c2d95439a872256aaadc1cd03a23e0c2d6555986824fa2aabc20712ba083410593e323cd3bd64d28ef4a70b1b949c2530d88824c3298dc3b526354b062eb84c725814b0e12492c2a25f44bc4ae5149884245228abd15712b93d566dd8f54aa770934a9d54099c96502286cc04d21b1532e1aa94caa98b1d8c99753958e8a431c3a59394a1ab34fc6a090d529894bf61a992fcaaab174426284d92319385670a895ca77b0c4c9de55538baa155c2c691b6a35746ac4ae50c5888643148615551a87a3d2c32381bcaa9f40ec4a686a2a88b51145b64f9da4a63e72aa6d1290cd63fc295bd2b712a554cea99844112c554662e89518aa6754cc4af82b9056a551aa20d44112b5552e37d86f91e21552634c88b72345551e85487f505f955161e283c112d9550e0ca8962aa83258c21f9190aa7f155c8cb5071a0e2257aa9ec69912b954ee1a893e4aa7333d488653b5a5fe4642a9ac1372a5701448e75533aa661bc415a82b92a6653744b1844105f1547e4a9803123a554ce15e82b9057e0b8c6fd8df71bfa0ad479095332a3e50f4a9595351bfa37ec15c9460aa6b54d44f3859312b2255c4b1895323f2074477a91d326764ed44ae553592a647e40e891d31e8e54d477a8962aa6f4b3c9f2553592ba22fca7c8e14aa5726944b1551f856a0afc4b1951f088227248c85529a46a474aa92c55b236d547e4b18441218554ce4b18953088225648e9953312be1d54a8f919d09ce54944af87552a3e54a489191f12a561b048f6895705e241caa99c95b031610848615531922a54be47991a0a75b25848fd93acaa5b25849de896d25ca0f048e4552b832a4b3aa94d51712ad547e4af890713ba500c86181952a364b3c4b0803111ea257434c951eaa4f47148e48565213e16b29ebc18b27ad54968c889c92185548ea048f10aa430d2c1a68f0ea9bf2564a6f9196a84b2564331856329be5092a70c96129c251f42ca90c0aa3f257c8ce890712c64874a8d83592a3b53844b0551b920e487419f8962aa2f545c4aa5519898e5332a8bc04d20d954561928302aa27255c02983e31fda06140c0896ca813391c72185cf281141ce4aa9171130a41caa88d35324ed543e6328c6ca1b304949ff54f7a9ee43644b6550d92aa45c44c3905caa17205446c92e2aa13338ca83d47519e24152a82c8731a81540e5b5908f16d954065b5818516d953fe4aa805320a553f67598f14a143336c1718cdca85f25846928d291a724a049279023285e41248b690a1208953ee47791a0a647334c991910ca1b3323486c8c8ea9f33aac7f154f7991e323414e94f5a29e2572a79cc8d137a323aa78c295052e25b2a77c76512bd4236374908ca9db014c4ab54bd92ae04e4a5e54eb8a1a142c83f54e98b2e20844504fdf8d7e3f7aa73c0db12a553961c681052755538e095812d1e1d5186a308952a9c3158c45c90a4a9bf27ac86554dd848e1b844ae54dba5ca037c07290ae9c4b389478954d992b62e9c8b08bb1178d3e664a98ac51f313cbe82294731e5d535e6a29044a20b44144ab54d586f6387c1c154d392b218749dc54d192b64fdc9cd9016a99f1d843b18f10a99b1d8c272918ca9970aaca64c207046e4f92a63c0d701b245fc7e04e8b87663a2a8a8cbcd22a22e9c5d8538ba39e3c3a9e2d3c527163c52a62c39b12d9530e5de9469177d53061da895ca97f51cc69554bd87b63d5aa5dc65d118e4682a5cc3d706f552de1eb8382a96b14342858f10a967084ca5454b1a00e466a97ec13525f952be95d87dd05a152b632d9196a9571fd48cd503b842e40ec4ae54a985aa26241674f299e5225baa53c66b229952960239058a947157478a54a180f6254aa4fd41f1e3e3c4aa45d48b12ad52760228f12a93725744b082151c4d526635e9204a92f3d4c78a549592ae47344c29140a927257418a9314a9234c7ca0f548f917e22b285bc7f5216d523695d87dd0599522e02281eb1ead52267af8df32325521e63c8c971932453c63292aea90b479c99a94839da63c52997c503265d50f6a1e818d12b537e68eb8df923a94cb61d6932ca30725548c189d9230d520606b80d912d951fe7148f12a8fb158c45c85aca097258c207904a9f333e3c7cc941715a951ee282859128f31264980547792c21a3488d527992ba472c4db91aca7a7255c081817123994e567918f14a7274e4c9ca93d2a72725849ca8d39250242849c95373a72a4dca93ad39527254d4e9a99274a0ab4d4c82a52539eb6494a889cf012225442e780910aa46f3d6c7a7923717b93e4e7808f92a4c33c049304f499eb63d227cdcf5b1f353d167a78f5b1e8949567ad9254a48f3d3c7808f5b248e332a921cf5b1e023d3c92151119e9e3d6c7809110a4973d3c7808f5b249549167a78f5b1e0249146544fa39e9e3d6c7d1523b9eb63d3c91d4f899eb63d3c7c44f919eb63d3c7c84f999eb6) (ReplayFast.packedGroup 6 0x15a4afa50cd831e4b42864d0c921995a16947848aad07157491256819bfe478a956c031255959fe3ee86e70fad59f647988ed12dd59ee78892c189c64b02b3cc561109159de95792b0aceb1a2ca4c4e798b5a39e4a6f56738cc24682b38c68b2cdf173c2e88f10acdb39344af8fcd09ba416ab35c95d06164742b34c6971091592685a9648abff258c15295fea20f256447a9106ac572ef4b158bbeaccf57047e4566592aa1ff4273918ea91f1b74a4755bf92be1ff4adf545b92be1e8ca2d5663a25206f2b30c95911ea158ca6f565f892a3c5279fc8f51e7d4af685a92bcacbb39ec78852bd8d22206c95e565b8d224af2b2cc8b70dba22b28ccc801233158764b086972c39595e3fc87d6acab3c8478a53dd88364f72888d1112561415639789d50e654126824895eac531d1478a50498d7e4122ae4c963080e106490b53738c3e18749b187431e2941264af87fd09ce240cabf516da2da41229c9c407081625b2b18d6312ada4e4c9b995c8ac5f58bcb148ab320a950beb18942ea89f58a4559944ea48f58c49b95275ac6249d2958d62f256148de5599629246d49aeb17926aa0af58bc82b4f4595663d12aced62f156658a4ace9246a2232accb149110a49758bcb148ab32b3a492a7d1cab31f4548ee559962924753e2655996291f113e465598f909f1f2acc7c7507dac5241f27bfd62915663dfa92bd62924ad3e16b148f85171e2e92811d63120454126b189048aca758bc6565651ac522e32b27d62917155936b178caea0ef41dc8c7564b8ffa125c9cc56498ffa3fae24c8728ab873d0cae150cda19a3fac80c564792c6485c4d19190ac8b2414abf53818c3a4e02b21c0fb23c1570e90892252176570a922c0332bcd4c564ae830b2629490eb14962f1566490c95896332489510eb18925128853e9e7d392c4ac83575c790941eac7f22e42c988a2a47348e48a9563d92ba3c4c7d58201235958ee45c95f6ac7319acb1bc5cd25e145ce7e591729bcb37f46f28e24ac6b25741e491caac6753cc63c56319afe55a46c0562f99460aa46525151976e4542b16cf3b2ad221749d5529f9d6a4a7ab15c6230352256a88ec95d223a39d44fe91e4a5a303ec9685629970250f45c1546b92b62ea45da946aac4f258c20782a52321589618582f8ac47258c21e82a5209557ee4b195fb24315836185960cac4352fc69b561f8dda1bcc788561d92c221948d2561ba55e445e88b9112ac33258410a840f2391585e10a91aeac2b2ef40d38bbeac270bfc4dd82fcac232bac57485410a7e25bab07c32505f5583619282feac172acc4aa8ad7282e3e42b04c44126b5581e4af9081140a47cab02cf11299e4812b01c2b305ed3e665598f98ab972e745d895caac0351d464255ff881e0d1482589a3242d57f618482fcabf7271c8615309a6123c4aafcc5d50bae3c42afbc8a91402229aafac597236d57ce09a813d1f9d57c64a980d52bc5493664690c7191d3d3e8a98bc717b53c066469395191d3d6e07d91e29bf70b346fd82d4a463042c9185055ab3a41547ad8f011e9e49346795153ab3a454a889d59d222548feace923ea4bf567492f4f5dab3a3d72921d59d24854446ace9110a48b567492255ef92c2103c19f91c8a2e745ccaf6c3b5075550568598051282a1cb2af5c60b0c1a463a86bc6dd12ba0a9418390d6abd3077c0de55e7809a473aaf2c40d23f54d5e21f9356abc7254c01a9114abc315b479d94b912ad577e4aa805326c9577640e9524a74b2f2c8a891612749576e40e9144abb325747f190fd090a3852aebc39d073e3c4a84fd09f10524bfc8f155d5a8d22562ae9c95f12061394abf55d196d617145b655cf92be1ad43cf9070ab9b32343a58c8eab972f245c8923cab933494694549f873e527aa7ecfc929fa16caae3c7770ee646529f6c3bf27da2572ae2c5b513a616caae1d1e32b8315944ac55bfa74e4d32adecf251e29527e1ce949eab77381c1c255b9a27647a27a8c9611ea20ed4706ce0d239156de82e9007242556d66e28dbf1f9d56ce7bd88d91ff556c609d9064ab5f15b48db55ad9e7615b44ab83df06f556ae1ef8ffaab53427c45c8960ab4f255c0ef81391ffd569647a9424ab472554192804f239e028c7af55a192b623e4acfc621242556765f4956717cd495692a8b5916c1566e21e9599854a4d6aacbc9610ac61a64acad195140e429274fc5370a7a3c52740ce811d3e3c42ac9cf3b2979564635d84991e21563e27393f69c3b386c70e82d29c5338a471182d2a95f1f7495d94af1c420b327d9c9531f663c3aac6c21f23d941462e685d912b6258c21082a5087a4142ac5c65b28f93fee2108ffaa80b04c4a02558992c248044f891a6ab0f255c0938f56ab0b14042828f10ab0705dc0b9896cab0325bc31088ed242155fe4af919b140647caabec7d329ba0be2abdc8ab13ce22826f1c445027207226eccdd91bc646f2abcd1232a424782abbc30d12b955d647f9198aae71a2c79b9204aae344a40ef920aa04b1ea4812556f8d82257a7bcc6bf12bd39fe45c8e7ea4b323ac8ff525da4ba49645de8bbf176a2ea44d38ba6a2175484207921ca8e71bec451545183165142777d0a51dde46a29fdce751cd6461a9ffd3ff1e2e473c7888f4727f54cee99d8958aa4f549c4b05353a6a651ca7c0cf8128e549de7c09276a2a7))))) (q (q (q (ReplayFast.packedGroup 6 0x2574a3d8fbcaf5b511c78857ab89c6466aa85c6f12a155ea6859805323115e9e16282b723215e964ad8421021a4422a36c95b084251b2bd1c3bd22614f0e7ce93c32c9d447e335911ea757040c1c693aaaf4325847298e570abe53f48ca53c5826a3c3a970c05125c13e865c88b9b1f422562ae6c44312c5499663c926924ca323464795cd190a1d14a3a93c52f3f2f1c91f579daa4225828b7cf3922dd5e6e97f88a0ae2b256c4819714af33099413482f8ae6751d4b995685ad0a3ddabcbd56722295d164aa866b2e895e5679c96c2af2700e418591d4a5db4bb44ad560b92a62b14b05576f84ae5dbabc8cc9b2c995e3e9c99190af1b453c632578b8cd24062a9ed53d23455e2634c870eaf0f31e48a79676a13f37fc84f53738e824dcabc2c30b05f15e0e7929380af030c1418f82fcaeff0c14972577d832a064c891945d23d953665cd94d8aef743dc396577989ce46729f2c24b27c93ea626d904ca047408c7d457778dce247c4525775a33a27d484056f9923e1424b7c5773a00e41cabb8d1232db15dbe12a97669bc709548918de29e9b3d340d5576da87a4862918c18f24615dae85d9646aed35a2c7e851e59cca4792bb3d123224d5d962709188aec748fc92f507b8a1241ea97dcfe325f6125c7f2510d99c64432bb0d56b19095d7e672910ca45f0644917575d83aa5792badc26704c2452a9acc7a326b15d667588f14aeaf27748265755a24607340e457538b9a4e049124fa19f425b42ba8d3ef25ee559ca50914aae9f063c7ed574d83223f6aba5c69129314c564ae824326293e362e693810bf13e7e7cf8f8cae935364b4d574795d63a7c574574592aa139c3fe93f92d115d0e9fc90c0ae83132c26f91f6ae7f4e348f6573d93924642b9dc2392a294a1e955928706655ce696d8fd0ae6f206cb2d56d9839a048cb6c57359f1e4922b99cc852e63326cb28572f854a0c1c17c572d9f9e3f62a2ac12328a95cae01c830b23ad5ca64aa8e9f2702125c8c2572795d64c1c574572592b2175479f52af903a176c2aa85672be9594eb5596532b9a4abca6191169f2b318c7ca572399aa339ab90ceff1cca3852935c90123313e567ca914f2d553e4e4ad92451e1e3f1e0c88fc6ad2f2404987528183a64b92a17c7a323e94af62cb92bd1e713f1e4ad81eb1f8d538ea718ff0a93f34fca4f8d40aadb55b4a178d37205a35149409696aaf33f3c89e53e5855e4f92ad1c2512b4537066e28dc12af155ce3718e4b2ae55a1e41085d52d0d497e92f8f929ebb3d747c95261a4be49827cbcf5d24c1408e8118f969f3f408c7cf564dac9a49aab8fd64d19815946b268cbe9e933d24b285255a4aa594291fcbe1247d593e5bb964eaa4f5b6ca9356bfad7e258ab8ec7dd21521fa417e510ba216258a96cd43d25b1596e3ab965aaa6f36fca9b571b867a049c1db93f29d0350f42ee56ad8ebe5ab2866c34d21995b5e21996d6ad1b2064b46511d9cda4472799d5c11e6555861a09560a8f71b7ca3d4e639cc63a028ddc03501aa05d402291baabfb0a94afe57198fba5122a52c95501aa5292b8bc86f23fd5c562b694a6ae272bac57496cd1db15c4615283091d594d567539354a94f256c27394a6ae1f08748f65245848a491279fcf3f12b15c360c7819128b94d7e272935eac1f04940908f0eac1b08e4185960d1386583a922c12524895c2e6a28d6f2d2d5c2648f86f111415c1e2e686569beb44246fa91b0ae0b2f1c91c5703a6ea3c52b68d6d12b95454e6638cceadd33f3497396e91e293dae1528f6aa46f48dc8a9570192c222dc34c90a4adff54848c856fd8fea4e7ab24c6bf2c915bee7308f10adf31fe4b3f56f7902a25842078fad27695bd6220819326d63f3c17b538fa4f64e3ab79d5212c8d5bc683e8fa0acdb394cb3656efa702484ab76c81512c15bae95186aeadd31ae434b91fcaca73264b2956e7a6f64bdc74f56e592a600e40e691d4a48f52fc92356e3867e258ab68d6d1178d5b8689b8f12adbf51749f053bbaa72325c7c093bb2c615b769c0920aad532bac57496a91db15b6e4b091c913224712b6bc3c708165b5ab6cc1e503915b5e18781d523f54b4609092d0a2df41fc8b756d5a5de4c4478a56d3a176485aac0d58112b13b867708eb6ada345845d456cf902a57dab66cf251d3d5b2e5ac9242a19b048486656c983d6464ab63c96303161104afd53bbaca64eeca8356c59bd6475ab61c91f0de25abab60d56d1a6d3dde8598f76ad7f5484b13568d8b9e5a32a43d52121d558a66468c8f2b9a58a28f5d3fd23d553ceb2994f3290d5af664096aaa2334bfc88c56bb81c6536ab5ccf231e25446619f911912c15adea849630ad6b2f7c91f56b39a7e575c6a056b196ea593ab57c8a514122282b56c4c728555aae64b9652ad533c8c74f56a79e8e00e48d1542b8ba250aab52c8a713d222aab51c8b7102a444c4f488a6ad231b74b4856a18ad6219c2b0861d23b95a7e9398ce72a2254e4b4a569da0fa2e72958d07d2479586eb0d92b0ad3352fc6b79698ad372f6c8a956999a6e3514b4bd0452885444e40a9118a47748ec8895695a4f652fc9c7d38f24e95a4e40a90daad232054b4888d913d24462b48c8d921b55a3e69f96411a815a362b69524ad1701349615689ab0a3c4424c8f86a91f164ca4756798d3222dcb3c56878aa6) (ReplayFast.packedGroup 6 0x1ca2701ce031e2560464a98171259a3f04c07c07928c150168bd9404b01b38147894f5b9eb62582c05c07528c1389e6fd8e26b013256c3359440b00f4c7c94f8f14a087257445b9042a013110c80494e39416228a7acc95d0db6576281bd0370e9a3d629a3d347032a538a84dc1cd21356016a38952aaf7b494c4ab8b5916c25ef2c01cb9b28d62edc9d254e3839a538a6f8cdf11bee0b3ac00c7f50de21afc394563b9e9658eabffc17f12ad5ff6788940d26015fee4a990d322294f8e4ae903b04164f8c81357f9a1521fe417e57f7842a0b5aabbc7e92aed5fd685a9688ada3040ca4a8e0f07013dfe7cc925316c25ac45ce8f7f2da22562a21cd45208a510abf9c3092a295fc645c88a2acb7401c8ce543fa87e596abf7c4cb24215b264aa80812d91486e194831f2b0554de78792bf2bcd5f264aa8ad7282e3e8abe5cc632f0d510e928944322da57347cf55f38eaa257a8c5d2ff067e5c0288cc34f22313eee18889529d2725642639660afa30d3ca5c577992be1fe4bbc53c996d62db44ab93c92fa1380e7018e0929295ba6a138f14ac8b257c35f9644a46b1afc3fe8728aadb34ccab654fb8fbe53ea9b7c95f27364dba775c24f1dd55e9e2ce859b2345565eacb8960a06f4d8c3a78f589e631424b83531592ba2324a9e4eeb9dd6258abd1d0af04420e12b8cc6db2e315db62e6895b086e107cbb656578eaa595aa60c279228d3bae77589529c1b38348f14eeb9dd60a9421e8955064a50428bbd3a91fd93bae775843d22ee0d141ed81392982257a775d59b12a541be4ae86dd20dd45e67fe9380af8b44a4be24fd59faa257aa60c75507565be4a605177a2ee258abd7c8c912b945de2c9834f12c222e48bb97af20a22562bd7c96112b223d42b1865b07b64c7cbd791791dd610fcbd14eeb9f925d3478a8697232a281c7755179af5e256432d8961220e131c4ae86990fba5ec2775c95911ea4c7ca7e8ed71dd55ebe4ac865b12c2441c4a984c72f5e2554b06843d064a257434c91792f6145de4b088b912c2256447a8563214a1a644ae86911da24344bd7895500a6196c1ed843d2f465f74a7e895b263e07acafc8f1712a645dcbf557078cd65c1abe6c5092c713f6e7e4961caf5f258c4a997af12be3f6c4ae97cd262a25649608f31206e256c4b0830b11ea158c32d859311725e9c2d68fc90b661a4491a927905265ba421e895f12b20f6c790966d263e13742658fab2c1a57e4865810102fe141472c8e931f76462caf9912922815ba6bf196e8a06f25644af92c1206e256432d89610b2622e4be54f31af9a2574185945f262a5fb44b1843d12c2256447a85630cb640dc1ed834f0b2622e42d68fc90b6648d4b35927907720a3479889590cb65f2c4b04f3192b610840868ffb1e62452413d9641232a4c6c34897c92a6e486caf98e39289a4b7c0c0816eaf975f2cbee4fdb92b24b044b1843d12c223d42b1865b206e1a6446490a50b265f24be5895b054a3f6abe5c66b0b9a5f2abd7c963087a257c15987552c4a257c4b1843d05661d5c3ac930312c2256447a85630cb640dcbe6895d0d32232485292ff2a6e5f244ad92190b9a3f54bd757e392c222e440a97e2afdb0ebc1479146afd70c2c7e79514a30307bc8c05017a7ee405abf4c1011e255016a028f0ea67b3ad4bab933cafcf131c88357e58cb6158c2d957e392c2157c43390d0a68307649a057e1a9fa3e362658f8ca2b3014c8ac5345a68a2572befc66522755d2e40b974aafbb25844ac96610ac623d426590d11da253f281bd03712c55f6ea7e90d0a66f4cdc4ae5037923e40dabdcc7a12f71516e4af890328b53fbea7e88489f77257c3d184dd1f763fbaacbc8f52b2d46be273895aa06f254cae697109d73434c0e4574d92b215742d98eb124495d3e2ae9752aa6f093ca9b974f2e9a3c3c9e28eb8ac3b258497391a72c3a40da85cd44d217246babecd4fd234d5ebea538e9d2f5d565e4b088c92b2d5f5e8c389df23095f5609c844507555f460bf8f129c47388cbe857d387360e544b657b98f3a3f3424297b8afa3386c1be57cdaf9a258abe7c95d0dd244b27ebc8d712dd3cc621381ed1e61370607c80ff1b815f3612797cc9d97068ca264e1386160c0abd3c961117223d42b19594af9b256481d97cd25fe0d144b088f52a393fbe18090a91fdd5f3621e97ccaa33142ca8c57cd87b65f34bd389ad02720eaa9e5cd33205a4f2abd3c95f2f4e25744a987552df20adc4aa832528215e9eb888952aa7f1754a9f4eb980a24ffab3dcfbd2cf55f364af89590cb640ec1ed8961117223d42b19195214a281c2c997cd2f465e847e48fcd1d723baca1e97a69d735f344a98eb91c26589275cd7a712a64b848914eeb92be1d542d98eeb1f92256447a931f21ca53f4a0f8ef31d723b2c8a4895b20e21fdc7eb8fd3123254babe6d7cd12b2196c81d97a712ba1f744ac896111ea22e42b190a5287a441c26397b0af9b5c444a957c9af924b62be5c6572f93141486053c5827a4f12be3c95d05121b6c39f92889c0f381c7079494a5134a244ae57c59e763d5abe1c5bb22755f061d091beaf7f256c0f597a4af7b4f0ca1896b0af77040ca5b57b9a12216ba904d209242627b44ad550b923e542aa82d5051a7d5ede20e841921715ed648f954b0fad5ece99993fd0b615ec689790c0af5f)) (q (ReplayFast.packedGroup 6 0x1cc48599587218261fa979c963088a0d3c15489532c12095412b9123209d590e85d9216b0ff3cecafa54b9aade1e348a694b8a36f5c444a94de392a64d2c85d84450fa20aa49ad825504ae564e4b191232e794d2e9a5843f12c54d2e4af8963069e25849a589530a122554b6c8193032a62144ae850d0a16564c4b189612696254c28489552e2a256c4ac855b06120734af896d903261434285834f07ae192c328812f1bc60fdc7d6802f1bf243048db98149bc7254c184850912aa07340f2834f07ae04bc6f18953039a57c40f290d92ee24414c3f5593a70a3c42a02c9530a122554b6c8195032625640f2850d0a16192c3288053280a3c7486094b52b265492c42c3bd1f965d1ac3fd847301d4d2e4a98963054a0d3cb8a895b025e0734b0497112696095412b90a922465dc44af81c912aa608c27381e7233650a435d8f0f1e365612b8ad7150316258ab8ac445258a254ac40c963087e62040c592c512a562064b1864b12be620428485050a025c544a98f1130fe62144af988112c6256c28485050a02192c4a9987f0ffa240ca53856b1e7610fc321812f06ba064cb2191e112b22584ae092ef25e6620ca6e824312ba4bec152885130fa4642c42d8831e3a254c0e6843f025e4afc12b81952ee207240f39429856206544a983091eaa01d49a5942923f247bc7169286b10762044b1850912a610fcacc587f887e5c42c40d88112a6256c3288963087e25544ac89612d1a61fc0ca8193257e4364bb88f1d296a6152c40c96330fe06540c992bf12c610fcb8d5131a2f644c27f2c73d1fc961fe4b1843f12aa5b644a9587da1765622c3dc17101fa055a9c4c73d271161e64ae87dd2a793ed610982df0595524e152843d305948064a995892402257481d803929263ed47e558779da23c52c3ac9610ac622e4768587392a647e48e98f472ab55396210833f29c961c645c955ca4eb51c483256edab52538c45683b52dd943fe74490feb05f32ec66a92732a2249ecc179274a35f255489481df235e4622b29d6ab2ca61d146464eabaace073475554bd9e7652f2c37cfe325ce15ac42f586d849e618ac35c591260161a66e68dc91e46255474f80ecb0cf1bbcb9b573d92c65cf4861586592c20cfcc26c9611e2642bcc26514d9e7604348a65303a60616b2c31c2a52fe54f4e85993d2aa6f07ac029816eb00b25841db9012b01f254c7e0980f1e255d1e09393f29ca7395472994172e8e25527a4cf4916d649547cd8b4513422db27bfc9630886248a91bd3eb07993dd64a98f471ee9578e1c695e2a17308ec85c57e9afd2255abfed08d2ff95fae11c97ea9bc7095c6f14f899f1248da7bcc32521523de480657f59e725fd27d2ce471f493e267c48f7e9b7f36fcc0253c5a78a54dab68d6d112ad5ec650497b0aea75d4c4ac567991ea59e2b09c7f52c2559267209648a42b205cc1053e3840e4f8a99ecea926795fb611d97ecae331d54b8c5793af26254a6e0cdbd1b81447e88f8954aebb0c64bae572bae56254a9afc75926bd59d63ab9674a09f258c8279218a45f0ab4917575792b65d5c90a57d7afae2552975c25125d549ae338926aa7cb0d549f252c18eb24b02ab9ce452ae548ce7dd9232a72f4e5c66d52d592ba0c1c96a572f887a090cb9758619b96371c9e44e899ba237349e45745ae8a3c42743ce871d1218f43249210b0bf44a43359108a6172344985524792c2349c9234e0191b259626ebd0af2291386670c8dd71c0143e6a1e90bb23213f567ea90f89f2b3e544ae4de1876a3782c2ed43d1faa48629eac95f12064f52c2dcf2322f95976427919aac3b22e4b0e4ea19d425972813d03b204d61667e49806b0af40ecb6d5281870a26641c055e392a60e2c7e095e303aa4a02c2ad2bf2b354cc61a29330b0a74accaf056fb9d365beac28c5c50b5d613e1058dfaac2742a4b09584d84265b6a763d03b05994e5e66e90a1272d5ffe562895315aa255483e944f16d62db49d997ff2e254ade10382ccad77255c0f29102ae531874b9454dba9b65aec06e90aeabc7578c95b90ae9d8b3b14763919ea913255419280532911475e0a7814b23ad48a606980b9017e02f405a9228b097034c95b5849861201d41664fa58ace3e92c23c2032b19592646c9648b08b082c8e256f98eaa5be2bf4d08722820124bf4584391b22054abd4ddba282376c7ab54eb91b253acb8454e3a9c62292c20d7c5307f266c8de583d92be240c26f957eb0773bfc72c8e14b073462406d8530a45f01d4917561792ba0ed4b0b4ec99d923b4c3955837a59e60d611095aab067256c9b185cd25d960c666a92732a2249ec927902322da4114c17cd451a6e52fca9c9153a2a633a2bf3d7e712b14fae46693eab05b42ecb2355bbab760deac15c95323f238747e0582999ba336c32f8661304948a67028fed24523c4ac13c443232160963d587b312dd608e7ea9218b0431a34a4c581f898e4ee2bd1d7a31e256076100958cb03725847898211200160664a9803701aa4752c0bc95f0fea41c270fd56f25a55eee78990af2f75558e15d9562a96352c482e50158fea4052af0cce52a0d465e7a391d2a85b5284a1691969ea3258410a8f50a16f42dc4af55af8ff23fca8dbd1b71e7656bcaf089571c3e52dabd7d03b0416081c85297af12c160564ab92cd1e26040ca4a5813a166) (q (ReplayFast.packedGroup 6 0x245c94f90c91fc643947579678a53f111c44e888f110a5cdc4ac88f50486257434c8897253e4f3ab8ec95912a6132c263824312ba0ea412b82552ece5d347f1971d12bd5cde4ac89530996131c4b188f50486257434c83a904ae095444b8885111e227c44e84470bca2124b9b97670b6653f475987372e3a257ab9bc959049e090c4ae83a9074e095c44b8885111e2274223891d122e257cb9b95f9320e60ec4ac90c924614a7e4ac84cb098e258c47a929f12be5c76121895d0d32479c70a824f04ae5cdc77f983b1cca3c44c738f1b1f9e5c72918c95911ea5c0491890e4b23f0c2ca8a591d890a4da2c8dd4a1098e4ade18a92b6ab5b3fd411195acab57088cad559198882072286fc81521bd645e6998cd324e633a4a8895392c6252fca83938f19c664569d8917cb22720dc8cf5911a9ba093c121895d1fc64e7c4af590fa112257aac1c2dd05b2560ac86d2551f32494ac85c243087a0eaac84c053205d641e7228e411192120c9815905aace196c0e150239f3e112481154e795d6539c57455d59cae5752c81cf7b07ae5aba96ac961079208547ad830725aa3edc713583fb07e3d5ac80c34f2525510ea5f9442aa9355244ae58ffb0065ad2c7ec53523ed57a6a3895e8b1f740ecb3558f992b223c49f758f79f763ab2c7ad007203d604e4aa98e53026464a933d2d71fb15f7e4ad97570cda5f7ab4bd36331aa5a5a918d43d0b9a258c4ad92312e59581635e9604b0b7616c9cb5155a2aa336a753ce591d4d52ae4af86bf29554a06110838b2501498e93192672c663212c79d38d30c563c65c89802b1df3e6492458ed89ce1ff429858eb9faa4fbac74c25504ae448aabcd2452af13b264af86b51d921ca483882b321b9639e36e9398b1cb014c1929192adeb0c94b7a58b7aad262dac71c2a52081455e4b0869510ca4692c49d89322ad638634691a4a80b2f4ca02969ab1bf2d84b58576592aa5614bb28f10b1bb5174c6dc30b05f16366a02923ea34b46944b058d7848247b2c6ac66d26c5619603a91da9ba3373c6e88dcb12c2103cc32545583165152c69c953307247e2c68c33f27ad5656aca8960aeff0c3cbbf4de19bc22572c67c7f50d76466ac66c6b30d125812c65cbb5179563264b182a5081e5584ac958c790e221d44b758c5a1825fc2b5ecc79229e5af2c61c96303164a4ab5dd6bb302963063328656ad47093cb515655aba25952c5fc961116e469c2b18958b17b1b9c8894fe5892e3f92c5dc95509ba463c74a91f29fff043485991a91ffe5abac5cc8b91f9162de79d8199294d62aec558956a9db53b4a5e58b59cd61ccac59c4e70ff23ff2c58c7f927a962be4ad866b09ce4e6ac56c95700a6255c08498ab87be3d5ac54d4a124195eae3b197aaa527258c210904eae5b5cb44b1570f84065c3a846cf11211a4a4ac53c6951e295a8ea6e82392d4562461459890a35342cc7bd8f56a34b46944f191a8b14b158c2db58a3a842553ac50c6e7116e538a98ec5972d194c6e475896ea7db4fb498d931d12b9627e47e866f11ae46628aad82519b95c2646c9708ac2b58548aa94c2b10f22fcc43589d876a4fca6efcddf23594b2e4ae831500724b2a7c4c2052e1d48e6a278b91247a3e649e18fa112b248e47c4962b29863c949e4553faa7e2562be1cff72f85405e2b59016ad475a8c4ae589b8df63e1ac4cc8c92329625e4ac865b2fcd6256a9c95071f0255b2a63d4c707260e64a404ea79c82390cb0f87f50e513a8e7518ea6b12727c48b34ea79d4e4392b29cc812d56594c6475889ac566222a21cd3724fa510ac48c20f2359623e3948ee50e6162364aa87fd223d622eab495faa58f0a94963531589064c52c44d1612986256c78f96151e25598e720908d30d56026c04966328815d069c08fcd2e823c52b3ac81f2ce9621e373987eb0fb137c3d1879a9b7f00c46df587f8b26247ca7155af92be139c48195aeb107620c895987f0df6538ac41c81f0df222aac3fd12b20fe57dab2ad3b32caa4f22a5cc3292901561e2c98f4b2bd2255aa02c18b29b325645c894d8a3f7073c8fd4ec39e221aecb0252fda87a3f62a14c95f0d6a55fabbad77512bd46de8be8f1f272d4f7e4b08563117261d489597d89cdb257c7e686b50eaa605a8d0d34b12ad48069a78fe2a61f55a48275293a99e4852882d38112b145962228963054a515e4b191232095378e9a79398acb34304b2c534ba6961114b8d825704aa378c4b182a52b256136184980ea027404cc264de3881e258ac40c8d311b64d8ab8ad56920c5554eaa985570c064892741d77125e7095c86c534b92c24d2c979895f12c24d2c2228e832e2a256cc4083d70c9618fc32186510caa04bcab48de328ae142428687c50f7a1f243b2875512c62554a678953069e0794b6c8f1b039a25649f7916507de0654af8855b310a537c872895d25ea188487b84d3220a4a4c86088b72cb24c3c469935d1e8248048d08ed122ce4d8c81d887d1cda52a49ef91e8a8af378c4b0934b088a5c54154945712ba258c20e88b7236e254c0e6960904aa095c891977112aa50a495f8f1b25fa5614ae0868d1d864292979d2f312be1114741971512b66204325863f0c86142428687c50f921d944aa94cf12a6258c0f296d91e360d3ca028959032a48742ad9885217643944ae90f72b0e1e2ca5c558787ae) (ReplayFast.packedGroup 6 0x559c4b08f83234e53f47e489592fba132c8d894691fd56196c32922f00ea401c16990891d7e553c35792a3254a65847408e431ee9658630393f92cdd6556220824332aa258446c970d29ba604acafd0bb218565764ac98672bf23c442ad9224b2b751a4318863b0e8225bac09d58721bd6556a2e824504720c2ccaa9813048a3f3cb8682ef084257eac09c95f11b253747e786bf2c922554040981308820bf2caac24328ba09147e788d91e325c34a6e907f32aa55eacacc7f526e1604e3fa981312ad655e10a840f3091655622584212bf5654e20d841f28995f362c9958aa2a35d3498f96699e2a4b9cb344fa1806e46aac28c48530a15ffe88b93c9256164f6a8391b719c538164ab805303ca3812a18d6b128623e3abc7c7f1247f1f6c3eb507da56250c4a2755cda59a3c4c0bf95c4aec73dec1ed88a89fd7559c7c190caa85f257c26e942ea70723249c15315a62a2572b0fce412c3e3faaa56d21712b242ec2b194aca2b34564bd44ed39d9e3b4c8cf546b9d0e51aaa6cd66f24254e964af87fd2afd64e6c7792b0a6e74dcc9c052498d321f748f354ab92be1d8ca55508b8f3a44ec84585b923b9470e8e189ad238951feb0c8e0d28fd50fea1f8f109f1f3e3cb278b592e69572e4b0958b2a3a3e9624190c0ae6f3e74b4e9737168963fe92b98feb29748f4743925d2c2a652a786d23d1d0e4974a35994aab5b173cad64f45b2863d12b28cc9d2ca15c7e64e971eac9b3274b26526399365c7aab5d56b24c53c1eab58c86a8eb51d4931569b97925a6a7a4cf49173d3e167a48f84a4ab49545cf4e87a4aa2e8291ed2551f09513ea27923c9f3b513c5ce4f999f323e72929cf9924a53e3e7c78f9c9fff3ffc4ab55538bb6554a85cd0b912b96336c668f10a79b4f347434f099e123c1c786895d20321b6c94452d5a5aa2572933d26712c562eec5d895eb13b0cf4c4e4ec3ac3e3b0abb7c9bb2edd3abe757895eb2330654c8c5909b212255ac8fc239323d5b3e46c96ceb19f1d84c675893b1262572c72d8e512a962cec59895eb16362c44af584bb096254aa5dc8f1297539b672b8e6c9c03205470051af83ca46ba6dfc23d1b7d598e72196629c97392c7d25077a0ee25528fbc4df23ed5eae4af87f92f55627e48e989eaceb1b94b3a56499c86592299ed33d12b55fb6bf6895cae971d5cba54dc1826637029afc5d126bd575672795d4a7874f0c48f95caaf7b401ca5555cbab962d145ac97bd1f324922bded5cb168a3e6c92a97bd32722e9c4ad8b5916c2593c9d294d92ec55ef6bde93c32b9a194cae58957168a3e6c5ac8b61328a319492a8f8517222e7c92e907d12c62dac5b6818503020a944b1818b06160bf4bc08329247e0cfcbc7523f92c6062c4b0958b0ac61c047ec973d25fe446a83ecf992d624924c01907d247d5ef6ae58ad51f1e5ef45ac8b4524923e6c92a8ba1327a2e44c0197632ffe3e82ae5c9571f32494c92a8963261a64e45c88b9f2c2a5d8cbde94d8a787255c9e18f9924a649544b1930d12b62e9cc9c97bd274a5364bb153c3958a3e649299255168a4f0cc9e95cb12aa2b5ca0b944f22a23e84bb159518ff2533c3eb55cb9f32494c92a8b4527862e84c9e8b592492572c7cc925324aa2d149e1993d12c6651463299511f32494c92a8b4527862e845c89802b2a3497cc6c995112c65f34b97595192c658e445f85930a02141422090e925fe4304b138960ab97256c5d4946b2ec6572c83e962b178e2ec45c88b9ab29f257c3cf86b320e1485637187612429512636d9448b29b652422096d92ee20abc77a4f5d8b2622fca715769848610f4bb458ffa4ba63fac86d90d17a664f45d08f5d2d6a2e44c01594bad6a3d7291fd23f24bd63fec7f8f5ca47f3e8491f5945b28a49547cc9252b28b3e145c88b9f24ba4984ca29802b29300c409b9947848a579aca2cf992f79650e7c79252a2a32e845ce9150ac2b256c5d39161319558aeb1598612ba25852ca0c91f2f9964fe1089146b27b3e145d0925cb0f70f24c3d53a597422ed49d2593b92aa2b5ca0b8f44a2430bec890895eb2732e9c4ad8f8524b649748b08b93173d64deb2490b511b241fc45059358472093cc43895cb2670914c96572b839a5caabe5d7cb12b964c663c8c8129e564be575854115d164b6184823f00723eca923cd2724de54449919246a06b40d44af581392aa07acc0951f992a60c6c8fc56c992aa0c94b64592ba03225bc46a8732b083255c8948f3b308164a67e094b0a6e362d49b8592792c2257410a82a51c4d52c67af90a9296164962209710b247090c7e856c992aa014cb645921aa8a451a8b5c8b322d540ae81580f0a91b25748cf916720765232c22d84512c141860229060aa4b2584a92855b10a6469aad9d5b312ad3ad67548eb5209948c67a380390b596406c808962a79f254c7e080792a3d3abe27387f92335602ec058952b183173432c98c0b16b62d439451f78996187c3d191f6ae0325642659660a53f34fc6a08879073a5952b9bd3af12ad53cea7996aaae43257439e9720ae3b5c741d4825704aa111cab38641037e448c4b1571dae3a5cdc4ac88f5112e111c94f824312ba50f447a83a70bc2589cb80529f8ac6432ab8ed737220d432648e891721915cde4b1895911ea090c4ae8897110a223c44f889d088e132cb9b971d123a)))) (q (q (ReplayFast.packedGroup 6 0xd3ca7a4f6b92be67744ae8f6b1172679aa53ce6128e5679e24c99dd33ce0a94cb7891f294e67a4b75930d12a55bae32d85630b2658fca8e98750b5a1be4aa796eb1ee967a6ca0895aa94f4be4ab48421294e256acf3d0b33282569c4ad59e5ac4e103cb5f835f3091678e4ad890309ca4d8cc2059e1b2be6752cefc65b1192158ccea520992b6173426f861f241162fe48184e529556716a6799c4a40f1964332861b240d629632d85933149529e2e6866b315e529c9a78f151d3a533cc59597b9cd665ea963c76f2b9d59869e0966127de1df487e59ddb3ba256c21092c733ba256c21092f9054a65bcc5f99dd12b64c344a958bf8cb6158ca8e99070d1a62fa963c33f258d62feafc99daa5f34bfc82750ef8b9a19ac95189d526ce41e438f90eeb3bb677419f96269c4b247ca5a9718b3bb0a94cb799dd25fe257c98785cd116e38944a992f9054a65bc4af99dd25fe4a4c98785cd116e19ac27398af13aa125c9b38f150d2a1ad48f98ed70ac6465297cd6d912a9389632d85930ac638949f794df263e641c78a90c10d2a1ad42728e7d232a3b5c840534991ea1a649a487dd0eaa4cdc9ac92f8b3bb254c2e682a532de676ccee85cd054a65bc24b98beb3bb5b644aa592d848a0734c9659db8cb6158c98f97d8b3b3093cbf959d7b0ce59eac5fc65b0ac661d4c0398beb3ab56247689806a9eb049ca7a59d384ae4b6ab6fd6df259d67468598f7b307d642e1eb83b532156196c3282f8afb325842c988b90ac661d4bec59cfb07a3f8ace6c17f2035659e5a293b332cd672eaa291beb39318d42ae90caa7af0cfc9eb4f379e6e59fa829c955064a036c82959c7a1663cec8e659c5aaaa3c42988c95b12064c42ce1c1e5024e0a94b0492f304aa5d52ce0d43d2c4d377e9b19756b0431b8c3b098209f43257411c82911f4158764b088152c393dae11c84411ed5379e6f38dde9d473a8c98f8f14a7db258498f93ecb37f3a9478a59bdb2be469a9f6d2e727d94cc6127843d2661585e2079616ad935b2478759bb9e4605fc2e459b9af9632f2920d8f9318d3d6e4b0840f054a0854183998f048a08fc7ad92409bdb25541928ded2719429e89190a6a3271ad49c053d7854a103c9eb599f87ae667a6f6cded23253b1e8d290bb1d8d66de3739950ade7258c20796f2b36b22dc86088a2aed7090cbb559b3a7565e8acd8c1490282406acd7cb91300566b611f92dca777331c4af88d30e3245546478ce72775666eccd917ca30310741949180b35708542078dfa9fff1bc448f85931ffd66a6cb099a7862a01d4cc75163aec2458a9bbcba926ee256acd2c5bb2405594e6329652b2cb31b4cb259a392c241041b89618b3430dd4ccfc3791ead594e87f965327664ac287fcc6512ba3204b2996ab21fe4ac2b3dc4992cf56676c328fd09c4b39a473285ae9bc325841a2895d076a090cc93561792ba0854cc896171bc237ec712599b8b764552cccce691cca16aaccbd8672cf53d3e95f82f8b2cb3c1ccb2562b8aba57129bbcb9126ee5a6cb158f4eb05f32ccc17599591a622cc45254e991b253a2cc9c66b1be9664610a840f05a9663e10a840f05995daea6e88d911415e7647a979d2ed5663633686652cf9662e0c58962a0c3256447a93b89b97372c6e489551f824182cc4d44f222e31944ae967721fe490ab28c2a5060e5ceaaffc43d2bfd64f6c9e8d28a2c75cc48b19650a887334c9378ce72a2254e4a21553d883a10644b651f9852646aac00c8d9300147664a9913323b247e47a3953cb30f165c4515985881e591ab11d4a7287a588ac4cd89912c154fe32d947b2a7e3c42cc1c8391076479acc0d4a123f165fe22091b09bd737ac95f597da8b2254aa73d4e72485649e4ae8961081e0c1cc9353d592be1ff49ea597b9cca467acbcd1290cd606f2cbbd123037965d6124813d31396566cac895eb2e70df44e48380b12362444ae558f8cd6563acb8c3df1c0959ce464891511e21f84b39572bae56254acb7d0bb2e7965b64a994812ff53ede7878fb72b1961069059841242565aea0b8f4528625e7cc6c8bb12db22d147ce53c79a7e21dc6a054f5877a642a926d24d29e95936bc896332c99440e4ab910302ea44a49e39494b2d325747898fab1f430c2c7d05967ae6a4ac2cb2d7312ca258ceb198c80b2c7513c88b54a592aa0c94a524e81afe2258282fc9550102014c7e0905eb2c336fc787593f92ba0a2cc9f52a5aace196c0df4e8f9ef6255c0f5810d008a60fa904d20b2f8a4822742ce851d1e48227cccf992c9e2d64c77522da15248b44e182faa547257c27393a4a36307940de556d88826192c18cd2519a649cca8889611a66333c8a998312a7234fc6a093b12ada0e7cc9e583fb07e255ab4dcb912d362562c2cc9590b9a196c8b4570da4da5444699973119a6645c6738ccf2a7232eca5f96ab271e320494f8c6d25625c12b92c63d2e4a5612b4dcf4f2d3645845d492b09c3b38a470e837cab07255c7ab908703da560c966586592b209147e7824330ca1084b86921925fe57ec4b091452b0e255c45c90c3217661d485d89610ac6469c32d864d261a6162c32c42128ba3c6411f82451f9e5c34185844112be551c4ab810d244e4c340ef95b112b2559cafd95932432258485d92ff1f0651f445c98712a3a61d47e491a720761c04c038eb330ca) (ReplayFast.packedGroup 6 0x125cc52895d18c662a456a914f275e2b149298b5916c25ac4743961531b2254cb888c792c025cc491e925d24c251d482b895b22c22e9c18482a519de34cca1e8d4d1ade2e445cd8bb130f234940db8123203605c40ba968f305e5aac6408c6d2e0a196c8eb92b129423e8c8af9712b0f3256c335895d0dba275424b943d067e103c8209403316e378c0db99d0b153254c18482a505fa02fca3094a112b650f432d946522be048cade92c4b14b254c79b82a51dea58d2ce1cd3f1a825414a29887727b563a6b1a818b12a63cdc18482a505f258d4c7499c31cd23994c5259c3b38625746b78d4d229e5b146598c6312a63cdc4aa971118f258d4562925332762b5ca188e872c2a6364b009731247a4974930947520ae0c246638cd324e6256c4af8cef1a6650f4c548ce72a723e040f281b3024657c4c2598792bfa0a94859833f2dae572490d901ab0f35accc3c58a992a6616c8be80d50ac21874a30865b3151670e4a98f37054a3bd4b1a56c5ac6a062c47a895f0b2658d4a1e895b2d8a257445b86dd0d32670c24c99d72582156c40e92af2bba462c42490a51e760e3c87794372cb25c74b8d59c39e6e254c4aa99c332f543be4ad8f7b0e4e0e0cab490eeb2f7254cb1a8f3712be256cb628955198e456c4ae914f158a494c91e8ba722c2496c631993b15ae50c474398f124c26364a3a971118f25804bc8926d2bfa22dc36e869932f60a946a68d6f19de34cc9d790b31722397c5cd8bb12e0a31b464096ab2e3e334c67395391f0206dc0d981232be25a3c9c794bf1a4a0cfcb6b95c92436406ab62c95f1e6e58d44a990b32d8a675c78d99331de95b1679b8953329a2552c99c2b11f9e517496d4e5f9722254c5d38ac525622d64be44de3b15e378a79bd6351e6e062c4ad5879a71e3494a5f4fa98c3e3ea2b4acd6f2d293cde79b891f0a1258e279bd6351e6e062c4ad4f379e6e2574373891f0b2661e472f850b269666d2c3cc5932c6a247c0d981b71e6e2574373990312aa61e44a990b3307e040c08482a5061257c4c079933024e0d3c80d96c5029a60446f59746b26758d44aa89530612164c48f81b32be206dc79b895d0dce640c859983f0206603c4af8f25021a3cecc998f3712ba22dc48f90e925fe5b0c46d88d320c258d4a1e9879318206cc3738179305666d472c849522ce467c9c087e10fb620ac417882312de483c8ee88fb1d0a3c52c99c1b920355b164a983092d8a4f1495f98469c533c44860868d1d8560ae4a98309054a5334a50913f3023254ca3080d901ae05dc0b8814d302260acbae8e289e6f247cb1a8f370a12559279bcf3725fe25543788953062a00e448f96352166491415299332c6a42cc09492e2b267640c0db81b3307e445408181091f8264cc733d81d1f6538a6a9e8e29212d62161a798849e6f1bc448f99e72c7d4b8e4aa998ba48a254c18a81950326448c96292cf28ba081c7db52c5836e604480d5879b0f258d4962998b12b561e64ae86e7116e61e472c86990fba479c48f87190e2e4b8c40e881b296a3cda971c95d0dce247c9715961a9966582956c12525594b16cf392c51cce39a4903895f2a32595aa7dc91f0cba22d4a7d5789916e1f74bc452c5ac6a254c01c88f5287a0c2cba88e6d30b23c52b1ad63511ea4b14c96881533ba196c2b188b90b263f244ea895f33ae1afc2ea96871f9a59a426e91f523e61d6cc459524b3bb64b4962895333ba2574b95963521664a444ad895f33ae3c6ccaa92db30c94a46c9692c5209258d2abac91d2ae964b6962963533ba64b432d85631172164ca3e8fc90b6639647ba848b2522554c4af92c133ae43042ea8ff51d4a46e2aa9c9d50b26196ca3e8e590ac622e47e4895f2582675c27390c10cb6554cba9586586163f3cc32592d92a667744ae96352e564b14859895f33ae3c6cc969738aaa7554ca14592db25a254a962c95333ba2554b6c99e98cb6158c45c85931f9267a2830c7110e325abab95d72b1cd23994c5255a7b096527ab2bc95f0eaa247c24a86f130ce4af4860979521d24c6438f88db116a44ecc0b572bac6a23d4cee90b3123e5cac4a996572db22552b95c65b0ac6164ca3e8e592d0a65044ad972b2182569c8a2572b8cb6175c26385eeacaf257c3fc96350eaa4b04284895333ba257401c891f0de21264c3399d7257a0c2cb2b99e72bf243042ad95f5039a1f643ef93191e765cac4ad937b2d2e4182cf4d6850b59563eac78954b14b22e4c525635ac6a0a94cf48953258a58d415299dd1f622572962c81511724d6ca6e88d92d4958d6a8599e8a597257401c8315042a4b2c4d99634ad4316f4b5057cdb282256ac8fc2a5323d67a6cf48e652f9a254c96296d912a94b1624b99e9b3ba67a4962895333d25b644aa52c58cb6164ca3e96859cb25a147ba4f6bb0925172cf4d9e9067e589acf4c95f33d20a947b58b5912a667744ae831518ca494c9628b451f3263bc6b78e871722600c5cd99ed17220a94cb78cef18f2349465993c312b62e9c8b085cd1762676c7d8979f24ca4be46a6960120ae5baacf6d9eb25255cae0ef99d111414b164a992c52e5567ae1ab9864ae570a94cb799dd12ba256c2e68563285a5caab75c95b0cd617348b08ba72ad24d9cc578cc722fa58a4b8659e787ae679acf4d0b30de2247cca0895b08424be4ad3963eb3cf)) (q (ReplayFast.packedGroup 6 0x1cc4999853d0d765a24a308f1b00ea6152c8bc91f12c6090cacd597bb2f6258ac17ccb3197660bc6678e4d322d65ee223997b123e566c12a8e82b05f334c9399511196634cc65d982f22a6333ca4f953921425adacbdd97b12ba0f5c48f844712b617344af865b0ac6232444e889f111e225ca3e8e291f923bfc39b90f71c4223d4bf093829c433d1c2b1865b054a0c24afe959b075243947a190bb29420b4416691d31c4248a2c76c95b0cd6158c32d85cd12be63acc7690ef26cd63b64ae88c90ac6196c4af96350cd6400c7e493170c9e63b272ace551f1965ee48f972f12c563ae4ad98eb315d377e4ad85cd1bbd586eb0d8cbcae3b1664ceb50d58dce1434285865133695f1e81d97c6a15754f49b690aa9e5354149e38f2921a943be7ea931eb3af533c9c28f10ae2747347f68f3b22525102acfc95b11f6567a8ebc73d33321cc2c3cd56f25b962a62429360b14b23ac8725317890a4c5ac74d30f26ce62bc80159d3ab8a3f2475898219c52400a7e3c95b021a3f1a730d2cf2b563c3ac4ed0892c0d52b682794ad03663ebac80c10302fe52527ffc563036a06ec0dc914b1c0f65bca1654e798f23194a73548b8bfa17fc8cd54d592ba0d3c1eb8ffb2292108408694d5087e257c3fa956f03d60434b4583d70de2522c7038fff1e261ca4790888b3202196c1a78191031e4b5c7e58e17313a60b4bec4ec79d8e469acc5d29b1ee9539ea7393b3331154ae4aa8509223d4b460c3834325a15c36663970ca7c3048c922824527c242cc88f538d85623f3c9c6952aad93092c12896c8b0db3bfc398956f2b6554deb079536b067453c63c96012f2234cc4b0902d1a4e35bc63696bd2c6660bc8ad8cc7248d66164b182a53309529e40a99daa2a33f248a853318902467a7d3c4452e36095c7d351fb8766105418c91fab2732d64c9c58bd92ba22fc7ac57cda6823ae27b3d3c71ece670ab99cc6312ba31e48a797329eb325743ee8f58a04f2554a0b8ad72f9241f2ae1d74f0b9a196caec8e4d1caa132c30f97532b86169c8134f3798da5af2700c73f0e7a46ecb2054bb923252eabaec3bb2eb950fe73a8530a8cb1f9ca9753bb853246fac26c8eb21215ba64ae88bf288e5ba2765cecb1f5556f69d995d12b795c7e48f98a09f233e4483e5633a4c658ccb8f4dc79b9e37346e3984d12a5640e40a9144a88755ac95690572885472e2c988bd122e538a6f2cde52395572e11f95caae9f196c7278e572e9d5b3663c9989229e4442956cc792ec24ab2ae5c03907920824b3553d788824f5ac37cdd12d75506e88b94f398de3204a79587b839a00e4c3d52d9b12e59da7d9c9530616081c7d958979c9a393cb14524d9b8e372492659e9ac6a258a956d7312f1a6592714d63512c54926924895cab7b56f49e4569d92b645845d3969d17625c145c892b0a3cb39ac8f25685acee1ed47804e659cca5a12b1ad635031638a4956895312b66504b884e29ac6a062c4ad8e2912a6255495683252bf94ab6b1a818b255a254c4ad8e292c6a566412a825722454ab64af895312b64ab432d8e292c6a158c45c85932b163d1c72c85b3216667a433598970dba4b6448b891d06120a9417e941b30de572aa0dd03d1ef661bc0db81b30372195488a8df922ee506c80d96652d9a5732c4bc95312ba0a9477a59e9a55a164c45c8d6f1a9a257c4a9895b0cb638a46778ac524a62d147cc8e872c2a48f492e963531b2497c5d38c792b1639642b18b590b663f24859895515ae67a4a0b9691229e331c934989719660a9482b9903122e24749dd89530612256c956865b2c6a164cac58f471172158c2d98fc9287a42cc0db81b3037237e489f941b203651948af943ea77740f40db8ef50372318ca0d901b247231b4cb2985b0b823204669926d2775640e714895312aa58d495699e91172164c32d85631f92562c72c95fd0dba3d1ca1e99b5320606cc0dc9115227e51948af95bd245161be05f81b32229572e335865b287a1404b3281b7036606e488a913f2036150490685c726c550feade95ccb12f50f4c4b96910ac623d48c586990b26562c72c943d218240f4a1f95cb27063dec38f87252bba0e3c79d83832ad255fc300986ea5b34b6428099b49c53254c95685932b163d1c72c9635287a247cca086f133d2257ca669659336a38a4aee8f3b036e04e48d454cda87a142ca6681b3227d4ab6b1a818b255a3804b888952a55b256c956866b1e6e5f344ae88b71c022054b1a943d12a61424c5e9331049e455cc31895f0ff2240cac796d4b17b5f344ae891f29764ab44ad8f370a122054373866b116e4c74c5e94a72616235c4af84e732a21f6cc1954bb8fc252ea956d2ad12aa3804c368952a55b5f344ae96911e6d48ee5c8923aaf9b254c70097112f9a3804b1a895312aa4ab40c997ea9c0358d40c58e00b0df196cc4b995c9c033cdc4a990b31c0261bc4a98e01054a3bd4b1a586f92ba5a4409386dd2d220c24152895b11b22054afe82f912be42a41d286bf12064e7cc5a920930dd38064ad8f37123e380479b963521665f344aa881533ce5c24094998a9c0325747008e6112be1bc498e88d9102a1fd435f89032dfa6084c5a986f296a6712b62ce8731e26362b3cd33d2cf13cdeb1a818b2c6a3cdc4a990b32b325b14ce9825522455b1685996351e6e257cb628cb331d2) (q (ReplayFast.packedGroup 6 0x39544ad98651e2e57e42f759db9d06258c75889c9067e4bfc8a2891f089622e42c9865b0ac63f2418482a533b667ac4ae990703166784b8390c2b3b7256c4b18eb125fe0cfc2e699db12be3a0c4b182a51d624bfc8a2844b32de2e9c5a28f9b247a256c8b0925b123e22e45ac8cb3067e3494677865b0ac6164c7e497e5123a245cccd8d6f18f235345c892552c2a640c4ae8c63229e49849348f9931de415cb628b9b2c022ec4b865707a8ee57e2c81c963054a3bd4cb74eb19d06164c758990311b2112c86f90d712c53eee7dd830b26293ac64b18eb10882062c9494eb192c6110432d8e830b26256c75895db228a206cb83923912be196c2c985cd1172158c7e4896322965d4c9639106ae0f5614b83523992c611044af896322962d147cd8ad71f1e3a1cb0a8ba7247a256c8b0925b12be3a0c4b18955158a65ac92f8e291d62196c2e690d716b2505c15283091966451440d95db1ade164cac58f471172158c7e48d4d2472256c4b189551d62196c2e690d70b2622e4a0e82a50612562c7a397e50ac63f24ca48fff3202424c18490bb32de564c0d9823f303a48a48ea5093a85a43948e99093270148e64ae8c632e66641ca3a90c12472415c63696bd19766254a5a94cf338a5334a24900332de589c37e97a0b12b3354939915319de62546638ccf3062338c416975122f9452e85487f52bf948a691494109d63256c758914ab3a7180ca1450558ffa20749578f150d2e1ad44248ed529aa27fc395574d8b9a5d4c91286b526e61cc2758c91f0896196c2e688b90ac6164c7e489631d6257f4ab490a92e9a441c3b7932aa297247c48e89170896196c4ad85cd1172158c2c98fc912be258c18482a521ae0bf48548eb12ad2452c273866b1f8a4e049b986b520aa47cc3d39880a2972d645a28f9b15ae3e3c7439615174e48f44ad916124b6112c4af8e8312c62554562996b24be505c7148eb1198e55a448f83090cb6173415282fd2152435c65988b90ac6164c7e497e5122e2474ccd8cef1a6635bcac58f471a9a19149a7923928a6510c69296271dea06cc4ae914b200652848af599ba2fa16e4ccd4f3792ba318c79b58dd854a669cc6e4eb1923e112c184865b0b9a258c15282fd2152435c48e89171172158c2c98fc9242e638c85d99db21ca38a444393730e593a0e741843d12c563ee7a398fa9d073a0c1a789629d07258c741930d1d0666144b18eb133a6196c2b1990711923a0ca4995950d1a57e4a535759ab8a3f24bac4eb19d066614ce98e8312c6414446485630cb6524c872931f0b2657147e48eb1314e0f5c2b1949322925244c4c59d392ba674c4b192fd1dd65cbc4aa895f23a245442ea9649332d454697e91d11172158c32d88f5102a164c8a851d192ba090c45c85630cb6257cb97895525fa3bac3fe92c111ea0c2c74183d70b263fec8a492312ade474491a943d0baa44e4a1790b52fb2222c7148728a46b4bf447a856312ba090c45c8e8307ae4524185865b0b2648c48e892352a1547464ae83b506c2474291ac69710f2465297ec95d33a6258c714895d0ac63a0ca498ecd054a090c45c865b06164bf4aca903b246a0f6c2c997ed24625f94b35927931220ee4146964708124b7c75e976d217206041d188152fb23c84bf44ebd92ba3a0ca4992fd0ac63b34a53523592ba3a0ca4988b925fa158c76695950cb648d475e94c90bae3972a64ce832926257497e85631d9a529a91ac95f2e5e255446c92349d9b0a9418599c1285a663a97ece8329260a942b1865b12ba0c2cb97895512be0f5c21092fd0b263fec8a488b9285a43947e497e5263e55bccc7941f1d623b1c8ca8f151d9a2264a6a94c925c24b5c97c54d58ffa1cc2916c7f52459542e7e4931f2e9a3c52981d4fd2b8d3976afc8e5d26055cbe4b1972f261a3a0ace9d9e712c55cbe4b185630cb64144741830912be0a941a799d929264c7c87296132e5e1b74464859333a55cbe09c82a533b23a0c4ae972f2a165352741ce83087a258a998c95d0dbe400c7f193309d07256c4af8e83322e2554cbd87f91c5254aac8bc24f30c6258a741c9631d06645c8d0895f12b638a4c465917869e257c4aa87fd12b619ac27399170b9a196c2b18f3129ba095c121825512ba23247149185262e448cc744f318cb6164c798959a9d073a0c900959912c5480612a825724025dc44b152018486257412a82570612256c4af8963054a584c9004e8392c63a0ccb6834f25e6049c15283d72ee2611c6e396bab2db3a0ccb6895d0cb6158c4ad895f12c60d3c1eb88b90b2616b42e68f47054a50443fa83090272579c9009847245247548e981b31c0d3a0e4b182551d06095412b996d12ba256c4af8963054a1fd4900c65b1192158c2c98fc90b9a448ca2b996f33b64c7c9f7888b31cd52b698f9002b2db0f5c4ad896323020a941219411063e196c2b188b90b2648c44b1834f0b9a04e49f983af077265b420c94aca623256c4819311240164464ad890326224d3cc885917923e111cc8b997bae22258ac8bd91712ba1b74cbd895f12b6111c714988d0c7a193c4aa87fd322e2574184866b123e17344b1834f054a63acc7696b71faa4f34801888f2711388673a8e20afc325744ad895509ce1ff49b39079200638869998e14ad6f25544ad988d0a021ff427397d70cd617349b390792006) (ReplayFast.packedGroup 6 0x60e4c6996d9258a4454a508075032625747a3802f298a3c3ccc38f1d103a5fd286ac9551d463a0c48f99db12c64b144ae90d512c6676c751895512b61104b6c81cd1c52064c0ca812333b657c46e385cd1d06247c378895f0fea258c152865b0ac622e42c991452bb658dccca98c1283a4bfc3369815314a0c2401c924528ba399ac52c95d2cc652eca6787d70fb66354c52896ea58b1104b6c8193032a073409182a5061200e492297931f66517496794111f6e02e496259878de2247c45b99872e3a43a2751c9631d461104b884ea3b3b6258c751930d12b53a8e4b199db261a258c2208ea31d9a207440d8f852b0a58e27c2d1611d063a8c5ac8f85174e496c9268c6315ae650cced93af16c25ac4743961524c22554663830912be258c15282fd0b9a3b346b792ff19de3534562996b2f92048cb6c81b72d3a60c4b6b8833105a572490d901b017250b4a30524d9d463b3440e881b249a5614b1c524d92c6676cca689549d47258cced8ea316b21734184895f12c60a9422582fd215249349ad8ecd1126221c48e8917103a206c97f99eb12c6676c986895f237619ac926830912c60a9422582fd21523b3444988872712207440d95851f0a17348b0891d122e35bc97f8d33174e378c92d95693046638c6928ddf12be139c335914f06123a0c4b182a505fa42a46778cb333b64ebc6a68e2924a6403477f85310f0e1cec7b38cc719ba644acf5c95d047e67acc4b95850cd6139c6ef92f930463f14c57934f0c42186c87986b52702125ca1f8efeb12f258c4ae99db329a2552751d30d12b5377e4b182a51de946ee4b199db261a2b5cca199db275e2d84b588e871f0a49742258955198e49348a785cd0612257c7418963054a0bf48548ecd1126221c48e89171ade33bc6598d331a9a38a477f8ec90e761ce439f873d23765a3cc2d994d0c8a5b643208ddf32263494419882d1d4556ae1aa95aa9d9b3b344b184412e2149364b1844b2e213b364b184411d9960c6659947520ae31e46368c8119664ab46928d33306232ecb55924d312e510acf5c2a506120914cf592669d9b258cced930d1d9a257474191451172158c32d895f12c60a9418499db12b6173417e90a92b1e25744b182a526b608fc12290bb2b25563ea16998f1d8e61d4c03994d0caa563aa21d85b2d1e510a766ce83228a247448b85931172158c32d895f12c60a9418499db0dba436c7bd8ecd1c52108408698e32b1204342108563054a0c2485d982d32de0d540c8935b25ae583c6e98dd5239a05d40a581511bf25794ac195cd1c460b52ac4d589214a40ec346986b285a677c87282d31e3e1cf42428ef30b6e42443f987312ade5184cb98dfd2bad3b36741859316b23e1486d8f7b0dba43b48a79145123a245c6b788b90ac6196c677895f12c60a941848cb31a66676c9d78d4d12b62e9c8b085cd24b60bf49ad90a91d9a34949578e4d0e7a12142db8e731cd216fc8aa97d7198e57e40bc8485054a65bc85d8b59229e0a946598d33275e562c6638f6b1c02494cc8955f9a85a429481d82d321ca60949b191e91b8e1bfc929949f32265b62957cecd12b61734cef8ecd1a4a0c244af8e8312c60a944ad85cd05fa42a42c990db1ef61b748769145123a245c45c88eb255e257c7418963054a65bc85d83090cb6256c2e682fd174e2d647c2916124b61b748a78d6f0b2622e42b18cef196634ccced93af1a9a331cafc82a526b60c2412d823f04be46ec1668dfb30925284b078f432f066052afcd5f918c6331c5d38f8512b6458492d914f18f232cc7a38ac51722494c92a8b612c2a5ac493098d924d25ccc82b982f2d7a31b4b4e97c9039a02fc88a55f98b6e05e4ccd8e013226650c56b8123036e031480d52af92aa19ac273947b1c5246149ed92aeb0d71924c3595f8afaf255427397d69ed7097c7b552afa0064abc99e98e12ec9644e6318c7916c25ac474396c531e2497cb99960128ea334cbc8969e9c0334fc6a08e0132253b36184895f1d06258c152865b12b6173417e90a90b26436c7bd86dd1172158c207833f1d9a258c19f8309054a196c17e90a90dba164c45c85631076608478f8fdd0e7a1214c6e99ab0b6e04248578e69228560864ad895f12c6103c152833f28060c242e682fd21521b74c108e83198e257c4b182a5067e57244ad840f28065cf4c7199db2dae173418482fd174e2d647c2916124b6453c63c8cef19664ebc6a6921b2b1663746318b9124a649545b096152d624984c6c92692e66415c66992731f46031cc5b80c523793e8e9d78b5915ae650c5b096b1282e256c8b08ba71ade32cc5628b91204e3e8c5cd96f12e0a31b4b5e8cbb22a6333ca9c8f812c62541c671917d30b61874af88143220560864aa866b315e4d3cc104ecda85a3b34166903b1fba38a49f794acab1704840849494b3b7258c2208e8312c6676c2c9958b12b61084bf2973b03164be437897f0ae77258cb8899daafcb247cb88558b9d06258c152830933b60f7c2c9958b1e8e22e4bf285cd2e2265044aa832500a65cecbf9918129fe4d944ae824b04a2036405997772b263ffc204840d2a25676e74199db0b26236486f8eb125fe4514225891f2d2253744ae8963054a5892cedce831d624bfc8a2891f089622e432d85630b263f244af896306ae0cfcced88f530ce462cbec895d0996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c0db8195257e35348059247235245048db8e0f2285447e5a2911f12a95826b04844b33b6258420782a52e225664b5f96090896676c4b082a50612257c36e833f330a670417e90a9273e191498856bf92ba655ca2e82452d7e54846ff921706e2470ab04c44b33b6258420782a5067e5cf4b04993b12ba4b541e48f5ab0af25848be91b71fba0e34c2b593b88965c4422599db12c20cfccc298e32ad2257cce0993b315e58244ad866b09ce3f143119223236e374476c934f316e45845d38ac524a648f492d82a5081e5cf4c6d8c63275e331c8168d331ade27a41848cb319de349c36e980f15aa3d14b588e87335e5b14930973328ea334c82b969f1a9a223cb2596b6b01f257c3fe895b0cd64d3cc5783092bfa031cc078f1f1bc6674480158db92c20cfc1528f8731b564ee22599db12c20cfccc2895b22c22e9c5629253247a496cb048dd1275e638c20e82a5081e5cf41848cb319de257c4aa993b05f25e0436e96b12e223e1caf18e87335e5b1463196db24c25ccca3a88bf2076082c82b8fdd2ac63534c0283d704ae562aab1c9610416331c6b792472246336cc2d802f2ac5582622599db12c25664152840f2e7a58244af844b33b6258419f99853382638cab4895b32322554335934f316e62bc2738309054a0bf4854957d2e22103cb9e81b90caa06dc8c491a92c956466ced8961054a112c207973d2b32582465999db12c20a945a28f9b1f323a1ccd7844b067e66144ad9161174e48f492d840f2e7a5b1492f99c10cb65c4463c98e32ad2257c88f98af0cd64d3cb14926920ae0c2417e80c7017e0314acc8cc7205a34cc6b7891d122e27a46778d27117e3e1cb998cd3036606e4c8c8193222a61547a38d4d0b5e5a7cccd9851203558264ae8245047e448a741c6bb2801447eced8961054a2b14207973d15ae447c77a895ca23f676c4b0833f330a2e9c7cc94171f3a2ec41528f9b1d0e66bc4ad9161247a496c207973d2d8a497cb888c792b3233bc4af914f24d23e1c63181b303720794c8c8193172261547c88d4d2e0a60ca7c3c961081e0854132968131b9676eced8963261a3e1a98ed18f27b63c52ae9c28125a548b6a8c954aa17f537435f90bf216a48b4ae94f879f0e256c98e99db223e3a0cb0486e70f96552c0e6895d285600e47d756099d0653744b182a52c113a0e88f896308823e1c4af8e8312c658d44ad85cd09ce19ac976989f054a0c24ced97112ff21424a9597a92d45627ec4f881511b21ff4b5288b521e9447e88f8963054a53743789608a23f676c4aa8e831f0e257c4b1911f00a61104b51511f92c6110488f56a392c60a94184895b263a173440a97112a2a647c48f96a312ba4c2c7bd88d72e3e4854a5d8599296a3ce4a6799e30fde48fa88fc95f1f0e1afc46c89632c6a452c3944f8792c611047c3911f12ba257c86a96f91c5256644b14f8792c625542208f871c52618c4b14e299c52447c4ae895f21aa5be47c3896308825c42714c963088225547c3824b33b64bacbb88962a23f676c4b1930d223d664e8949992a23f256c88f99db1c5214240e6866b12be139c3fc89632f2660e422099e89c53258c2208f870472257c4b190d512b6447c3358e292c1a0c2cced92eb05f63ab47e8912121521d6c78d95852fae653c2e6803911ea0734b7396e4a23f3e1c4b189550882258c11c830b33b64baca8a82af2ee13e1eced8963261a3e1c86a895f1d06619cced895b223e4b0433584e70ffa3ce40e6979521aa257c74198671f0e256c88f95790b9a19ac18599db039a00e49bd97930ffa139c47a8f3f2cf6156c40e95f5241e180ca1497289e7f619c9608f390ffa139c33585cd11ea60e4beb85052b0a1504860855b1e7e43a4907865d115e5a5abcac95d116e1b7445199b5103a141424c97f530723d1c88a55798cd6676c0e6979312be1ff4273896301b602fc2208e290a621424ac28f1b2af1447e86a911f12ba256c36e8699116e173447a865b1fba598288fc96308823a0c86a895f12b6619c88f95192f2a3a0c4ff895f21aa256c88f951933b638a47c392bd218258fa95ec8d311b654643aa92bd0fea53ec2e688f51c861434c4d97b5318207343ec8fd322763dbcc4088fb24b2483c412883521d1447eced8963329a25527c3d9db12c63e1c986895aae4b35bc6998cc719a65a7cc718d249f0f3e1c86a895f0ffa139c33592c1089638a44f4986711ea676c4b190d72e4a257445b911f0612112c48f8963054a0bf4960986711ea02fca3094a12a7d447e88f97452fae18f42ad8e211caa4152b92c44b12be258c86b83090ffa4b04714891d122e27a4c3399db2e4a676c48f994d12c55c9688f97452fae5c9431e855b29425d3429e94609f0f1954225895512be258c2e68e2913d243547c3844b1d06258c86b89e926be3dec45c88a6a6bf257c86a935f1d06258c4aa844b2296435c2e68e29123e245c4f488f533b639c4792994d0c8225749f79169116e1a6486d8f15266e4cc43f2988132b939c6ced89551b8e602a7c3d35f0896452c86b830911ea43044438f871dfe3b247a38e712ea23c54ba0916901b65e5ac05c1232d7560de086842107be60dc03a8e1cab17371c18492cd1f82562cc058f0ea1ab258cced930d21aa256c7418ea333b614240e6895f09ce19ac2e687f50612258c2208e29311a) (ReplayFast.packedGroup 6 0x3514b10910d30b645f40229176acc7256c4af920909be187c85992132cc63a74a67507392aa605c8cd9095200e41cc9b280d5247742cc3988fe31e465e1e78982df2965409eb828b91204d5c165ac8cb32e0a31b4b5e8cbb199e496c93b927b249e3e7c8b690451a8a5884886975f19b6337495982df2f0e595491d980b16893dae4b082151ed60994b4055c5a49e5f0e6a293d1a7a23e7abdcd7b90aba5f0cae2508191b24dc2b4ccf2f1f3d535ea6b916ca97f52fcb4c53d1a08a45b2797cf2f22d9673ece78732a8df349c4b0946f27a241148b68f9f20ce40b4a5f578d98f249a4bc69474b0a3614478a5773a6563f3485489f52ee64202b15d17d333658aa925d24b19ca58ba7c5cce31f153d167a2964ea97f52fc93e546fa97e34e2784ccd519d149c66699270a4b7334c674523da47a496a92bd25724b5497691e925cae27495c92e524f9ade493a928cd6f24a145b66b7916ca31b52848c65725ae4a258a9f6d3ed12b15ba62ca96e8a6934d244ae59e5b3ca258acd1d9a312c54d0e9a1895c9d8f43447635605ac0a3c42843d0872e255916b22895eb20364044ab587b824661eacddd9bb12ad638ec718962b39367244ac57898dce5e228c0c439230155d633695749f533ea44ad5377a6ee2562cb8d97112ad587e721961eb2af0ac4cab4f0b9e163c22b8ac2a92e2947ee21a91faaebb10c4bae574fae9e2562cd6c2a3335957feaff8962a387470c4b058cfb19e257a736ce511cd936fe6dd8dbeacc71434b315163a2c64ab2923cc7912ba453c631923d12b645845d3925b1f2e49a474390572c2a5ad4b999246af035e044b14fa7ab5248c2968d2d1067a11147d38dc32e8d47e6a2e8fb6acf755bc9bfcddb26fd42d640f90b4ac8b1ff4b2250b5a58242d43fe895d2fea59ec7a391f90e695a2646c9436a68722fc9a15465917e196c48b94649d73062c0ef94711d715e06220978133b6258419f99849ff7196c4af87fd25823f3481a91f51e2a51a4ab786bb0996432c7fd96890b4a5072c0dcf1f303651bcad49666afdf3f3481a8f1528d25fbab88d7471a995e06bc0971124a641244ad571188825c44ced896131c665344ae86dd12be5e043fe99db12c257f44ad84e70cd617349299569316e3f14c57957f2852378c31086232ade4e047bd88db11a61c7c91199730716603cbf0c95d0dba1ff44ad84e72fc24cfc8c2594d8882494c4af9781329a57f4185947b0ffa256c273866b0b9a55a47e294292e525b92a3dd9db31c62582ca6d94d2bfb5e04afe99db24a62574a3d895f0ffa256c2e6866b09ce196c4b088bf08824b0474198e2a2bb257436e915d1e293baea0d8cbaabfb1104ced89612bfa638ac1dd949224557f6ced896108820cfcb1383f71de93a0eab48fc52afe50a47419380af0b255406a804529615e06220978133b6258419f895d054a3bd4b135781af02676c9eb8960af03494cbc097852bfa60ec77586dd1eb960ee92992a712be236436e895b281222fc32d85cd2e9e5c847de983b26221ce439d8fe30cca19b42659580af03110415289550b2622fcafe86dd283a4604bc0996b24a6676c4b0833f0612103c6e88dc72bc66054b6d803501aa0b1c8e9596b854a65aacd9c3df336565aeced996b2b32095c12a945712c165ae4aa86dd174e2b5cca1923d12b6458492d978518c62d147c78e872c2a498445f99db282e494c6778d4d32d625544ad895f064a53fc06d91f731ee5d3caec596b98f2453c9348ac532d63e3c7ce8bb118c645844af8b911f225c14c19515d9fc64572bc2c2a508822554ced8961067e5e1420797992c4d5c8636e88d9117e5c8435f945b2cea240c7f18fcd210260ec2729522ae8f0edc95f9746a48f35bc6778cc7248d57f648e89170896256c2e6925312be0c2415297112bfa55f4854943112061afcc1e543188965c448a78c79054a676c4b0840f174e2b5cca1923d12b6458492d8cef12be5cf45ac8b6128623a1cb62961524be49a4aa18ef503262e446319855173635345d898332e0a2b14813583da73e55fcc1e90c926221ce439d8fe30c125f7c332998d2e2e64aabccc30912c20854bcc8267239238348f1838b1bfe3f04a2e807523a5494eced896124a62574152840f08823bd4b9e5253b24a494ab04c95501a601e48398df728b1494eced896112be494cb04991111b2164ca47900b10b22154aff9622b2232554ced8961067e494c46c9609054a0c244af85930882402cc71998533820be4afe914b32220ea47bc91292166667a929c44124a56056c0a814720253e1ec1290b3311d375e03c977505c65162747c33f0dba164c45f900b283a3a3c6eb4de3a712378a929d25312b64c347c3534b98c660ca929d9db12c20cfcce08f872c12196c2c9959927ae494c12b8255075207349a590a6a4a72b147c393af33b6257c9298b5916c25ac47439615247a49746a688bf12c20cfc20782a5280667048168d33229e1b746598cef1a4e35bcb9e8cc731b65b14631991324be51d4c1998572d3a62bcbe44f8788823e1acd7cac51722409a7c3c5932c12676c4b088bf0dba507420782a52e7a2d147cd923d33b6258419f9985174e256c8b0925b338256647c38c63198e638cab48d6f06120a9417e90a9196633bc4af8f991d0e5b14cd7925f2e6651d482b911f0cd662dcc5790790372)) (q (ReplayFast.packedGroup 6 0x22f4c6a97deab03164c4aa9781123e257cc9387550fea1bc4cca95812396600435f88d92e1253ac85998b52d2e256c0c597bd90aa5ef4bdf5697b24e5e044af87550fea247c37887d70fb2164c4aa81e511b21afc48196972aea6304a588fd32cfa44ec06d91ff2e9e4214ba055b3b3b62584bc0895f0fea1bc4c9396e3229256cc85d98592e9e39b478a55b3b3b62584b7184210316487a8a4c4211e3e42bc8a490971ef655bcc5a5581af020c24ced8961081e2554378891f0b2656040f5810d2b66257410a976b008a035401b905905e2428c6f391bcab035e044af87f50de2164c48f999512b65604ced896133b2257410a85cd054a103cc9387552dc6196c7368e0d30364e04321951b2eae4d5499551bda83a46f2ad9c421021a649cced89612f02257c3aa96e30de2164c32d891f117e5194805941d11b656cc1c197b92ade42bcc7a8dcaab031734bc0895f324e1d5448f85930cb64bc43eb98c10cda1f643ef877d2b0138362c989611c1a0e34ad491c52b823f24ba959d9b24e5e044af85930cb6247c45f94652016236cbdc8755123e1fd4b3f850d117e546432d8e6d302e1aec71294010aae5d4a828c96325d61104c644f2fa21a3cbacd4cdbf1f5a66a26f0c1331b7e532c7d699a728e164a64aa8f250d7264a2aefd0072bbd61469d49850a96754f416c94b2a9374fcc181831f1d1553e674892faa7ab1afc9ea53d1a49e4f429f4c24d27d1465e4ae80d300f23c848e99461232e3d1ca7c598f862a663abb5c961067e42bc80091492b525072bc3c38102065e1aa4ac7b52b79649eced89612f02649ca4a95ff3282256aa4ad781292a258c152830933b6258420798870b26247c4ae82153356669cbb5949ab24f2554bc0949512c60a94ced896112be649caff843d1bc20f5c828906333b21b9c1bc98012dfa42cc988912902723d5ac93c96312c20cfc48f8593310e2574c93896312c20cfc15294dd05ea538c9f599a2b24f649cad486f129c5526e4ae88d90de25bb4bcd949aaed7537417a976b28ba538c84f93b4a92b258cced89612f025254ca093d712b552564aa896333b6258419f82a50612103c32d978112be164ca4a95ff087a37841eb905112b66764ae488bf0dce500cb09986306065c6c8bb99c124b61efc0f293452faa47ec1d694b9259240ec10592890e6e482292dd49512c60a94ced8961081e10f44aa95ff12b6618c8bb830912be584c19f9403060657241eb91f1233661bc803925b215e04e4bea91fb075a52e4a8b9165041656347019844a47747c484a94b12f0a61bc91d52c9a9520b34a50915f321e581c80384df20ba42cc80159c1b3b6258419f8139321545de4af8963054a10f4ced8de112c2103c19f95ff12b6500cb8d88bf0b26196cab786b525a648261eb895f02720794ac9804d241245dcc28901ab0c75254ced896104aa095c8b2549592c65254220895533b625844b1833f2c4e4dacc31549592c61104bc086f1123e164c4aa896333b6258419f82a50612589c82095c9083a5254ced896112c60a942078cc7208255a419f964712b6589cce09781123e164c37899951a9a25548168d33061232cc69388bf2592402ca0e8b592c1241cc3df81e5036606e45c896631e925854b4e81b92f02257c3fa86f133b6258419f82a50612196c10a998f32925284bbe915f1ed60ddc7f191a90e615a76b4e984b2b795a76b4e8dd121b25aecc279592a0e7582446d9781123e164c37888bf283a258c15299db12c2103c19f964712b6589cce0895520e65c146318b5912c60a94ced8961081e0cfcb238ba715ae650c4ad9161247a331cb138955282e40b4699830919665e04693895f0d6a1c4c56297c91e8a3a1cc7898d92e6e4984bc697331762415c9389197204d5c16ced896112c60a94207833f2c8e4104ab4978112be1fd4184895b302e61bc48f89550b261bc445f941d2336401c92d981512c60a94ced8961081e0cfcb238b912c4e4104ab4978112be1fd484a830912b6605cc378cc712aa505c8168d331a4e06e40f28cb318f2453c6318ba715ae650c4ad9161247a2d647a4961524c249a482b8963168a3e3cc6c973324e22e6c5d8891f2c16164c37888bf283a25544af95bd25625a743e187e10fb663044b78ac50f5a5c12a4ac95d042a66accd39495047e60eaa4ac303324e0c7cad49545283a07740dc819332925df48fc8377292a376c0bd8f12a8df34a4a37581592c20cfc2078dd13029496e4aa80d5008a41b2c37c07905c640c28cbc07901a6465ca4650738b26676c4b0833f054a0c24207865b2f02257c10a998f332266aca50915f1ed6605c8448f1f090a42bca934f6b854a55bc96e983aac132d64bc0891f0b261bc445f941d33b625844b182a5081e331c8209569067e591c4ad96273382257c3fa8955205a34cc6598d2705e258247b5907333b625844b1840f054a0cfcb138f6b18c65e04178960916b2591c5d38ad73286256c8b0923d198e2554a0b902d1a6632cc693895f0d6a2b14be48f451d0e63c4c6c973724c25e34b998bb120ae49c48135073a0e61efc0f281b917223d24b0a96632b7a61bcb4ecc79229e318c5d38ad73286256c8b0923d24c249a482b88bf0de2164c4aa89630cb6257c5a293451f1e582cc6c973324e25a7463696bd1976333c92d927724f6493c7cf916d208a) (q (ReplayFast.packedGroup 6 0x1104acc8309054a0bf40f28ef5047e65fcc82813b28e248c47aa8075016a474ac29c44130a60cfccc2585386120a94bc0895508820bf4854992512be614c35f90d711b262d4ced895d273e1cdca6195991fbe331c56b909d168a2e442078cef067e32cc7c79781321a2f4cca18e8730065ad4bc690572e6649c44ae8c6317365d2463696bd1976333c784953926a62e9c85988d91a9a079490b8b592e6a5784a3796931e966682a37cd2728dd614e4aa82a52f02110420798d112b645845e98ad7213a2d147c78b9117365d245d3902d33b66494c8699431d0e600cb5a978d198e33bc659941730a5578665995092bc2336c66e90a125660b7cbff97cab0a735346999057168a3e3cca18e8730065ad4b99927112ba318c63696bd1976333c784953926a649ec9278f9f22da2b14822944f1a8a445cb6097cb30a5676e22082a531ba3bd4099997eaf03258cbc099db12c2371cba799270a120d144af891f2df13986bdc88c52275417e82f8e60ae9f676c4b089551b8e5d3c9688dc733b625841db9781324e1bc41eb895f2dc6247c4b196d929ea1f0c4ae88bf2b854b46968895aae9f371cced89612e9e57fc4ad574faf02649c37885930cb65d3cced89611b8e5b8c4b1813932155d3e9a18dc712c610f4ced896131c65e044af99270fea1d54ab4974f26555be609c9719321625726e3d9272f02257c6e396f912ba4b04ced89610616164c11c99412df2247c37886bf11b253a485a9708b283676c4b099272f02257c6e396f925823e84ca097552dc60434aaf95192f02371cbaa99db12c2649c960895f2df23e84b71955f021a664aaafc963084266ca960c593324e257c6e392c12f02247c378955f29d264daaafcdc72f026504baa810d2abe5464cc9555faabe371cbc099412eaa142448f907b00fe258cab297bea0f75d540f5992733b62584bc0895f0eaa5b8c6e3891f0de241ecca085930cb65be44ae830b25821fe4978943d0baa258c210914928da5efc90f9007016e42ec7fd99c929421dc48e9901f1e8e1aecbfa52f192c6649c6e39781123e142497885210a3a19bc4af87550de241ec2c999950cce3f4c91085232eaa07acced89612dc61f7cca0865b0ff255948a4986d28da656ca1194a2aabf5d54c9399db12c25e044af96e31b8e1bc43fc955f287a17544b191492f02371cbaa810d12c6108488490073282676c4b0992712be1d54b71921f080e42ec9a8891f0de2164c0ef84412d8e51b47e182ed055e3dcc7fd8ef91d72022479195d51c7e3d32aafc10d12be1d54b71891f0de241ec3ec8593332a650432d87f90a12077c97886670cde3f4cb3e955f12c655948a4946d30be18ec80392250aba5fbaa8cd43d12c610840ef8df4b327142448f92f112c6557cab29992a21365040ef9108a947528c9125755af02371cca0895a9b8f371c4aa975503ca52226e3c9552eaa371ca8c54bf9a4e2584699902d297d54664b199db12c25e044aa975501a6546403f81eb084245c417696c6aa33649cced89612f02257cbaa895b2a322574a99c30b081e0a9403c95332fed5466a8c85930cb61bc43fa8f21123e1d54a32900b2e3222fc46d850d2f7241c435d871f28025d3c801575592c65d549869580aeab2554ac0975530fa676c4b08f3912ba3e841e48239327e61ec7894f3992be256c48199272f0254642e68955123e1b9cb3a8f3929c622ec458967f0fde1fdc3e3936303ca6304c72967d227625bc80391ff2b42212c42888a0acff5e04373891f324e257c4ad95192cea3ce4a7188b11176240c4aa87552cfe14348b78f7b11ae0794bc099270fba2554192805312b617344af98e51ebe401c06d98410c3640dcadc9362b0fb257c4ad89032f02247cc9387550fea1bc435f94e92dfa61f4712895d272a257cbc099271c4a257401c99db12c2572c922830b23560bd4bb84e25acea3892baad9db12c25b8cac089552eaa0f7c74795ab29ca60d408692cd20be54da747ce8f2b0200e4ced89612f025d54c6a936504fe0bac13e91aa9d1f4d944ae5755b3b62584bc0958112aa247cbaa8e8f219a04347c995b32ea93e4e4ae95cb1f255d56ced89612b024d944ae895503ca572c922812308825d529b2c9552f02247c378859333b6560445f941d26ca0114c0a5365b24e5e0448f895f12aa164c37888bf283a676c4b096d712b60794b71936520da44dc17682f305d602d4ae4921b1fda050c0a291d4a26f3d7c06d91f72e9e62f2836d9272f02257c4aa906d01b647dcba798bca6cb25540f2896126ca44dc17682f3016a0304ae497932436050c7f6536592c20f244aa906d26ca035405e983f33625b8289bc96107922554c1f99b11ebe040c89b8fbeadc3040cb7056d98fea5c64220895d2db24f84ae59122ab035604916895503d65e04bef988712ba649cc7290071ec264d4aa58f1b08826524bf55935afbe5604bc0895533b62584c438fa1326a2574c3f93eb327e3c4c22094a4a45b256cbc097df12be649ca04922d30fe4facc43895d12aa5604ced8961326a3e84c9f8f1308825296ca48dc12fd55f7eac099db12c25b8cbef94e5306a529478957df92aa560419298d58b265e0448f86f1332a257c3fa895b0b9a0f7cc9399db12c21d54b71895500a653fc9b280d5200e66cc857956923364674ab787210f3a0e044528f3b229a) (ReplayFast.packedGroup 6 0x236435f895b1206502492e8f9728ea415cab3840f198e49c4959975f1f025a4c2ca94cf2f095a4e46c88bf0dce3534a7190092d26245448d946f2c563e2abc2d785014a52c2b23c9551bc2257445f98530dce428c09d8133026e40247d69647245e5bcab23c3092c8d44bea04813702663eb44ae88bf0dce103c81d820b225e51c489194cf1e324ed4a4c95229be325540698df120b9591e6f089552146614c4ae88bf0dce04ec804895b2812591ca71813702663eb4b02819531e5577e8f896072152577ac8ec7b3321e1eac848991cac0b257445f86e7081e609c9da95211e3201d4166903b2c0a1f04897564799662b5cca1978112aa42745a28f8f1d0e49745e98de118c63e5c0f290a330a6257445f86e7027640245c898032d6a51d482b94e31236245409b81331f5a103c6a696fd2e662364b499689067e1cf439d87371a4e4ed4b2394c3214250145d3926f18da5af45ac8cbb2e46331c93b8ccf221a66bca374de192aa3784b0c4fb592aa1afc85b94b101423ed47e04e27917222fc9f58e269bc307946f094cb315a66a2a3fd54528fd5866c2987f52146236437886bf316a5bf4c0090b3062a103cbc0895503ca5864a7782ab055a51c47f8978512b663440c589212f7a55eab0cc33f081e4874ab48421083a0dc420c96191e966682b0cc95b067e2364378840f12aa437cb0c95a92dda0f041e295f7122a246cc13948110b24dcca1e95b6af0b1afc3fa8955120641c4a58978532b2034c0508f231f6a3c4a925ccdb19ba0b6c17090d2a5b345f496c92b2a8373e3c5cd895b174e5d248b0944f2835428e22090a2ae17318c4ad9161174e32cc5cd974918da5af465d8ccf1e125784a9c96c11f0249fcb8550a392be2554bc090a303ca492c85181373191492e0de8193032a63cac68c40f12b63f1cc6882ab24e966be4ae914f18f2318c6598955213a2d14a0b8ad717a62b14cd7924b222e618474497cb272e4acc7c550a1a2aa60a4b1585bf323952ce207950129664f22851d0a32f022f4c56b8955213a2d147c799431d0e2e44c0196b519665cccc868c6328ea415c4ae8b9b067e40b46998d4d3186331c4ad8ba72e9249c48b08c6d2d7a32ec6678f0921422554bc0956b21465e044aa909d067e630c2078133026e3eb4ac98309041637eca54978117a62b5c4aa9417196635346638b9112ba2d147c7990d32863a1cc0196b518c651d44ad916117365d245d3902d2e6631b4b5e8cbb199e3c2482b9271229e31e46998ac5289e445cbe592b32ebe3e0493d924f1f3e45b48228d452d823e2c66e87b52b7a2d64925556ba542428c5e98ad7213a2d147c799431d0e2e44c0196b519665ccc4ae8c6317360cfcc61974918da5af465d8cc7199e3c244ad9161321a51d482b9271174e22fc8168d3330a63534a0b85632ad616542c78b59299e675c2728ac5067e630c5d3895b081e331c4ae914f18f2318c4aa8b91205a34cc659909d168a505c56b8bd3054a546ccd797751bae445cbe592b32ebe3e0493d924f1f3e45b48228d452d823e2c925949519b555aeab3895d229e31e46318b451f922b14a2791172f964accbaf8f8124f6493c7cf916d208a3514b608f8b22fa4eccab550a19a4e49dc93d924f1f3e45b48228d452c424434baf8cdb19ba428495987b52f9656f488b960b256155ae5ac924aa147257cbc0895503ca428ccbbcdbf29963784cbb55c5a4f65712be1d6c12f85428ec2986f10fea5e0419f98c312b6103c10a831512aa079484e82a52c4e6524c71951b331e564cae4943d2efa107411f956f06de0c0c18f90a312aa0a94bc08315081e6524ac9823f06060c7ccd5833f042a589c0c9995723f24f24c71977d06de0ddc1b9956f331e528420e943d2b926644c61895b2a36331c6598bd315ae42745a28f8f32863a1c0f28b9130065ad4c868b9b2e9255ac82b92ad24e231e48b08ba730a635340d890e1277a255418f8315054a66ac10a833f081e614cbfd88bf02761bc43fa831512aa079485e8f1324761f443e787630f7e5abca0c99b51062120c8279300a477255491d80b922ea52e2bfdd6192a5a0f0413580d72ff543866328c6d21c2349ca968f2701ae5a1437887f5122a246c3e790711f0e52c2b42cb592e6a594c9588cbb222e333c7849277297e4434baf968519b9428e95093292ace501c0539545214657bcb35856323ae4b22b42d6852565438609d86f10fea158c45c90e11172158c37887f512aa079448a891b0f9e5e1484a90711e261ebc7918f1526e23f24469865f30494386b579419332a236c416881d104e20c4a6f94d3241e197c330861f31026094870907123fa1cc4b2f94cea09f1c6438756cda5662d64b665853af0225540f2992508820a9418482fd2b32435c854895f30a625842b188b9330a257482786bf11b23f7c9cf9113102a62d4b4985951e9656c4aa88f7725424c4494795671e0624a4cea88f11efd413e67798531a4a2554bc08441198e32ccc928ad7213a2d147c7990d17a6650c7438b9130065ad4bc6905712c26614b9992712a22257cacc906720ca062c91784211c32413a833cd331f1e650c74398032d6a32ccb998c6312ba25846928b9b1a9a5d2463696bd1976333c78495392c4249fcc9e904520ce45b47cf593d9a6635146a38d3f1a824ec469a839f32796616bc088b90ac6)))) (q (q (ReplayFast.packedGroup 6 0x466c9c08fd521c5465e8af8f430c3e4e62a03d5671efa4c7c9cc4effaace3df498f99d51fc6666477f53c592aa5af41eb9781027207947f8955d3202556c7a39567213a158c7e4834f1fc210fc9c3819530aa40744ad81cf26520a9418492bf278a0c0c90b95e7308e0c7ca9e9407030a465ca4e901aa9375e044aa96bd087e4e1c09c81e51fc206549949180a2e75a2c8b95181869e0f5c152830923024afcae4949aa6e34b3cc6156bdaf022554b5e9371031665fa9b8d6bd12aa48bc0c58133026e3eb496784411fb15af6220978112aa0794b5e9371037a064c0ca98f2ad7b1104bc08955213a5af4c299647027604cc9b896a112be258445c85632ace556c7e48f65323e2572b50d227032a63ca7b2c95b1206258440a88b90ac63d9490a84832702548cb378f4309ca1314a4b5371ac8e2584b5e881512aa256c45c985303ca2364b67963b0b2a2364378940912be240cc0086bf0fea533c85993712d42406ab5ec4412f0225540f296bd27a22554b5e9653323e25729e8cff1244e04cc0ca98f2a9cf333c959975eaca7257cbc08955213a0794b5e895b2c8e614c3fa994b037a064c0ca98f2b297257c09d8133026e3eb4b4956bd88825e045e98ad712aa42745a28f8f17222e6cba496bd18ca31b465999431d0e5854b5a8c7922c6652cbc69057198e49c44af895b22c22e9cb238d2512c23534a0b8b592e6a594c65d8ccf1e1249dcbaf92b3158a539ac9eccc712be34cc6678f092a72588493f993d27a15af6659978117a62b5cca18955213a2d147c78e872c2a5ad463c8b9117365d248b1994b2f1a415c663927112be256c8b08ba72c8e25846928d4d282e5af41528315229e5e046f8895503ca06f4a1e8cb317a62b5cca1909d168a3e3c74396152d6a31e47f88b9117365d248b1994b2f1a415c663927112be559c699895b22c22e9cb2389610ac63494c298d4d282e651c2ca858f16b2533cceb84e5158a506c65d8ccf1e1249dc8eb90bb07e63ee498f94a12d3237346e780d323a6099cc3c93cf2245475eb23978112aa42740f28df11fe2614c4ad8961037a1bc445c9949062a06540c9895f0fea559c2b1895522464b3ca0382071e3e1cf48eb99991bf63a24ab78eff1ef65b42b5ecc6318da5af465d8ccf1e1249dcbaf92b32f96445c562944eaebf34ccbaf962124fe493c7cf916d208a35146a38d3f1a824ec469a839f214561e610382d305c661e480f5699ab7a527c888927b2566493cbaf9698b28f37c4bc0895503ca06f4a1e895f1fe2559c4ad909d2c8e258445c856330a6556c7e484830e02651c85d911b232a601c40e86b51dae533cc0b5947af02255484e964712c222e40f28df11fe2559c2b192311f9206f4c2986f112b6651ca03c315032a50f44af87f52ace448c9678207256e500ca0394a12592464c7a14df192be11046639781026e04cc7d6813b19662f4c56b994312aa42745a28f8f1d0e5854b5a994b2f1a415c63c8d332c8e258445c8d251a9a2e445cd974922c649c46f88cc719665e045e98ad73286255484e8b451f1e3a1cb0a96b532965e3482b8c7917222e6cba4916324e2614c3fa813702663eb409d8d3312b645845d3964712c234946a69417158a513c88b8c6f326232ec6678f0924ee5a4c913819522464b3cb058cb332862d147c78e872c2a5ad4ca5978d20ae31e45cd974922c649c4a0b8ba7158a513c4ad9161222e31bcc988cbb199e3c2493b8d331a9a0c54c0c820730965acc93d924f23f23e7c9e48f1322da3c8c8228d452c425b34baf560baf964accbaf962124fe493c7cf916d208a35146a38d3f1a824ec469a839f214537c64ae8c65062a31b46f89227032a448c96782072c163724c25831530323a226e4cdcd1b913a268fc8f129b933c8c6e48e892d6643fab05cb452c1543fe6328c7912b645845d392b121fe445c65d8ccf1e1249dc93d924f1f3e45b48228d452c42443496c975e9be3650c5a28f8f1d0e5854b5a8b9b2e92458c699895b0ac6505cab381b11f9265bca1294a130e62b1406980d528365accc2d8cbb251a333c6f0d2772d2b4434b4a50a39a5246dc7c5569392c222e42b195670362556c7e4996f09065094750868d0d2a4ad6b37938121c53a864b088b90ac654748ca92ff103a206c8608ea13046533c2728ffd300d591eb23895ea8ff0854207990f05c23c7ca3f5647af02591c95a844120c94ad615292b4af0b240cc0086bf11b242ccbc252b592aa4ad4bc081e52c8e3fc4ad1840f2d2652a4105978112aa591c891997ead275e044aa969330a6428c4ad94090b2a533c0f28de12c8e3fc495a80532652257445f840f1be2082c109905d2b4607948918dc1124206f26e0cdc11c0a3c3c7bd8f19310541764ad890312aa3f04c948f5f20ba52c485490071bee1af48ce8f132cde1ed478f94969be32554029895b1206073c0f28df1280e3d7c82e94b121520cb419090070d721af48ce966f0f6a0b7c1708f5312da3c541ea8f1f30195a4ebc0895503ca614c8518de12c8e4ad44ae88bf0dce40240de8193032a63ca95ac95b22c22e9cbc08955172242746f08b45282e2b5c5e98ac5289e445cbe58de118c65e045e98ad712aa42745a28f8f32863a1c0f296471fe22e44c0196b519662e6cba4996518da2574b5e8cbb256a3c2485198530dce5bf439e98012166) (ReplayFast.packedGroup 6 0x6524bbe5533a7823df4c5e932b062a085478f945d2a660c0c18f9545200164c64ad8fc7031641947ec82af28e1543e931950f2c65526eb5e895f22b6331c56b978112aa42745a28f8f321a2f4cca18e871722600cb5a978d173631e4099813729365144ba497612fb649b47e796bd2f022f4c56b8955213a2d147c78b911a9a569ca4d922717365144ba4943d174e64c4b5e95a712c20cfcbc08bd315ae255484e8b451f1e650c7438b9130065ad4c86978d1a9a257ca4d922717365144ba4934b2be604dc8918779302e55bc969895f168a3e3cca18e871722600cb5a8c7917365d24bb08ba722c2456c6638961205a349c699941728362b14a27911718de58cc946927724f6493c7cf916d208a3514b10910d199e08fccdc5931a78225845a28f8f32863a1c5c898032d6a31e4bb0916112be456c663902d1a4e34cca0b8ac5289e445c63799312c664a3493b927b249e3e7c8b690451a8a58848868ccf061232f4c2597cb2b7a3c045ac9110afb75e44b26950fa29e543aa0dcb9118f22d14562941aa69733bc77a934b12b9526e09b81332b4e25840d88fcf2c53103cb9e55a795ae5e044aa909d168a3e3cc868bd332863a1c0f28b9130065ad4bc68b9b18f25af4a0b856311ea569c7f8901d037a559c4ad8ba72e9250f4b8091612ec23df45629629289e5e4488b8c6f326231e4bb08c6f2c665c04749943d11723534699895f198e456cc33926d251a44ac7e4950b28a639b467797c307ee5c92ad3d78112aa427445c96bd11ea158c0f2813b026604dcad381951f8e070cc8295a52e02257c7e4914b0ede526cae792ff067e5f6aad3d781026e51c4099813b2d7a2b5c4aa909d168a3e3cc868bd332863a1c5c898032d6a5e345cd8c79282e257c663915b2b4e04dc96796772f02255484e88b90276158cab38fc903625af409b92cf026623d4a4d95a4acef630c4ad55a7a8a2489c4ad8ba72e924584bb08ac5289e445c63799312c9a58cc936928d22c22e44a0b8ac5289e445c47a943d2782257c8ad8cc7259e35346998c7921ae3eb48a595a712be452c7d690d722c22e44a0b8ac5289e445c47a943d2782456c66392cf1a9a34cc63c840f205a082ca0197c32cee257c3aa88f527824764bc4932aacef25746328315309656f47809677197a333c8868f8124f6493c7cf916d208a3514b608f8b16b25672ad3cd2524ee569cac6895d18ca0c54c0c984b2d663c0493d9677249e32f479755a7af860c24ad355c5b27a542469296c1205a5712797cf9f199e3cbaac6ce6d11ea4f043ee958d05820b1c9db93e2ab1b476478a97899fc61214bc451d98fba257c3aa88b911ea3c8c97b94a1098e1dec8ec90711f825634bad9249262a1c4c81e57c399de3bd4a9c97cb1f0232f493d8ccf249e5424be153bba15e425c20e84192a7a55141e993baa937257c7d6914b261e1dbc3bf973d2656103cbd056bdad7a5e044aa81e51fc210fc9c3819530aa04e480e895b1fe2559c84e949b278a0f6c029895f120662fc4b0968b081e22fca0494ed1c9a3944c848e0530a21654a6783091f6953b6a4d97812d7a04e44aa81e5087e40744ad8fe11fe24e1c0ca93c512be240c8bd805329da6154a1e997129de0aac9c580a32a1a52c480386b92ddd65c6bc093c532e22554b5e813903ca10fc9c381951fc245ec7f8895f317e25841a2932d039e4ca4a9e9062b2e3255419080d929fd62feb5e9781087e4f144aa9387032a07947f098bf2d7a5e0421f8139278a255484e88b9270e06540f28fe100a6526cc2a943d1fe240744ad89030ac62554a7695672d1a1d8c272921332e262a4c845971920625549c09971325162fecb0895cad1b4854895968ca78b5e04b5e8955087e4e1c0ca81e51fc24f14b45949b278a62fc4b0568b92c20d14207895d2d160c547e58f511f5a585ac5fc95f0d7e5af4bc0895503ca3f8421f9387032a61543fa8139203a256c48198bf0de2103c7f8940911b222fcbc298b505521d84a67912b1e2e3a9c75591232732082c26f989d29514f16a4d96bd278a2552b46c8c92ab65a34241908ca78b257c35f978103ca3f8421f9387032a615409c901d12b662fca1e8ff12812236445c93c512ba5a2c8918fad215a3c74a4e8e652a454f1645c88d90d7e4854846912b1ccb3a9caad54d7a05a535aa4dd6bd2f02255409c843f270e07947f081952652526cbc089552d7a10fc9c381e51fc20654c798e64a93746044b04e65ad7a5e044aa81e51fc210fc9c3819530aa1bc445c8563069e0f5c09c901d12b650f47f8895f0fea3994b5e978112aa07947f0843f270e0654c2a895f0fea1bc484e88b90ac604e480e895b287a3fc4ab3949b1136222c7e4940721764f12a4dd49b2d7a5e044aa81e51fc210fc9c3819530aa257c3fa86f1213a22e42b18139203a256ca1e8ff1039e4ca4c8085950b1e2244a6799d70612139477f834f07ae0a9495f830327e60c7c4ad90bb1faa485c8cd953d2ade38c4719997320363cec859977b24256406bc08955213a22e4b5e81e51fc210fc9c3819530aa1bc4a4d81391fe2158ca1e95671f92675485d93c49ccb2574b458fcb22463eb478e984725ba081cab7949d12ba0c54ab389552ab655749188e65320249e43988fc1218e01e4c39549d92be1fd4378843f0b2a163c448912b299e1cccc5a84e52846)) (q (ReplayFast.packedGroup 6 0x457c84493810d6a581a7dbc23f1f6e4f24c9c59dbaf02676ccc289609faf04cc0c981bc9c9b1104726552f8fbe1984a975009917e1b9c804516b8ac620547e488a922d6197c3308fd69c9b5e04726895503ca568cbc08955213a5af4a72895f1c9a5bd43aa950d12ba1b9c0f29597117e04e409d8133026e538c48a891b29fe5e044aa9675244e0654726813331e553fe4ad818b28a26414bdc94ff1f9e622aa7fc13702662554a7f80a5064a3f3cb648302ab473fc4ad181bcaceb257ca7289032f023934b7a8955213a54344ae88bf02721b9c09d94e312362454b5e96750eaa559c9a197b92bbe53fc35c80db2e824cec75584832cdd5436bc08e4d12aa0794a868e4d1b7e255409997eaaa1b3fc4ad181bca9ff25540f294ff2a1a42a4b2d513ba276197c7fb85b2a9cb1104bc089551c9a0794a72972112ba5e0472696f512aa04dc09996bd0fba0f7c02981e51bda5af4bc089552e42257472696f50dce04ec0d88137026622fcc0f941925fe04e445281e531ca3f3c80398232a2937b69139123044625541928ded2f8e4f92a72cff12b4606f2a8ac95f0fea1c84abf581fae422574bc08e4d2dea1b9c4aa976912be22fcb5e981f2f02255472681e52a2a5c84bc08e4d29ca257c3fa96bd0eaa2574373813702664a0409d833f12aa5da41ef805303ca0c94c72948920a63f3c3ea94ff200e47dc91980d51e46187485799b31f8255a4110957f319e65cc3918f3b26025362a8acff12b4606f2c0fc961303e4d22b7ac95503ca53947f896f50379607e40d889312ba1a6447a88bf0fba245448d92492f9e5ec481b966f303d568e0c9895500a6079419295a31f9e37b4a7f80a52a295bd64aa95a32de9539609b813312aa0794b7a83251f9e070c17e80a529fd5c862209720a5030cfc1ef928129ca417ab90d7811c9a36fc4aa81e52e4225547268dbf03265faab90c1bd02665faabb4c95b1f8e062cad595e8a70f103c7d6973c9c9b11047264fe192be1e7c81a4e63b0ce5f9c2e78e630ac623d445c98671cf142fec3397e78ac623d4bf3950aa66f2574b8088c9266e4f62726ce4d2f0225540f296bd12be1afc85f8fe102724e1c7f8901d287a559c4ad968312065da44ae97210eaa1fd43739080ae435af4bc08955217e4e1c0f28e4d1fc204e40ca901d12b63fc4ab3943d2d065da495f88d912ba257c35f86dd2e42673c8549602aed3257c48186bf2ed21d5446c86f132b142fe726895f0d7e5af48ad8cc715ae5e044aa909d168a3e3cc868bd332863a1c0f28b9130065ad4bc68b9b18f2353446c90bf1c9a2364b5e813b026604dc9a6813702663f3caa3534d92c2565c40a90df12ba58eca6e8fd0a17f3fc480e81bd2ace256cba4943d12065024bb097db217e49b4b41934d19de43744ae8f37339e5c848a5950f21521d6c7de8ccf2e460bf488695091f763e04a37534da69a257ab41c61d2d0543760c98ef532923f3aaa3d5471c9a5e044aa909d0276236486e90df1a4e04dc0998d4d12be1afcb5e915b198e2b5c5a28f8f321a2f4cca18e8703ca2e44c0196b52f1a31e4a1e94050316065489197612fb6256ca90926d12065bf44af818b12b6240c4aa819511b2437435f8ef530021d54859995929623c8c7e0945d30395bf64ae8f372016543c94692772296333c886946f2a1233bc3e796fd122a246ca2d8edd216e1ce439d865f2bb1551e207973ca69b1d54cac55d98f4225ba8a5c95d12b645845d38e4d11b2257c35f978112aa2e44b5e909d15ae2f4c65e97cb2296445cce78b5932cd48ce4ae915d117e573c91995d89dbb257445f895f26864cec76e934d2aee551a726d6bd1c9a0accbc0895503ca569c09c901d12b63fc4ab39387032a50f47f0909d12be386c56b978112aa42745a28f8f321a2f4cca18e8703ca2e44c0196b52f1a569c9c3940518f25d84bed96bd12be456c663926d0272393484c83f7056640747f89567032a50f41a783d71fc234cc816917312ba3cdc36e914f117e498c99d928d2bce5e044aa909d2d7a4e1ca1e81e502723fc4ab3933b1fc206548b9895d12be40744ad97010d323f7479a8f14abcf349c93b927b2bce349c816895f22b6331c4ad9161174e34cc5c8978112aa0794a0b8ad717a63c848fb861f01b64894ae097bb008a3d7c562944f222e5f2c65e8ccf221a58846a29251204645b479e93cb1a5254241768ceeabcf45cc4ae8fe31c2a4afcaf38fce9c3725842b188f51c36257436e88c90d3246547ee8f35300d386e749895f2ed239b4c33950aabcf3d1caf357bba15e5eec84b8e1b23893cd695f8f352b9d3936bc08955213a0794ad39387027240744ad8ff12ace0654a1e8fe12d7a39344b0856311ea4fbcb808e9312be4374c3388b92a163d647369768aa1744ac45c950a9c9b257cbc0895503ca04e480e895b1fe2559c9c38195287a0d3c1eb8fe12d7a42748b9895d0dba22fc99d8f591c9a47dc8b4861f01b63f5491297730aae3ef43b3876d22593d667ac95d92aee3d3aad3d5a712c20cfcbc0895532620a944af978117a62b5c4aa909d168a3e3cca18e8703ca2e44c0196b5321a5e346a695a7293606f45cd901d2e924d2c3fa96bd0eaa258419f95c9032a064ca1e8ff12ace4ca4820840f2ad21074a9996bd12be1d544aa943d13ae1de48af98172eea55bc26f98bd042a) (q (ReplayFast.packedGroup 6 0x44acc6253a9acde3c4474e904ca8571d8ca154e81a5fe0cfc74059458ac622e4a2357bfaf0207947268fd72f7e5e040f28fd7328a65247e759459c9a5e0484e81e5328a4ea47f89567037a43747eb9329329250f44af8e6d217e258419f86f12d064cbc0ca91231e3a082489595bf1faa57249e08f1521d65174c2584972ade0c7c19494d52a8a3f8c3a59146af7f256c7e3818b20ca51c4bdf80c32b6a612a9b8c95f265e139cc67912b2b7d4ea6bc081e51fae04dc7e793a912c25e0409b8e4d213a07947eb994526e20cfc9d2813b320a4e742e781c3039e39b4b5686f112be1d5427387fd30ba43e4afd92a3274e633cbbc841d2ade5644bd6966f281a1e9478a830b31361574a6f94a121d654a4a3894c706165e040f281c3039664144b0833f1c9a52848ed80b70186474c1818f4704ba098c12c9527238e477c9c98f3307a646fa9ced5bf1f9e608aadfd6832d5a1bc44af875509ce633cbbc95bf0f421e74bd68e430aae50049df9225117a4e74c40891b0ce24662bd6d40d2f5946fe0c291bea74b06c48918fcf12be50f4378875509ce1ff49d28195226a02fcc2553a5a1d655bca1793a520e254c447d89011faa1e7432f86612772534cc4090f2aa635a0c73686f112be1d5427387fd285e4e948388f1511f624047ea879d092e62d49dc988f0c3662047e9939d2a61612e185984aa75365149b88e6d12be1d54bc0813b1c9a139c0f2909d0ffa158c45c986727525e0484e8b45328a07947cc990d17a62e447cd925530065ad4bc6937112be04e409b813b22b63f5c63c8cc71c9a50f40c581950362448ca028ba72ec25f6c936958ca753070cc8281cf03965694b808e63217e3f24a5094fd061659bc78a987309323c8c9d480d301b6035406c85311f82181495197792ade571c19f93bab0975174181558d97223e6c92a8f9930065ad463c9761259e23d49e0895f0de235348b0915b1a661ff466383151f5a5634103984b18ca3c04a4f8c6d19025aacb19928d1e4a349493b927b249e3e7c8b690451a8a58848868ccf1f6e586a792c95f081e500c951956f21d54dc6bc081371c9a07947eb90dd1fa23f3ca2e913d01863d52ca2d949328963364af94c51e8643049c098cd3166180c8355447a952511c1665945b28a34944b0895f1c9a5e040f29371203a256c27381bd21ba0654a1e8ff12ace2e447eb909d168a2f4c7d69123259e3c741038f99280a3c942ca858f22565034a6799c528564634c8d90bb1efa406c6a698d72ade527280dc207062a0b4c5a28b5931de406c45c856312be256c27383150ffa46dc06982e323a640d47a393611e2946de6638cb3168a3e6c92a96152e265ad492f978d20ae31e48b1927112be256c45c856322c22e9c69995bd293e4ac4775911722fa46dc63798a91b91406e80d80c5047e5042792d781213a07940de90dd1fae3eb4a1e8ff1203a256c4af9123032a4b3c45c85631c9a139cab3831530e248c47e492b721763ee487194a12702474c79280bb339a3f02ca2ccb32f0242745a28f9b03ca2e4492a9371203a5854b898bd32d6a497cbc69057037a43740ca8ba712b63fc47eb8e4d067e65147e58d4d329240b66938215081e40b419f895f09ce45840ca943d2ace0c546598b91168a31e46638bd31f5a448ccd5998f277a5284800915f1e3e3e648be940524da458c663895f22fa3baa800d001216256a4ae092b69f970f5c7e595ecb28b0cfcbc081e526e206f486e901d12b63fc4ab38fd7213a3934ca49944a77b103c4af84e7331e500ca5098cf2779651645c8563081e257c273943d1f5a448ccc78f1d256e52849ded4c522554dc609b9371026e04ec18a8e4d277a258445c994506aa4b3c89180751eaa02dcc395945b28a5e0409c99db12be4ef44b0909d1172158c692916103ca3f5c09b8fad1a9a04ec18a90d719662d147cd8b9124aa39343fe8c79198e2f4cb499451244e612cc0c8ba72c2a065489196b31f325ad4967990d280a5e348b1905724e23bac66d985b1c9e19847e4594598ca6514bc0813912be4ef44b0909d1172158c692916103ca3f5c09b8fad1a9a04ec18a8cb3168a3e6c5c8925518f2331c7268bd331862e9cb0a96b52f1a580482b8e3719663194ca28bd3168a3e6c5c8925512be630cb0a96b52f1a415c5d39161062a34cc63c8cc7032a06c4891984b30323e64b59940522c631b49388eeb272e37245ac98ee9c6f070cc82919132de48640e781cb1f9248c471b9425083a53dca50973123a649c406980b701aa3e648ed96b330b62e6ca3897491dd54dc64ad8fc726e1464e45c856324624adc7d78fb8a56f081c4af92b72952500ca23d4a133093bae1038cb31a6631e4946927724f6493c7cf916d208a3514b10910d199e3edc77553bd9c9a5e04ced81e51fae04dc7d68315213a669ccc8998f28e252849de840f1e3a257c19f940309ce04ec09c90d70ac622e4b9e943d298a661432f86612d7a2294cca941911b6609440e90c1105a581ca06944723264ee29dec95f067e103ca018315332266ac273973d208257240d8841d277a0854207833f062a606480090b10782520488a826325a66074ab78f132c0e3c8c7058e0905b646cca3f56bdb35a1f3cab78eaeab4755bcb034e4f917e1ff466e985b1c9e4e2446d991ca9672dac5b68181296566164af8fc9241a) (ReplayFast.packedGroup 6 0x587caf585030ec655548c68ddcacd75e047f88193032a517445c8563054a257c72684e733161bc43fe947d246259ac8c991cf216646bc28192b69bbb514c6ee987930b63baa95bc7d53189464e0ca943d22464b3c8c94fb9af7e662c8e193bd2f02064c0ca945d287a22e42b19329054a257c72684e70de20c543fe95671f720d3c9f992b70b2a163c44f889b1122533ca45926b258642cca0a8ec9202a3c44a069555231a46248c393fb1e2a3b1c3348ee324814ade1a781cf2ace064c1528195309650f445c856312be3934273998b0de20c54bdf87fd30e2556c7e4966b256e4b0c8599807103a206c86088971116533ca06955532a249ac764872d23123b6c78a8eed264219a4c7c931ab00f0ebc1a7856312be139cc0387d1299e462483585fb1e864394a5096432a3e38b4a9e5807869e257c45c856309ce6334a50951f1d8e38b49ba98072f6e5b4a95bd567287a0a944af84e70ffa448ca458f1d256e391c40e90c69f73559cbdf998b23864ef4692978103260654a2e943d198e32cc56a99431722495483296152e262f4cb5a925f2f1a415c63c8b451f1e2e6cba4916324e2257c5d382a51a6639342739161062a1ff46a68fb90b2a163c5ac94cf2e6a522c01891cf27ea42cc98285032aaa46348c3951f0a7a0384b47985b2b7a4a349589277222e49eca798f2e9f733534ab397bf3316470c9de8d252f02064c0ca945d287a331c6598ad532862e4492a90652c2a5c4c5e996b524be5e3482b8c79168a3e3c5cd974922c649c44af88b90ac62e9c1528d331c9a139c8b086f1062a1ff4aad92311f9259ac7dc91cf27ea42ccb47985b251a49dc93d924f1f3e45b48228d452c4244346678cbb29e6445cb8185030ec655548c6918716b2547cb9a80e11bf95c0e45c85631f922e444af84e70de22b543fe98c521821f543e79187319a2d64a508e8d32ce5c0c76350c7a176481698f93de9e5f493c65d8f2ea60b257c2ca858f299e34942b186f11966331c89590c133ae1aec982920518ca535481d8c6d235a37243a590c72702439c6fd548b92be533c0ca943d054a139c18a9123259e3c7410399ad1e225034ab7918d233647d41698fd50f5e438c9c0948b27ed37f6ade92b09f73559c7e48195032650f45a2895f1722139c8b08315198e448c9678207256e42ec7dc8f7d263e52848be945330e60b4c6fe8eeaacd748c40c9819528ba50f4152895f09ce3c5c24c848322464b3c10399ad256e59acab790bb264253529ded78103260a940ca984b287a257c45c856320ca4ca472684e7062a1ff4207821533220cfc82095c92a3638ac9de841d328a5514ab395e52a9a54f4972914d2f664e6c1e98381321e568a8e1c2a512be3934273998b0de20c543fe81390276048c099813723865e0409c8d4d026e267c099812302760a944af8e4d09ce662c18a97bf0ffa2f4c2b188b933ca257c45c8cb315aa650c5c8925517a62d147c798ff30065ad4bc690571a9a0a942739161062a1ff463c8cc7287a062c0ca81b1224650145d3945d259e081c8b192dd232649c4ab7865f0cc24da4152895f09ce1bc43fe840f3322546c8f996bd0f561ecccca8efb11494da6692961f2bd6140ca628763227e5eac8c691f51e8e00dc47d890130f20b4c3d593692d664244ccd8eeab3cb489cc82996f33ca5a4caad8fc9284a5284c398e411eea4a5475051c392c2103c10a995733220cfca8d945d28e2612c71392dd2d7a38acab79995114a47cc46d87ab0f660b848209387083a0dbca1e81b12a5a470c79395c112de1984a235295891a4a5494b954f1c921d8cc51554fa1824bd47688e911d7e553a720cc7917222b54ca19255168a3e3cc0196b518ca580469288b90ac63f244af8cb331fe5e3482b8b9b1a66139c3fe8cc71c8239142838499230e2d6474680e101ce5cd49ef92f528a656f4780985b2de25a6c97f84d72e6249b463698c3253243fc72b954f2f4157ae78e895f09ce1bc43fe90c11e226314876906b12361f54b5e87cf2bd623ec77091f4ac3f331c6598ad5328649547c798ff30065ad4bc6905718f2458c9388f1d0de2257c3fe8e431c82141c24c961f2f5a623c8c388db22aa670c95c8eeab3175e0422095992ada256cbc08441054a3bd4bdf8e4d33165e0422082a51dea489c0e681cb039e559cacc8245047e44f47d883152f7e04ec099947130ca637403a8f5512c2158c45c996f28fa48c4c398df31c5a47bc0468089221e4a148808331255638f420e923725f25474768903b0e0261a46f282d2b31706f4cbc998b12be3934273978108820a9477a9227039a559cacc824521ae0c543fe8563117265bca1294a1331e39e472d8f191cfa39ec945598b92c2103cb9e556d8882077c7eb956ca5174b3c7b84e5ba94222e42b190c12a3a3b1c7688e5b0a1e144c94592f5263e3a4475f966e9cb74fdc8348f1527be4bd472d90393316135a73cc7fd1c86391424c85951cf246babdfc95f1c9a1ff4bc081e52f7e1afc46c99db2092256cca486f130021d54c5a851f2cda3f84b228f152fc61104ada594983ca1104ca48fd73339676e726895f2f7e5924bc099db21d6256c0c5922f26ae1bc446c8441228d56d6bc0818b1fae4194afd81371f9d451e0c5906524ea604c09b82ab2de62582875c95f27aa5024a6757bf88825efaadfd86721bb))))) (q (q (q (ReplayFast.packedGroup 6 0x53f47e4966f1e2a4fe475285bb0c0a422cbbc51639a66331c8b1928d2a723e0465d8ccf2b89662e4af91c330ce22e447a85630886393427397bf0ffa5e04cc591c32f020c2c45c88f50ac6110c4af8e4d2f7e1ff409d81230266267c09b999d1fa23f3ca2e913d1dea489cc8295a52e025284c3991db1c5a37cc8f7910f06624aac20e876f0efe4be4ae78feeb317662c0df81bd224e4a9473c8e932cde44ac78890c121c6542cce9906ab3170c2c47a895f09ce1ff4a1e81931dea0acc7e795cf00624754ab381cd217d4756aa691d526f65ca49dc51c3af02470c4ad818b26ae077ccc592952f1a258422096f2a52b470c4ad930d2386256c94a93d712c15bce0c581df037a3f5c09b8fad334e5bcabc6c8d90de22054c21963b088606f2949c44325254a56bc091c312b6062c0ef998b252a22e42b18cb32f022f4cbdf8ad53286470c5a28f8f1e1a51acb5a978d20ae256c0c581df084204349ab8d4d1752662c18a8c79198e257c7268443122a246c0de92931fae4be409d8137067e58ec9678fad1a4a489cc828f7b16b201d48628b912ab655747e497351d8e3874a8e987533363acc9bb98892caa5aa4380926d22c64ac4946911724ee53cc5628cbb3312539a94ad295117210840c586f12832110497c5295888206f28e1d98b12be39348e1964921d5470e22091c2a7fb4ff499985aaa2f345e4ab8548392be139c37887fd32de5cf4871840f27021ad4c3a92ff103a4c3c7fe940b299e1264a6a4e9592be139c3fe860b2f8a47cc859918729aa39d474a9482a4d7246c46d926aa3870a94bc0831523864ca494a8961081e0854cab9991067e4e440c9990b309647040e683c91c56079c9d6590ba52a25848e1833f32163534152998f2942257cbc0840f2a360c54cc89957042a32ccbdf8ad532862e4492a90652c2a5c4c5e996b524be5e3482b8ba726523934cc5819328ba612c7138e2b205a3fc40f395c92a594e464b0840f054a5cf2816c193287a257ca1584e7319e44ac4b09567205a661478b9390a52b5e048e1895f1c9a139ccc586f1062a5efc3fe9295224e47040e68039287a064c0ca91291bba517489f90c133ce163c89599d71d863c7435d8ebf20764e2c8d690b329aa433c6fc9394b3cf51744af8ddd2252679c01c81cd11721bc418a87fd318a43043ea95f7235e59947bd90b327a64b6cb6f8fb2a52b662c4af88b90ac65e048e1906517220a946998e4d09ce0c54bdf87fd17a64a548e1978133161bc4bdf895f1c9a1ff4a1e93bd1f723fc4b35834f27e6163c44d88912586257cbc08e4d1fe237742c794cf2a9a22e42b19065054a139c18a87fd1e3a66b4895940f2ade46349fb966530ee3ad476352c3a2464b0c85991af202a50329f9d7811c9a257ccc591c31f723fc46ee966b03260654a2e834f27e60ebc1dc81e72a9a50f445c856309ce1bc4bdf87fd2f665d2401892c3216646bc8c285030fa21f5488a8faf0a7e430445693070a82633446d88d31e5a3f9aba4c8b912be39343fe84e70ac6470cbc08fb92a9a5efcbd9966b03260654a2e834f27e60ebc1dc8ff103ce662c9de943d198e32cc56a99431722495483296152e262f4cb5a925f2f1a415c63c8b451f1e2e6cba4916324e20a948b091232326197c33092b90a0653143b1918d2cca646c8998409260d4ae61a799ad2ade3c744af8ff11bba51749f983af0772349445c82a509ce1bc43fe8cc721823c448358e4b1e7645f4946927725721f443ea919b23ea22b4ab489011faa234ca5b91a7204a507a95cc95f22fa1ff437899ad2ade2d6456282a528ba611c1038ff103ce55346929065174e4ca45c88d3309ce0c5456a8c79198e2f4c8d7966525723edc9e4911729e632ec667910d2c4249fcc3b87cf115a236c46987191e52323c6a292511f3e45b479e8d431a6a34a47c592b3222264bc8239726a52b489ccb7973d037a4a94cbc94251cf2103c94a858f299e3724a12895f09ce140c73d93f721c63a84a1093809b9344ac6e498cf239e35326e4cad5168a2d64b9a858f1a4a52846638cb332864954b0a97132d6a497cbc6905718f23e3c5cd974922c649c44af88b90ac6139c3fe912b2182675c7618ebf234e319481d8e9118da0b4c6e482e305be4bd4a4f95bd1e26135c87f8f1f25363dd481c513fa27e53127d9cfb323f237e498451cf869e4c3a94ad4251172158c4af955b2f663a8438092951ee961de8cd91f51faa3a54c3b4ddd8ffa141c24c91aeacd739348e197811f7255347f897bf33164ef46928193032a5174a1e8cc719662b54ca18b9124aa4194b0a971317a65ad492f978d20ae31e45a28f8f17365d248b1927111722e9c1528d3312be139c37883150ffa3534b3585950b1e2d64b9a8ddd0062473c85991af230a140c3ea9115281e14fc2a090c1260a22ac98c98cf0cc2236c8194ddd92be16542c794cf03260654a2e943d054a139c8b087fd198e448c9678f1d22565034aaa918d27ee3772b35ce4d23865e047dc954d2f7e662c9de8d2503260654a2e8cc719662b54ca18b9124aa4194b0a971317a65ad492f978d20ae31e45a28f8f17365d248b192711172158c5d3895f09ce1bc418a87fd2f6659acb0f8f170062473c8ea8faf216660e4a1592b6ac3f198432f8d4d03260654a2e943d12be0a942739161198e448c96799ad2ade) (ReplayFast.packedGroup 6 0x73c5a28f491f365854b5a8961032a064cc2a8d4d054a4d2c82094052966637ab60d4df12c20cfcb1354dfa38625742219781224e22fc91395671c9a41944ad9979037a46c44af84e706120a943fe8f8332de537c9fe8e79206a39f4b9e840f1cb55786152978120ca06540c998551a9a2e445e98b451f364954b0a96b526963e64a02516398f2458a862c4e719b633743c287830f5e55c49c090f7092e5352c9ecd4d067e3494a88993d19763cdca028b5931bd419e6638cb318f2470c4ae914f18c65e045e9895b22c22e445d392571f2e49a482b8f9b24aa5854b5a973324e206540c99855287a0a9467786dd12be44a40f28f7115aa0cfc692951120cd535e0ca819330aa3534a6b54678612110cbc082a505fa56646598b9119de470c4ae914f18c631e4663895f1c9a2f4c09d8123133e519c5a288bf1f36495492e8f9724d2415c86291c32f02048c221959928ce04dc4cf813302760a944af8e4d0ffa139ca6b9227320a4e849c38960a18b256c0c5842127ae489cc8297a5218a2584061856330e24be456a8fc9234e3e3c5ac8eb328d65cd48be96b526ee49b48b1cf3722c54e864ae88bf0886158ccb7955b1f92509424190351cfa4e1cb9e90c128ee59bccea503592ba1b744af93852cde438c7be931f280e188430d938126ba236c46990350f4e4e82a6bcc7912ba453c6318bd3168a3e6c5c8925524ba3e5c93482a50886257c0c596152d6a535c6598bd3168a3e6c92a818b2c2a5ad4b99916119663e64a028f371976331c6678f0918f225748a78c6317a63e6c92a925d1f2e49a482b927119de54e47c0818b174e110c6998b5931de5784b60927ea9af4d2c7cc9404a6473374991527f9a6649fcc9e924f1a4a535c7cf51c39c9a5e048e192a32092256c0ef818b2f7e470c4af97811c9a4a8c824895b2ada1bc40c5935711b2592409d8133026e5e6c824895b2ada077c0c593572f1a258409b813308863f3c824895b084257eabcdc8a12f3641fc271932f295611047e7985caf7f11040de52a3af024a8c4ad81df03165efcbc092a312b655b409d8133026e3bd495292a32f02256cab684432386257c72687fd0316077cbd290070eaa3f84a3688b921a14a96951895b088604dc099818b12c20cfcb964ef588825e040c593570de23a047e857bf888206f27e8c18b2e59434647a97810246158c09b8133027610840c581df1f9e5cb491399052bf64bfc7e490d128d253f42658feaaadb077c220956d20ca3f5c09b8fd0a5474a8cbc097bf1dea11048934ef5af7e4a8c72691c312be3bd4bc08e6d088206f49528ddd335a55a4cc598e312c1662ec33966f217d5efebdf91c333163bd4951952f12c21104b14552f933e048c726895f24d639b43fe88b930ce54bc220955ca5475e040ca8193134a062ca1e8ef53316470c4af8e4d2d5a39b437884e72f7e1ff4951977d039a00e484d98852a9a079c6ee95bf12c20cfc185945d2dae5e4c8ea972929b642ec9058fc527e2425ca018e1727155df695197812f7e3bd48e1895f1c9a39b4bbe943d2d5a158c47a9867217e4f04ab396bcaefb0c2c4b0833f134a50f44af87551cda139c3fe82a531c60854ab4977d26e2467401895670ef24752951c195032650f472691c31dea662c37881390276048c09b94711d024a8c378999512be49acb5687550ac622e4adf93bf2a5e141ca258fd3227647ba951c96104123f3cbbec961134a5df4ab792a32ad2638a8f7c8fb2ef13bd6cc5895f23865e042208ef5244e559c0e691ef2f7e5e042208ef5244e470c185998b12be393427387fd027204ec0998137333a3f447e794dd28ba44f47409823254665d44af8e81304650a40e695672b4a51f4b578e6329421c7ca94921923b6461c07080eb083a4a1acbad38712c147be0de91ef088239342b188f51172619c7498e792256430478890e92fba3c6ccba9922a3df258419f9626a50f4a1c8f759ad92be139cc67966f26e1662e221998b12c266b419f9626ac5304dc0998fcf2c5166b6cd691c31cda257ccc58961067e3934bdf87fd287a062c0c981951ed206540c9998b12c2470c726813728e23f3c1048195067e5df4ab792a32ad2442a7b4cf6900725e040e6895f0eaa110c72684e706161f54a2e91c12a9a4dec8d793f729a242cc9c092db27723f3c7ea4f69831650f422187d51ed255a4c714f6992be1d5427387fd26e25344ab3954cb35b662c4b0833f0886589c77ac2a51de9662e221895f1c9a139c8e197bf0ffa5e042b188b930ce662c37887551cda5ab49358915225666b47b499ad12be470cc338e4d33165ab473688f52f7e5e04a1e93c12a160734af5550baf025efc8e18563287a23d49e099ad331639344af96ad1cda619ca8595672bd53da60de91291bba59bc78890c11fea392c79d97d1224e5ecabe8c95f09ce1ff48bc8f152e8255a447d942f27b655bcbe890ecad7b44ac45c84e70ffa3fc4aa68ddd2f665af2af5c4e70ffa1f547f8954d1bba4fdcb5ecf112182392c78a59ad92be470cc338e4d331624549358e6d08865efc3fe8139024604cc4cf81372aba06c44af8195259e23d4c338e6d2d5a158ca1e950b2246110c1858fcf0faa257cc33912b335a5af4ab794032bd60b2424c8f693135557672696ad2256257c3aa88b90ac6139cbc09227320a556caae97012fce)) (q (ReplayFast.packedGroup 6 0x22fc4af84e728fa3f242d98483270263349098e91337d659e2b19747198e32cc63c91c312ba453c631978117a645845c8818b174e495c7cb926920ae2d147cd92552c2a5ad4b999271117e50f44af8e4d09ce407448d891508861b743fe87cf0faa1f04152830932ce40743e087cf0ac6331c6598c79238625748a78c632f022f4c8b08b9103162e9c92b8f9724d2415c5a28f9b24aa5854b5a973324e222fc0ca895f1c9a139c48d891508861b743fe95671f32501479b8cbb199e3c248fb833f069e4b3c6928d4d1e2e2d6493b975f31de4accbe5911725622dac5b694452ba24ecc2e3903527b223ac81293db23d2540a8fbd56712ba257c3e7938506120a943e087d50ac622fc0c5943d09ce110c36e87fd23ee25744af87cf270a0a943e087d50ac6062ca1e84e71236245422186dd0ffa103c8209403316665142ca858f111a67149c494071e2a23accc1978b273547de8fb85950b1e2254446912b338a4e2477f9197231a4d747ea85eb1d523b1a8fbd567054a1f3c2b1895d117e257c27384430ffa556c7e48483206a42ec7ea99452439659e950954d15aa4fdcb3294d11f1e2d64ab488fb280a5cd48208f371a4a32ec6678f0924ee504c7ea834f1a9a5d7c95997cb222e4ac4cb395030a6a4f62a09c95d117e1b74a09938127724394a50865f276e41ba8f4d01923d13aa67549212b28b1f3cc59956706120a943e0856312ba22fca1e895f09ce246c48a86dd0ffa6514aad8fc92076120c81a938123ce23acbc58fc4ae8f5e048e1895d032a064c80e844312be393409c813b133e04dc0d894711a9a3eb496797470f9e32cc5e9818b17222d147cd92552c2a5ad4b99895d1f32501479b8cbb198e333c7848c79229e318c8b08ba724ae3e5c934905724e250f448d891508861b744af87c1061263f469292772ebe4accbe591172742197c8fb895d117e1b744af8b6b16da57449d985c70b464f6481291ef20dd47de9588b5931dd5d1e4b0840f0416500ca33d4a9117e062ca1e895f09ce246c48a87cf06125de416687b3323a1eaca50861d0aba4e6ccc292130cd23fa47528ea926f1669645f8cdb19ba4284c8e88d30e7621c4cd253a18ac622fca3e8fc9276e120ca5098ccb1fb22fca1e895f09ce103c1059403328a52a4bbc865f0f566474c1298c711a61ceccd2501da03a2584c7e901d12c20cfc221962718f2470c4ae914f18c65e045e991611722110c9d09065174e495c7cb9269203a258419f8193032a519c9d7909d2e8e2b546a6994324aa5854b5a91f6a8cf5e040ca819318f2470c4ae914f18c62f4c8b08b9108864e848328ba724ae3e5c9349329203a258419f946719de257c5a28f9b24aa5854b5a942f0eb65724b3e87570eb244ac3ad8b452f0206540c9943d12c20cfc677844312ba1b746318e4d0ffa559c0e7968326863e64a0298331a9a0f5c95f888f05f25f54c738305075a4f04a9e9642acfb4a847f88ad503ce3e3ca0298331a9a0f5c95f82f92faa0c1474558fda7ae256a8fbccef12be60cca028b5931bd50be8e1895d2f0250f419f86dd1c9a4574ab3954d054a3dc28aec95f0ffa573c4ae88bf09ce1b74b41915d09964e9ca17861f23ee1e8c9e0853331fa4834ab488fb120255bc479967d2032425c4698e15071e168490153a1a03a2584bc08cef0886470c09c8123026604dc9c38c7912ba453c6318bd3168a3e6c5c8925524ba3e5c9348d4d12be110c0c596152d6a3e64a029832a03b519cbc084432386257447a901d2386257445b946711ea5e0422186dd12be39343fe84e72742395cbc0943d2386110c9d0906528ce257c7269383039a5534c7f88f512ba1b743b5876f26724a0c97b90f70e6e1cec39c90792e82484447d89011d6d63fea3391c312ba5e0422193a120ca39349c181cd2a9a50f436e98ff054a3dc272bd1b1224e489c0de99791f06559cad293fd1cf2662c81a8e570ed24cda80ec95b03be062c80e8fd7026e3e0c8c5972cacc350f447a895d0d3222dc36e8fdd2cc21dac2d49548b1ff470c4ae869911ea4bfc19f951ca70750f44af84e712ba1a6445b88f508861b743fe8b450ac63f749e0918b217e1d6c8ad8d4d112e223c9c1940731ce553475a50bfa87a23d49e0819312be139cc3386dd0ffa573c85f93811e2a559c9dc954d098e3dc4b3c8fcf1e2e4ea29d0c95f1c9a139c8e1895d28ce1a6445b978108861b743fe81390276048c099899f026e35345a28fcf1fba456c91399052741456e4af915b198e25748a78c7917223e6c92a8bd31f3263fc9348c6330065ad4b00979124da458447a8cef1a6650f40c5940527822e9c79b94532a1e5c9494695692f8650a488b8f15276664e2a33c44328ce5b0463c91c312ba453c631978117a6110ca33906512b645845c88ba724ae3e5c934895f1c9a32cc36e943d03260654c2a8d4d1e925e040ca819330aa3534a1e8cb318f2470c4ae914f18c62f4c221946720ca256c8b08b91174e495c7cb926920ae0a9467786dd12be393466394d7275e42740e6909b15aa5534ca192552c2a5ad4b999271327a3dc48629163280a2d64c6f54d7a3865e04221946720ca535c4ad4f499e9257849d7909d21362b548629943248e2d64c6f4f4992c2103c221978120ca256c152895f2a360cfca1e8e4d09ce2e445e98f711bae44a4aa691c116b2) (q (ReplayFast.packedGroup 6 0x3e64a02934aa85f50bc3ad8f99280a4d2cc2a8d4cb0cf4e5c4af8e4d09ce5e0422091c312ba22fc7e386dd0ffa23d4c3385631d264e5c8e1895d0dba158c47a918b0d324e8c4af8e4d09ce5e0422088bf168a1ff4a1e818b032606549e090bf2f02064c4af8e4d09ce11045a287fd027204dc6a68fcf22b542fe85f875b0eb2456c6a692bf05f255dc7dd90fd2f62392c7de4e93a44e559c749970b225606f473c90c11e2259bccc5906b33a6438a9cbc441238625747e393972f0211041528c79238625748a78c6317a62d147cd8b9124aa49747cb92691966415c4af8cef1f8e331ca1e818b03260654b0a98552d6a3534b998b5924e254448338cc718f2470c4ae914f18c65e045e98b451f362e4492a925d1f2e49a4659905703165854b5a973324e206540c9985516b235342208cef0dba257c7269915092e574439e94d531be1e0ca028cdd22c564568e19781172206540c99855088233bc7e39914aa23349ca88934b2bc2501480595d131bd402e4b0840f1a9a0c2415284412b3233bc36e8cc712be04ec80588db297e38449915397a72e5e0422092272ace257c72684e7117e1ff42b197751f923d2c8d8997927f95dd6bc08441244e0a94cb794250ac6559c184895f1c9a139c45f86dd0ffa5dd473e970b236206f4cbc8e791cb60cfcb135775af021104152996f0ac6489cab388bf0dba257c72687fd270a5cf4207977512be3934273813902763a04aad930f09063ff495a5775837a65e473c966f2eea67529cbc961067e589ab85c1390276556c24199b4aeeb4bfc7b850679f8e470c4ae9781032a064cc2a8b591a9a2f4c5a28f9b172249540c596152d6a50f4152895f1c9a139c63c914f18c649747cb9269088233bc36e90672eea331c63c895d229e318c5e98b451f36495492e8f9724d232cc82b818b2c2a5ad4b99927116b2353445f86dd12be1ff42b1970b1e3e57449c4848531be3dec46d88d3280a458c9cb9829020651f4c548f4b22815dd64b0833f081e3dc4a0186712eea457cae898df280a4d2a8afc2a512c21104207819503266154a1e83092b321b74af08e11827651c4cca8e11059a52a4a5087b30f56643c7f4915eae17257c4ae8cc718f2453c6318bd3168a3e6c92a925d1f2e49a4659905703165854b5a973324e22d646a68d332e1564566638c7912ba453c6318bd3168a3e6c92a925d1f2e49a4659905703165854b5a973324e22d646a68d3312be5c2e7cc98ef280a5c2cc8a91629f8f470c4ae86dd12be39343fe978108863f1c7e8909d0246426c832912912b6139c80e93890e7a4ccc4408e14a03b257c8e18fc7203a25743ee875508865e047e8812320ca426c8948e4d1bba449ca1e932f267225844ad96dd2ad2638a99cc95d0dba23d445b8699267243049ac967921f93f468e1895d1f8e5e042218fd123863f1c9d1895d203a5e044af875508863934b56931512c20cfcac8901d0faa40747e38e6d2702257c8e18e4d2d5a4c544b0895d2f02062c19f943d0eaa457432f956709ce22fc3ee86dd1236245422187fd209a39b49c0818b032a064ca1e96ad12be139c3aa86dd0ffa04ec09b947128f23f3c78e8f11081e500c9d38e3b0ace484a826d2a11fe25534a688ddd209a23ec79d901920de4a242cf868b27523c4472597d0ab23489cab3915d0b9e5e044af87550886489cab38e4d2d5a22fc48d89150ffa1f54ac886dd027604cc09b94791f9e608ccd65591837a37748d7966f2b2255ca7e8c95b03be062c8328fd7026e3f4447a856323164a4a7e8c961067e3f42ab9d0712ae62254bdc53a392ba1b749d153158eaa25743ee86dd11ea619c34c931521823b0c9ac966f1c9662f27e3d01d1236245422191c312ba453c63c8cc712be5e045e98cb31f8e110cbc099671e1a048c8934f0da03a1f3ccb384431e1a659c80e856312be39342738443238625743fe97810faa0a94913973d32de559c207994b236206f4cbc8ddd27ee40d2786c961067e589a7e3c95b1752077c0c59357252606f47eb8d4d25fe0cfc1aa813b024604dc7d689611a4a51c45a2973d32de22dc78c8fc71f326694c828b910ac63e6ca3b987516b22b54786946b27be3f24a618ac52e6a49a4b5a8e5326ee41f482b97331e6e445c936928d19765f2c93b94e6acf745e4a6897b30b1e5032cb3d01d0f9e659ab8ac34f07ae3cec4af84e720825c547e295712cf63a52cb3d78132ce42740e68123203a257c72687fd33ae258419f840f337d675e8e1818b32ce0654a1e99d720395b764af84e731665b72876d94316b2637acebc56312ba257c9c29781039a048c84e8e4d09ce246c48a84430dba1ff43ea87c1054a0c248e0954d1bba534483b93f72ad223ec82094131faa4bfc1a792cf005e44fcceb912b1c9643b49ed935cb2cf40743e7996712c2103c19f974723865e0480e844312be39343fe91f712c22574a1e86dd12be1ff49a2888d2712103c19f895f09ce246c48a84430faa0a94c7195c928061074c679779316644ac9c0918d1f8a516433482db304a3cac869534592c206bcab3840f067e257445f943d12be139c48d891508861b743fe87c1054a638c9a294032ef262cc8cd9467270240ec7e291e71e1619a480c8715204a3bc47be9002a3ef4a84cdfc18b287a257c27384430faa0a94aa6940329a16336c5997790ac6) (ReplayFast.packedGroup 6 0x5ccc6a6928d16b254e4c6f8f81280a458ca5f4f71a386257445f914f18f2318cbc08bd32906427456a99431722495492e8f9724d24c344ad9161174e632cb5a96012f22257c72684e70882048c893943d238244a49d78fc70dba1ff47b892a72746573c9b7938111f624049df856313c2258419f915c9ee306540c9943d088233bc4ae86dd198e32ccc2a82a52e663dc4938833f327a2582b88c33f2e214efe4ae93bf244a40642d48e14a9073f1c8e19781290650bc8e1895f21ba1d549d18441319d4376a1791c312ba22fc36e90dd0e7a12148b387bf1c9a470c4ae942f12be437424b86dd0e7a535435d88bf090a459c7ee903b0ffa4e2446998fd1f8e1104bc08e4d2496125c4af926b0dba1ff491387e10fb64d8c4af8e4d2f020a943e191af037a04e409d994b1d02103c9eb9824a90725744ad844103164d5c0ef86dd20ca56c47eb81371d025cb286ec95f1c9a50bc8e1895d21ba1d84a77924b088263f4726942f2f025cf420789612906489a86ec441319d4e1636e938521b9633ebc0942f31fa39344af84e7238625743fe98cf31fa5e04a179227238625744af8e4d270a492c1529482b19f258419f930f319e492c8bc81bd1fae04dc9c3524b8ba2173cb37912b09325ff2c7ece4d12be50bc8e1895d1f8e50f40c589a531fa258492593a31cda5c649c0932b2ad2638a995c95f0eaa139c3fe98cf2656484c2b3940ca49763f44b0833f238625740c589a5287a257c72684e7285e22fc36e87fd081e492c78f849727121cf47ee84851ef6535481d916725761f843ed9881283a53bc3c58dfb242642bc8a1541d91a62584207833f287a257c93582a53049492e7e391c312ba22fc36e942f12be492c3b1876122565074a779781134a63f44b09041083a103c19f94032b926654663914f18f2318c5e99161168a3e6c0c58ba7247a3e5c9348b9124aa5854b5a96012f2232ccb9992711a4e06540c9943d1c9a139c18487d10f7e4ca4a3c99511f32501479b8cbb199e3c2493b917d257e4604bea83031d1638ac16a82d1207601e494490f72426159cb8a517d9a9a50eca5f8e9d221a484c30e917ca2873cec8a1582592be139ca0194a92ef2482c3349824a497665466391c312ba453c63c8c632f022f4c8b08b451f36062c5d3923d1f2e49a45c892552c2a5ad4b00979119665ccc93898fd1a4e50bc7e38f99280a3cdc65d8ccf1e1249dc6ebd78112c2103c19f89a5031650f44af8e4d09ce1ff4152940322f262cc8cd8dd71fe24e04ab792131e76492c6a683d726fd492e4b09041297e1074886985b24960f4c6ed5995b1fa2584207833f0316470c4ae819503262694a1e8e4d12be50bc93588bf1f8e1b7409c813b026e5064a3899951f5a082ca018e1112be1d8ca5484e712ba0c243e887bf059a51e4ca894a11d323a74cc294392426197c330861d21ee609487d96069c2351c409c895f09ce1ff418497792336384470f58fda85e470c4af8e4d31fa5ab498a58fdb1fa158ca1e8e4d12be50bc93591c312ba22fc36e87fd2f0263bc24b93890e7a12148b387c30fc21f6c8d798811fe2559c871984d0b5563be18482a52f0263f42b1819503262694a1e895f1c9a139ca1791c312ba22fc7e386dd0ffa63bc3b187610fa21efc895947932a25074cda90c12cb241ac2b3834f257e3cec9ec83030c3e504ca1e9567035e3d0c7ab91a91d1a03148c1541383824a84aa6957120d2483ac77d78131fa4ca418482a50ac650bc4af8195032626940c5943d1c9a49ac27391c312ba22fc7e386dd0ffa4e14c7783d7069e4afcbea830328260a94c71840f23f60eb41b1953d1c5652a2a09d4130b2a163c448912b11365034ce2918d1d8e5124bc793990fc23ad433498c6a8270c2415297810ac62694a1e8e4d12be49ac27391c312ba1b743fe9413134a062ca1e86dd12be1ff4ab398cd1172158cab390e51136222c7e49406a1cb559c2b190e5263e22e4c3a8eff11225d62a09c1c1254255349d081e71bba45e432f866111f63f54a019413081a10243e187db2cca25bc79588d3260e5964cc094c4b1df5e045e9818b168a3e6c5c892552c2a5ad48e18cb32e6639347e3895d285e3e64a028f371976331c6678f0931fa453c63c8c6322c22e9c91e8f9724d25804bc8927112be26949358d330dba35345ac98ef2f960a94bc089a5031650f44af8e4d09ce1ff4c7195692ef262cc8bc96dd27023fc4334956721c63d0c478882d294265f498c9824af97349493b975f25665f2c88b92b130c24a7cc2d9694a41f3f5490758cd9faa6332c7eccc7238625748a78c7918c65e045e99161168a3e6c0c58ba7247a3e5c9348b9124aa5854b5a96012f2232ccb999271285e257c0ca8193134a50f4726926b117e3f1c69986dd027204ec4cf813703625064a388d4d332a3a047d6881d103650347cc830928f25014cdb94cf1e6e1f843ed93a1197663f48508fe9199e5c8c69293c71bc150be8e1895d1f8e1b74bc08441285e1104c338961067e4e5cb13542f92b6077c0c5935720ca56c47eb81371d025cb29cbd86712c2257c9cb8c79238625748a78c632f022f4c5a28f9b1722495492e8f9724d211040c58193032a5854b5a942f2f022f4c5a28f9b172249540c596152d6a064cc3391c312ba257c63c914f18c649747cb9269088204e409b8d4d1f9e)))) (q (q (ReplayFast.packedGroup 6 0x24049ed536d998e32ccbc0818b12b645845c88ba724ae2f4ca428c631f2e2d147cd92552c2a5ad4a3a9057238606540c998f315aa3e3ca02996524e231b49b59411063a0c8c89195351e8e5564841830929062574b3988b712be1b9ca1e83df1c9a42bc692936d25fe0d3c1f98d4d2c5a44a49a788fb1202410c81d8ac5168a32cc6318d33198e257c1668dfb013e5acc574944f222e3e5465d8ccf1e1249dcbaf927b2566493c7cf916d208a3514b10910d30b65744b65504392ba1b9c4af895b09ce1fe4821919f234a1f0ca1193271dd23ad498e562d87e64bfc7a3830929065e048e19559290a2574b3985632246014445b86e70316256c1ef895f1c9a3fc4b169567014e40ec2d58ec7291a0b448218eef1fda40e473b8edb21121f0484797791e0a4462b16cf470ac65e047f89567014e16ac1668fed08120614869536d9c9a470c1ef94832f02062c4ad83092ab2448c9b59083215e3494a08831d064654d47a3856300a24ca4a42895d116e4d047f89567039e16ac7f6818526da434a9a0ccc719665e040c5895b22c22e445d3925717a652146318f97168a3e6c92a96152d6a51d482b91c3032a064cc798ad51f1e5014cb2927126d6504418e8323290655644ae9673265222dc4af86e71c9a50f41ef9129269e55a447d89012806103420493411e565404b088ac532c63534bea8e312c5a5d5c81b93630fb6459acb1cad5168a2e440c58ba717a6658c6318b4515aa3e3ca028c6d1722062c5d38bd31f2a32ec6678f0924ee5d7c9598285070a56ec5ac917f1db2490a9a7d12912be256c27387f91d5e45e4a68939b269e4c9cc6550af92be0cfc20794031d5e5de4ab7986f215e5e1aa42c193032a65848e154d3881e500cbbc93a70ef21dd43bd94d3290955660ca9471026e064c8e1936b1f9e55648e1819528e24f9481d81932906257c45c8fa50ec61f3c3df87cb28326584bd84fa59172470c0ca947127ca40ec78e895f1c9a062c4ad84e7287a520c3fc8fa512ba1b9c92f96ad11ea1f747b6924927825f3cbd894231e2a392c788525faf02062c5c88123168a3e6c92a961512b645845d3925717a65ad492f8fa518c651d409d813912ba2b147cc940518da3c1cb2694830dce257c8e1819528e24f9481d8193026e3f3c9b58223259e35340d8899f287a0f7c6998cc71c9a32ccc799561308e0c24cb28ad51a4a4e84938865f0cc249accd2928d24ee5aa44ae9505278e40644b787db1e815aa693d924f1f3e45b48228d452c4244346678cbb1f2a445ca278ed92d5256ecab498b2aab355644b04fa5a38606540c99960aa3b54747d294e0a42f106490b8e39212d520ec9291c392be39348e1895d2906592487597810882257c8e1895d0dba39343fe9483273e5924a1b813920ca256c27393d5120643dc159959904aa095c1d3912328ae55040de89612ae23e0c40a94772cdd50de8e1895d117e5e04726895f2906110436e87fd273e1cec39b88d90d7e50dc4ad84e720924f5448190f7056647cc1848fe51c9a257ca4187fd2f02470c4ae943712b6139c35f890323e6412436e939f21ee110446c984321be3d2caa89571287a537a7f2c961081e3f94a1e973ca1d73934bc090eb12b6062c9ab94369fcb256c48184e70ffa25747f296d51ea648344ad890309ce1ff47f296d51ea619a433892fb204a3a4477b93b8a41b19a433892fb2112538c8128e9105aa19849dc903b241a3bf4bd355519e96256c48184e70ffa3f947f895512ace465c7a994f8a86f22fc22088d903be062c83295b11fae04dcb7b9436a9075e04a418123235e258492e843f2ede5c6a92ed25d12be43b48e1895d2f0253bc8d78961067e103c90e842112b6520c72684e72ad21d843b181cd02463f1c36e909b2a9a3774a2094cf1d3a50ea8d7d1c31f8e257ca41925d21da257445b94ef0ec21d8cbc081cd213a1b7472687fd0882470498687d10f7e489c8948ddd12b646bcca8943d2182139c24b855b1f52159cb7d935d21d2187c9b39069069e483a7d4d43d207e3ea49ae50edaf02520c09190ed23862574bc0948324ba426c0ef909d12b639344af926b09ce377489486dd0ffa50f44d293af0fba5ab499c896131c655a47e2936f273641e4310849711625f82876c441224d4ebebc091c312ba520c92e8fc72136077c4ad93af213a2b54876940518f2318c8b099431d0e63c4c6c96011e6e543c6598cbb198e333c784914f17a62e9c91e8f9724d25f6c93882a51c9a0c24bc089a52136077c4af8ddd03ce44a40919329039a42746eb938507ae0d3cbb7975d2faa0c0c1d88155222a38b4855538592ba22fca1e895f12b649ac27381cd0dba1ff49c285032aaa44fc8c694492f1e4fdc83b94d11e8e51843f088fb26fa14fcc63903f1d4a4de44b74dd792ba22fc15289a5287a257c726895b09ce1b743fe89611a4e0cfc20792772806375c8cd94d1269e4e6c39e98caa0f3257c0ef895b09ce44a44ae87fd22f253449cd907926661f0c8b3536daa7a4db2c65c7c321f549768e1895d229e31e4631978117a6520c84e8ad532862e4492a925d1f2e49a4986895b22c22e9cc6596b52c025e444af8e4d0882048c8938195032650f48e093af1f8e1b746638f7105664314936985521da5014b88966112b55c464b09711269561560ca8193088233bc6638cb330aa) (ReplayFast.packedGroup 6 0x393427397812692489c0e681cb039e559c18482a529061fe48e183df270e41940de91b132f2079cbe68e4d2f024d249c39979236206f4832895f09ce489c0e69567054a520c3fc86e7117e384cbc09349244e07348e19387117e06f40f38e4d32f246c4832895f09ce072c0e79567054a520c3fc83df0472504418e94cb1e360d5c08491e1261e5704c048eaf27fa55bc8bc837b0702174487c953d25ca5f4c71a8961234e671c40d9976a997532cbc09227039a22fcab382a532c266a478c896132de5474380868d2256556a709ce13067e589a709c9611f0665bc9fe8e13269e675497f930eaf9b257411c9411063a5f3418482a507be3e8485757cd92c23e0ccb788b9284a5cf49fe94a108125134be690e30ba23a44ab492f91d8e429481d91ad1e8e48c481c912b20223aec8384e9192be139cc04977931663abc79d8e912ade3c54cb99313204238c4c7d50e392c2438c8bc93812ad24be4c3a4e138ba2173ca8e868d22563c44241955ab2ef44acbfe538792be3934bc09349244e073415294830ff204ec0998137270e5e044cf81330276257c72684e72692489c0e681cb039e559c18482a529061fe48e199612ca265dc11c8e131eaa37a44b09693064665bc45c94251f06556cb9e8fc924621024c39944d235a40ecbd08ea1232a141c72c93751d3e461a9c3c95d270e5a4a9a4d1c303264d2499997812692073484e9483290a25749b687dd12be1d548e181952ab21b9c726818b12b6139ca1e87f925d64704aa69767259e4f9481d932722f20b14a015333a5d63f3a993d3272666479488e91eaa73744a44af895b09ce55fc9d3917927364c9c87d5349a90652149b697810316256c72696ad12be470caac84e72692534c19f83f7275625740c988bf0fba1b9c0c5895b287a0f7c9b58fcf271a420c78b8f472f4638548d18f211fc61a2c99d8f112ace159caa6903ea9a73934a41943d0316256ca42895d0dce4db445f895f2d5a4d2419f895d0fba257c3aa87f929a54d264ae88bf0fba1b9c4b093490d325ec29b6d36d12c262ac82891c2b1570a94bc081952386064cc55917b290a2574aac88bf26da2584207833f29061b9c4af8e4d0316256c273943d07be546c9f491231e2e0144a9a9217210e3d1c3b18761299e44ac2ab93ff0b62559c2e28ff12ae24e047698ec52c0d62ae152936d12c2470cc5580512ac2448ac55d36d12c25e040c5895b081e257ca8d948512ba470caac88bf1c9a139ca4192170ec61d8489598ab225251043b087630dce63243e787d10f7e3c5ca1d8e9d336d62ae9b598c91fe2559c9ff5217a6da25840c5895b081e257ca8d948512ba470c45f94830dce3934273943d0ff20f7c90b948326da25840c5895b081e257ca8d8e4d3166470caac84e7287a0f7c0f298ab1e76484c18493811e3e42ba90bd217225245e478f8485264e42bc4c4948ca42f520c9b689610316256c207895f2a363934c5991c32ab2139ca1e83df31563cec90993811e3e0c24857536d854a5564a42895d116e520cbc08193238606544af818b12b61b9c72684e70ff20f7c9b68f1d04460d5490b9341213a073484d954d03ce4ca43b195572166057c8ac918506f6141c3e687bd281a55a4a208e9b336a44c4a9d975d076240ec98396a6aaaf520c4af932903165564726895b26da52144ae88b7238650f4aab56a7ad4e4452994d7812682426c84e936d290a257445b85632f02079c1aa91c3044655649949483290a2574373818b12b650f41ef895f1c9a4dac9f2956128224d3c81d831d2ad23f54a01838531321034be95341a6da0d548e182231e3a5564a42895d116e257c726818b12b6139ca1e94830ff20f7c2b193410ec644acbe790b30092014cbfe8e43103a577479d8381266a4fa4a9d903b234a590424297b32ab6553299acf1d12be1d8c895895d0dce1f3cc6257cf8316256ca42895d2ab222dc9b691c32906257c9a08e4d287a555e78e876322560d544ae86e709ce0f7c9f295610f9e1f443df903b2aae5f3c99a99b72f625774ad691a52f8a3f1476a9380acf70794894895f12b6139c3fc967aa683470c9b59411050e470cbc0936b28220c8caac936d06aa088c90b831d26823fc486983df31265f54719902eb1274d045628d4d3126331c65997810316256c8b08b91174e495c5e9948518c63e5c5a28f9b24aa5854b5a947520ae470c0ca819331e62b547c7940532ca49c49b59411063a0c8c9b695611a4a520caac895d2ce6257c1aa8223242e4ca472684e7287a1fe41ef8ff12ace073c86995012f5e430428194d11e5659cc373895b09ce19a433897c51fda567c0c2896f30e22254bc754d1a9a255a447d89012e4e658a9a0d36d238655846928309032a064cc7993e506aa52144ae88b729061b9c0c5895b287a257c72681af269e4d04a0182c3276d5ebe9f2903b2ac2158c1aa88b712be256c27383df2f5e4694b088fd526ea484c84398a92701624e9b691c32ac234941aa9559290a257445b97810b2a120caad934103814db68e1912325d64db2b08cf3b31555c9eb938f2b2c214db6a41819323860654aac948512ba59cc89180511e2e22dc373895f1c9a062c4ad84e7287a1fe41ef936b31e654d47a3936d0ec61d843e787d10f7e533c860912b115a624c9f38ff51c963b949fd97c527023c54905918f11f6)) (q (ReplayFast.packedGroup 6 0x4fe434a870eb323082c8029991323644aa6e1d1c32f02649450084431c9a257c3fc93491b86077c0c593572b0e41949928fd7244e641409b8fad039e5bdcc0997812692370c0c59357088641940ef8fd7026e561cb7b88bf2d11604e4ae96f312c2604c2b188b91f9248c4c16884d109e219c3e7900eb05b257418a91a7234a3b1cc16995f207601d470c99532359370e8e1992514022454726895f2692256c27389032812370c6dd8f171b7a04dc6df94cf12ba56bc82d98b3117e503478899c52cde0c248c68f531e2a12148c18e4d23864c5c9a4518392c2103c152948c9b874d244ad940912be240c72684e723865e04c928a010886370c4ae91831b86257418a934912b650244af8903238664945008e4d027204ec0998fad30e2081c11b945f3356649445c96ceb3572584cd5834b1f125ae4cc85871af0204cc7d6899f027604e46e1895d062a257c9a4895b1206393427391c3324a280448d89150886448ccd49471244e5bdcc82896100ea61c4915947d0ac622e4b1d8ec71cde213c97388512c0e4094a205183a306258440a955b287a064c0ca91231ea63eb48028f1d040e646c89597ad331e559c0e0954d2ae25b542f49874a91b257427387f9291a40c43a98e751cd63b7c3d997690a61646e4af942b2f56646c1f99028b31f25740c98195200a448c1038fad12c222e42b199251f921f3c4af84e73162416c814990f07e652a2aadc8b912b650244af84e70ff25e0491381bd32f2079480b87630ec2533c89593f92ab5664611b82071e3a0c544af84e73322663c1a594a1205250acccc9606a04b19a48124dc3a692256ca04895f1206393427391c32f02649450087f9117e370c4b0840f3012256c6e18961027604cc4cf8fad1b8a04cc7d6840f0886470cc92934912be39343e787c1316244bcab7984928e25484b9f5809a306602478e82ab0696082ca069827287a62ec89481e52ae2405c9fb9105299e1eeca1358bb92be256c27389031ea652a4c929409281a22fc500891b122a62ec3b194cf0f7644acbfe96e9323a42cca1c58bba95222fc48d891512be416c184991d059a46348955809a692256ca04895f1206393427391c32f02649450084430ff2448c0de980932f207942b590170ec2533c3dd87cd2dd262ec42d876329de44ac42b94572bed50e6a1c9607297a215c42d88a6a02f257c4ad84e70ff2405a8c1c40f2692256ca04895f1206393427391c3324a280418a821523063c74155834b046e6644c139029287a5eacb038f53225666628c1c40f12be39344ad84e70886470cbc099250ff24d2489199a9037a65e41a681e5304e0aa480b5999af5a422280bd5af281a405a6e2c40f117e257c9a4895b1206393427391c32f02649448d8915062a66a410a9991069608dc81498272c0e50f47a9991c9b874d2472691c3324a110cbee8dc31b8a4c5c9a48815117e04e409d9688a62f64944ad940912be4854a068563117e240c27384430ff21f3cc7998b3202e65e4aa6943d2ace5a347a995551e2a4c5cccc9182a02f257c4ad8903202e5102beec5632692257c90a88bf12b6240c72697812246489cb468f190ec61744a38967b03794d262209348aed319a4338896ea693470cbc093492ed25f744ad81df2b5606f49a397a528da51c478c8def244e64147c193492f02470cbee895b2b56077cbd281bd28e237bc21095fa9f07258447a8f83117250cc7ec92ff27be132c31c8feaa86750cc4b057ddaf024d24bee81bd03ca44a4bb494831c9a5ab44af84e70ff2449c91390c126920cfc98797812692489c0e797dd037a07640f381e503be44a44af8e4d09ce520cbb487550ff2470c1ef98092afe5de479d956f0f4a65cc1c483872efe536c972831d28c6477c4ae94f10dce22fc3ee8e1525124e6c9fc9670a183258447a856311724304a19c81b28655ee645f97b9122a4a9abeed76929064d2409d81230266267c09b97dd026e04cc9a4833f2e5a4d240998137067e672c7e79822afbb258445c89610ac6257c3aa8e4d2f023f3c91399052fba5694b8092ff30465de4c599302b39704cc09b8fcf2ed2257c72684e729061fe4abf956f2692470c1ef9781244e073c0e599cb2f024d2491381cb039e267c09199052ed2257c72684e729061fe4abf956f0eaa62ccbbc93a702765ab48e183df0dce22fcc28953d26863f3499d855d1d56173c2d984831e223fdc7528ec12882506433889151cc1672e4ae830b047254f4181815906460c749729972aa7b0cfc185823906060c8c18e92e5070a1064a9e944d3395430689589611172158cab3955b27f259bc8609204aed34d248e183df2f020a9418492272ace07340e597692f024d2491381cd2ace0a94726895f29061fe427393870ec61d843e8973d2176103c4b0942523624d24bc09227054a520c4af93872e7a42ec0e6840f12c25094a5087d10f9e1f2c3b18e4d09ce559c18487f9238604e409d96af30e251f4c6296931dce3d1c73795291cb22574c1c9651047219a48c3989101c2039c29b8f1325ea66ec94e84d6a36346c4cbc912b20d251f4ba193deaed3256cbb481df2b56419408684212b624f5cbd2946d24ea04dc6fa89611bd222e4c1b996f1f064be4c388fc91d8e3b448528eb329fa51a481d90cb30920b4c8088e8d081261cc6ec8e2f05ca40ac076538792be) (q (ReplayFast.packedGroup 6 0x138cb0e8e43280222e49f58961327e530474b91db32d2029c7fc8ecb23555306bc090490316077c0de88b912c24fac986895d0616470c11c8dbf1fae3f3c18199052112257cab687551c9a4d24b3694712f3a0824a60557fa3864c344ae830b04725e046df904903be3f5c7e78303063a0c8c0c59227039e06f40919905264a04ec844895f2ada1d5472693492cda1fe4abf956f2f3a3c6474b905b0aae3e9c83a8f1f1f9222e49f58961327e3c4cafd841b32a65f044b6505ba11239344af9781261a2574824956d0ff255fcab787552692416c8e18239024604ec0c593571b7e552cbd690751e465f8c7d094e327d664fc7898e97290e51c2ab4d5693116430c90c896121764bfc2b188b91fb53b2e0d28ecaac3b552cbd657c187aa05f4be04fa792ba08e41858f232fc63eaccb491ab1f4e64fabcec12302765e74a38948712c258742b198b8a9c71574a7185b3122a246c2dd913ab163257c3aa86bf3161412684493491c9a41244ad530daf024c340ef818b088206f409197812692422498681df03164d5c09d9925201222fc373942b1236257c3aa81370266565c7e7990531165ee485b5925b24a470a986d34912b642248248e4ca113422498697812112048c84e9127211225749b589a528a94276bc090890246449c9a4936b12c2470cbc09925102a22dc844909d1c9a257c09181cd12b6139c48195af281a50f44d292e722524702973c95f12b6139c3fc92e6a6d70a94844930d2f024224091936b224d50364ad940d2a9a15b4a2051278882449a9b5d0891c9a4d244af91c312b6240c27383092f0206544d2812326d64bacbb394112e1e5484ae9570faf0206544d2840f02464dac975976728225484105970f23da0a0c6fd92cd210d4226220908912c2370c4ae97812de6426a6e1d7812136062c0ef8dc3238664949a486e7117e50ac22081bca113110484488b90ac64d2440a97812136062c9ab81df1b8639344af91c3324a1fe47eb81bd027604dcb1d942b31423eb4a6e895d062a51ccb2e91c326925e04c928dc32136062c0ef81bd11721f2ca15565dacba401c26e92a928e2081ca2f91f13142257418a88b90ac6257ca548865320a53f28f8d1f112ba0c54103945f0d72216c4278ff5234e3b1c2f180791f9248c478a8f232c7947c68f89569109a66f2b2ed8a112ba0c5445c881512be1fe482d965d234a40eca2f94a8acbb2134b2e5473827662844ae8315117250aca6e881528e658ec4af954b299e3c64271947120b6081ca2f94a9109a213cbd554a99172158c40a91a71d8e42ec03c94a905be5ae48b55089a13611049a4978103164d5c0ef8dc3238664940de813b31425bcc4ae516b91721ecc3d5916b2111426e220909aab5f257c3b095aea1375e048e1909b12ba36fc9a4895b281264947269215213625749a4895b2812257c4818e4d09ce370c8e19781324a20542b188b92ab622e42b19349102a470c6df895b2812257c4818e4d09ce370cc92943d032606548918f53200a3eb478e82073236552c89597ad1cfe5064cc89763215a0eac97790292a9a581cab3990f27da42eca54555ba44e556cab3813902765064a398fc90df2552ca67940d2cde5554c599496a42b25842079215335206f4cbc81e5202e53bccd396feb353103c8e18dbf02663eb4cd4834b2321485610a895b2812257c48184e7324a50f40c9819522463d4c7d690051e3a6644c8d954aa1371104bc093491b86470cc9286e7117e50ac4ad940912be393484d93491b86470cc9286e7117e50ac726955b2692257c726895b09ce240ca1e8f532f0206540c988bf2386649437394091b861fe440a9215283250348ab8dc31c9a257c8e199250dce4d244ad9409242a503415288bf102a5064a1a8563287a240c273840f2fba3c5c0289951211a533c84392bb231a5de4b3d92e930de52bcc0657dd881e370c726895f238664943fc86e72692256ca049215054a22fc40a941909ce240ca1e8f53032a064ca9097dd041652a48788e7f2d1a44acbd6917b2a9a5b54c87902928163d8a8abd1572542205445f9157324a1fe43739409242a503415296730ac6139cab3968d0ec655548c683092f1e3c5476398f327fa21844319768a5434a84aa693f72da9426e4b0840f213606f4cbc81e5202e1d8c3b094ef299e44ac82593b528e5426e20788bf23866494373934912b650244af89031c9a139c6e1943d1ea6426c78b8dbf299e56bc18498b32ef25034a9199c5054a65448c68f150fc21214a46509b832a064c20788bf324a1b9ca04895f1206139ca9091231f5a3c7410594a921e244acbd694e3321e45ec8149606a85704e409d94e2a1e343c4a154dc3a386110c6e1909b12ba4b2ca2ad34912c22054bc091c31b7e257c0e6945512b6240c72684e702464274c9287f9224e5534892943d28823c742b6940f11724b9e9fb92ef92c2257c4ad890309ce4bbcb6a92e70d7246947679606a137370c84d8dc323866494500891b122a22dc976509b92c2103c4af93492f02110c0e6945512b6240c72684e7024642748e199250ff2449c84d954d287a5104ab8856d202e53bc3e694cf27ee3c5c9c091250d72082cb0387af29514bb69a4895f242a5e0422181cd28aa256c4818e4d09ce048c84e87f9224e5534a1e944125da15b481b940f202e4fdc3dd94cf2702) (ReplayFast.packedGroup 3 0x25644a9895712c61104bc090490316077c0de812302763f5c844895f261a2574ab687551c9a4d24b3687f9238636fc18582391f9e4c9491399050606073c19198b12ad255fc78e86f91fe657a4ba590071d2e476c4b080a72356654ca268fab034a46d2abfd57f23864c344ae830b04725e046df904903be3f5c7e78303063a0c8c0c581bd320a4c9409d908912be55b43aa8e4d269259b4bf1855d1f4e3a5ca38979d2a42082413c93dd324155fe72691c326924224986895d20925e040c5956d03be06f409182391b7e3f5c7e79905244e073c1858303064662c409d895f0eaa1fe4abf9075200e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080000008000000060001000000000000080086000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080000008000000060001000000000000080086000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080000008000000060001000000000000080086000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 86, 91, 103, 156, 173, 174, 207, 235, 242] 0x4080000008000000060001000000000000080086000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
