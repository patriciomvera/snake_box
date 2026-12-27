import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a23346584d)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcd593242)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba354668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe7dc838e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xda1ac32863)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdbdb035e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf75e725a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3746d85b)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb5563234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1942a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c4f897)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12781e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4780f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11f88e)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x12f8ae)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd159b244)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f87d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a824)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2b44e88d)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e88c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x6604c)) (.fork (leaf 0x14e29451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef25c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd85a9248)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11e23445883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb956b236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c8a8)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744d895) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120890)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15222414809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcf597242)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1b235c6a8d3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe9dcc252)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c440871)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdcdb2362)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc05792f0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x5602c)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf95eb25a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f63746d85b)) (.fork (leaf 0x19224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11b806)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf15db256)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2ec4f89b)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc758730c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x107169) (leaf 0xff5f725e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235464859)) (.fork (leaf 0x20220438861) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb355f2bc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2844f897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeddd4254)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32835) (leaf 0x13583a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17a2d44e895)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc3d802fe)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2102202402803004)) (.fork (leaf 0x16629c51883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfc5f13e0)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xee1d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45588d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12581a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f636c6985b)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbc5712e0)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f89d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf55e3258)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5388)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x12e25449883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcb58f240)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3446688d)) (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xce595242)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f42e83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10113f) (leaf 0xde1ac33863)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdc5b1360)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbf57723a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf85e925a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x13224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb6565234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14227c4e89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe24e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc6d8623e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfedf625e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd1d9c336)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043f861) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xecdd2254)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3345688d)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f23c)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf025c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c436851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd95ab248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x15623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba56d236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf45e1258)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc568ab)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x116a2b)) (.fork (leaf 0x1a22c448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xca58d240)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1161a5) (leaf 0x151872))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0d416825)) (.fork (leaf 0x15229c52889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x122894)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x138840))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c728e3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeadce252)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023f44087d)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdd5b3364)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12e8ac)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469853)) (.fork (leaf 0x108a0f) (leaf 0x133836))) (.fork (.fork (leaf 0x10813d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb8569236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf25dd256)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1da394568a5)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc8589310)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xffdf825e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 18 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22c454889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x123896)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb4561234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee5d53a8)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a895)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe0dba24c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc4d82302)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2402803004003004)) (.fork (leaf 0x1c62ac51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfcdf23e2)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc31833) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f636c6589b)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023f460881)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12d82a)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe75c738c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x121812)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346588d)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da394718c5)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcdd94242)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da394668c5)) (leaf 0x1de2fc578ab))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129822)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xea1cc32863)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdc5b124a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf7de825a)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb5d64234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe25bd24e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12223c46889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc658523e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfe5f525e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b42682d) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c244)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043f879) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12a8a4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba3344e88d)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc2d7e23c)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x6704e)) (.fork (leaf 0x15629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437831) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd8daa248)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f636c698cb)) (.fork (leaf 0x13623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf3de0258)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744d895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x19222424809)) (.fork (leaf 0x1131a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x122814)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xea5cd252)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e440879)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5702e)) (.fork (leaf 0x1822844e891) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12e82c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1722d41c835)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1be36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x10615d) (leaf 0xf1ddc256)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c63857)) (.fork (leaf 0xee1cc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc7d8830e)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xff5f73ec)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x123816)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee5d5254)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3544e895)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4581300)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfcdf225c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1151d3)) (.fork (leaf 0xea1cc31833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12589a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbcd722e2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf5de4258)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43b859) (leaf 0x11862926c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744a81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16625449883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcbd9031e)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xced96242)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe95cb252)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10613f) (leaf 0xee1cc33863)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb224a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb6d66234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17a2ec4e89b)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc758723e)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xfedf63ea)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x10616d) (leaf 0x107607262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722a452889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd259d338)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f841) (leaf 0x11f637270))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4b88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xed5d3254)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc32855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2bc4f88f)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc357f2fc)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfbdf03de)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd9dac248)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x19623445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbbd702de)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf4de2258)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2ec568ab)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744a88d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe65c5250)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xcad8e240)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1171a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xda19416825)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd0d9a244)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeb5cf252)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc4087f)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12681c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x5d03a)) (.fork (leaf 0x14227448821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfadee25c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10b13d) (leaf 0x20230440841)) (.fork (leaf 0x1762b45582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd7da8248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8d6a236)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12c828)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3646b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120810)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b452825) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xffdf83ee)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb4d62234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1141fb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d42a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2dc4f897)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1181ed)) (.fork (leaf 0x17627c4d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe0dba372)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e23c4580f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11f80e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62cc51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12f82e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac5288d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f636c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12d8aa)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce39471863)) (.fork (leaf 0x16625c49883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x102dfe3fa)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x406e17d8faea033272c21490178bfa1a6a80ac9d3083e0a1416050138b82170c4f150118faa24f4489500f80a2013c2d287a5139540363ea893d0ff5402e7dc85131062141a804ccb91976401e14389d2a00b326c7de8c9ca0071c9c394872b0e5a3ed4800c81d1042278a7ffc13513953ff603780669ff727441578e69056d3fe64e4866714a21992778cb0b161a3f6628e807d13a93f4e299808513993f565c18fbb17093f8e5d08ba31fbf18244e580cf0c1627327edcb9114222e4a7ebcbbd177e3f9607b8105139218a44e54feb975e3f0c5d84ff796e62dc45058b4e9feb3fd45b08b6e9feb3fd47fb8fe1166e3fbc5948feb16323f9c5848fe51fae3f6c7ef8fe31faa3f4c71e8e3b15313f4e7e98aa69fab3f5455a4fe39fc62afa7efcfdf15993f6e7ed8adc9faf3f5c5764fe59fca2bea7fbcfe11fde3fb47f38fe916962d3459d8b35164a2c9c58e8b1516062bd47fb8fdd1fb22b5456b8ad1158a3bc45614ff795ca167c5704ff59fc23fbc7f68b5d16be2d3c7f98b47166a2c9c5898b0b14022c327f9cb4f1672282459d4ff19fe22b047db8ac29fe33f645624fe196563f045964fef9fda3fac58b4fed9fda3fbc7f08fdd1fb22b9c5748ae115aa2b5c5688ac51dde2b0a7f7cfe915ed3fb67f38b049fd73fac7f48fe515f13fae7f38b069fd32bbc7df8af09fcf2bf47dc8afe9fcb3f5c7f08aea9faf3f6c7eb8ada9fb73f7c7ed8aca9fbf3f8c7ef8abc9fc73f8c7f28e3b1c722a5a7f2cfd315493f8e7ea8ab29fc33f5c7ee8ad89faf3f6c7eb8ac89fb73f7c7ed8aba9fbf3f7c7f08e391c6e2a527f0cfd315453f7e7ea8ab09fbb3f5c7ec8ac69faf3f6c7eb8ab89fb73f6c7ee8e371c6a2a4a7eecfd315413f6e7ea8aae9fb33f5c55b8fd91fb638cc7188a8e9fb73f4c54e4fd99faa2aaa7ebcfd71fb238d47198a909fb33f4c54f4fd7955a3f564e28aa89fa7270454d4fd18012293c0054fcf801229340054fcd8012292c0054fcb801229240054fc9801228fc0054fc7801228bc0054fc5800a27cc0034fc3800a27c40034fc1800a27bc0034fbf800a27b40034fbd800227ac0014fbb800227a40014fb98002279c0014fb7800227940014fb5938e270c4ef4fb3938a27044ee4fb19386271c4ed4faf938227144ec4fad801626fc0044fab801626f40044fa9801626ec0044fa7801626e40044fa5801626dc0044fa39366002a7d0c9b100153e7e4d7800a9f3b26b40054f9b9352002a7ccc9a700153e5e4d2800a9f2b268c0054f939342002a7c8c99500153e3e4c9800a9f1b26440054f8b92e2002a7c4c96f00153e1e4b6800a9f0b25ac0054f8392d2002a7c0c8f900153dfe47b800a9efb1fe40034f7b8fee001a7bcc7f5000d3dde3f980069eeb1fc40034f738fde001a7b8c7ed000d3dbe3f580069edb1fa40034f6b8fce001a7b4c7c300053d9e3e080029ecb1efc0014f638f7a000a7b0c7bb00053d7e3dc80029ebb1edc0014f5b8f66002a7acc7b100153d5e3d7800a9eab187c0034f538c3a001a7a8c61b000d3d3e30c80069e9b185c0034f4b8c2a001a7a4c613000d3d1e30880069e8b183c0034f438c1a001a7a0c5df00053cfe2ee80029e7b176c0014f3b8bb2000a79cc5d700053cde2ea80029e6b174c0014f338ba2000a798c547000d3cbe2a280069e5b150c0034f2b8a82001a794c53f000d3c9e29e80069e4b14ec0034f238a72001a790c537000d3c7e29a80069e3b14140014f1b8a06000a78cc50100053c5e27f80029e2b13f40014f1389f6000a788c4f900053c3e27a80069e1b13cc0034f0b89e2001a784c4ef000d3c1e27680069e0b13ac0034f0389d2001a780c4e7000d3bfe27280069dfb138c0034efb897a000a77cc4bb00053bde25c80029deb12dc0014ef3896a000a778c4b300053bbe25880029ddb001c25780049dd7001c25680049dd3001c25580049dcf001c25480049dcb001c25380049dc7001c25280049dc3000c25180009dbf000c25080009dbb000c24f80009db7000c24e80009db3000c24d80009daf002424c800a9dab002424b800a9da7002424a800a9da30024249800a9d9f0024248800a9d9b12340044ecb89160022764c48900113b1e24280089d8b11fc0044ec388fa0022760c47b00113afe23c80089d7b10d40044ebb8866002275cc43100113ade21780089d6b0f140044eb387860022758c3c100113abe1df80089d5b0a540024eab85260012754c29100093a9e14780049d4b0a340024ea385160012750c28900093a7e12c80009d3b095c0004e9b84aa000274cc25300113a5e12880089d2b093c0044e93849a0022748c24b00113a3e07180049d1b03840024e8b81be0012744c0dd00093a1e06d80049d0b03640024e8381ae0012740c0d5000939fe04980049cfb02440024e7b811e001273cc08d000939de04580049ceb02240024e73810e0012738c065000139be03180009cdb01840004e6b80be0012734c05d0009399e02d80049ccb01640024e6380ae0012730c0550009397e01580009cbb00a40004e5b804e000272cc0250001395e0028023000d39560028021000d394e002801f000d3946002801d000d393e002801b000d39360028019000d392e00080170005392600080150005391e00080130005391600080110005390e000800f00053906000800d0005) (ReplayFast.packedGroup 6 0x46de2618588a36b27443ff88d7098a202a8d9c9cb026a3a0c09c51b184fa096a8d7c4c90cd146b62fe8698a3573dc47b5890ca35345f422551a78a2a1bfa898c39b072244c42c651a58a9a130c25f51a38b3216328d0cfdf1fa61c540e2519f8a9615347d8519d92262a1448a519b9e4a3cbc2d3519990b227528cbc16913c13d164e591411e8a1a5a8cac9cd039607140408fb303ba07644f05193939a45548c8c0811f65463e6ae8d5f222a22744ea501b85ee406a8c6c1cd1399462e22389d6a313159c8c3c79d0b493a961a38ea5069946164e480f50816046a8c1c66313913f967f2862f139d46064e7876b133626644f1517f93963d0c7a58694a2fb11744eb517b8b5245748bcc5b51f6945de3c28225139145d61ff840713c145ce20580f107e545c650181b0a2df272407589c90182050408f516d83a203040d9516b82de019a8b4c09701363eba8b3c3dd07b63eba8b2c401081227828b1c9d321ea0b228b0c81b104a3ed28afc9d510be2a14430515d8b523c842d2515ba0ae0ac28acc85b13a9455e22b83c9089945560e281c91d0a454e0e98fb2a2a3172c2e689e2a29f24fc49d8939127a3ed42e285c713c545366df89411b81452e44c889f1f6945264ea8fb50a1a41cc43051479eb63e044f151459132225444f8fb50d5e278a8a1c1ad13fa06c28a0c6931395431e23790c6a27f14442c4513d9396274c87e842721960b0409a8ea31d063eca89dc6cd0d9644de3fe8fb0a26b382423a8e0aa1e31cdc39889e2a2671a6c52b8698a1531e043b45139912622447da512988c20c8a72cca130275397601889c9006627440178e69006a3efc72e8e591cb63edc89489d712ae42bc89c90a713a6425484b82c312ca401c2f489d1215227244eb90af21aa44cc4ab90a721e23ed487585e5226a181c4e68171226e274485489d70f8e202c3fe82f906f944de7d8851113aa116c89b893708e20ba42235135a1d6275c87d913513a243ec3e38f67101544d64978fb121b6152c288912713aa05dc22d83df226944e64e58e59225239a487e513793ae0f7c2378448a26b1124238898d139944ce2d985170b1627542a8910ca263145c4ea512f8586274a896cbf9181d44ae62181d7188944a61d989d2a24f273c3128770a24b0f4c20f83f0a247218c4ea50db9e263cdc7d850ef878e43ba7b2c3d308420fc27afc9d11ebe3d944054f338402273a79ccf391e65430e4e689c92186436c39051218bca178288fc3f114820fd280cc4272031447678f8f270b55446e6f58fcb1bd944665138200a22f17947d850a19e4a4282859c9cf046e42ca88acd5d06b6357a889cdbf1b82251c4a48fb4a15f1e0485751119f6a1f4c431510f85d2111a886c38114720df2885cd2f1a8944266c98fc91b2943e670690f8a20f0be41be510587a61102881ca3b0891440639189cca1ff0f2422150fd93a6109c16150fba1ca43ac49950c5a18a385a87cd0c51c2943de49d893913c543d61de89d2a1e715442c550f18f4a1e743d590b3139943be22b844aa1db112c5128440a1c7438c2d550eb93a23ddc7bd8808a1d3273c1018a232135439e3c0854f0b1543964e88f6b1eda2022871ca570b5943863ec89d4a1bf15cc2bc85aaa1bb27243318f4b0cc1428e79590a2a1b73d447a6865ea147428c7da50c3a186272286cc54b0a0d435e2f48fb4a1ab429485c90af2155434e22d90d182e2111a851c9d121463de440450cf8d8a1782866c45b088d42fe4c590bea1473cac85150cb9396109c84150c98d421a944f150c782e21132862ce111f9a384a861cf431e8a197a860c67b0cf242f285fc6070e3142f62d28a650b4d42ee3ce854f0b4942e63c0854f0b1142de2ab8588a16b181c4e550b3939e060c84d50a591ae4292799cf330cc142c609f89caa15f273c3c78177040142b63498a750d2942ae2c48a650b0d42a647388d70701429e4e4866114ea197a852c8df11ce2754177837ea1473dd47da50a19efa3ed284fc781211d3b5e1d48ed70829427610189cea0eb41d44ea509b83fe273a84cc79d0ed5425e4e99095146a0b0a84ac2c713a5424e22289d6a1233f341b78480a11f235c2ae8588a11b273406581cca11718147d85089939e08440bb8204a10f272c3018692a10b0d641aa8fb2a10704e44e550819ed223f47d8507f87a641f62368440a0f711c44c789cca0e722248395079919e231c4f15077860a0c1c7d75075a0be217c839c88d1f6941c64e5869d14e21a5a837c3c907be2604833506d939a11bc04181c4a0d728ac37f506988de1102833c7d7127a2442832c82910563ec2831c44120c30c0417f8faea0bf275442d8f7510bd417617882ed1f5d416e17a82f31f5d416621483faa0af0b341698fb2a0ab38bc71f5005a00a329a829d005194941468028ca2a09f4014650504da00a327a7f5cfeb1775412e7f58bb8a0933fac5db50479fd62ed2822cfeb17653f8e7f18baca0873f8c5d550419fc62ea281fcfe3174d40f67f18ba49fab3f545c7503b9faa2e3281ccfd5171540de7ea8b88a06b3f545c350339fea2dfa818cfe1166940be7f08b32a05b3f84598502b9fc22cba814cfed16253f9e7f38b02a04f3f9c5804fe99fd22bd27eecfe915e53fc65728ff11fba2b5a812cff115a5408e4e185f0a0432704138501f9382031a80ec39106fd)) (q (ReplayFast.packedGroup 6 0x409e81391c91b21409e8848d9a9de33bc48e48d8e9de344246cc5037a06e3bc48048cc49de3472c669503799aa337a81fd03f206e40246615037a396334281fccd519b94106820903f2012330281fd1cb199d410666a8cdaa09341248209009197d41068e58ccca093335466c5005a00a41249068c8aa093473464c5053a0a641249068c88a093473464b5051a0a241249068c86a093473464a504fa09e41249068c84a09347346495047a08e412481c8b992081411e8e18bc4a37b46f4823903f206e2e5a8ded1c3178540ae81591bd1de2409c7ee9025239d4be66f091f91bc5451644e9144a36f08441078215236e27228aad1551399418e4eb846b20c54bde4eb846f20c54bd67dd80ff019a02f2904cd5d1abe463c90452f3939e03d48f0521f872a487a978cfb90a1a141a8d6c9cb0d3e46b2977cfb900da019a976c9cf0f3a47f2975d0f511420e0a8d8cfbd236146be4e486a3235d45c60e880c122e245b28d2cfb7234944867dd9120a29f3ee40418066a2d73ee48b55151927224ec8a8914ea5d33ee403782eb00cd44fe2aa913ea1b33ee486c52e7a3c6090a972d1e304814b8e4eb830320d140367e2900ca0ff41fc4eb52e196e616ec5b852df8ada1b1c8054fd188463f441db848ea5bb162c52d8590a5b7273c7998a1b04094b664e4811b141a047296bc5191f821d0c44d8548a5ab11244eb4f399e722722969cfc101294b4634b89caa59f1a744e552cd8892275a965c44113ad4b2622589d6a58f1c844e652c58e3a2732961c71f13994b0638d89cca57f3f1c3da52bd8d32272a95dc69b13954ae633489c8a56f0c8c4ea52b59f7a1f12959cfcb12e53f367e68996a5633f143fd4fcf9f9e121a957c76d139d4ab63b489cea5573f042a452a990c22752953c85d13a94a967ef89c501a14a8e7de825aa543217c4ea529f9f7e13da94ec81313a14a6e40889d0a5333eec05e52978642275294ac32513a94a4e19389d4a5230cac4ea528f86522752946cfc30c414a2e7dc8066a5130abc4e852879f6e00b2942c13b13954a0e7e28296a5033f2c21b527f826e272a93ec121139149ee08d89c8a4f3045c4e45277823a272293ac11f139149ce7dd85e0a4e3071c4e6526f83922732936c1cb139949ae15b89d0a4d30ad44e8526785622742932c6651391498e32f89c8a4c3199c4e4525f9012274292ec6611391496e40589d0a4b33f3c4d55257901e274292ac2c913a5494e16089d2a4a33f444da524f8ede273a926c44313ad492e10289cea493081c4e752479f72141a922c771139d490e3b589cea4831d9c4e7523f9fa2123a91ec95722fa243a8e9c0450086274426a89c8a07340e48e98b7b16e216ec5b951d396c2474a89ccd5d2272357a91dc9cf0ed229e43b652398232272291bc77d0a36163291ac9cb01fe03347ff5233899e439a918cbf30d4e2fd2917c3cd1f5d48b67e8848ea457272c34f9016a453272c8388f450d463ed28e7d1cf15c5474e8e98b68a38b47147035227a38a3812778cef1161d46f68de8b1ea44b27543ec88e110b5488e34a89caa44320344e851b9814205d48dc521f93aa0e641cf89d10fb2218a90ecd0b05aa34328dccfb905e246e290dcc430e5e311290ccd5d111e357a90bcc430e6a311290ac4d31021484e4e882af1d4e0ac2908c9cb0f3a136c34e520f8d6a059c7da8fc51f65483664091e318fd482e6288c531886311461b8a2d185d482644a89e2a40f1c644e6520586fa281c1c3520385662742900c79d0ecd47fe7de82e7236147f62b38766a3f71dec3b451f98852274a8fbc9d1056e27dc15951f588420fc28f9c9d5210a27541728391065547c609e89caa3df222c44389e2a0fb41f44eb51ed871647ae1d78386a3d3273c07a820f040d479e21380eb07f94796263880aa3c71e8c4e7823b0f5227328f0c9cf042e3cca8efc9cf042e08048eec18b03123eba8edc3b923b314c42d250eda1da275a8ebc9cb0c0e45028eac0f51e653fc602889d29fd340bc8a15033939240bc11081189fe727447828f0d10113f861b6888f13a93fbe2708fed858a274a7facfb7097d40be06285ef139140c61a28d489fab27342ff87290e393f8e418882f1f613fae1ab835313c13f6e68582e31a1947468e88fdb1fd63f8c81d8b9f1faa40c48178ff51fda3fbc7f08b7f17023fcc8198b3b16e615c4586503396262c9c8198b3b16e6165458e5033966a2c8c5998b4916b22d845b5502fa05e2d0c8198ff716a940c68198ff720622d645b68ff517013f6e8e18bc8a3a32f745ed91d117963f6c5e651d1a0762e6c821904b1fcf470c5e3503ba0763f9c8e98b6d23a240c45ad4fe796fa474c5b08b68a3a747445ab8b551fe640b459f51d1a05a40bc5a2502da05a47448e98fe71fd2473c7f851d39de22c428e8d1bd1641473e4e991cf15c2138456f51cf93962b840298adea39b32347e38c8ea397331c7e28cc8a393362487a8d8aa38f471c6ec89591bad471e4e891c71bae256c6ec51c79392375c2098dd8a38b380c8be8e00a053387c7e78e209faf389c7e88e28a06340bc5a49031237a3fbc592502fa05e3f5c77890289faf46f459151c3977a470c5de8fd7139e18bc5df51c3939203ec5df51c1939a181c3cc8720a37f310c0f88c44a37b2c6c7e98b1ca3772dc45b985cf0b923ed28dcc07100cd) (q (ReplayFast.packedGroup 6 0x511620283f2a88716cc29385aaa883275c0bb943f88b64932a1ec40523cd50ee4ea87d913024562a1cc9d1099e255c92d54378a5a491aa1ac41907f950ce46f84cf2863146c3c58588a85f040c1f8542d820650ae21383f0a853273430385311316481aa02c7812809509e4ea8519278950967868f090b15508e2d985150b1950869d493bea83f102c4e485ed12b624529d8d3b113994f8e9f18346a2630e642d99130a83b1dec893541ba596506623789cca82f026404e8faea82b1f7413589d4a827232c46d90f6a82324549d48f051e16498aa07c9d108160104944540da4e2284c937540b9f624fb47fa54098bfe4b1a9bbc18326ed501e7e985a4a80b18943b95403a3f20fd2a00c9c924f6283c93e53ff91fe4faa9fec9d708de43b29fdc0bb017227829fcc63501ea49029fbc9d708de434a8d1c511234643629fac9d722fa05c48c553f3a48229dc95753f1898a3fd29f7d177041e4aba841c9cd03a2032c84153ed8c6618c47d853eba73e272c9f4c63507e54f9e0788faea7cb45449d484c925b94f8e7e985a4a7c308dc10453df8cb619548ce53dd9eca272a9edc62d0c563ec29ecc5250e664b029ebc6490ca2243a9eac4c71fe94dd617d809926e94f4e05f80e525314f464e681d3010249c29e7c9d50a2626049e253cd8ace1df42d9851511ae16329e5cf231e5a16aa9e4c9810fb224429e3c62b22414f164ea87d926c14f0e28b85b30b194f062b388d10a2e16cc3c0858ca77f245c48a87d5277b17ac7da53bb9192235487b53b991f623f47d853b78f9e4ad29dac10301d627243bd8fe524894ece201939ea763149439593afa20229cc96153ad844e27829bbc09f26ed4eae0a5815121094ea649e893f1f694e9e28f92f0a74b040c07589c91fca42a29d1c03f25b1420e4e6926d140a463272cc9cb1cb2420a9d0c45b13ad4dce04e9372a73f0fcc50e83faa45f0f2c917539d9cea3eca9cdc235047e27829ccc26125454e5e01b809d01d24a1a9cac283254543be87789d6a727275c22d90d323161b3c4e6539193ae116c0be918aa71f275422d8071256d434e86989d6a71b4ab43b9818327171e6c4e6538993ae11bc9659387830e06147d7538584ca4a8a9c1c7950eea4aba9c0c141028a42129bfd279142a48e29bed27d26f705040a28fb2a6f301e495b5377846e085c0738208a6eb020c036916aa6e700e49b8c107250d4dbe2af9246a6db01e44ea536ba6d6234c1d389d4a6d723644e853699ec23d9c49653679ed23d8c4965365818249d29b1cd691ad644546a88d331a794d864ea88cd22b14d7e4e786250ef6493a9aec9cf0c6615bc920535b90360b544e85359a60e354a9abcd391aa54d5669c8d4ca6a734446935351a41a33ea9a7cce719f5472e6738d00a39b47348e551c39892317a97dcc4918c94c0e8e78c32a09b30746195049983a30e281ad035181d41168228beaa09f2f445f55305a08a2f92984cbd117c94c36985930d1ac54c2e983930b1a9d4c1e98393091a754c1e80493071a51402680493051a254026906900919f94836906904f20924134658520da41a33a2827d301209e4c0c63b5301a5fe4c0463052ffa5fa4bfc62552fda39e4bf461a51cfa39e4bec60f51cfa06a473c6085035a07a40d45fd503da08a40f45f34ffd9f72391c82d8ffca08b41148e18bd2a3f7040c4e780eb021247ec4e4534d9f72025c037818100cd483e356815f241d433e31888fd1f76180c2f390cea6971eb42fb534991ea20ea9a3c9670be54d16124822ea68710b41f451c588ee09ca814c47701a5471e23b80c8a05b120c1155043a08640b28ded04316ca46f48e38b78a08b410c822902916cd446e88d91c4a627446c989530fa61e4c4a9a0cdbd1b914cfe6de8dc6a67b36ec6e3533b9b4a36c299ccda51b5d4cde6bd9026a66b356c6b753339ab235ba998cd5b1ad94cbe6ac8d6ca65b34bc6a3532b9a623512994cd071a394c9e6848d1ca64b341c68f53239a12347a990d03719e540166359004a63f31b4802531d9882315298dcc3f18a94c666208c56a077305c61451d1a3a2301a81cd1d1180940b65b29044a087410c8168b40a0872cf45a950559c324152825ce191c394c5e98b8bee9fcf4c5c5f651d1a62e47445f85047a08e2f5298bd3171fce412c821903920762e7298bd04717b14c568238bd6a0ab386c82a50c59c1e43128e2cdff23894c4e6fe91c4a44f37ec91353119bf2489a88dcdd522354c3e6e9911aa04b374481251c99b9e40927eecdcd1fb9409e6c390269de3361477851099b0644248e48d8ca21344246cb530d9a964c2e69b93099a4a4c1e687930599f240269068ce4a06f32dc81b503f996a40fa820ccb32081472e6579048a41b413490691cb195a402465e51cba396332a906ccd519ad401663e9004a0a731ec829505198f241428e6cc75209d4136981904d239a31cc9068c82a39b4734648530398ba4c0662392ff98624bf660d92fb981a473e5fb903597c640f68e18bcea08b2ddc8de51c3a38e470c822903d172a2dd481a51c3a3862f028e3cb6320532cf45a8502b95a240aa7ebcacf2055415682a8fd7205238927ebcfd71c59415682a91c72052388a8e3cfd71c55446e88d8de9238e377a88dd11b1be540968128de7238e3772812d11b1be13f767ee8de5238e376a7eed11b1bdd) (ReplayFast.packedGroup 6 0x14c4e955978aa61632acace7d1cf206a2ac9c03b2b1f03cc91c559193ae56441ee958f22cd56464eb845b259a4b240bd905aab1f416c9c8558d96c2410a94bc9d5252e28dc95b54df88b64ada84cc5672131519e7e18fb4aab72754a8092a6a5f34be46dc93412ab6519a7ebc54f248954de97c95371fae346c6968d1529bd411e8158be1139627245e694c1208e2fa45fe546da5f254dc7eb946cab174be4a335337aa6e4cda7eed2f91fb94426a9b9108a62b40ac98a51cda8f64732906d02b28f6524c9068d00a08351ec82052ffa056524c97f8c64a07f51ec81f5321a8f64c827f3d02b1fcd56268159046a08b524c8159044a62f40ac98b5307a92651ec81593071a994d46a49902b28f64d42981d02b29264c0a97ed02b29264bf2985d49328f640ac9855009a92640aca3d90091a4d4c16a49902b26094c0681594932601561ea49902b25fe317a81ad02b292640d281ed02b292640f2821d02b2926410a8e7d02b2926473c61c503ba07240ea9acd02b28f6524c9ac530fa5f24c3a88dd2f922354c4e97c9312a04b4be481251c9a5f2472299dcfd726754ce67eb93389de354dc7785027aa6e35f481355859fae3682ac1cfd71b4556062aa85591f61399e91c8e6724e955fe07e81011f5d480690089ceaafb3f9407a89c8aaf7042c0868faeaaf344ac62855719dce136c8bd51af939246bc26486a32ae155de1428346a6d31b2c36689cb0f32181c9b48fb127da3be48eb55759392085c07a9238aae74a9c54092a0a573272495c957194da460aab7d27f143a42c2ab6c427020e0fc2a81c8d12a0555ae62181ef188955a61af836713c143464eb846f21a1559e5b985bb16e1559659c85531675532e4ea8d35222a532aab1d02f0bda06caab0c9cb0f3a4b3aaafc9cf0206557611b9248aab745346e255599392130caabc78b24b9548e6df95231b815556a49902b207a44b481a923117c1554e20580f507e629141fa5551859e0b444f0554f80f201ec8ac554d80e6074c0d9554b99ee274c68c8d1b2a93487467f954799c233aaaa2cd151a2e4874670934eaa874b0453d9206aa831e6c3668ff6aa7f027c10892daaa7b0ecc1728346a01f403c94351d1a1ea494aa9ad00722c554ee3e8890ea07340ac81c953b17be54e4a9a91d0aa773f9c8e85539a9822f2a7ebcd9d11fe367a815cb91205e2e4aa49d493205613447eb54939392524c81584d31fad524e4e88fd7008e40aaa3dd47b29262742a9bcd8129e635faa9ad047262d5126a2489d4aa6715842959246aa6303d420f83fcaa5f159426e93d4aa5b48c45e6552b818648e2a94c0f32a25549e4ea8519113e4662a92c04b1cba4a1a877c9d708d643baa91c94d12963ed2757ceb11d5e0d32a90c3ad0711547e2b0852b0b5d54767e985310695546e87a88ef06a13fd62b284dd1fe954663e387e1256953bea778934aa2f013c4e95515872a0e22a4cc9d1119a5262a89c037250d54462d58eff0b494efe4e88fb5277e1f547bd929caa1f3f6428d928eaa1b16d4265944b2a1729642c555098b6e16e44f155078b6614942d7550593aa1f74a81c51b22b1540652d9122a9ff3de47b992a6a9fb16cc29285aaa9f739740249286a9f3274494d929d09a6256491c50d98a564362a7bc9c912ae17b485354f5a4423dcc92d54f3a9e6239c1d389d0a9e723944ea54f180764a1a85ec531217942b685689caa8fb01fca3e54ef9ee224b2a76c5bf29d716f44f154e9939e085c07a909ca9cf03d4a72c40507e5538e1d99204a9c3272c34f85fb259d537e695946d9a863554a36548fa91e4a72a6ec5310e49536e16c8fb2a8f3273c11b9478a9b31a7c7da54d78f924ad2a6acf271e3e169aa69cdb51b8553465f9815717e9533e6218739188953369188be12611532e69e91bd9aa235927fbc52b240d410e8218ff72379532668a94c799d633faa62cbf30d722fd2a61cdbf129a3702a60cbf302922fd2a5fcd5d06d6357aa5ec9cb0bfa24d47a992baa97736a46da54b98e7a3ed2a5bc7e31f6952d68259054a923272c8eb8607292152ce5f986b517e952c660c8c20a95f272c4e685fb25763d4488054ad9d2a2782a55d00706a152a64e589cd0bf64b1c7a892baa94f3c8c7da54a5818606aaa51c4590899527ea4f9100a943310c39e8c44a29735748a58d5ea93f3c9478f92a09e8f4b0c7a39206a93b272c4e685fb22023d44911549ba2463cac8ac54998fba3c22a4bc17f03023ebaa4acbf30d5a2fd2a49cca90fb632aaa48cf01257551b699a9363266e35dc99c8ef128d9520e3939482a91f295494d548d8fb2522e2f5893f121950264e68729281152262898fb0a90f49cc7d854859fca2722a41c72d13c552066a0947f9aaa35a2a3ec069251551ee6549415195551e6081909aa8ef107c1fd5475809e4e5aa39c281254551c61ca837ea8df49747839260a8db4cf46d1946728d736aca34cdb71b893f867f08fb2a8cf4c3c8e490c52622412c87c9054a8cb1cac7da5463847a2782a30c6230c4e3ec2a2fcc21186d517628c8864a8b7243c7a78916a8b3273c84d8a172495515e9638f551e9a2432a2ac4c11fe9514e4e685fb0e524b1aa28cf551e924b1aa27c5af14c216a2a26c7d91e13496c784929ca223275483a90730a324442a25c4cb0b6a163aa24d0731f6a1f4c954544781ea)))) (q (q (ReplayFast.packedGroup 6 0x274c13d83511d564252b7dd1f907e13a5e0d58e9703595be64e491d3044249f2b7bc9d124ae294c94e56f5a3f2107c49a56f39fbe1804af956f18a625442b77c389073a0e3c4f056ed939e1e6431a9240add71ffca2a56e993ae416ca1f547787a651dab73c91115062452b72c55f0ac63ec2b71c14702862782739c511248d39e67d9915300ee39e473e8e7325a55b860818208adbf35046e28d551b6e35a4b3695f4adbb0b941d996b4adb72f3482789c917fa2ffca6096d997be4c22b6bc9cf013e085c88cc9cf22324272b6ad2a12ae65b4e1cd89d0ada3262492856cf931a11ac49656cd8f9a3f8c95a56cb939203040af9274a7c305ac9f056c98f36153c2d552c3a3c608dc96156c78a9e1dcab62cd651ace48646a49354ad87273c10891691e6549864e4869f0bd24982b60c07903555afe3eb955aad7b137c92956bb89be44bab5cc39713c15ade4e78211013e3ccab5ac391070d5ace4e887cf28715ac64e587a523ad5abe28b85b30b1d5ab61ea83d72cc15aae0d88a0303655aa60a6815521095a9e62181eb18894a3e4ea928f14064a42b52c9d708b2588298cc9771f994c7698e93191886311461d8c2f145a30b2b51d16725955a862c58f270b115a7e0bb82089f23243c7c88912ad3b3914725901b04fa0ecc1a3569b9a16343490e882313a141067868f030b594f6648e89cd21ee4ea449093d8ab0743dc4f1897712214f8e23793e2a66f4cdcac15027a04e560a99cd0272671414682890409fcf3f9c600533ba62e300aac1d58326755a66ac18daca06f44246b08d74a07f40fca3d903719e95a5e81f8cf0ab0b40fc6775109a2125612778cd791de159860509660ad2b44544ea914b0d661abc90455d1844a1e3c4e45097a12e5742b49c9d3126a24c44b29007058144f6aea913cacb73b94b2d56298fc258a2b48c211013e040c9f0567d91be59f29bcc9d508c24de2acec40b2b393f5e4e7879d1fad54be313952eaae33b94ab8568f8766274ab46c54f0f2a16dc2d453dd8c4a3f949ee541f8806507ab45d41d139d506e4eb86c90d7a506a9c1d383139d4dbe363851326dd485690a89d09ffb39047fe55f989ba57e2a1bc837286d53fe1e582e704ca46c2ab9d57313a955beab789caaa53026ca9455018302028417d914eaa8355044e64f799ee627547bc950129fd4fce9f989cead1345f48c55021a82a4082b43d415138209bab42d415138209b2827d315209d550eaa189cc9d733ae44f056838f324fb43b9568193ae459c926567f841a4592b3ec51b2ced59ee265929aacf3459c95156778fb22604432567581ea2722b39c7d913a159c620183f2acdf3edc7d8566d9aee3bc2b35c981284159a60279286accf10447e756658426082c4f056638c025962b30c0a31f5d597e26784d125115976a7a8fb4acb74ea42f58910acb3179c9395657927a1f8c4985655a9de3ed2b29d55124d559467858eff259d593e7b68fb4ac9b0f3c1e88faeac97028494556498fb250e2b23d33726715916b13962b13c1590e81e9035225a53045ef5599ab3213844e54e739ce639d40d756419aca58feac28d73221158f63c0962eac7758d49205639853643f2a06d40d139939f673d8e7f035d39e673c8e7d035d58de2c68a510b1d536635194d8ac6b1b343658fb0ac675054489563192f649628bbc9cf22ee58be9218a7f255958b63cd9242ac57342cb128d0cac534ee43e592b4ac4f343468582dd13a5589617089d2ac4720cc17489d4a26f1ffc89b562193ae493451e92ccabe7272c08195f2ac3f2344462561d939249f44fc9274ac37273c9208a67249d50662929418ac33155c28786c12c09585e07780f31f5d58567558fb2ac272734616921b2c2330dc62655579392133caab560fa39251aeac1946aaa07540c4ea515383a2454ab06c2ef2c17116c2264ff193963fc43ce9222ac1317a448750bfa17e2732b03c835106e3ec2b02c8370a5e491a905cc53241630b461b5603a75224d2b00c9d31fda28cc89755ffa99e52847da55fd91ae133c2c555fba6d6235c93455f98c4e469284cd099139d499e4e892031462499aafbc16102ca2782afad5831b5557ce2138ffeabe31dfc4a99258a6db23349b695e4abdf02d405781aaabdb28c494955eb8a2e3ed2af4c56f0ada3ec2af3c0791fb24d82af2d36b119a4a4aaf1c5110fa23ec2af0c34d14660d2aa0ad4150fb62742aefc9d5252227fc94a55dd92c224d2a55c7e5295542a64e793db2151576e3cd9206abb3401c14295d7926e29c449855d593a6272c0268427225e39ac86555d38efa146c2c455c99392102cae455b5ab6a273aae8d12f212a47e4803892cab9f24445368916ab9b227c9d495cb9f7e0d947d955c9808248e28add15b13a13ac675889e0ab8f1f9495a55c5817e570e11081aaab8327441d2940eab7f1ff49db55bd85be2782addc625213156e63fe92b4a6bf4d7c4e755b78c4a498284fc4cf213d56d63cc935ca6bf1e649af55b3a05e49daad8d293252201c41308faeab5f4a747848f791f6950de2b09436ab5b275c0c19068ab57237ca7989d505ca0e1aad4c2e5013e0ecca8a55a797e62fd40af81671f6545e62d99178ab4b48e4743927aab4716a452f85acab4306ac74481aeab3f2744133926aab3b27242f6895b24b9566e4ad83f4a1ff275c22b90feab33) (q (ReplayFast.packedGroup 6 0x26347055135a26a2732bf5cc3d24155aa68f181f7255d4eae9d596a91fd55fa62c68a530b215f9e0f781eb1f655f960bb96a4afc7275441388d125415f8660497db18155f7e205939eaaf327346178c3b2af15f764eb845705de4932bedc179139e1b3c0b989ccafb323fcb9057d793ae0be4237934aa68f275c17790fea30346049a389d0af23275cbc896a4afab342c9ad8d0ca30327541c3839b23015e2e4eb8f772f154d2e4eb934b25955e064e888df2f015f4e15d926aafa311bc9a457cf807e0b4c93357cd807e456abe5c6750cf253babe4c8b5114e448abe3c8b3114a448abe2d5f51b6d41e683c9122af8724f448b53e781f24f9abe0d34f2f7f470c8e657bd89a2011c4e4534d81060bac9a657bb808e1622bdcd22f2f6f55ec1f957b5927a573abd9c34f140a0d42bd8cf6d1ef6575abd7d08505d20cb2bd6d56524622724ab39642ac2330648958c212c215eae22c81b09efb3dbc7be95d6af534394aeb57a7ae5e0fd29d9c3c927655e967d8960725695e8e184837caf43274c2139252af3f274c2139252af3b235ca798386af3755945b09567207946368a9918cab1b5594ac65799984630dcb9c4f779ed63ddcaeb510f88de443ab0bd5851a055e364ea88df23014d1e4ea838711c2460628d9198af2f115c1e490ff14524b22adcc8352b714166b9790589ee3316c3b08c58af173bac773978b2752575abc5d78b0fc6274c3f08f711ede401cbcb4fa988de0ba4869579782e611bc1d982f926920d1c96590d31222020c79b91671f6e3ec486d8f1d254d3eae7d78fa781060d1a9a4c3c905f2528a9a5ca432315408e1888350af2b1b143638fb0af173bb44e6860729de258c8fc978b2bae1f8c7b787e11ed63db4bca89cd0c0e53bc8fc89d72046100c1e483faa047273430394ef13a625848fc978b2bae1f8c7b587e11ede3bb4ae78911122e27248178f372e5e5dec4e78a7f0d9a1af4b1a93ed204617d49a5934912be3e9cb6e95e91f5625743ff88071fe95e56bca89d72f22275cbcb89d113ae116422d95cf1222245c4e4902f1e6e408cb9785f526923ea47d890db1e3a55cabcbd7972302273c36586cd2c6a4fb48c089cf13a2275cb1083c92b9e244448b8953205e408c9a3899f0ab25e344ce9176af2f5e5cb1083c907b6573c4888917139240bc79b90232e5e17d49a4961713ae3edc7d4807122cd585eb1a8fb1139e3ee4b0b83f4af2f27444eb81ab205e5b9c1e496a4af2b274436189d70dbe5b9cbc9c3c92d495e460bb86cf139d46064eb820f2c4227241e495ce9f533b647db978d1f513e6e82b81e52aa13e9e7db972f13923e9c7d4c9d707ea03c483088392ab53e9e4e793ed2e5e57a47d5895d098a1ffc7fa4fab9f563e9c7d48f9b23015e3e4ea919915164a9abc6c9d1098a1ffc46b929aaf173b9c77593a8a88f0f24a23578993aa2334891552f8ffe54babc3c53111095e16b30978387665d42bc0c4c525355dfe45688bd0b495df620183c907f55dee07a977988160fd29fdd3fb0b514f8608193e0abc72754aad95e322bd5dde2888fb0aeeb24cc5438934aee740bc061890eaee303fc0839076adbf03e40789076a85327343d29428a3ab273c10789cf02ee4752b5cc38d2d71563e4e480372b1d519e1b2889928cd414e8e9804125354c364e7877d2475524e8288c4d18c551ee7458fb2a05723448154e7ba56e39ec948502b8a362192884d317221240aca3d9493261a35d2828d31720a1401698b931d187a4014628932118ce4ca4829910b2b0a4cbc68196471a324cf469696df2b15473698b91ccaedf4c5c829531fa62e4c7abb6d31720094d4698b9350a0134c5c804576b8aa2235c4625467a8ce3ecabb4c2e72ecf09e495157659d063a0493a53419b665a646db93412b1645346e25763939e08dc84d5761889e114cb71575f88a63f3abaec9cd0f4a181c2929542aeb743d4a8d97532c2944ee3ff913aaeb310141fb5757838606fc7ff4e859d0a3ecabaad5a121095d4e1a88e77068d5d461c882e507115d3e10793e0ae9b237c2678588a8d7109c88f532b99d63414ba593231a5a4cac6a0932f1aaa591c6b4933d2cda51acac5574b9a0a552aabac9c9008255d2ba4c54f0efa1dcaba3d2191a9152c6628920b243652c29f8c4dd27e15d164e585fd0d524aeaba1d72f08064672ba0c40b01ea0fcab9fd733151a5cc2a57c9cd295e298ca54573d939a1e64b1a8fb10c024402b9dcbf30d762fd2b9cd12b18995c66312971927d55cdeb97840312195cd622a8fceae67214c427890cae63214c427890eae5f10344ac89d0a83b24b4546892ea6bf1af44e7879926be29aca0e572da9ea5362a6dcd0b1a1a3f6ca6d572ba8ee28648925729a59e4aecacc91f924a55c9e7738eeb28915c963bb878313c557aeaf589d4ae473f147da5721a7d20fcab8fc52d0b4957aeaf59074ae3b1374b5856bf93aa2224b5f54b7a96e24dab8dc40b01ea0fcab8cc40b13915c5e0ea81cf13c15c564e7810521655c4e68591611a195c463029272ae1f5abc52893c2a62f31c4ae88c6ea6774cec98b970d17d14c5e98b8c00ae1b2fcc5fa8be114422f7ab85cd2305fa34829f8c55927e151c61779470ae13155c80557078bda1f64b82c90d2e072a3448753e9aafa4fa44e75701927e27549d4851720e95bfe7858fb4adfb) (ReplayFast.packedGroup 6 0x4144b8557318fb22334a1d89810df65cc4bc45919836a06cac8bcd3d1aa164563609532b22735746af986b06d20d84afb5283859a4a0ac88cc6320a233aac87c6cd21b164367978864b21734ccb8559098bfe24fc2f587292519641e97d970ab20b06b450681aeb20744b4611590196c2559c8e758ffa25a4132c7ed085232163ee1d989d2b1f3342c686969b103e278ac7bd7fb189a44b4ab595a6a6a735746af94bf28cd43e69969536a44f489c87c57c1af824d4ac7acced19fd519e44f9466b1e7145c44f915eb1e34134bdf58ef9a2a609c69e58ed9a160b6468658ebaa8a609ac74c4db2445639ea4898c0b1cb4ea44994ebb9d9a3aec74a96b8b1c7274c13d82cd2129638695298df9f8a57fac6ecbf317ea569c7e09852b1b7352461d94b118ce5dbcac28c37189a4c9c6818c631a324144c108ceb265a33fca9b57fb98465feaac9d5931391529ea5389cab1b341446118c632ff730b4b098c372ff546461a8834d04f64642c6bd49319d563566319050b1a744b46118c36b1a3020c8a78ea500d63ecac67c9d1007e0b4c90158cd969e2d84ab39302b187630c4e858cb84fa4a8ac64c46308a2462ac07d80f13a1594eb2989d0b18f088cb9a5653ad725cd4b2958c593a260a401d837725115326a649826b18749ac4fc9268a6034c048e658c1a97a5952c5fd3391de251a699e95f528d2562ac5ec9d1243a338c6a48d65241a35449a98d3d269e34cc8e68391238649acb53956b20ad62ee2659220b1731a7c2f49264a41b34fc6a896c5241a3592995d32b1f5d62de17c8399013e0e22b75c4d92dd562d64bf897913c562ce7d8936f8a5a4dbac58c79d240229f492158afa6a240249a998ada43a3382966c46508a24b32a4fc72b293d62ae9a79352b1531f34ae34f6b9ede3dac89158a7912e4ac2c52c6bf0d823ec2a44d5192912417aa5bd3a9296d628e1c0910d2da9628684d8e911e65627e3cf9250b13b420c8c9589b82ee275abe5d7cb29b1626626485b525b9535e3f094d69ff707540e789d12d723feac4bd0f511de4812914d22b13963ed426d9228a0d30be4834589583b65032c49c9cf2f2a4c32c48c23304164922c47d17925b962363ec9198b0fb1b34c3e588ba1ae4672c44c30d0636605ac43d7db03064ab2c42cfb527523d2c8ce4eb993a2011c75c586597be61944e558839e0a16328aacea522a9532667b89d313a2338c90e94c8b10353cc468837eb0ff23442c4587d8a5e39cac3dd5d1041e4912c32d30530c961e6839851722bd61de7898fb0b0eb53cc4688380b0e708c4104581d8a366072c38cf2d1f6961be17c93fcb0db3f7c8179298aabf273c0b5955ea96b446c91394b4b0d752fc7d998699aba0d946af586782f66112a53d4a9238253bca539206b0cb44b4a969564aa8b33dc4e98ced19fe5512c31c8f324a161867e0937aab9735746af94bf2b96452a86cc51121b1617e3eb97c2b0bb4134ad3912cb0b76044c2cd6bf2bd5615e1b58fb2b0ab1f448ac58538d5a1ad47da50298fa2556ac1ed83d2fd22742952cc432fce3112972d2e5254a40a41235851ad7e6044af5984fa2f255c426d984d94c216bac25c8ef118961262ff8fb4b08f310c6265845817e4a62c21c2f921d961068bc858ca5a33bfc78592d0a87f275c177943eb07f3f047da583da5ba5ef4c04d7e930121632c1dd6370b1e134c91c57d3afa60e1ac1cc9cf041a08c492458379aba0d846af58358ab613142c458339ede24cac18c6c121b160be3e89502b05b52447da582bad725482c14c9d100764a1c15e9202a41b445469956438e121c1c49654b5a18a43e4a5a532ba0c246c2988d31121f13ae694492031d663ae289ac4232aa15eb617c94e2afc35f84bd6570bae1644d49955341a26a4d02ab2d7e12aca590a884d70b2fc255948845005ae1644d480252f9a26a4be2a9bd70b226a54daaaad7e12aca5552a36d13528d9562e89a958aa6a75c2c9a95317afc2559498b920ca5ff5594bf092fea65b5c2c996510bae16442a822d56520894c1eb8595652fc24c5c9835351aaca5f849a85303aaca5f8498152fdaaca5f8497e530bae165f84ab2931726154c16ab29304a6035594bf09300ab0f5594bf09586a06b5594bf09034a07b559481e5043aaca410a896d7e12259473ebf09565239d40eebf0903aa0735f8481c8c1718554d66b8597e12aca4c5c9ac50c5a26a431287cd13521f1609eb858d2ab04b5f8460a5823afc2304ac10d70b1a593ab6b5c89e1075a0e1a7fdd26b1ff63ab48a957bbaf7a197491c581fb03e2744bdd926ab03f237c2698588b03b237ca1d581b818611641f258198a361df4c058f050b11602e4e8877d246e602c96e581793ae4b24514924cb02b1624847856906f9604e2a791790b255eeea7997bab02317f449f9774b01f5ae4b2954658e525192c06c51b0efa27442a791790b2248dcc05d7bd301353cc944568fa0be5a3ca7988d1070d601e4e88399281d4026bf0970b2aca33dc8045805a25630b2c01c9c90182587474581b0b00327543ec8f371f623f8c78993c49e6f3cdc7a0890eafff5e54b4557fd93ae43b40bd9060aff7313c60c904caff30d747d957f7afc25594982912d2a7240d2bfac1e713c14bee97d9050afe745f41f187d9122d5fc61dd923eafdf3a2c0d957ed8fb25e2289ad1351c12))) (q (ReplayFast.packedGroup 6 0x4d5cc5f5957ab163594cab8dc4b4171af4ba45a0988d64b2aafbc36b06c257dad03d6771fa60d6caf05a0599c267eacfccbdf13962f344e4992d33f65f54c7699f8b407648c9075a01983230848249944b3ff355c6b459fd97e6058c5fa59fba396609c67b934eb3f3637497e97beb3ef306497e97bf300a561acfac8cd2f1229749544f9b9f36078caa859f39dd23b8caf5587d8aaa61f2bfacc43188a46fcbfa532d979a2724bdf9587294264c6c988bf2a07f2fccc298bf4a20f0ecc88356cd8bd64a32c97c9cf041e619cc974ee18ffa3b84b6655ab91ae56aab5bc9cf02ee5adab14cedd1dbe58a298fd31f207d5db6bb6903ea6434c7c990504baeda4c82862d0c520956086c10932cb3e360846a15825b04235027f3cfe730494cee99d9824aedf31a4bb7582397fe608acf7c98d08ea2732cf5d9eb1399527ea4f89ccaeb723bcbad59c5b38a275ac9bd937139d5a8eb5189d6a71b5f6c9c6598db31a273ac9dd93b139d65fecbf89d4a3fb47f44e758c9b192275ac58d8b1139d62e6c5c89c8a59b4b344eb57cfaf9e2742bddc4132f755e5ebcb89d69f533ea44eb57f392b25fca887d10f13ad5f460b897d0ae4f3bb4b9353f18c664fc2b2dcee92cb55a460b59690a39b5744114598fb31e273ac8ac831322964e62089938b063143cc18581db03a2752b54c5692d515da612f9768a6bf4d7c4e753c78d9623f430293c6a03f40bc80f5987b30e5fea906d20d29955e66bcc97faa387470c8e659ed939a1b342978799217d67ae61795792f32646e6338c632ede646aba2c9cb0f265d12c5fcd691aca62facf4c4db0b51679e30295dab3cb05f403681aaa8ab1364a2a59e3a2fa4892cf0c2ef072a0dfacefc8df2ba61314bca55db939a14c4aed54dd93161814a6e59dd88b24932cedd1512752145cbf4591198b26442cecc277254558c64719630b01b37dcc06574f81ce5d3aac3d5872399675e3c3877921ed67566218c45237e079cc0759d393a666f44e859d1939a05c40cb926cb32727344c587993325673e3cc86bd0ee5627e4c3989e9e0b0e6c1c88f04af570e8c22d831d07425c5eb8b9904b03f607c9014ffb989a4beacc0c2ef3301661ecc397989d6f3adc4e8840f327205c476484651ff6603c10d97aab01b355cc0659cda0e64ea428b8864b01b35a4b3690272fae66ba782d5d3246e3c14c0659bfb37e2742ccbd0732752665c7da580d9302616a828d81120a26032c27cee7309d672e177901cb3931f24954505193025afa97fd2ff20a1671e30198c0b38b115c82d9816b387273430286bf2589593622c964d24996706298898b29fa16aca8893a92eea24dc2ff87e322f15e0e6d38d3f1aae35a499c99af1de235949ab97831a6566fe17783912fa5551669f954526ad66f66ab95451a7945c68b8845b1cf166ee237989cb3732734aa185a50c0a3bdc7d859b7939e083c0bb9248b36b149c955584da2f261348bd54a588b25292cd9c18920ee4812cd8d32f1aaa591c6b4966d335f36cc6d3914d28d166b6c0899aba0e659f2cd4c88d2551669e8969048b34b4134c6e912ca057260481551c3a60644ac8e156b585de5ad2cd1c4dd228166866b48d652cda58fc8d0d5f51b5236dc6da8dc51b8652d68e48fdd29696146b5f981122f223442a888ef21c66144441888123c64684a0e599fb332457accec87f10fa5072ccdc52d21c56666435886f2839665e3f187d7256166564e6898b0a621e94cc9c6072a855206c1094812cd946f68de8ef0a4ef49d44fa9276a08f411cc115991a00e5d4ab6dd6db3045609e68b9826b31f153c3cd993ab31b153cc5855b3a6f656cacc5c7992c3566266759948b30f65c462659859e4a2192cc1c9cb17c253048045615ac2a0d42cc0c39107095516b6e8d32b2bf136c2d7546daa9660844e98d4928da54dcc1397d531da657caa2546d9a9251b2cbfc7d311325e228a2c6b3228957deafb8fb2acab5024b2a4e739ce63ec2cbed3b128123ed2cbdc98d32f143e6c1090f8b2f3275c17c934ab2ef132c2c799759e163bfc91159739f86536acb8d21b185d64f65e6993d13916576cae91cca803500493e902f121d65beae88f32b2db2d3c5e689c916c2559cab253bda77a4672cb5c9d703064d2ab9cd739139965a66218c4503c2077c82b51fd8f3647f2cb3d6991b6d62de1d998b6b2cb4a24cb1d7bd0b1165861068208b2bf4734c6e995db1fe470abf0cb4f179a5f84896595b9e1e488acaccce313a2274c67b921d3155655e6db8ef12be965564a19508b2a745e487159519de61622c41d8830b11653e2319092b29b272c5f094c125f9652e5e689c913962f84a609928a3c3273c8b491e0b29333fcc9659479cba4b62bfcd7b32ea65fe2ca2d7fb22563132ca1cd5d1abe65061b0836913c15f96bf289d6b087275c2359842b27f2f840998bdeb27b4b84ab2539598ce5dba9d1c9c932264e8cc35501b8146406c9ca593b8d7a1df4957546786d6519ac9cc397318d5eae06197aab26f1e64b1a961aac2b5d4c735ce6b2c2964d65fe9822b26752ccaff5395a72a59827d5d01b1f5564c69078bf4b25f59847994fa786023e9ac8ac513322964b668a9826a5e31484978592ba0264ea2c94d3092259649e0bd992582fa3ebac91ce751cfe5782c90d3a92339647e17c94e2b23b4ff44e6591bab0a) (q (ReplayFast.packedGroup 6 0x355499a8ebf0792369c5b0996d2c8e559cd00933d31aa33ac67f992d1a7a4d8c6a8966d2bea36dc6e291c92236431482a92271fba370c6da8da92c7e3594b6294bf30d26564ad399f69d7f27444e99107234e316417c841f084610646e5840b07e645ccc6580f91f5e39c475f5925a3f2274c20f898b084e272c303941d084610644e88dcb08165d041f9917318b203e4b6f8ebf28e664928b8c9c922e2146cd179a2b0aba2744205877d303e2344ae997bd251229141f791f913a6109c15c82bb13966734c6288ff0aba3c12c62c46f1f4e63148b359cda3f22344d1788ff148a45c4d15877d13922744205855d301660644e686bd13a6109c4e58607339a1e64ae997bd2512146cc0f898107de4b64c6283911d72527ccf796549d730aec15c842307ba2744205916720c205f48c598c92c2a11540ad8eb8b39b6734bba517193a2274c4e49a2f081645341f79a2b22e2274cd178a4511fe68acd189850a2e363146a48df719ee27444e9921d19c62f34ac4933b20723064612931d169e5634827842717be4c24c118c21187a482c99093291392102cc6783c9148a36cc1f78dcb22ce05f48b8916702fa0f7483089c913a2102c4e998cf07de594c237808321a244d4c61821b07660ddc94598d1034668d2b29d16702fa0f7483098c91a9237dc67b89d113a648746718bcd2b124cec81c8c19184a4c746108c3d24164c8499484271396272420598cf084610641e48da707de29141ed8dcb185a594c61b8439328a5dbcac28d031a326084c9c99d5301e086ccfe9803225a61ac826932f25f633ac67f992d33e235549b19339335e3bc46b298bd1aa2316469e97851a6545c64e68c2f22e25eac237808322565844ac28d33226a630c681910b043667f40e78b611a3260a4938956725fe4c04c128c592eca4d448048ceb23963554c359827266a0ddcbc15a3582b65872d19d491294d68c621389cb0aba47e43cc9a1cb45f68ac2ae89c913a2102c8fc974107e645ccbef93eb01f2272cd179a310efa528c4e6906127124a8c8039a1ab46327244e8840b07e603e48b989d3346239249954f458efa272c3ce8fd71e8a1374bca5a1ba1da4ff4cf789cd0c0e5072d18ccf713922744ba08c5919c62f34ac4933b2072563482797df17be4c24c118c27263a412c4e9921d265230646108c3d24164e54ac28d031a3260842058423083268bc1f980f922e6372c7d7817d2dbe3afe4e989d13272675490e8cf71832338c6fb96e921da49346998ebf08b26094c078da733fa44b4d0098d519d633fcc968d3d1aae4cd4d18935734366562d18cd6b267266bc77896c532b2686e97b9a1b2f7d68be20f89d2b45b45f49265a2b9392273c4e891a723a968a67d88fb722cd689e30394eea34f028405191672e813ade8629054b187274420598c325120aec15c8eb6b39b260449f93a9339a242c79691a6b44b5664a895a2393a633dc90e98daa947273c35e879924895d3eb30974e9d6f3e9cacfc03b22cd662677899ae9d5f569cc9a587388de3e9ac14cce3179a562499d8c25084e2f7c5f489c907de56349849823184230f4905976f2b0a340c237912b02e235244e8921d1bee0f246d383dd07b6102c1079829209a4bec6758cff2a6e35c4c62966130e644d2c14c42717be2f344e483ef2b1a4c244e8840b225a67f489a9829013665b289ac171084610641ee89d122ce418404190d13192115489a89e11d5e630ab29c9d113a6487467b8ce3179a562499d9039184a4c742138bdf17d227241f7958d2612608c6108c3d24164c8499489cb084610646fb83c91b4e36cc20591f9185a30dcca2976f2b0a340c68c98212aea3164c6a8ceb19fe64b4a9b99f11aaa4cd49b19339335e3bc4b2998c51ae1594e4e989d1081664e4cea82f922ce56440be8d33319234f4c078d512d8a67f4cae9958aaeb272c303879917be27244e8840b319e05dc10790cd1a6655d44e8921d19c62f34ac4933b2072309498e8be93046308461e920b26424ca44e48c2d186e6514bb795851a063464c10932f041e05dc6fb8da7081660946aa8d69300e64e417c933933aa6324cd796531de267f46b298cd33123542abacd5d1abe61aca3380c12b4a5244cba95752f7a1d8c3a692dca19b0ba48665481985a369cc118c21296230dc990994526525dbc8859585265e340cb238d19290266bac28c9d113a627344e497ab07de109c0b889cb07ba23fc20591f9318a41dc23793f530a145c64e6912b179a562499d8c19184a30bc61d8c5117d25dbcb08982326122d8482157ab82e2274420598cf08461064bd5917131864a24c63821b226a00ec2329590a2e305c44e89171059a5eacacf581b82e2606c75b94a2b44314448ac57fd88d65ff48315a1fb02223bcbba984f28864ea2d0ec8ef3381686e616904cacdf59bc83b5a19a202298ca295a179ea62432b09d61331a9685635486ab13c5684e4e592d132bd592e46f84c52ba56466c8c964ab42350fc52398f6b41f291c926532da09a5efcab5932cb2231df47eb59bda0864c22c99cd193049682617c9a08a0fb41dc83e58f785de4332ca2d94531ee31348968fc53265562e6b8921d2ede56146818d19304a4cc4b23933d2b1637146db95f52cda35a4cde992d220e33fcb309910b3134beccc48d3caabb273c073955cb41b5efc8e558bf9aae) (ReplayFast.packedGroup 6 0x5f6c0be949d22ce566484a96fd2c2a651c7d94e699396181c4e491d729224aecacc98c1275267bc49996fd200e4254ba9920f25b2134c73482a31f664a6c7e191609e8b27344e5860713a61e6446687d91e8a272c4e68799119a1f647c699ed27da66a44e689cb0c0e262ca0e87e325765244c608fb5277252bc7a892d32fb64b041f999bf2dbe68b48914f4585f20eccd0d90ed200e67bc74a8f450a2e14449f8983a9e8b4d8495498192fb605f40bd920726563f4c07c834f07e6519cb97840b00964a741719094b0774ea4d19d3b912693a564e58799099652449f597192e7b5cbc92d59a98a2e66a2c9bc9d3083e66144e589cd0f321574d1591f9139222fc89d93f9326e5cf43fe87ff139a272c20f86070aba23343ec91f913923f6428b851110ae3ec49dc93ed1d2a0facd19573db40623fc1e483eb2e7a23fc4e5855d139a44ec4e48799117e4fe44ba897b307564de4e9841f07660be44e5855d139a44ec4e48799117e4fe43fe87ff0fb264dc8fc8f45139a44ec3fe87ff1396181c3cc855d119a3f6428b85111f624ee49f6971129223a0c2f193a907d63ed449999911ed564de9b09937139615744e6913b12f625d48fc841f13921e6445f93f911fe0facc1d593793962734c0c8177326e643c9f64f458ffe3d144e558c59396181ca4892bb342a3ed2ce6d9d733b560f64e589cd0c0e1e648fc96f529de60f449f91510a2e3ed426594910e964b72c2ecda71a92355499a9647335e6174b3694cf2d4e572c6b45a2f9dd252848dd99a0b07b272c4e686070f3247e4b7a91510b1e60f426587470e96529a82accf713a627343038c2d229a36cc6fb8dcb08b647fc1749621288243b4d0d97db02fa05ec62c99ef200e3ebcc6a920701f25a5c7e9944507e6340c1a78da708161024991954b06a63384c1097f519d633fca3652d3ae5e102c8da4f8d91f662a2cdfd07310d221b4cdf573d919a1574a2587d910ca272c3ce87fd0ffe273489d8607321e5cf49f693a9294e245c7c68953307556564e5879d0ffa1ffc2ae88cd13923f6428b851127da3ec430190872576136c9d489332dce40bc86d85e330f63ed4b6592751cce3dac907908508b668cc04081d32b2a4b4acd0cda7179a562499d8be92b1a4c24c118c27184230f49059039263a5dbc98f8cf71392413497d96971a064c8caa5910b304a355499a9647335e59b46b49363297e61a4ce995a7260160ee466855d2896272c3ce87fd0ffe27244e6913b0c0e643c9f68fb130f6529c95d9711131240bcc1d92750d6e5422863c45b218d680e3ff89cd3406643c9dc50c785d2431ad01c7fd13962734303990f27da0ba4741585d9b4e36cc67b946d335e33fcb368ced1ad25efca5f986930b968ce4e5860308b6274c4e489cd346644ec3cc971130f6524495d82e9205e529c0d4927533de680aaa2c5e3306760cc7da573d939a3cc479292f12e79674e67b89d319da67ec67f8ce1243a64b2cc8c9cb0c0645f447f89c922761e64b889491257661ec8178909318249d40d5893333de483c21f9990a5cb3f4c1a74e839396273489d879921da5244cf794a6b25f132c7f9858e9d2b51141f9972f0816245c9d484cb24be3c0c78792bc9e8b67b49dc9a338ffa272c4e699ed22761e64303898b27da68cacc2c9cb345666144e489cf01ea68ac46687d923aa66dc1078177234e0284051837b1d9a459cd1683f329ce5cbc8da925b1e12134c7a2841f13a53d167a289172802274c9d48e953196526cc97960d037a3a0ac05c9cd3016181ccf783512316401cbed893327624ea2741ce8325c966164e489cf0ffe23044579447139e03d446687d923aa66dc0bb80a101460dec8f1957122ce68b41f9972f1e8a617c48b893f275245e428b998521c53d169dc94411e89649687b95d8b0373ec49dc85e7121d6756ab893a89e8b14449e25819a2fa5882b47c1772199602ebae8f7d1f6941468ee8217041166fe2fe941cb4572724c039a2a9d7f15bc2b695e9277245c63e895c6b45768ac4e491711d7e66fc4e957d38d7a519437f59bf8efa146c4c089d1081647e420f8427337e272cbe988ff0a9e4144c05981f0b6a16cc15c82bb05f25a3c7da93a91f8617f482b893533de5d4abe9c9d1081666fc213851b130247e4ba083f327d65b7c2a797d330160e6cb6a8f2f22b2417cc0c8fb50fa23d12862c5e324e53afe5e69589267640e460c8c25263a27448b88d71169e56348278dcb1392102c67189d319ee107c213921d337e36cc5ef8d33229a4c24c118c21187a482c990932922163afc8b889c913a2102c4e999bf1a6633dc90e8ce3179a562499d90391832309498e958d209e109c5ef93093046308461e920b26424ca4885841f229a36ccd158dcb243243141ed83dd0792369ccb69a011bee562a862d0c502e248644e9841f229a274420599bf1a66109c4e58db33272108c20c99d5243a33dc60c8d711b96338cba083f318b25b7c9ca97d3345a606cac2839b2d7e369c68199f31a3240fcc129925225a4cc46179a01209a591cc6a97bf267a33accac934f19fe609cce995453341431660c8c2113a6109c4e5841f13a2487467b8ce323f2273461699ed13161e643038c37283a65143f2976f27da5614a4891d71a063464c9288ff294e1374b1a4ebf9a92441c8d38c59272a56146818d19304a))))) (q (q (q (ReplayFast.packedGroup 6 0x462ac33c0bf30ce06e48a1599182e2571483b9816a10f272c3ce8fb127da180c843977509b64ea27f8d20f25b15656ccc88710bfa54448395973b2e65c4ac54c41f13a568664e685fb0e526862aa2c3f3288a5cbc205948b2b5d3a0e8b3932aa8bb2234a2e5985b26e68accc28e8307b60f74a0b89d32a8a0bbc1d99514aa8b0fac1f783c911fe27344e4985b13961e6430388cd0fb247e44e98419084655143fe962931524ad417c83b32b2a27344e4985b13961e64b68856707ba0f6ca0b8607044245f44ba897b13023fc417c89cd02fa01b497798c9231664147e996ef131a079c9604ff1a2ce00dc943927b2b323fc435886b730a6278c474915cab2b526caca999132b6414aaa2c3dd07b6505c1e488ff139a272c4e4985b0f32181c46687d92da2680caa296350ace23fc4e58799139208848be897512f626049399167006e4a1c819927b2b323fc4a4386b10d6e547c2958f7f13c55516bf6949b2a893a0ecc289cd139264dcc2d89cb0f32181cd1588cd0fb247e474180f9143203c4b6f93e921da524495d898d283a401c95194171f5e05f497796e9345a3f4ca4d8f6b296d3a0ecc289cd139264dcc2d89cb0f32181c11091f91d0601e41ca82ef08b650fc19690ed02fa05ec7608ec9131a0fcca0e84010812401c95194171f5e0e2401b928721ea15749fd80b69d0747e4cc289c9326e616cd158e831e895516aca9545006e51267dc91669eff3dfc2d254b7a5823d447da53fbab324fea741c9cd30b6272c30387ff0ffa0be4876898d2a824ee49f68e82b0b7273c07a96b6b2b7136ccad5545ac6a5512acac9c90442272c819927b2dce419cc2998e92751594e885982530b9680e4e587990c6613748eb554593961e6430393ed1f62521ca489544a90f4fb4a4352739f7267949f68fb1205e49cab68c99b11e25b42a40cbcd2b122f7c5f490432612608cbfd8c2d2676309c61d9039263a33dc4e689cb13925cbc205973f19c21bec60c99a1299e5a9cb8995cb2901661620f89d2b26f68acc9b99851f526072cc2d98513962734c9b9a2b119a1574ae984cb2cfa48dc797981d13021f648fc9a03083e274ad01d3a90c0e60cc4e988cd34063ae289ad3b92b7e3ec2c19c8ff0792596cc195937b4566614c9b913523f2274c211965307b60f741e483ef07d6565447f81710aba272cc08985b0f3a23bcc27966f288652dac2dc8ff13960f74c2d855d0fb20be423793f52fda4f14ccc886b0a22180cadc9448ab2b3ea447f82f908de4fd49e285111fb223343ec949b2fda274c1d981710aba272c4e4918b31921154aca879d27e24edc7df84cb0b6a136c96e85af2ba23f4c8b698572bc14ede4e493a92dce55147d89629276e3ed480394ab1f863eac1b294672bee651ab29c2f927f9615e7529856aa8b4ea43019544acdf41ecc7b571787260c741c59716a8934fb4b758fb0b3134ce4cc4585b8fb22334cd4981130b64ea47da999728925dd43f197b10a2241ec30195b92cde4fd289ac41f13a564decc289cb139a1e642ae9a2b119a1f648fc89d3083e181cc9b913505de3ae447f83ef07d6594c4e689cb083e181c2ae88cd23f2262ccce88c513362664c1e56538766594c4e983b3079223fc22d82ef139a272c30387990fb23f6428b851110ae39a49f69629276e401ca4e8fbf099665d496e95d10e8a54f47e99207220267bc48e94ab2dce0d54a4f553d8766116c177953d069e10f4baa5653aca6274c1d983eb07de23fc22d82ef139a107c4e58607084610643cc855d119a1f648fc89c91e0a2194b2a93b7200e631c4bd9850b18f24d4cf7959129560c4c1c498c71cb6397ca7e8feb25b242540ad81612eb559564e6855d139623343ec96550c6668c49f656559dc6274c1d982ef139a272c3cc855d2caa67bc9c9968f2c3622c4a7e565593a6107c8fc89cb139a1e648eb95990c0e5bd4a539097120e58d426296552369594e73496532c524edc8039977293944d6c9b9985139a274c20f89cb0c0e108c20c87990aba372cd1588cd0fb247e44e48f4511fe0fbc1f59135139a272c20f86070f3223348fc8f8d33da262c9f6999f2922145cc60513585f20ecc89a89d307660be46a483c91b4e23fc69989cd1bee272c3038cf7179a562499d8bdf17d22d3cac693093046309c60c8c21187a482c81c931d139230b461b99452ede4c7c3cc855d119a1f6428b85111cd24fb4b1493b7207e44b4cc88ee51f7e132ccba91bb2e264b7499495d10e9a442c62c98d52d2e340caa598251aaa4cd4c6189c9139a2f7c5e6958d2612272cac48be9304630646108c2d186e6514c6a99d316c24cb2c61cd3d26c6354499c99af1de23594c3596cb09b6488a89ad361255245f47828e69321e4fb4b1493b732ee66427a7d72f0816101448b890f1e9e56bab29c9cd321e4fb2c28cee3139a53f447888e927b168c6b1a92f0acab0b5440a549fa05e5f9c0d4549d93a60ecc47f82ef139a272c30393a91f6a24d4cf7949d31ed3ae617789cd1396181c3cc87d9287e3a5487697db02fa05ec4c6941d240e4704a398f231f5e4ea47db8935321e4ee2782cf311e4a4b0488099ef2fb6462acc8d007079223fc4e689cb0c0e1f649d48fb5126a67bc4c2898929565274c64918b22fa1154bf68917112a0d844a7895313c25c467e389e2a93b0d1c7e997531f86) (q (ReplayFast.packedGroup 6 0x108c47f981113923ae41ee879d0a9e613cc088171139266b483d82ef08b65c5c1d98386a0f741cc3ce88df02e21f644e498593352457c8be897512f63ed4ccb8fd91f8a205cbd88819320a41ec4c381d303ae454c9fa89e32a1241dc3bc92bf1cba3fc2843c9c9326e3b24d158eb92b7205c46e583eb07de0f241ee8a4507b623fc8fc846f05f2274c20c8423323e441c1d98387210e4fdcc0e5087a10e116cb8b5087979a562499d8bdf17d22d8482193093046309c4e597e1184630f4905966118b24e54d0098d52d2e40e498e931f11be154c1d9879d0fb24fd46a48da71ae22724699955b293645647ec8cf71a064c8caa5910b304a355499a9647210e3efc26d85b509964b742d795d11fa645b4c2b834ca10f4ea4b7390871e863f0c8bf89332b32401c84a8fab2c2a62a2843cd71229635a4b368df7335d56e652288ff139647e44e489cd0c0e56e44c5941d0fca3ae43cc99ed27da475ca4894a709ba58d2adccc2d139a29148a68dcb0792369c6d983dd07b623fc5e6958917be2fa44e58d7123f24cec81c89c905f22d8482193093046309c98e8c3b296256e4c8f89d2ab7365b4bfd976f263e3ae42a789d319ee10642119107076659841c38c5931aa5a5c68193232a966084adc845b23da5b741c9831319c25fd46758cff210e237c4e687a50fb22604b2d967d2a1a602a843cc191bee51b2adccbcd2b122f7c5f490432612608c4e68c2d2676309c61d94b12ff65dbcc6a969720724c7498f8cf71a064c8caa59821229a272c4e48d33303a609460c8df730b93ae61ee83db1d7165fe29585a4a29f13149dc50559bee605c22c99aeb2e34beccb892fe9d933b2417c846f21d9656eb9789cf01ea237c17c89cb0996136c92f89d31e1e441c8d8966125323f7c8f491e3244552069f383f29d73273cb3091d4a547401c43583509d2b65d49d44ec9b26e3b2417c94e313a53e9ea4d95af22453b26d158ec91f4e107c4e94fa7b03a0bbcb3e898123f23e9c74a88df1396433c4e686bd0f32181cd0d90ed1ec23dbc4c69581238248dccba94649f4f0bbca2089ce9d933b248fc9a2b326e3e9c60c92a31ae23a546fb82f9139a272c303914d179a56245ef8be9169e56349849823185a4cec6138c3b296240e498e89c9184230dcca2976f263e372c46f87d9139e316c8ea97e52882469cc6a8b6132da448c67096972ace4cb4ccc8ceb33f63414ba599f126466084c2e4e95939a272c17c90ed131a47e430388df0fb2274c74a8eb9293645649d485112dea680c9dc4ec9a3f268acc9b8fa7139227345ef8bcd2b1a4c244e5958917d2608c6168c19184230dcca2933b184e30eca58976f20724c7498f92a305f2181c46f8d710fb2686c8768f611d922634a40879926d2481c440995b13a610641d99054a90337dc17c89cd1396181c6e588df169e1f644e489cf01ea5f94a208b6132da0fcc699949b22464564ab399991a925202cadc9cd1396181c3cc92c7240e3c8c8ac8f6b0a224fb4a54982ca5470be44e689cb0c0e237c3ec9819343643b4bed817702fa05ec803898d139e4a8c3cc8faf240e3edc292852b277224d448493a9290e3d8474a54899dca613ac85cdf71b9635c44e78c5b02ee511cb8d98d5287e369c670969732153e9e20f89d2abef0d94afb4ebf9aca3bc27c6c2e9288164dec9b842713a555164e7966121655b5e4a78939122d47fe9068ef0b153396c96c59858ef21632c9bc9d3326e6614c5482ef0766545404e809922ce47fc9c458a988461064c5489cb139264dccc296d7219e2604d1588cd0fb247e4cfa93cf2876509c89b9545119a272cb6b90cf279e44dc4c091f91f1a3afc9f68fb12dd644442fe99a2aa8b11bc17c83b32a8a23fc1ed83dd07920fbc1f5965b282e0e241ce85670f3a3e9c7db80372a2652247d891352b3252accad821f3281551617c8fd92a8a46c407c80f1282e3ebc0c3914eb347272c3ce99a2adaf273c07a96d69f4f0f7447f846f22ce41840418fa72bc2401ccbf95bf226a3ed49f696eab2b7272c91c927b205e614c9e495e79242488aaa2c981119a1f64aa295e70bce44daaf3c3f3288a5cbcb9f58a993a62724c9b8221330a05c4d1587d9315211bc17c93f52bce45b41d9842308de0be49fa937502e23ea4c6490d127fa5fb422a83db07ba0fbc1f5916732b6505c04095251f660d948c852d1ad2e340acadc9c92bc23a941b58fb32bee4b3601e92d8b15362a4cc299371396272496689d302e2116c03c95c530b647e4a1f88ff07b60fbcc0885670f3a656a966c9d313962724c9b985b34566614c54879d0ace23bc3ec91f9259a23fc1ed83dd07de604496889cb11fe60443ce856711de23343ec8fd900da4aa48b3888d20e63edca88852d10d256e484352d1b2b645f4bf6907309b654442d4852d10d24b44adc93eca59b272c4e4993730b668accc298a90f3a159c4778171119a1f648fc92cd1fb2579c954917d345a4b54b6f837b07e65cbc20599bf02e2619acdfd077006e4a1cacc91890b523fcccdf52cdb30a2724d1599373152272cc2d879d0ace23bc211841923f24b348be95952fd94b360b892cd0442605ccc896df06ea0dec01b83f3250e02dc20493faa0a7359c778595ba82e05c4110916d320a074ccad80372a4a4a1c7d995991f8a6132cadd41702e23ebc83b92ef0376) (ReplayFast.packedGroup 6 0x181c31993ed1fc641947b48f6326ce35c46a489330e062634cbd8c45272634cc49e893f16c2410c984994513a6538c5a7996d2376668279ed45132b63c74bed89cb1d5e25944e686071392273c07a8f3d0f4a475c1078f330146028426e89d706123ae48d394472d025a8c1f989d1131a5cbc9b38fb122fa1f6479b4f3d9392273c07a995b2fb651447578f3d1e3a272c4b289cd0c0e083c79980a30142275c1848eb9234e5a8cb9089d1131a5cbc3ec88df26ce3ec477d8ef324b5656ecad96cb1d5e27344e5896528a266dc3cc8f5931f6275c184914d1ae22f34ac48bdf17d230b499d903913925e041be83870ad2469c1c88c59248a1df4ac68d3318324c246129823328a30ec98e98d529624e5498f96971bee372c61689cd13a633dc90e980b1a064c9c68c9652af03272ca288eaf12ca2734cdb87992d96275c184914d1b96656c3038db313925e0478c920713a6602c6d38f98af03272ca288eaf12ca66dcb65995b13a627443ec89cb139a1e644eb8309229a52448eb8dcb0c0e36cc4e4980b1b4e3e648e097e1240e52a4a0e93b91e463be4b2797809eb32734303898b217e21dca0e4f9999c22f34ac4933b20722f7c5f494e32b1a4c24c118c27263a27346168c3b29624c844eb91070ad227446fb89cb0c0e1e6495d8d71131626144c4898d1a9243b41ed83dd2cc265b462c961b248a6444ab39799272a63547cc8f5919ee3064c2b958519d663e499491cb21f15b2e6e5995b1ae2272c4e699b70f323abc3038db328a22f34ac48bdf17d230b499d9039139218cc318906513ae37dc6a483092d96102cb8c93ff0792369c8a68b6120864c24c118c2718764c74a5889d32dba538c88383b3243a34cccb68569234e0e1cab3979918b20e6cbb798d5263e5a5c993910b30ba3c6478a910119ee340ca9b8cff19d633b46719857289630644c086ef20ce5192c2ed451139666dc319863120ca656cb6589d71d5e25944e4840b27fe5c641e489d32dba34cc5e6958917be2fa45b090432612608c4e68c2d2676309c61d94b120724c7418494e332da5e64bb7931f243a441c8d38c5931aa5a5c993910b07660e1c1cd95670ad245346fb8dcb1ae2181c9f68f63126624f449f9179246e3064c2b8ced2e963414c12985cad97656ccdb94511d5e27244e896cb18b233844e586330c62275c18490651a9237dc6e58d71139a1e643038db3179a56245ef8be9185a4cec81c914d265a3c6478a8f1b2202481c4c690ed0792369c5b090432612608c6138c3b263a637c82593952b0a274c67b94e31a0665b499188df2f32512cc6a8ceb2a9633fcc1095372faa57fca328c1928d94cb68a689c913a25b2c62c8ce1139618cc31889d7061241946fb8dcb1ae225944e68607179a56245ef8be9185a4cec81c93ed27723d8c499893d127e686c1e48b6120864c24c118c2718764c74c6f904b272a56144e994e3220e2d3ccb6856911be46ec8bc9799246e635460c8ceb265a5d2c68299fb264667c4c10985ca94f0f24a2256cb9396275c18489652d964fb47de8f6334360f74b30910713a55b2e4eb89cd0f32181c7dc8f19240e2634b65910713a55b2e0fd80a32d45656e4e984190846656c67b89cd13963abc4b299b70f325144418882f27da4b4c4e48833104e602c6e589cb139a181c3cc8831105e4fb495d949113ae35245ef8bcd01ea083c0bb971b2d96632447f958d1832529c984898513122634aba918b0fb245f422a96d72e7a40bcd019486ae7b272407a840b24ea058c358855d13c23f244f189990f0e1dcaae4c9c904425722b65c9cd1396433cd018fe2b2b75144cdb8eaf32b627444e689cb12ca1e64418882f27da475cacc8607257652444138a8b1066272407a820f0fb25b2c47f93b907e63be4777973cad97529c4c690ed116a63ec1f596fd2d96668ca43902f1cce3ecc7e08e68b2b7272c4e68799106220bc9f692d2b017275c1e494452d4a46c40be93e6a5a722ec45c9240b36f51444eb99b71d5e272418489cf139625944e6860723aa3ae43d280a30142475c26e89d326563eecd0d90ed1ec626347d88f19240d5f864e589cd0c0e5244a77d20729de4b1acdbc9d7139e27248ea91a7139227344e58bcd2b122f7c5f48c2d2676273c4eb8b6120864c24c118c271876637c81c931d18b64e5498f8eaf28523524abe99b723c605dc8ea9451061225943038db313a2274cbf089d313a227244e789d723aa5144abe87d91d72028c05083f326564b4cc0557e1a9c63ae405180a12fc24cacbcc80bf288e0fccb97914d0fb268b4cad90ed32162634a2b914ab0173eec7f158a9b06a3f8aa77cf2329dd5856a50917faad664c27a1ca6b249d52cea6d8fc12e2543e6681974b21f1637ea5898df296664d2757c41f13a5651660c8c2d139a608ca2f9944b1bf3144c6f8eae9cbb3974af5594993a633dc90e9948b0af2d3c5ef89cb185a27345b0996d26593fc683986b323dd39763e9955aaa570884a955451b26e275aa77c93529de51447da571799fe63ba757cc51296255ac757507babfe3efc95259ad8a4a4402c9ecb613279613e3e69360a10f1804af455b9939e1df42ae94a29d930e3ca905a2bafb64b2acabd3391aa24cf4cab5a19939a1e6435e9a18b26f64dc21389d2b26f64dcd1591f913963b2452283ef07d656e484389d30832))) (q (ReplayFast.packedGroup 6 0x153c3c09899282a471447f9685139a0ecc237838727ea53ccae793c327514eb626190b8ad0b5a148e283d3229a0f7474f88ff1ae2369ca4e958d262a4cec81c854f0f0262646fb9415084e1e6c9d68c19184a4c741d9910731920e1cb3094f318b24f0c9d495cf22fa25d44bd918b131a119c7cf89572b3625444e88ce301d63f946e5829920962f2c9229243299a3084d1195351f4254242d7959921f954d63cd854f2b2a43f27cfc8ff282a0f4c2a78781313253cc9e193a92b9e25ec4ba917d06323a7c1ee96610f364eb42138913205e17a47da8fc5204209d49a28ec71cce3e7c14c83d311fe109ca9a912f126e56640278fa30b5e459ca848e6d1f963a5cb5c4f9f93a2133c919925f21ca206449b8fa32a11688e6d9853134453b1e3cd854f0f02505476382a505323e7c80392549f3f24dc498870f248a3f94a014ec7a05e53cc2a7878113a25d3426792331fb2497c8728e970356206449b89311d8e4734a84870f0c823e7cb294e67a9e6505421395951cce0a648974e6793a2133c92f935b21f93b5e7da8343332e4d6c92a5685a38a23fca4e854f0f026264a0a842702fa459c083804f2b360fd41d9838729e60a949e189d12752133c489925f0bd24584b0051c5a1da4714213949d0a9e1e043cd985d25aa4934d1684552d0a0ecc1c351c588de2732b42d48731325054a7993c3275224342f48fb507e20fec7e280eb054a5a148e283ab082e3b5ac2ecfed1fca0fc27f6d7db02ee4912a4ed49d323d3d262f48f4912193a9e7508ea71fd9407e0279397250e02ac058901ea93b52741ee8e9f282e109c1d9985d23c61e6c4e6817108de4dd48419167020e013ca928e6723256176c2e949d07923a7c1ee941705f20ecca8a9687238a105c1c4838f073a505447f94b713a2255c4668567084e5a444e693c726e252741e494150ace617447f82f9296e0f7474f941707665454b4889cd278e0e244e88957119a109c45788e911e2458ca4c925b253a131cc399599009a013c8b38fb902fa01b4945947d226a3f4c7d995351eda16bc7e1882330ae3ed44ba897b29d54dc6b0488bf2932496c94e84c709a2622caca9947226a3ee49b89166b28f401c929588b92ae14ac292913527523db4c45560993a2255c4668567084e60f4462810302ee0844104913707ea6324119823d0a56459420a95951d7a5802b48c2f9079227444ab88cd11fe5a44237937527ea459cb048fa71f6e22fc3fe994727e56176a4e83dd1d3e505c1cc985d20ee0ecc1c44f499e923d549605947921e436c8ac549da82a0be49fe89cd293a4f1cca382f907660e641c48099084e3a6aa4ec2f927fa273421393c7293a0be41d98399071202642138e9aa93b27444ab942d0ace527445788b127165e22a4ec9d1119a0be49fe89cd0f3643b4cf78567282a60f445f978924b64a74ab697db02f605f42638faf1f7a3ec429592f12b2a3d1c8b09600b07b4fcc89d88c49d370fecaba829b1d364952ccec29b2d75651e4e8895724e54ede23389e09e8b5efccac54b793a2255c93985e5278e48f4a8fd0d1139949ce4e88a8b10623f8c89b91e4a12705c42379092a75b109c35e89810bda4ed4acd890ea7b34ea4ae7592b927224ecc95501fab42407c0d55873a78e255c2b391d12c02401c40d95bf226a58d497893a91f6a17a4489562591d223bc87a83c912ae0f7447f842722ce41847dc806d319244d4803953505ba5894c3993d92b9e244c8be8981205e679474b93aca7f7179491e599188ce5fc2acad5990b49688e3888701185a3114d11577981d65de2b9fc46f27e95e264e888cd282a4b54b1096a522fa5e249e28fa70bd25cfac33c981303566fe8038feca5ab0c7c187924ca7175f6c0b8938b27e566eecdd89cca2c73a847539162a8af102c8f354cda09e64d4a669822b21717944874e698f364762733cea11d4e0b2aa43c95b07f53e667cc9252ae7b3f941f85575884e55b478a83f0a8db464cc6fc04d05a6580278dc55d0f024f04996d89927513c5607f8faeb0bb013c9b950f987660e22c2bd41506320aa47d34f999d363ebc083913ca0d70f241fd56599302179cb2c851b0efa3f7c835926caca74ab4534924eb0171df4bc0c55d255963ee626976eb3031ce4b9197e6b2cb2744cb285693301653e228994e9eb324dc5398932b3cf27344c599e6b36f24fc7a6919cb2cb2744426884507226592b65cee50bd65f4ad17c4cb0b6a162ab25c5592c9564f62dd80b6b2f73f4c9d7d3af13995c5e6a88ced2e2d4d9e47e8605126962a646f98a89ec7132c2c55537a29a369c6d99537335e3524b3692191ad15e36544978cae433464c104f3d9e7a109c4e951bb969e2d84c6695671e3b5efc90d99f6b2b767dc981921b2f7d654654599511fc563e6c7c8fc72c893abea8490e2ae3b5c744e55451b3fa591279ec9cd1396259479e9a03139a5144757995b1e3a3cf436586bd13ae0c248dd972113a635c44e589650f32524460c8df71b965f6c3038bcd2b122f7c5f48c2d139258d483293b91ec64d9c6a489332d9e65eca7193a9127a4e4cac68b4f1a664c24c9e8b61328a68bab90c9cd1396259479e995b28a21b2cd018fe2b3435cbc2059673ace6496a8ddc9c9139a272c5e6958917be2fa4cad8f3d0d7a30b460c945113ae0c246fb86cb1b963c74bed8eaf12ca) (q (ReplayFast.packedGroup 6 0x4c7c9408fb52752665c3f191c5131614c49ad89371f423e0ca849965225d4a066a497d52dba0e5c6998dcb2ef22f2caaa9a0131aa5a5cb858ce3099e5d3415082ad1fb20fd40838fe5324e460cb4498c922863a5c0d584671d5a47340ac822d25024d0c74783e6afab5f547e2842713a233842678dcb24be33dc9ad98db225e01349525965ab3216bac85c2f92b1a4c5499d903929c62d3cab38f6907ba0f6c5b090451d8e309c98e83d30f02441c2b4989907920ecc1c394f32e1e4ea4b308c59229a369c6d988ff1bee35c4a4e842732165cbc4ab959b32ca27446718dcb2ef23f9478a8d3320962f2c7389555184630f490593952b0a399c3c0887b10f2533449893c71fbe3cecbfd906c9ccf35247338d5f2e1667acc6a91933401399e41e883f2b9d5fee8f19244b2171e04c4c93a918b2559c5a7914d1b4e36cc6fb990b21ae46746a4917d1302212441f884b2466196460c974d1abe34cc5e590d11842338caaa8c3d2416412cbfd939531aa56146e5970ab21753342f287810a9e6264c85919d10865c3c9d454cd8f02153cc4c906509864b742d993a92466573c4238841217148ce424884321715c1e4c097069ed335c47b4923328ae2f2c1d982f929c6441cb6e83872b1a2d3c2b494f3299a1e04c4c970f28ae2f2cac4933b2072309c98e95670f020e341cb94f31a6615a417c84272e7a37dc9fe96851cce43b49d689cd185a36cc6d3846722fa643c61d914d290e52c486b93b91b9650b41fd83f1098631641ff82ad29d643749ca97f519c630645b0914b30b24c7cac295551a924134bcc9906abb72734b1a95da9f17153c3c090dd311d48ce6fb8d71084e0ecc17c94e3220e0e1cac6856929e61e0473393ad27fa5a14876917d08b627346d98d3324654f7e4e887d924b64a749ef86551f163e444f14f699ed20c242138e669ed30c24a7191070ad21e04c4c83b3070e53ccb8795232ace2d3ca4e91b1084e521c6d3958d262a4cec81c973d1bee35c49fe968521da4eb44e68c2d1b6645f422d879b1a6648cc90e945717965334613931d187652c486b8f691b9650b41fd83f118b2491415680ff272a58d46718b61263e56142619555264e4374bfd910b229633dcac550d7a7522454c2f90d6a4671e04c4c970f2a46559c5a783b3084e521c6d39315267640e4b9e89d119c21f64a1984cf2466497c60c8f5322f24584612997719ee5c4c8a58fc52c0249546e58f71009a2d841a192a5208a35248028ec71841667eaac8fb0b217617cc8585e9127e2452c85c54f311e3ed4261970f20ca2104c85588f8f02623acbbc79b0f02153ca169244ae0f255cb835a3193a223344ab91e522695fc623997f0aeb716a48ae992ab0a33f4cb4e58c78b5a29a42d3549da93a275ab63c7812d8d450e8a181ad1fb25d32b2ac10307f95d560a78fb29ea717a44868f530cd547964e887ff23c9646e990991aa93f209ca2e5737b2463ecab81d7032e6d54de0ec9550b1af27340c3812b025a41b2cb4d21d19ee44bc681996931ae3464c128cf71b4e652467f8d3d1aae4cd4b2395369e87040c7a193b4aa7b505c1cc8388aeb303acbac5789a26e56ba74dc56729d53d567f2946aa9d71af43cd93b4b1674194c5958578d7a458e3cd92449e2b041c78a548fa91e27429b8cfdf0d163ffaa9ac1ed03d23ecad11d16707f93b1ea669345aa7264d27cccf9901fe44f2810cdcb23913e8e41189e2a3271e044c085ed20de146cbe94f0b89924b7478592b8a7cb4f948a885172c6d3e7e96092c514fe2732bd0c46522e94bbe0be92eea93b109ca4e8e671d3a0f2418095749ccf11641e4854f0f024eb6c0b924d139a1e6cc2e550593025412ccec4c32771527617c949c9e3717a449f8912a38b14c483987e313162212a4ed49d238a153c3c09415084e0ecc78d999d11fe573c8be897512f643444e6879b278e4eb4c878e672b3625440818fe52486266c45f88b12a124b742618fb1256a401cb4397a09ccf4714a4e96851e365054213999d11fe573c8be90d1139a4f1c9d6990f07ba3a7c9e0854f0f0262648ce85e91f6a399c9e3879b0a9e1e040bb938b1fda22fc45c862d2c523e7a733ce67115e464a733c4270a9e1e04c4c83b327823c6ca0a95cf22fa462ccf7919d0bd23b5c6a48fb52faa3f148a588d121a227349e393ad321e3f2c6168b4f2b1a4c5499d89811832309461d9039263a559c6fb8e671b965de45e594cd29623e8c7e2919d282a573c4bd8975130245f418c82a520420fd413a8103268a3b1a7d1c3892cc22d8462c8fa32aaa4e5402697fb209a4c7c95298d52f7e5a5c67693272e96608499796529ccf3c6c8ce94152b9e45f486889cd0a9e1e6caca878131324f042f48fb5278e3c6c1d994151cce0e24b309a23321e54d2b43d5992b45464eb1493db1f62130c8d2859d25b9594e6d3994933e235546b49339335e3bc46b2920d1aa2656469e974d10ae34ca9d6c8d11fc621249d64fcb93a244dca1c4fa38a9e1e04c4c93c10bd23ed49e3879b1e36688cc8795358f02153cd1183b311a2109cb00979f26b6401c95888532172130c31f8fb1248622fc95a5a23917220bc41893db24853e7ec878fb0b33b0ecc2a78781282a521c9fe89cd0f366174d1695cf11f650b41f883fb1fca49149219635117e46d4cce91a4ad0b0f4cc2151c5a93a) (ReplayFast.packedGroup 6 0x3c5492191e314fe1e8484189cd31ae41b423780831fbe4fd4a06906703a6075c7da9057251a66fc32889312faa4b7276bd88b21ae45f476b918ab23b0be4c8e93270a9e109cb9e87810f3650b492157d5930654229e0c54f0f024f048988386ac632554b185143a2ce4ff2a4ed1a5293a0f6c1ee913ea93b4694a4e83b305f20e641c498cb013255d27afc73b1f6944fe1d982f92a79548e2f288fd121d5c964b09724a84b391c7259424aa6b0b341699534a74f1e6c9d3542587ba55d28d2c9d7234a2d3cac69315267640e44e8854f28663064612931d0f02237c4ab87d9099e497ca1296a12a46559c89f932719c2369c213938b07663d7c47f83d307b60f746d98df721ae4ea478d917d233a623c8b0902f0bca3f14b00925522863f2c0268b6122a635c488382f9208a2734616966123163b1c62c83431842412cbea4f5fa34a4c9c2a7938b1ebe27444ab87d911be133c92f8781084e5cf4c0c8f53296e623c4e690c71ef13d7e2a789d111be1e04267913f12ae1f647af923327b63d4cc4790eb2b9e23fca5b92e3139952de2a78781264e1e6ca1692429e17032c7d955bd988631148df92a503ce0b6cade51a593ae0ecc17c91a507b60f74a0b95151e1652dc4e887d9264e159c9c596911e16159c1d982f9234a0f6c1ee94172a2a23fc4e887d912ae3c6ca5b88cd0f364f1c9ef91a5278e1e6c9938f0b0ace4e2c17c83b307b60f74a0b8389073a0e3c4e88957296e23fca8a9731119a45f44bd918b08ce61cc4579137307a58247dc8103082e459c8e3901eb0e74f1c3cd93270ace4e2c47f89d112ae23343ec91e5084e513494e88c530e623c40279624a7bf573c7d3949b278a4ea445791371e225442b48c3db07ba505c1d98427139a4dd4b488f1522ce478c0279525337609ec929538b82ee4e2a8d2c9d7293a0be4c658f0b234a52dc2b3949d05f2632c213973d13a2255c46687d923ca4c9c3cd942d2aea60f49218fb9115e23c447487830eee4ee49ef51a5939a4dd4aba54b793a2255c46687d923ca20c49dc94b6b247179489b4f0bb23e275a9d3c6cd27e568c6a0b837eab7f41b44f080cb03b6415aca3d4c52e763ed2c45c5e9127e46727cdc23f3321518e1199462a96f275c18489d10fb252daa9ad5351f353f6eb148fb0b1db09ec92a5273a4e63e9ace9d92d33a663b47ed92a52f7d6126413897511165fb28b8c8fb22e14c9e99389d69ed31a8c932532785f24c9c1e483d307b623fc7b488b9115222fc535899b133252742139849264e0f741ed988b12ae27441d9953cb1174c9c1ee83db282e0f2447f8f69117222a445888bf14d6109c1d9953d2a2a2744a2687d9291e3c6c7d3917d21a227349e389d10fb23c6c8f2879b31165654ca395bf34625804b1a93a722c161263c0964927ca5de4c24972f14da566c4ab89511fca3c541d98fb90f0229ac78588bf2c9222e445488b113362664b8799232e1e1e049f293c7234a3ec43e892b52b9e401c4ba92532a125a1ac91c9cd08de020c0c39689231650348338fb51f86648cb8787811e164f94b2f837703324a2ac91d92320ae49ac901837709a25af49455849879223fc21383b32d755af67ec90b8a34b130c8d290e72d7a5424803898512ea24c48339848acbf1e04b2f926b21ce4ae416a85b72a12665c8f7897513063d447e656bba33a17942f496490f026264b8790d71f6a45f4542962921a22734c8793db1f62130c8d290b92d765af442982d5200e4ac2a26d44d13a14c9e7b488b9115222fc535899b1332109cb9e932707f655b41f880eb2ee25a943c096ff2766101cc8599692aea3ee49c489cd0766109cb9e80eb0f025bfcbb8970f0f366174b4290ed287e6064ca799ef08ce435c9dc84c32bf246948738f8b21724ae492e95992d761f5c7b58fd92aa23e6caad81532ac6225c748950924fe3e147ef941cb2d3109c1f89771293a632ab7fc9d12e9a133cafe851721ba460ca7a96fe9e93649ccee56a59ed2109c1f8977101fe55b499388b9115222fca4e83b331964cac9c494172a7a2734a8a89d10f361f64876992725de67bcb5298191fa63d247d3564993a2237cb2489d0a64f5cbc1fd590b884e3c2c07583f09ed335c42138df71ed20f4c1e483db07ba0ecc17c94e3220e56345a785692cc22d8498a956718b2411499d8ec72072309c98e990b12ae566c4e88ce31b965de478a921d2dba412c5e58d332aaa308c61e920b272a5614993910b32d23da4c85895713a25b7469983db07ba441cb308c5905f2563498a933b2072538c5a7956716c241147638c27263a338c825921d084e5de45e59555184630f490593952b0a4c9c885959b1e2a39bc7388dcb0f0215a4c4c83d31bee35c490c979924320f241e9914d1b4e36cc1ee83db2326680467b958aaf332734617846f2f32462ca0698d519d644acba598252662603469e992d23965efc826819b183165a66a4996919c627443c0989907920f4c8a68da71b66109c8c99a0131aa5c2cc6f9352b2d3273461798d7186e65a2c85d90b05f2563498a933b2072538c5a795671ed20f741ed8b61208a3b1c613931d07a61e04883856931320f241d9838729e65c3c9d4966118b245346d38db311fe37dc6b8842721ae46748be8a85130225d47c9902f0bd230648a58fb521a230847e289cd185a30f4905879b272a)))) (q (q (ReplayFast.packedGroup 6 0x275a7ffd1f11ffe51eabd5c9d3212a27ec92a589bb01e272cc4d83db13ad626ea1689d2a57b55ec1f8580fb01e0dec95e88b5117e626cbd5980f013e274c05080a3115e0dec453856b0a22145c4eb944121da5934c478f6711fa4ee4546946131ae137477a942d13a25c6c9f487a52d62568c4b08963124a4164d1a98b922f654243eb8f79314d623e8d294d92f56274c457942d311e137477d90710f4a11bc4e652bda88227529f4c46f1399623e8d294d9311e5cbcbcc905927d255ec9148fbd14ae3ec430192bcb11f4694a6c90d7311655c4c4c84c9311e478cae891e9249255f4abd92651f7a445abd5c17713ad62f6a2089d4b1370dec8be980f31364932c01c957202257f478d9178b01f0284051916713ad68d63c69258a25327541349128b1a363444e9587793a603ac21383f0aecf0974bb34f419e8261dac68c427285a0fc44e780eb2c5a2722897c29b24a9456e4e989d11c9a393c169915b1cc244ba925d5d10f02492ac61c3c928794016ae8955eb2ef1b6c36c97e8b20f3bac9d654eba82a4ada7f0cd5f297e3f829d6d1791f6a149c2d6518789ba158c8c359eb81d62722bfdc261256d5f9ebf380c103513ceea868fb4a4af294c92b54cd8286054c7fc4e679f664dec0ab8ff8a4cf102c93358db9f6a4584c5d4f0b9cb247c40268f0a9fff47c47318ffea4ff490c53e9240a6e34dc450a927e9d1f255c4e493e72f314d0e3be858b0b1a132c28a93a8b2cb01dc735c35925253b1e76396da9cf739ec73592909f0727243c08625235d4d6e4e4862524c146368c689ccaf4311a4bd0528181fe0f741f84f9388060f249cf5679acf23ebacb5c9d705f265aa80ac9d307664052b85d0572a6a01dcc82580d939a520c35e93aeab1703ac1fa5799ae5e0fca7c2d17d302d3a464e7854f2619558ec9a92312db53e2e07a8635139d4fa69f483f2b29f2f7c4e589c9179648c4c945685b3de4b2ac2ec7cf2b8d5df68fc977cb2d3511c4e4590b91ae5432b7fc9d3083e09fc92956a5b30e6352bb8d56b2b4d5af610e81e7035d480e7ec8079213d597eb5094d8b03f58b44e951f7a3ee607abe6c9d10816393472797cca59b4b347d956c184425b02afbc3692bed546e7548ea12a355a1e05980b524f55896a268fb4b2c7274495b92891fb2658a9fcc0eb27f2272abacc4272eb1407e4e787750f224aba8e3c9cf27da4bb2bb1c9cb01d6109cbb15079a3de41e2801c21b03613dee7b68f7b1261646ec8d8817200559a61ed91b0aaff55fcb3455ed93aa57b494a4ec7a62a272c5f08be91d8d52c66109579187a52c2b04c51b11a21632811c30b204560f62a9837cada72384b695987ab1a4c545f499351846473ccc392feb3174fb4cc557d59b8a4724bea5873899e255c33552478d8e491ab98cfd323114f7ea8496c8ae233c7c7929572b2832254ca0889d2e215a46075841b21d710041fa523388360fd2c86c517321a1632a5bcf21275d65c697e9970ab0f30bcac35277a4ee2722ae1c06d2b853d4e7ef91f0afab4c4c9888eb6aeab148c92353cf93aa20c49e758bfb04a4cc4c5f54d19c82416c038928aab4f2fcc5fa95a7139248c44e594d12ea9601684295deaa5754ac4e45763828a013472c5497939e5984a4b9762b1e330644e68c2f225663c297fd58d262a2fa4c9a9309225a680460c92fd25fe601497d5531881654c2cdfd7db02ee4fcab29c4cd25715aee9f3840b07f9646ea4188192005482e4e889572ce558b6b1689d6a327237c2678586ae7f040c1fa546da10663b4a3658d7a26e5daab63c5112e993e8e40f8fa2a80b1e74a0255c38186570aaded7f505ae56f2b16d62d2d8e51aa993d95926a95b1e07f810720c258b4b639326b097209cc2556c788b25f6c1e4924ca64f58b49938f552d8e1e6cbe889cca45b0edc234922c9d4744bc7519252af031e04bc051558aba4e929e0d00724a54dc68f19370a7af1f449eb51a58fae5ed29c5c3af071158b6b1689d69daf45e4b1b52e9a80e4ba2c8ec2f7319563b616698eca93b05c4616562dac5a0f6c47f9327293a647476b938b0f0262648d2842707660be49e09155234a52741d982f9278258b447f87811dae626421398d71fca566c86b973f185a2d8467b91a5243a52745a7958d262a4cec3c0991d1dae6264b16919318323094ab390451d8e308461e920b20724c7421398df31c230dc626976f263e4ca49a98d4911fe0f6c1ee83d31b66646c46893c707660be49e093a91bee635c7f2862d0c4a566c7f18dcb2ef22f8486b919d321e5aec5e597f70c6e18fc89b904d17ea162467192fb2602215cac28ceb1a665d2c8369652a2ab2734237973f21ae566c0818fe51e2a490c04191e331be4552836d10b265d635e993949d1dae4e2c17c98c9234a1e04c4c962d11fe0f6c1ee879b07664f04213924302065984acd838921ae0e348be918b08ce0fd48ba823304160822c8dd58d262a4cec81c8c19184a4c743cd82f9076645346d39327084e35c488396dd070e59846998b6118b2490c8228df71fca1894763959b07ea372c5f08c2131160ab4bfb8c3d2416452c6719a01323558b69938ed7084e5cf43c082f927fa50bcb1689cc9daf15a42ae9106b23b4c9ca4e87812c624694213854f31324e2c1d982f92782647447f83d307b64ea476b89512b3629b40818fe5274a) (q (ReplayFast.packedGroup 6 0x2724c3b89cb116a273c89d90d933153d069fe89ccaf932744793840b2e3227341f993e724021e7484c8fb933764774ab890c722b25f247a090df1ec23d9c49b94bd21413d064e59571293645642bc85a909ba3ec47a099c6b3ab626c4e78f1b139222fc1bd88b51f7a6754c4d8f1b06f615ac78f93fd139967564e8987713964ff44e6913b21b2662ab4ec3f114320fea78fc9c9117e3c9a9bfd37f13913c9e4e797df0816272c1fd83f32dda47e4cdd9368a3bb5f6c8be924cb1373c6c4e488bf115e0dec45a856b2e822744c4d80f507e25d044e889d3083e47e43ff979930ee272ca7388af114e477479389d30ffe22bc7e98f1f1e2244dc9dc86032d3a14c4d0f89cd23c61e740c191e8ad3b5a7423799ef139a24d43d299d49e4f438c79385770b6a4ea4c5e91372772180c87d96f51f6a67bc8d493a6a3bb22d48ee589bacc23eecc6b98bd23b94e9e2f196e6b17b1444c5e51dd82ee477278dcf1b0142028c4eb9167274e229cc4d837b116a5ee4995963723ba2742995cf1b0142028c4eb93a71c964caa8eed24d288245f49e2532ba2ce4cac4e957b99e3605dc4eb5637a82a09848ac817734594e9e9d3917d1e365984050957b013e229cc4d856b2c6e16e42d985b5014622fc457837b116a0de4bdc89d722ce47741f897992d4647e4d1a99ef08d64ea4c368f67253245f4bcc83f123f2229cb1b85b50b664ea4c368f670b7240bc8d5917d114e22d4a1f905f22f217fc9fe89cca35750748d59179200e0fcc08a902f114e22fc8be9799346a0fc48fc89d7115e22d4a1f93c513a256b44e69251139650944e95299a5323f7ca0e90072b5a2734a1f93c522b2417c4e8890522f2469c92889cb284a274a928d4d90f4a3fe4946925128c243c4a998f17256616944e9959905aa4252c68c78126b561b648a986d12695ee61f197b8af03258ca8450b587e250b485a96f4a74f3c6c05080a306f6275c8b391dd24995feebfd89d49e373c6c4eb59899b4e662278dcf1b139a273cc4d837b114e0ddc2b593a71fca189453b89cb2f02427cb1b98d1310616244e884d10c8e19149d98f5d11fe653ca0893a922fa244c8ce941513aa658c95b929124d20fac7368eb522ce397c72c8e7b02965e848694f5d939e4e9c31289cb2e7a109c4e95781939e4e9c31289cb013a02648b3973d084e274a9d3c9cf3136229c2b593a72f2e027404c91671e3627341bd93fcaf2f1e04c4153a78ad6229cc4d93a7329e3c6c4e6837b08de43b2cddd7db33de4b2aca7c3db07ba505c2d99636a74f274c78d89cd139e22fc1bd93a7329e58b44ea99bb06f65e5c4e788ff27525e04ae797db22fa443acddc45b302d653e45f994f13954e9e78d89cf313622fc45383770ad650549d39415013a02648b399bb284a4caacddc9cb139e22fc3c09098a74f427cbc0878113a25f6c921858909a249a416982cd274e478ccdd53a7b29e272a78dc9cf117e15ac78d89cf313622fc453856b1fca189453b89cb274e3ef47ae8f6713a63d54213959b13ae5094a0b963731a216ccc4192aca74f273c2b593a727b53c6e3c0962ea2733f0c89c50a98bd23fe2c07c97512f6278ac68c63d0c7e1622c4dc8bf313663444e5994f939e18943c09098b0cb6194ca752ada752244ac68c8bf31366344bed92ad139e603c21389d2b01f5cf4bc058d1a55a6344a1f89d4a55b4ab4371980ea55b626c4e7980f0ef615ac45f92ad1fca23fc453850f0a2a42a47de8f5d13a6109c7aa83f52e5e17b44eb8913284a505c78d893d2c9a4ea2c07d89b139e22fcc0786250f024262c07d80f1d2e15acc4d88bf2fb64fcc8f189cf1fb20dec1bc837727413a5ec07989b139e3f641bd837906ee15ac74b95d51f7a3d743fe941713a2274c213962d28f64a4c95b91292fee39bc78a8faf07ea397cb1c57f799c631645a7958d1d8e2d845f095672fee6804c6a8ceb18324c5499d8c2529624e54ac2974b139e274cb168d3513a2652469e88ff117e22bc45398f107a6275ac78cea913a2274c21389cf0f02372c81798f12c5e1e6c7f283f52b360a6c4898f1b21fa24f4acc917ab1e345346d989cf13a658b469a8cf713a2487462c8ce3183240ecac693152676309498e904b2652442c6d38781084e40bcc789959223a27344e789d32c5a2754213972f2b36456c7f291532486478c8469084a23b244c78d893d22f2439c26493a9223a3cac8f18d5f317e637ccdd8df4abab626c4e795d513ae116c4ea962d13a55756c07989b139e3f6445f837b06f20ddcaea8a7727b63ee478996a913a6109cb1689d5256e3a7c7d78e5f32ca3e62aeac56b117e626caea89cd06f643429d0ce7113a658b44ea93a1256e3a7c78a8faf1cbe659489e564da2f213248734e9793a6603c47f989b139e3f6445f837b06f20ddc2b584272c5a2754a3d81ab1d2e06b494992b70f0239fca0a8e9f1d52505c4eb918b21fe6844cf7964d1ffe50543ff87fd0556600c1fa90db22a93ffe7ff83ed1fca456c8bb915313993ffe4e984271ffe3b2c0db92e7048a5de41fa902d080e4732b26d89b139e22fc453856b13a21ffc3fe84cf2bfa255cc01925f1e36436c8bc96a9274a59347bd55d5939e1e04b174fff9ffe5754742564d9fbe3ffaa3dd3a113a9603e4e9942513ad66266a4936329966622c4dc9d331365984c0789cb284a) (ReplayFast.packedGroup 6 0x68b44eb86cd03fa50b48928f792f16272abc1c56903f64164aa5875513aa027c3a497830ad207ec82c954b13aa027c3e897651cde41ccc0c955aaf0758d49a898192d7d4d468bc984d1dde4b72bb2d8192d7d4bee82c81fb13ae116cb1056118f963ed27a3c9cd0f3614c47a3554b93a6552c4e6905903fa1e6c298898b0bfe3d1c960875d1ea240641f858a7939617f4cd15563a7725b9ab33c45f2ccd41f683e89d6a7a703349e950c58bf24312c14d8111395552e82c89d703f6552c2379102aa97274c82c81fd07e65cbca7381fb13aa552cc1489d111be1f6460c8df72ac635c41bd8827236a68b48ac945b0a224ee2ab1c9d320b207f41f9954b16c2558c61789d520b207f41f9982913a2275482c81fb0fb26064c535563813e2d3cab39043262a275490c8d3313a644ac82c94e703fa4114ab19611285a4bec20f83f0b0535cbc205953331a2272ac53d87d20b207f41f9972f29ce516c7bcc1fd285a0fc48fc9a032771552e4ea877d1302552c4e8981d0fb25e32aa5d72f081654cc9ad89cab1a363444e452fba076410c98a933b184a4c7461d8c512ede4c7c6e58cf71dda3ba46d389cb17be619481f904d25f65a5c68193232a96442cc1293312c8e66bcb368d691aae34f4c75930117962f34b8d87810bd2189434f987313a141664eb83db07ba59829f4d72f1ff14ab67d891372559623e7db95909d0b17a4c394e6f8b6a3b943aa87491cde6132cdac51733693dee234842b247d5336a6696e313c205647fc5269859a49a28e6c98b2bb55fee4ea807908b65fea816c5b911d616aa973c91714de244a8bbc4272b3545563ce9488a6074c0c89592fab0075cbca0f942113a13ffea6092fea173133c85c4f9993aa4214af654e7a9ce0f2c1e69660ad531454bf457f793924f6caabc9570bda555ab1bd3ab1e155f76201842707f96026c5e9808b23b0994c8e55ab876656aaa73d4e713aa07ecbee54378a1e50da92ec4cf24b966d62d9888d336939be77e92dca9cf027c0fe81fb0ad207cc1f9979929ce100c4e489d10f025d344e98e6f13963f644e489d12c6e133c3c097f707c606aac5fc3b3070d42368fc969cae7b5c644e5842728ae5cf44e458618996134c7da986128015216b4e948507e139ae4ea80751cd5456e8ae85a91e1a3ed2976c9cf2e324bb2a6ac9c90816050496c57d59b6e4cfcbea526984ce49a2bf3c3552fce42128cdd19b29aa466288ed49b2246225c7da58cb84c6632ab1dc7992c7544162359104b1e3649c1ed90ecae9703e4a785a01a58e3c8c9035639a20266ec9604e6f820651aabfbd02f0186429a9a5d9ef269544a604f80a52865464ea19878b0a3629948c953d5898e482a835c40320d55c0e4ad9702a9ef272426794f69db33b6489b93d4a8f7272c26d86a320e148b611c8423245942c604d80392afd47c64e591f113f642c2aeac53111de1e6c2b385aab07f5314c1f95a6aa7f05dca9f558b922e573cb97958b13914e864e480eb2b9142768f1879921393a5e4e699ef0c0e550ab26d72f07e54ab6b03985c9eab27344c597e0af4345f49644e7b883610944f04eb5b03a2742cb1c9d1119a59caca7c2ef1f093d767e9853124e154ceb16945713914946878928cabe73f7c30395f2a35744546b2529985ca54529eac62d27a9683e4eb9a0f23155f964eb83c92fc961b6cf7846b28395a7e107969eb46b1e64893525991be25ec4a9878724b158de2a79432a6575de4bdcd62d139146a61eb83f0a1f7275c1e99842a4af274492b929cb17b1644bf48f1faf7a2742ce3c3b5247d4ede23193b6a14311bc8c8556591a2144476b5865ab1a6192aaad5552aca2722ceed9dd13ad5b56b6a9415251152f689594a113993d9e26787810b253b1e2a888ef21c5502e7d884dd28153b8689b9987a9c6274aa7cd5d10efa3cca7f3cfe717e64cecac48bcd1796287c5fa546da8da274ab2cc6c52cb160ce1e99832a0f341e44ea5273a4e62752c8cc1813231415682a89d6b1b7636c4e84f0b9e16272acb8d97125fd39764ea88df1cb9523ea4794f8a06b40d4cc3557f9c8a55fab52d0352d49662ecc589ceb3a7674c4e94f499e92275ab65ceed2d9564bec9789d0affb5ff44eb50058f024012cb2d96513a953460be94d0b0bb23ecc2e58edb1da274aa02c54f2809424e84989d6b017602c4e75911b222273ac6fd8df13a55b463d096d0b1ef63dc4eb5a11b422275ab47d68f13ad433686689d6b35366a44ea5a09b412275ac4fc963313d682e3cd9a0ab3e73baccf959e388b6678abf6d7ed13a9440e4eb9103259549fe93f89ceacd30bfcb345849b09227529e0d0f5278158beb1789ceac631e34b1859818e7a6602c3ec82b30f94dbe415936e9dbb3b7477052eba9e64baa7f0cfe11ab9558eab18ec69ec301dcaf64f419ca23934ad34e539cae394cad359858b6e6612793d0852f6567d6cfa89d49ccb495473292529ce339b47389904b3ab67544eb57c99aaa4cbccc4589ba7523ed43f195d6b3ab3c6ccea89cd3136273c4e488bf06f615acbe498771e4e272c30389d10ffa44eccc590ed33de5502cead9d5218e2752baac5092ea9675678d89c933aa5cac4e957c99e362724b9589d2b3ab6754c4d89cf1e36272445f88af06f6229c45a856b2d3a61dc8fc993713965054be4989b06f63d043fe88bf1e36))) (q (ReplayFast.packedGroup 6 0x483e4cc991e9d4f5f6c39595070a4a19bc33b99110306440275ac9c901d64df4c2389d2a93b3144a4e8c3aac47588c17497af1d694dfe17496233039611e21383f0b00b05c44e65a75ab1a4c22b65c77d0a362604b6557af88160fcad39c55d327569be4749482b2531a243388bdf17ea64a29bed37d208e6364ac6994aadb3679cb034e5f93aa3f8cc0e537dafb64df40b89428a6fb4df472f8b6120865b6cc6c96d934f6159c3ce9a6f219e05c41e489c901f265b401b8b61087a10ec21f88ff179a5f6c73593b108165cbc4e88191032a064c93e94cf34e6394472b97af21ea69d497387d930095ebe5b090431f8a40fc896930913a65bf40278bdeb4e7410c7db8bcd139240fc896930917be05149bd8141024e544c0549a732f5e60728dfcfe3326d6016c0289d4a99f1f5449e92e6a6fb272472f8b6120865b6cc6c996d006e5b64d3d85670f3a2f34827843d087e5f6c60c817702e208846108c59139a30b4a1498d501f230dc9be9945189a39447e293091886533c8df8bdf031e136c93e812722f643d4b7e537dadb630640b88c21185a4df461b818d308d5b66b6c8e5f26fe441c4e956d9b1b25b6c5b09042ae735ce4c6a4e5f87b6649a750c17702e2528c4e651bf983205dc0b88c2118b227346168c3731aa63846265a6f9d3e649cac689c901f20f24d379415087a10fc47f96db31b2652cd3d817718b263548df996d006e05c44e68ea1329627343cc89c9006e03e4a0a88ff2fb615a472f80a72db20facb978ea7241e4df2b6ccbcd209e27241fa8e6b24f65b64ca24ea1aa26566475089c901f227343cc80372fb6433c735840b2e5e27443fe95e9241d3a86110937d1d423aa4a8d951d23114df66168bcd209e5b6c4e48c19328a30849848c3717be4df4626520fa7624c3497388ad34e939ae0c88193247148168a89342a37f4dfca0a91bea6ff0274cb651bf887e0df44e480f932da00dc8df89d2b4f705dc4e75a6f87a605dc74f8b6120865b6cc9398d932da652c5e6904f34de10f421f89c9139e3164c6a9a7b087e10ec21e8b6120865b6cca5996d02e2272407489cf0f3a00dca0a88ff2fb630b4a149a7926fe0f84902840b2e5e08849be8c4d186e308460c93b125ce064c9d4927d1e1252649bd936b1cd54dfe61689c926fe306496c8c2126f630dcab58c4cb4f72f7c984912d17e62fd4d3d854f0f3a3954d3c920f2886546c9025a7bb1ba569c21e843f11fe5f6c49e9a7b2fb605c4a145a7baea6401c0b889cd328a3d643389910a6fb2724621956b031e4df2b0fc8272c3d69e67508ea906a14dfe0c9819126fd69de5f49934b4df69bc5b09042b4df3a7cd37941513925b6cc6c817702fa649c62c98d532da00dc9f391bf13a565feb72997f1f6146febed994b02e20f244e48221139a1e6487a88ff323e0eec1d88567237e064c9d8923934ea5cbc97351bf985a2f3482796db13923064ca28c21261230dc5ef8c4d084e310c62291bf07ea079c8b25a75aae24ea2d39cfe31cd569c69ca817718b15b6609496d8b1b305dc0b88c5931b169be0bb89ceb4db275c177918ab4d723fc1e995d6ab7756ec4e75a69a3f25212796c06f25154a0e72b8e5125053c8e7918f2d21c565a63129968a1e745e48795a67846208e44f05a6591fe56b2a9dc8fb2a75698e8fc977ab4c305a435389c8b4bf273c3ce9126b4bb275c9c39068b4b727544139122aabb55745ef92fcaf4b1f7c3e597a4b4b330ec6284e7fa2f265da877c9d705d243ba8ecc7a523b139d673a8e7f0699695eb1a9a00b4ab3cf49295a4b93ae692c1ee83db2cc1692e4eb9a4b03fa07ec2b4954b05f22734965879d0c0e53f4cf795712a824ea485a8f7913a542d685a89d2b4a74f3cc0d58e7a772639ac1fd73b307d3c9e1728f26b4a32754174845b2bd9693e8b3942cb1db0eccc765a4d983244ac98050e1b3de2474493910321c2245ad25c9d71396028c0509167285a274ad24c51b0b2549664cc9258b48f0a7c9475a459062643ad21d9ef32f966266aa99889fff2f844e589c9179a3ffad20d1792d5168fe2139778b47b3cf44ea5a37a9fa40a69d48f58a50742141339282ac1711acb055105a20a275ad1dc9d72b5a4b2c4e6860730d95bce4eb82f92df6686acf4d3a9325667a27c6cf8d13ad5a164eb95ad147a440a9ccc27d273168e6065814123e1436641890d8aa9741a44eb5059b0da4b2a7fac7ff1fe94bee97d89d7139a41640fd9068a4eb1f8c7be97b120193a267448e8b24e95aa63be96a8a5f74bec4ea954b20b207ec2b480a330fa14c4d1c968513a65bcc8bc96c9303268ec81496f3076668dc4eb879b1f7641dc1c394f330b25224a1689caa0533ec44339028b4771374a1689caade76064b5f56858f366134c0c96beb4731e6c97d89d530fa552c82c94e703fa07ec2b4882d345a68e497d89d5105a41640fd96850f3661f40fe81f70ad25664b799059285a274ab79c9cb09ba274c8328e6f1ef25bccb7d941d10e66702d1cd84d13a60fcc7bc972f30bd5d963ea9256a4bb49744e4582da3f2109c49789cb0fc64fb4c1652fba5f65d94a1489cb20b250b44e95a37a2f25752737c41f07e15d960fd905913ae11bc88153519f6a51942948724af0743d447796b4a5f715a4aa587550e924bec4ea809f0d965e0c832935103f641644e9882d2d0a) (q (ReplayFast.packedGroup 6 0x6ae6acc90acb56f1e04893557788d655da7f8c88b342a3fc2cd1c9cb0c66668ad5ac8ef2b2949962f48f5124c96aceca28208b5634e5496e5aaf9dde658ad56d40b2af15e3e4e7863331614d3e2368171269d53de3c594f69e6369d4c7f4f299e523cc4bc7529d8fb2233494e5aab985a63fad54c9cd0f32481aa40c40b290148864e884cf11ae4882d53c9cd185e44ac61b98fab54b649cbc95aa3a19e397a821d043326a608cb8699bcb54302648b35323b51a2fa4c1196ad179a66f2c6cd78d13a9520e8279903179a48c4a418bcaaf1b1f644c0978d303940ee81d98d8b51f4124a05931d2af26a3ac30d861139160b620f982cb47368e44e55045b51a4112c12cd1b304967c668d99f0b043346cc105697ad2e4c8ad4fd6971a095616ac29322b53b5614682576f989e5dbac6acc4f31a93f9e7f38c24b5373f9c61350399fce40e299dd33b1849502e99d8c26a0934cec81c5555aaaa4122826d5552099413eaaa8c22ab1b56348275315ab1a4c52821d043209d4c0eb9791f907f55e96bd28fb09ec33d844ea5035a06a4c0a7a1c1091e855d263629748a23b44744ea563bac76273aab2c5612ac95ffebff89ceb1e363c44eb56e5adca502acb8d03532e13b668b389d6b50b6a144e7588db11a2752d37da6f139d4e9e47e93a6b08b03c4c225069a0d2275ad39da73139d3e6e2158f9aabe325f4af85793af26275a76dcedb1db13a5e2378e96b533275c23781870602462ad4bd59923c616a2d4ad1e31fa616ba941c27b2505431647e90c4a7a705b49e95171905245c2d49d4372559581e477960711896a467f595e0b0bb1ff441a985cb1b34c74c6c5119842e4462d47d3952ed96366c6c976cb51b410c98a5a8b939a30b490d9a58b5131caccda5a87a67640e4613931ca7330b9c9cc59ebac5a67aac89d91302b60574ca15a858c624802ac3d2fd2b0d4c262059308a9a3391ca6853719396478c7ef9370af73189431a9445139150f6a1e97b8ab8b01e422d817b2b89561e78e9586ab87392472099272b8548fe212923eb5075364b9456c5a6ae5b12d40c9cf27da6442d3fd39f07f64fac8fc9490b11b2604c465a7da82a1f64c0354cb9a92532ad37c56734bd54ee4c0953aa49f493c5359244a35734d44ea9357235566ce26e879d289d598e47f83f0ad43133cb504f8f939a1af43cd93b0aeff3f941fa5483a982272abd0d45b1f4d44064eb82f92591588e4eb82f9231540767238e4120ba4072852ce4b1c86391c4eb916734b94d3e22d83d30899609ec138cf7269d5feebfd89d4b2d35efca47cf412e766382a15c9d52ff6649aba4c6312e9147ee8fd942aaf5f58b44e5592991de4762bc3c98b2f0d3a863ea92b111320d6c4ea520f8f9e3ec29d3c93f274d4be66d38da925f13f3e22f822307263f3a753c0eb28d544b6ca290f8afbb040cbee560b87a6582ac22c3dd308958f64e7855d2c7948be9179444b00b1574ae9560b82ee582aaf3c91b2bcd542ea85858e9d6b179c9e4596d92ae622a93dd9ef2205398e7ec806d0b195f8639c81d713994f5e6ae88951abd582e174960aa0ab0c2492659af9b96275c0b88df720fe66bc1e490549ef341ccaad52dd99ee274c9919329315a5612b79c1692ad15f56afa97d4a127116484958638f3a266c4c39862a1d71064875586392c6618ad25c9d5349664dabfdc3a52ff555fe7d780372afd54fea9f89cea53f136c94f5a4ba82a4562a73c7ff27e1484e4e8804108160e64909511981ea4462984d3e707e95ab64e58bdf246269dac6cd4b12729460e2ae987eacbf597c8c150e1a9e60dfa744c9c901823a240d85945b28a4384312878131b25ab40fe96fb26121e7404f94e7349643d40fd856913ae5884aa58f8d2de60be48be89cd13aa401c965860734064f1cb58972933de1674aa092dd1ef24f5c7d850e1b1b25ab4ca281fd2df60fccb9793090f3a027ca7381fb0ad22724ba089d12c42552c7c696f322fa27344ea90e10c0e55047bc985f1fc21d343a497e09cc33984731927aa6136364a165945b1b250b44e54f61a10a3d847d95a7ba2fa5882ca5c9d113aa6074c0c87d9105e46d4d295865b0ca4132c6cc9d707b60f74b3058fdb01e4692d1cda3908de63f2937c42b332139d64e680811cea49bac7ec2e931f93a063bc878713c546364e68e4f03a2463474081b1062e06ca7f0c8df0fb24f0cd17945b1f69418e7258e4513ae0f6483156adad5a07f420f83f0a27344e47f056db9392130c95c538f93aa0bd49c75a31872a68c2991d32319ee340a9becbcd13924df45b090432db6413cc6c994b34f605dc0b88c5931aa65149848bdf01d6611c4e95a7b96c2410cb6d98d9329669ec3ce996d26fa2f344e48eb517be6014984912d17e62fd42a786b71d4e40fc9078ea10c6a18c4c94866d2f5e2744a4789d30eca07ec0c186310c6618d43ce97db32d25e6485294cf277223ecc8f852b32fe588cb6891011d2e5e8447495f12905523ed3d879d17ea153c75397af13a2274c1f997db261a2fcc35b920f323e235cb11948f2efe14ac770548f93a240fc3ea8bf3021e0444a4790ed1eda61b2750da7b0efa153c750520fb4f61e74bed959909ba19bc33b89d32e9264440fc81fb2a26649c7de920f1f1e14ac7d888fd2cc53e3e0c197db2202481c7c78f9d27be43d4cd9899934dd) (ReplayFast.packedGroup 6 0x5b127cdd3a9283e244c8be941525223e6c9d5540daeb22752b62d3312d894cae4e689d70aba2744d92877d2b32274cd1f842713924cac2f689d507225034177912ca81b4914bed8f9b2c02443ca0682cf089e114cbd395b7299a3962d93cf3520ce5f4a8cac52b275d39d611b92fb04115fc6cf79590ab6f5e9cadb55bfa752600aa06c2d1059e11bc7a180ff020e5f6c35e92f722ce443c041844f08a650349cd926f2b7d56de4e4867d2b6d41f64eb83d320f96c96d9289d70d7a2734bed868f23c656644e997f133d639d44e997f12c5a2724cf5919511be146c8f195990d1e6c9435e89cd084e48d44eb87510efa6c9c83b98c336525e342cd923734625a7273ac46f05f20ecc73a913cb4630f6cd1857f193a6109c8ca9b2513ae1af44e687510e9e1d4c36386c52fb61a3c8f1877d2b32275423782e92fe2462c92e80eb36465d8cbb083b1347262548f6925d2b32478c34789d336460524213937101d6235c89b859b2c0e3bbc26b85930a2a1b4c36d93a9251a5e9cb2e58958efa4654d92874f347e49728cac9d113a64654b169a3f139146564e889d3084e6c944eb86bd139a5f6c8f1959913aa11bcb0098df05d2462c16682cf05a2113c22997f1232a27840658fb301026252bb5c8072ba56c9eacc93970b361632943d92d33e1619e3ec9866b653235c2ae91830fb22604413967d20e6596cd94948aa9d74b9c8be94eaae1365ccc555a49a5a25522d96cceb36595de6ab3904eb62b640cd8a599fb206669a9edc9c927b6667a931cf011dfa498abacc427265564761e7991cb64b1e6c4e69b2513aa0b949fb5b258b3629a43be851b364a5d64bbc89d72f5a274abacd7e913a268fc4e95b25939258b44e95b2db53e6b82ad7cf2f2b5d6b76c7f9adcaef35de43cd89cd1392274cb168fa913a9497692e89c8b61b2754174990317ea3d04729845b0c724214d8682671ec147d61e991f4a4bb17b492e57798aba5de44689b2d364a1ffc3fe89d313ae5d644c087d90b361684d2497091006606ad92db2d0aba5de4468851b23c66c943ab89d701d6166c3cd85a134923d9c4e692872e123bbc78f846f364e1f64bb593b9130220bc7f1981b2cb25cbc735576ba7ee50ead93c9d7250e0f248495b25b64a0be44eb5b25aef2146cd969b25364e157446891830efa166c3cd85a3246e2734bb589d71fc64ddcc058f3f1e6a539475a89810fb24ea437f93f71e5153961e494e4b64b1df42629b24a50f0be44eb5b2d93a268fc4e951839dfe3bf4d2457bd80825ef48c1577993aa0b943be855d2ef253cc4ea839507260ddc1c58373365a28540a1814723c656644eb93b70b361e6c2c589cd1e3e4a1c4eb923f2ec26cac880575987925d62d96d59923c61a3cd9189d2b6576a648b34f639dfe3d8a910c95724416ca647f964c9fbb275c23583d325915de64eb89d508b61df42ae977913a23f744ea938125263f642cd80792fd15b166ab96c49fbb1a3c8f195993646274a913d2271b963f72d93c0ed364d5de6bbc842713a56c9e073980ab64b235c2ae859b0b25621ec43910eb64703ac8655b2193aa09a422b92b6b63f316cca28c58a127424c4eb5267a4ce2742d52daa513ad6b565ef89cb26464c14d6a5b1da6464b865ef89cb16c22d3cab3930525c16c6e5a79567208963961e998e4a423272c3519210b6332734617912b32b9609636d86dd26c15526c99954930496c5e918990324623164bea935f2c2630bcd8acc37362744aca4957d598326b32778d9493409594e4e4895724c25364b298fb4ad8b4d5cb628d6b1de24ce4bea533599da33dcc758cff1a7a67c46ab9335267235a46b59b11a43235246a85b0f939e159cc5854df80f2537ad86d2912bbe4a547ec94f30efa1622917ce471c8603c49175b0b86f635c2b79cbf317ea67f4b7995a6b6136a2c60c94b0b60f109cb4e5b0599d66a72d24c77d3491628ebd198a2b607115cc0b5b01869228f41a7515785d2455ad7fc8fb12214de69bc89d4b5fb3f4ca6852f59c864e1c97a5afb99da472ad7cd1e30f36426ad7bc103139d46ae18492caad8b5b148d55af59a7a34fcc558d35119a338a934d26913a16bce47785670f365bc2d78d62d28ea2722cc4cd351a92472ccfd982533116bbeab3904c9f173f9408489c91f16272ad76c54f22f56aded5b89cea5c32d849709ad4b5d7102c1fe520d9a924832b89d71313a248744e954dba9b6274ad74dadf30416b9e2a793a513961e74a0293f913916b96ac696ad17994c8e5ef9322b5c760fcc7f5ae1b04a6b7e67b8cfea16342c47d75add9ff6531a7bbc0f5041e0822a6bd13729ae3ec27becf7d1eee4aa2d6dc4272ca96b664e5879d0c4a48a2d6bc46f05f20d32cb5c9d708de65aad6ad9032a5a413a92ec9c912ae4972b86c9d702e25e4a972c5af289e4b92c11c9d51fc6457a78fc4d31e3d3c4e7898f1135515636ac6993530465c34d3a5ad3b1fe3fead68d17d2315554623284692aa15ed63ea97b4ac6f58dc4e55ac193961a94d6092b2b59f5efcad398feb59b669ca4998d5359744acd555379872a4de2d64cb612ace4c12d63d9352a72410a793c3b31ca209ec793563786b20d54b1b5ac591d223244625ac3b1fe54e482658edb1da274ad60c919123e4aead5fd37b06ba0d8cb715abd93aa26049535abba7e627229ead3d513a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f6c4eb86bd139a11bc36382f9231645f446b89c901d61df48ab8f7f32ee4264a73990b279a4fb49dc93a90f9e5b9cc01965b0db645e48478fc51e3e56cacbbc6c732ee4d0ca85914f2dcd677e4ea851b33be62a4c2750ffb47e2742a4ec9d7293a58b44ea90ff1f52273287fce9b17c2527487f93c70aba3a8c76d9a3f179669d42138df70d7a372cb1689d505d24c545f493450efa31641f891f507ea101c1ff879b249e6c3484f9637329211bcd48563797c2101c4ea82e9084e49bcca4846f2c6e57840419757009e459aca4c9d5222a352469a931517d24d14a0597eb20924c749ca931f19c65614885932f1b6645346d3961319d66cb46aa994932ad427e4ea909f05560ab47ec845b252d66c6d96910b33613b6e2ae89d1213e235c76d850f241e3f2a87fd49d2c5a2754a7f83c905d243fcab69926a93b275c4e4855d0efa68fc4e8949d139a630cc8593cd27523ea4c5dc9d5303a146cd9298a8a93b1af43be949d317637dc5f089c918b268fc4e89b2705d24fdccc4549d8f36493acc4c9c9347e27449e6855d321644546a4931517d24d14a0589c929822f34d3a99032fd6412498e9395263e68fc67095852c2633acd4f9ae9265e30b44e880eb084e46eccc45b2791ae15743be89d5303a4f3cb25851b130262a49dc9883364d66266e5972b223e6624b658fb4b177630c4e45537aa6e415ab91d4c52e765c8ad48c235047e06fcd485a418a9e3ba4d2053639a924d8aa32c397070d411e8339178aea30eccba85363a6c66b7c6aa4efd9a924ccc9978d55222a34ccd965adfb5be67c2b4ad18f27ae5a52c75cc2d139a63acab3995ab2af352469e936332ad5a56d0a96949eff02041ac95e0b01b60347bf85aeb57f33b4ca45569a14255a4d5f52f9988a5f8462154db9cae3954a6d563f9dc63b94b8954cf9dd63bb4b894e4f9c9a393ca6d59b19b4e352488a99b0b3c367ac9da99e113a94d169a2958ca23f0fc4bd3911f11fe533a94ed29d13a15c8eb9195a6a3973384d0291cb33e150ae4ea817b20b650aa906d20d2c7d4d0626e98b2a1df2354af854cb9bee2754a65963f2d3243bc9a052478a46142c92350efa1de4be2781cf031dfa497acd6c72b335951a6b368df728d146fe18f91beacd75b3c8665861919a696ac09c46508996a86d839aa121f1690e4e68f8f0d7a1e6cd2159e18ad26782a2ec9810fb2516c4668827289a51749df56398a4a58e2d75c0eb35d553b6a7685aab357209ccd54ea3a81a566480a5183b3de6802a06c54f2819535e7f194d6b64b23f475a540d93a65034d9288df0a361df4acc962d33d6109c4e49183076651acd8397a71d4623fca6787d91302596cc099861014e02d487c82f913ad4f0e11b8217328a060c1045183b64a274cb1689c9084e67aca0688df23061df4a359b072f4e4f0c47f966a9e430ecc8865b25b64a275a942d5991fbe1a34942532b872a505c87c54b7939a1af4a5b56a9b4023ed2a5bc72b296e5aa2b08d9a736256c96d9289d50d7a3ea44e6567bb2ee5b9a92ecf8b01d64972d92c9d3364a15a42ae9106b64b6c949da89d3084e5034b3d961126563c8447f9b069e43274cb3d8f21364a503421393b52b563e3cb08932b347e33846e5877d208e274cd928427276a5e9cb3d89d31e426c94a068427276a3e3cb08932b347e33846e5946513aa59eca0689d32b561df4c859b25276a5844213932b347e62ecad488bf255d411ebd69a2f2f4e5196a678c2d139a486c5e6958920924c6c67b89d313aa0ba488a8d352752690ca1094651f6a65f46fb937d14de4ebca0485ff251a67bc6758fd31a9219f4af08cff208e0d64a05949d32e64c84d389329325a6cb488597c89e436c94a068427276a56ac4ea82e91f1e58449959a3f139a1df4acc89571e4217b49e3924530e63bfc33e8149219607d4d2188ff2881690ea1094cf34866b42995cf8f139a1df44e489570bda498c9d4932b1226533c3e79465232a5fdab08db252c213c864e68957278e18ec77f99092656533c7904eff8efa3bfc7b198bb1ece143c7704f21939a51947da93af0a2a3c847b3532b91fe0fc2b3dcfa913a962eec5d8a832cf5438646b90e0a7b7609c69e5ac797d26b1aa04c9cd13165022d20ceeb348155beacc8fdf0d1a55bab08c54f276a51aab3dcf032cf562ee78198baa40b26644cd88d70aba4812a06c9d1281a2754bac89d2b62b30bcd8a89cca3e765148835597a09e54e4c81540d93a25034b6e89d29e8726043e895cea81b50344ea89d12eb2274aa06c9d1281a68fc4e9540da81a275c4e889c9364a1af49d993c70bda1df47a1839105de1574acc89d3084e5d64a12917707ea0fc493188ff07b6565c9d4912d2c02637c973891532760a6c8be88b923e660c47e1961127b5565e28a94fd076616cc45083892a7a565aa06c9d113a650344e8839113ae0bbc4e9932b0d0e2f8461789cd1bee36cc3be95991b964ecca129a3f2eb23e2cb9e84271b4e27245e58d3511fe0f6c1fa97a71cb245342f69589080e0ffc9318be916c26b1ca0595791f3627444e9921d19ee2f8481c958907220bbc5b08be9358e502c98e8ce326424ca48859567084e39642ae877d1f823bac1d9838921fa54f4751913d363e0b3c82b8b4f284660fc11a939527363a2c746903523865544227909129926cb4cac9af51abe) (q (ReplayFast.packedGroup 6 0x64b499e93632c1d4426987964122114cfe99e933ea213659c8845539aa7269da99bd47f221659b499897c5266e57d499f59eba6223ada822d0432a724112a34d32f28fe591ca34533fa61e44266e291091d6d583e987966d2c1e3ada884d1c92621583eb079310a6174c2c6b39108a06f359481b5699ad324cfaafad5f5267d64d66ab8d6aa6673554999531b9aaa35aa824d04926354c76824931ca07340e498e530f9bee4c3a989cdf726254c466fb9310b3f367e44e95887b10e275aa75d19d29d53e96af089d2b1cb23fcc725201a402273a7f8c8871fe16a862399aa0b46b68d44e75779a0865de27bdc23f1ef566b6cd689cca9bf537c4ea4f279cae3c9a932d26513913eb67d68fa5103e1ccc8789160ae931e74ba451cfa09e473a927d24f139d55568279554acc73e2cb314fcf88123f3ac22c17b3089500e7c59402b49369244e9504fab1a413a822d04532694efea2d93beb607442c9984f0bb40a34f2a38c9d7317651c47859b0311fe274cb1689c934fa260421399eb33c25e9c48785e726de5174b169a3f13915176bd6913728b9678678589d32c5a2724d1f89d0b6070f244eb4f0b93ae51c41ed83dd13aa0bbc99589d2a7374e6c7855471a8e26c1c4e95471939251c4b1689d2a8e32754a389b0313ae27541ca99e1139217b44ab9471329e0bbcb82941529bd6786cf089d12a66274acf0c9d12fbe275c4ea89d107320bbca38994f139267842f69b212e0a5054a6f5b2193aa0bbc1cc807936416786b97939ea8e3273435e98bb28e226044e9842733d658b44e48ea734fa14c43cd97a7275e1bbcb825471939a62ec4ea89d30f3651c44e689d333c2275c74d9124a8e350344eb9797072a0bbca3883870ad2476acf0c9d70f361af41e999e11cdd49fe8f1823724fd3a8eacc8edaa7e7159c3cd93f2af2f23bc76d54eba9d6245276dc5671cd160164689804b607275c1779b02a7ff4fb4ce7549db28a3c82c5dc9d731762734237949d030608dc08193ff07b60f74b30962303420822c5dd49d13ae62eccbf89d2b177275cc5d8edb0ace1e6cbcb89d3293a4ffc1ed83dd22d20f242f6877b02063a8c47f962d22ee68fc85889d5269a0c040c58f2d00de3e3c7e985af282245f4be99ad0af2f5e5c4e957d3866a57b2bcbd8bb1db64ffc4eb949d079223fcbcb99452ea22752bcbc55d0bda1dec4c091a511a2146cbcb97d29db7274c4eb98bb13a24ffc1e4949d1d464f1c76d97072b522752c5dc9d7293a62eccbf89d2b17762ec4e99a3f139162ee3cd89c913ae2744c5d997b13a64ffc1e4898113aa0ba4537917d293a0f6c1ee916921de153c0818ea311fe4f0cabf8f8f1c82062c7fe905135a24ba47e99a95066a23c4c06992b2bbe253cb19597b93a652744e498bb27fe275c1ed83dd22d20f242a781031d4623fc9e1957f03162744180879b0d7a65ec87796e700da24e49458fd3280e23c4c06597b86021bbccbd92eeb177274c9ff89d7079252742a7877d13a2642cc5d937f020623fc21389d71f5205dcbd39a42b2ff65148835b1baf325132c5dc9d5317658229ffd49d285a274ad50c23f338d4bd61ee92f4a4034fb4900549da93a6a847d489d4a93b275ca4e93ff13a62734d8d86bd0f36159c9f9877b249e18b44eb8ea3354227549e3997f29394ffebd689d2b5436c6cb1689d2b2ff5eb4174942511624cac7de997eb5c76b8cbdf5b1bb636274a877c99921dd6c6e4eb9b1b13aa52744e482e928ea0e54d505b1b93a66c6cd1f89c8b637275ca4e9b1b2f5a274ad8dc9d313ae6c6c23789d1119a4ffc3ec8981139203ac2139af10ffa1ffcbd3986734a6144c41892df05d2681ad78c9d73636274446693ff1392527417c83b3084e27443ec898101d66bc4d839aa12c4a459c1ca952701066b5ad8dc9d3139a64549ff89d10fb226044e480eb084e6c6c3fe87ff2f4e606ad8dc4271f1e274446693ff139203acb12c9d10fb22604bd3911f291658929ffc9c9080a275c1e4939ea93b43eca4e89d705f231649ff89cd3636424cbac89d2b6374fdc4ea53bd9302617c9d493bca127275c4e6854f05f22744849943327ee2752849c9cd13a2424c3be925d169e2d84d8d9345262a6a3cd56939519c25614d2095670a9e35c44e48bcd209e372c4e990ff084e56acd8389812f4e68bc47f9420a127275c17c83c921254ffe2a7949d13ae1df435e879b248a4ffc9d993b52e062754b6e89d2a76b2724d1f89d2a7ff153c35e8dcb169e4c548248b6136364d14a05931d2ace52746b8877d18b22744670904b27fe153c3cd86bd276a51ac4e953ffa7fe50ccd1a8be1260a565cbf593952b0a43fa9ffcb4f262a41245b09b1b268a502c98e8ce1209627442a7940d0f36541c35e93b51b96559c3be8bcd209e5fac9ca958521fe146c46f988313a25b2c7da911f084e274ab81c5ed0a9e1df428d989913025f4c8d287d72e064ffa87fcdf713aa34d487f99b0b11b1f5c8cc549da93a274ac5dc9d50a36235cc5d988d1e5e4ea287fcfa92c255276a4e90ff26be58b44e68fa913a943fe4eb877d139203ac87f9a3f294e274490298bb05d2677c9fb89ccb3bf2724a4e9a3f13a203ac2ae8ea3084e56e43cc86733212541cc85911f1f6943fe4e490ff293a275c2ae930d0d7a273423786c52fb61df417c918b22fa677ca4e855d261a) (ReplayFast.packedGroup 6 0x4ea487293f527a268b296dcd7125b634f4b9d8bdf284a040ca1683db2a89648e72a89d5243233845a7931518324cec5e5958d2962316c9ca89c919ee585c4e888df12ae133c3ec925f13a65924cbb93212b0a34cc88589cf184227346168c37268a2d84ab38531209a674c69e92db1ae222d446088af1e3666a482093a932462734298898b1392255c26786070f4a3b1cd0892c121fe42bc7f29264b247272c081942d2fca42bc47f89132d8e648a9e8d9ef34d54b6e6e5933133fe59b4bd4d027267e5e4c6d35109acda4cc4813933d221168464e48957099e5b1cc9190a69cab274c7d4943f07ba273c1ed9661220e33845a79315183265dc99d8bcb2b1a52c49908c5b272a56146108c2d186e559c72a98d519d66a7cd7489cd287e0f744e783db2cc263dccf788ff34224d1c6d38dcb13922744bd495d1215e4b6cabd8b6113962f7c9d991b927a253148188efd35e15ea662d8b4f2ace30b472a89cd18322f2cac68c21186e3384c6a8ceb262a4ceca589395353e6b84a1f83dd139e0f6cb3098f733de23fc9a38da73422372cbd48b6113962f84213810331224b6ccb483f535f2084c778855119c24c5460c997726762f2cac694b126424e54ac29ae92ace63dcd0882ef08b644541d990f926620e2c9db8ebd2c6e4f342989ab5059558de6a4936326724cfca6291feb5e34d8cd78514fa6724cfad70cce133a66b7a9e8c9cd0c0e1e942a889c912ae133c4778531325249d4d0e85ab258245e43429264af53274446b89c90aa25a84d1793a912ae133cbd493d0a9a736cc8a694d29cab2f2c60c8b61209939367268e54a98b2d845e589c918322d3c82694c4b2d330645e58c2d209a27344e4996933ed4f464e490f30bd2429a72ac9cd1caa4f44509989cb2ab45e44a29954b41b2d3c5b09ac9358540f64e6912b185e306481e9a0cb53b6a74d705a0da09a68348a7516ba6aa414a731ce6322d5427e2a7878131316c36119969eb12362444e75083939a08dc0b59082b2ab65548bc505da0ba0e441c4528f969e4a3acb7d4632cca5b82947d5672e454a564ea9415252a4a3c855837732dd613e1c59462b1530f24c0b51a1a9fe55d2b91cc191796563461089c92aaa40f4ab55809aa126022ab5d4932ad63064d669493297a5c8aa42c177290940de6a489d5222a2d3c98a8c1932ee3384825933b17965634a58939525ba34d4885932f13a633dcb0b8b612aaa4d14a3f9339267a27244e68c2d209a674ca628d3d26aa47fc6a890372341453e60c992d1de2536cad39b18ae7764b477894db299e60fccfb54c599c2274467b89d326863d0472994c52e766384a5997c0a6872d8467b91bb201156ce6a48ce113a233dc4e994691aba357ca5f95cb113e65ccad95485939e05c44e6879b1fda109c1e49484ab67524cb0759d399ee6354a6399d2a60f354472798eea6174c2c9838d33222a40da847cc19211d3d861748f60a11f669cd6553cd86860cec8c557dd87925f72955c89f25554a7e2da86a3253d4266a9a9254b2ef4cec98e5a079396306498a933b35ca52c46168c21186e27344e48bdf179a69d4d4a8cf72c2e58546758cff340e6b7ad69da4935a664ca8abc7e52bad677e0bb9a10a52b50547ec8855252943a6abd90e8a40b0ebc1c58388b363149c8715597860e0c1495e546ba7ce5112798cf312f7d5c0ec4c93b5a49651ea804cb4f20114ece67593b2ad8f155cb6353b399ee33fc84957b1af62497ac74c9cb0d6a63a287fd1c522f1402660c98ab29b6393c9529008a68b64ccaa494db1c9e4a94a494f3197be3cc44e55407969e501a849cc19169e674cab39864a013559c8045ac9969e6b22a93cf1b2ea1405e4e5914b2d2a405aae5d1152b962752d67cc19297e61a4ae59aceac2b3064d728c2117be272c4e48bcd34ea5852d03d9d3334a64b296fcbcd139230b47fe89ccaa8f5c84d74921d2a8d6b4e60c94db1c9e533c95298dd35a54e8ea499b2cab974be4b5395caa6cb644c9b293a2b0f361e47da5a53860a55ead78d33923fe4cfe6d9933eb34b536ca6799a4b487536ca6798dca6ff52044e456a9a9525aa2978cfe325e1501e5b0956730c96b2ec7d9acb2edd3cc64e48bcb24623cc2d5fcc1928fe4c6c6ae8d5f297e354444f99311a7a6c64d5f517fa60262aa7fecffd22fd4a2eb6d8fb0a353042c8d45633939e043405190e8abbf41cc72e517f97be45fc4e5524ba3c6492aa65cd7129956036312963cb52b63ecab598fb2ede5284c9898fea5d327348958c2f18322d3cd7797beaa5b63fca96904ca2ff46ec8bf97bea0a330645ef89cb1ff645fccb84ffda97a5efab08d61527865844abfd52d2aa95fa62d997e8a7876c4cb0acc2d186e2734a49961535996b9698a9ae4ad876a6cabc516987b60f748b45569828a05040a381432ad1645ed029916a2d345a44e751dfa216584cd969468a7774eec7845169a2d2477acbdd471139e040ccbd89d3084e5094a1783db2d8565eea388177139d48ce1ff9232ade323bcb7857d39c9e4d4ca3451c591de209c8e252bf8f2e4afaa08cd511a7a63e4c964f2d88a6462aa9cd5392b1953b629294ecaa6f0774a9b534da2fa5a02858c7970f4e278a812d02536434c4ccf5533faf8a453499f594f87320e22a2eda4928fd678608191f4acab106cb2a560fa5a233ac77e8cff2c8e))) (q (ReplayFast.packedGroup 6 0x3c849978bdf16c263dc23398c91f9e116c4e890eb13c25fd4be999fd1ff65a7c6759b2d1d2651fcc82933924064cfc5e68ebf2602645acd3d31518324cecaae97eb185a30dca03976f17be6b244e58b61139a36ccca29b1f327e6bbcb598d70b5df33845a79315183265dc99d97eb264230b461b976f2b0a442c99789cb2c224b7c6759b2d35dd5ec64e6860719c2274467b96172f624736a7391ccafa74c5460c997719c231648258c2d26765fd4d2c93952b0a442c99789cd13962f7cb598bcd2c2a69d46759b2d32ba6bbea3f9aeeb2bb30644f097f533fa6572c36d43f13a96bbe99c9a0535dd66669659a2d211a6664c3688792245442667b89d31a926354ce9934519d64d8c8844fcb9e0616c2b63c9d10fb2235cb6358d18f0263428e6c9cd30ba4732b63c781278e5b1c7e556b38f3215744e888d7356e189489d96b32fa5597e69f965eb59b34cc72ecd3d2cbd5f4e3cc855d13a2235c2678957356e1e04b508e85227658d4a7a96eb1f69583eb07963f2fa561ce34f85e90c4a61ca742c69f1d095f4e69989d51a92583cd9697d2b4434ce4d77cd3d237a4cfac9fcc2d229a4c5460c997719c2412cac2940731aa33acd4f9ae928d2674cd6f4e6f9dce3c0cc26555daace2d845a78c21208a6c72a1ccb4f262a3064cbb8ce118b6412c72a89cf041e274499d91d501ea2d84ab39439179a5634bcd94b1272a5614a698ceb353e6ba4aae89d51a661f6446f9b2d1d7239bcc9f92f935de24fcbdf9a051a7a597c6b89b0b33ba4934d16979907e65fcc9d391b527723f8cd10593f93a639544e780f51d7247547378c5b169e4c5460c933b28722f34ac694b1272a33845b095672f36534caae8d33365a27444ea88df32ee412cac28ceb353e6ba48f491e31b96511cd83964d1b4e272cb7d993f13aa154ca44907305f26064d1d88791cb964fe6a48efd20d22734616904d1ffa681469e93632cbe354499c8d71267e675475f944d229539be73789d2acbf33acd4f8dcb2f52486477e93632f2659b4b2f555d9caa3ae4a1f5aefb29a6bbca4a955d1859534e5e6904f183258447ff54b5a96a36a4a69544391de510a800c607139950e672a89cf01ea50e472a956723d22d844e780f51b962d3c98a8c1932ee338462d904b267636cc8a690011ae23ae4c9f8e551d7250fac9fc9d51a66274c67b94e507e20fccd838da7327e044cd729b1d260a2fcca589acd334e60fc9ca8ceb365a442c67f95b324325ea469e9069185a424aa1cd12513a540064e884cf1caa47542a991e923c6273c07a820f11ae400422d8eb906f63c6c7e7960d07e65924a1c8ecb0802045494a96ab1d263faa800c9d111ae255c26789d52d5e511c4e998d10f1a190c32b87890c9e4004c4590192ad540064e887d912ae5c148be88d7099e497c80088ff2c4140064e887d92e0a25d446b919d20224ea4781900111e245eaab5c8ff2d3963464e896490ffe235c26796af0fb2255cd1796c727523f2c9dc85e5233960a68fc84273051597e8138da7267d40966d48dc529a64092884cd3d1aa24422886c3db07ba59848864e559caa0f4cd044e559caa597cd0889d331a215a488358d199c22724b2f8cf718322f2cac68c21262a4ceca588e5513a658b45ef9a75139648c4847961732ee4c84c1f89d112ae63447c1914b334e1e04d088d7111be5d34b5097132e4255ac42b9347324650faab5cd3332665ea469e992d19fe33acab5997f18b1648e47f90d6acbf274c5e58e5513aa116cb2f8be134ea272cc7b99ef268e369c69a914d1b6627243c08dcb19c24c5460c997726765634a58932113a2153cc9189d51f525e5ac91cd492b56443c88a99232b0a442c94789c9139a4f1c2a789d10f0256acb5084cf0b120ecc6d3914d1b66372c4ab9567345e1e6c81b8c59214643743ae90c2a14727444ab84cf1f6a428c3ea94f521ca40347e588af103614acaca90fca51f35c4cbf946916c231649479b2caf2f2754bcb95671caa597c4e58b61169e2f2c5f09a75183230b4d618d3519c24c5460c997726765634a5893212aaa5dbcac2910b19ee585cbd8ccf71ae234d44ea997f222a31649a299d31a7a5ea2bcbce5513aa116c7d489d52cbe272c4e693cd87664f34bcf95992f2d597ec7b99ef287e23fc4e989c90c4a1e044e8854f2b5627444e48957099e597c3ea97b0b42327243c089d12c926844bd789d2b2473064ac68c21185a30dc4e69315267652c4c7d908f345e3d04c70583f99ee4ca496e94db299e60fc84757a99b964cc4cff966d2f51395672a83d3341139564e48e5513aa274c4e887d92c92273c4ab82f92f26648c834846f34ca42941ed93f531165984a9197b5220e559489b5923b2465e4c6d38d49229a36cc6708b4f262a306499d8bcb2b1a52c462d9395139239544ea8cf72c2e274ccbb93212b0a34cc88589d111be59246e58c21099e30b461b93452b664ccc6b888c116c25e6cab396af2e46413467599d32e114b6e28b9198ae1334f49b18d5126724cfc75f91ff297e6b3cb84592399c22d3c98a8c1926762f2cac694b118b64e544e48e5513aa33dcb0b89d332ee4c84ac28d332216273c90c992316c2559caaa9723268a33ac67f92db13a2275446f87d9139259244e78957099e22d44608f1b335251e44e59a11215e3f94086810b31725c0c8308fb530b2) (q (ReplayFast.packedGroup 6 0x33acac29a9f35d26b3472a82f9297250e4c3698c3360e23fc07584272f4e274446f87d90a9e1e6c29897a91f5211bc9fa945b2f8645e473796c910ea57aabd4d43919c22d3c72a986d297258b4ab38bcd05f2630cd8388ff01d6109cbd383b333525e6c8839b1f16c2534c6758c192b1a308498a933b296253048479a9f32ee4c84ac29ae92aaa35c490c8c2d35865ea4616853128721e6c6708b4f1caa61b4a5c962d2ace2f3417c98c3360e23fc07584272f4e0ecccd4979b220e6c7c5b094d319d63064ac68c21262a4ceca5894c1211e6a7ccbb93212b0a6ba46b898c907ea10241ed9691284a153c22d98f723da399423397f532ba660cd0291cb2cbd5ea66999b2d2f52674c69e5acd939a6c647d49a0523966b32cd4c42713a2237c3ec882711de66a44e887d9236a61744778827084e237c2a7879b0a6261f44c59635356a4ab492999e70c0a53741a18fa927ea595ccdb95eb22f23f2acd4c9cd1f5211bc9fa99a934b6562ca2d97c310e24ea48bc8f03318d52e6a5c8d3319c22d3c98a8c1932ee4cecd7294b126423974d4a9107363e4e54ac2910b1ae25e4c6d38c2117be272cab38dcb229a36cc72a8b613592584467b960eb52b3974bc98da705f26324a5c8d3319c22d3c98a8c1932ee4cecd7294b1264230845ef89cb13a261b43ec95671b9650e472a8b6135926a54895954b08de4fd4abf88ff2dae5614885900105f26a548688455169e559c5b08bdf359244acabf846f13a2272c92c83b31a923064b638bcd2aaa5b449eb8cf73442524c97f8c5917e62fd47a08e5333fa48b48969a611d624642d10cce1262a3064cbb933b35ca52c4990958522164cbc6759b2d19fe51fcd10912b19c23064c9699f92c4e58ac62c9b1f34ce03d4b4f5001985e30dca038ffb19d66cb477e9a9f2002153cc685001979a33dc80056d192c65b42d4acbdf35922d844e58ce1169e4c5460c997726766b94a5893211842559c4e68c2d2d8e30dcd4a9407179a5614885905119d66cb477e9a9f19ee4002828cffb297a4142800cd4919c2274467f900122fe67ecc969a43260145fe6a48ce113a24d8c69e93391aa24cfc75f91ff1aba357ca5f889f326265cc8bf53d791be153c9eb918f24125a547409509257e68bc878914aa0034be4b5395cb296651fcc969a209cbb33dc72e912b20020f2447f993f1ae261b490c94b91a6633845a79315183265dc99d9ae529624c846108bdf1396274446f94390a9e559c72a9107363e2d84d6493952c225614b0b8ceb2a8e6cb467f97a91a7a67e4c96996d2e1e5c4aabfd31518324cecd7294b11842272cc7d957f211d3976c9f94b91a663384c3695671caa30b467b8c19169e6b946108c371ae24c54cbb933b29624c845ef89cb220e6c7c5b09ac9280e4e54b0899d32b0a585caa39b2d1cb94006c3694b91396274446f87d91caa0be483490013331618e3f2941cb27f61b4a5c943913962744c9f986313a250e44e5846f2399618e1e488ff30c64734413984924b2237c3ec854f05f24fd489196d720f221ac437877934d668bcb80593fa87227444e5954b239952e698a8c1926766b94a588c2130da372c6d994391caa116cc7b93471b4e52e46a4910f222a30b461b9699272a64fc72a943930da63dca5c969908b6443c4e6846705de632488a8d49268e369c7e78dcb19c25b1c60c8c2d280e2d8467b931526766b94a5889cb139a308461b8bdf179a69d4d4a961732ee4c84ac293c3340e3ff49d99547266251fc99c933f23fe62aca289008b27f35c4c9f56999f9e0bbc22d8c59363e44b41c5831d320a03d4875969f1d264edaa5cd43f11fe63dccf78e55139661b4a1c89d124ea52e44e898f7139650e423791cca97311bc2a7879d05de522422d89cd0a62181c7cf97e1320a0c741d98386afc35f84a5c5641a29a36ccbe28dc526625904b239699296961b6c3689d505de116c868514fa8fe3afc8a7586d93a630b4c3683c91b4e39544ea8fcf05de34d4ab38dcb2872338498a8c1932ee4cec88a98f73192119caae97eb186e4c84bd894c101d65a44c278e552f625a44a608ce1262a3064cbb933b2aba5fac9908c2d186e2754c7b846705de632488a9439139a1e6cc3683db07ba3f3c22d8d350a9e559c2988e6517c26b24d06908f2b0a442c9e68d7123da3c2ccbf8c589e173384c6a8ceb365a5ea4cae8f0ab09f3524c2780eb222a3f3c1778f2119c24c5460c997726765574bf59321185a30dc8a68db3328a6c7c9ca9585221639c46b891ed28d25fd49d14f219e4243e41c589e1361a3164738584f97c26b24d06908f2b0a442cbea8c59363e44b4c27969ea39b273430391ccafab4cbc67097d5365a51fccc04e7199c22d3c98a8c1932ee4cecaae97eb26424e54ac2910b265e30b461b8b61139a5acc5e6979b209a5844d96947f33034ce499f8ebf1aa2674c69e4e65b1ee0d0c21399ef0766273430394891f3e4f34bcf8e651e42013ccc08e711f5d5ec66709315183265dc99d8e552aba5fac9908c2d186e2d844ea9115139a61b41e48da71a6a559c6e5943913962f7ca039ac92ede561488597b11a92669c79097d301ea3164b599aeeafa727541778e552872372cab38d3530da0f246d39115185a3064aae8c371396501c5a7931526765facbb78ce132ee4c84ac2910b2f623524cd390f90716) (ReplayFast.packedGroup 6 0x14acc1d84c52e3a3becb39573f8aa6441acc7cc372e7160d699f9a172cd942e685c983513aa0bbcc3689d129ee604ccc789cf245a03d4c1c90eb2e7e0e2c1d783890142028c8b39068ae7f27848b2973ea3db03d491682ef23da50d488689e122ca0dc4baf598f93aa0bbcc1a981313a261b485c94f7331e48b407a994521d611bc8968f2d1ce9663ec3690b90f3a2744d2089d50a9e1df49a3983505de41fc8a68da71b66372c69a8ce1262a3164cc7998d1d225e3c7c586250d8e5e545e693b90f9e5634d569a8f272a56148858f270f9e4ee43f28f8529124ea4d3592e733de261c4c18953129e6b44a84967a9f0b53dcb4e8f852c9a66ecc14978b1cfe243a793cd491e4e62ecad5911520d20ecc237990b17be5434d688f7f12b269d49d4965b2dce569ca018fb50db66c543f090ab365a6394401880528d21a0495a8ea11ae222acb989ad69ceb0e2ccb05435a3da0dfc1c99960b027113c232918ab2c3699ccb089e0a21b0bbc8f6910d01ea48b4177981322ca50d44f0973f87265d7e10c975eb027113cc0950b993aa4d1cc1a82ef1396109cc3689d135aa509485c922d020650b4b9f97a711fe0f6caa29661348262ec73a90e12a1a50849d49ad125ce11943e797f7240a59fa85cc9cb306a6b544ea934705de109cc3689d1139e1df4d20925d2f4e0fc447f990aafef2724bfb850f2171642ead5846f2a1a6b44a105ad58aa6153ca3c542f8766272c886942cb06b61b44e8983529ee61b44e88b4f19c234d44ea82ef268e369c88a91051b6645346e59567139a663cad583b3285e60d4cca8d4935aa1544c8580f521d669ec4e6998f0f4a0bbccca860707664d1c35e9a0b348218cc89693a9250a42d485e99ef23166b448119803200e54b285ad2cb33de42d2d3dda7b05de23fca205a7bb4f60f741ed966129f243e4c50942307160e4c9db918b35a26292d6ac9cd24364c54616904935ca502cd8493211ae2441cd8f8b61272a6b548ef5a73939e1e64d3954f7a9ee2722d3dd2cb34f65934cf7975d284154b6a0198e4a17b65f4b7a911ea50b23fc9dc92cb33de5502c52c44f2842278421197a6a3bf56148ef583593aa0ecc4e895ab268e61b44e5942fa84a109c4e682ef331e040ca1797a7223e23fc1ed910d2cc21544c8594f935f2508c7da9421275217acd68891333de1f3ccbe86e1306a6292d53d72b05de272c0758427360e50941fa911f07b6272c21380eb139a262ccc785312cc26be4aa185ff354e3ccc0889285217a613487a88ef30796a9e2a7940d309966a675c943ea16f143c85b5557aaae2722c6dc9cf2c6a4802bb2d1612eca636ad0bd11533fd395688a9330b0db61b472a972b13a53d2e7a59a16a5b7275444692daa7c3083c9f05af19a92674c9a19af0a973338467b9617268a56caa1ccfe3321d4f86ca293e0b0db274c4e8986d11be1f64a1c854f2ace372c72a8ce1169e4c5460c9977267652e4a6080eb360e109cb1698c3284a23fc1ed97a707ea2f346d384092b1a3084a5893213352352417c83b3354e66a46708b4f262a3064cbb933b30da50e4a5c962d179a5634a5893211caa03ac21383f50812630c6d396912ace372c8a68db32a5a2744c3694b9084e3954c619b0711fe6b34cd482f931920ecc6a48ce1169e4c5460c9977267650e4b168bcd2b1a52c49908c2101d60fd42048da707b65a44a1294c12ace372cb4c8d3316c25e6caaa908f2b0a442c9eb994d1ffe30b4d50974f2ad23164bea94bf30d260dc9cd4fffaace2d84c369439297258b45a78e551b965a44d8388ff01d6109c1fa98c31b4e66a46a482f913a26b34b4c8d3327ae3ffc60c8bcd2b1a308498a933b29625304bcd908f19c233acd4f9977264256148858efd365a6324204998318b26c7c10796e1047a6c34ca1964528fe4ce499f8ebf1aa234f4c968cf719fd54b66b89107363e2d84bcd939529a656146759a9f35d23bf4b23933f2cda4d8ccfd952d19ee583ad53c9cd185e6a9c8959aa12e9e3ea42379569186e561462c8d331c9a4fd4a49910b2f863f8467595d1353e50045b0979b1e3e40f4d8c96af26c634f4cb98cf7266a3544c55916b267d54b617c98c908b663dc88791ed08ce30b4cae598396c22d3c60c994d17c2338498a997726765634a58932118425e6c8479585221655546a497d52376572cd02998335e14f5e6708b4f262a3064cbb933b2c5a2f34ac694b126423084a60979b211e5614885956716c255544e892593192102421386072da24f5c49c89612fe624d4cf7918aa7af4f5c9978cf72c2e54b41d98c59363e083c89696e10262518c75990fcaa5b4d14a6997d528fe33aca96933919fe30b499f9aa128223afab4cd43930da274492c94b9084e3954c619b0711fe6b34cd482f931920ecc6a48ce1169e4c5460c9977267658b45e6958d29624c8461080eb07ea10246d396912982559c6e5845b31ee443cb4c911533de119c616939516c25e6c61b95853586534c6759a9f35d26b84997947f26724cfcbd48ce113a25b44c7c8cf733a65f0490b95bd2fea5eac7e49924af835f048ff57a997c2656cd02934323fd6b363ec89751276562acd4cce1169e4c5460c9977267661b4a1c94b92c5a2f34ac694b12642308472a80eb084e5e9cd8388ff31865304ab382f9076666a46b8910716c25e6cd8f94d3211e)))) (q (q (ReplayFast.packedGroup 6 0xf24c36c9d130da6a8cc6c943f13a661b485c973f1e5e6a8c4e883d331b20bbc2f588ff127e5b9cb44940908de4972a04c75f0eb211bca045aa3b0da3cbc2f5973f13a262ec4e59aa3127e592ca2996e711fe116cb105aa3b546274aa29c2e922fa5a2488799ef139a1af43cc9452b5470be4797986d2e7e6a8c6b88ce1169e4c54c36973f31766b94a05931d1e5e272ca4a8bdf13a21df4c398bcd34ea640cbf593211a9217aca618da725f223fc88383d3363e36ccc809395127e524cac293c919d6275469a8dcb353a445499b5aa3a83662ec4e5906925962734cf787292381592e4ea964b35453cbe79797d71e5e4d1c82c973f1e5e4d1c4ea83c9139650f44e95059939a5cfc3cc89d130da3cbc4ea86bd07921df4bdc905928664914a2389c8a0b3153cb9f4f3ba88e5ee4a514f2f9e5e274ad20da411e753cbeb9f89d130da3cbc85c854f20b26904c6c82ef20fe11bc83495ab2d1223fca86990b1f6a4ea47ca894f1506562c4e59275130e220c43f89831d5d562e213958a9e5f274cc36973f3176272c85c905905f22744a7b972b219e45346d98f2f076656ac6a493f70a9e1df44e889d5303a592c45c97a31b966c7c670931535ca502c98e9aad26424e54ac28c2f13a2369c4ea8d331cbe146c8858d7131062d84d8e914b186e51a4b9c9b2c9e5f2744c3690b92e7e4164c5d89cb29ee5cac79782f927ed3cbec5d89cb0c0e0be42a795ab08de5a243be89d5303a146c3ec923720d222e48cc988311fe65fc79794211f6a4ea4a5189591ede500c499505993a65cfcc3689d120b2153c17798b524ba2744c36973f21724164c5a98bb1396433c1d995ab05de153c4e6877d348268bc7da9285117e22e4a7398311fb54a169d489cd3176272c303997f070e528c7c58633223e4a148fc9603126667bc8039023231549764e6898b0d7a1df43cd999513964974a06842723b6447cbce997cb16b5cac8928f8b2aad41664e6986d2e7e1df485c89d113aa6364c0e851b11be26043ec98bb061222e48cc997f1396153ca518607246e620c7c58f2f1f6a4ea488f8f6f23f260cc82c51ef93aa47bcc5a597db45e65f2a7ccbcd2b0d5fa628a97e8a77f3c249df573fae7e53e44e489cf30da2744a7b955713965c5489480a3014227548b39684ae7f5e4ca7c89c930da2744a7b973f0aa2235c3c589cd335214c447784cf216e555c7c589cb139e262cc2e99b935f2693c4e9573fa9f22724b9f89d130da53dc4e7942f13a566a6a7c89c92e7e42e44e8986d1b9653dc5f08c5b179635241749115220a66a44e888d719c22d3c98a958d28164c748259a8b272a5614b838d3522164cbc4ab8c2d139a133c3c58b610aa25de4b50961319d66cb48a78d51117e34f4a7a994733f566a64e7942f13a5651eca391baae7f42e4c3689d113aa6074a1988b72e7e274acc8c23d3321693e05180a1349d53e6c3689d1217253e445c99a9303953e64e79447139e03d4c3689d129f2272cc9d98d905de6654c1c89d2b27764ec17c9105229a36cc670931529f26b94a05931d25c25fac9908c5b272a56146d38dcb1ae2273cc368c2d2c2630dc6759a9f35d2274c88380a30142459ca1f89d51a6652e2a7cc9d130da53e4cd498d8a9f366a44ea986d13a2274cb9f94f8a6a3262c303879926a14a8607a92a0a29f369c8a750b9a172274a8decd49222a46f2812d7c52bea4092c9dc9cf05f23ae4ad650b993a242e4c36993b23da6a9ccbc993aa3db47b41e49068b2f311bccbc5aa793a242e43ec986d13026a9cc33877d11be146cc0a98d90a9e620c986986d2172146c4e888df30ce1df42a798832be2592c415882920ca4204bca8eb5255e1e84ced530dacee41ccb2d88ff287d6056b958dcb1b66274485c87d930da2604d5398672c961df4c9d88df0a3662ec23783b305f241a44e5918b302a153c47f90cf09964c34b2d86c730263164670931513a25c1c5e6958d28164c7482598bb13964c3435e9aad272a5614617964b312645346d3882f1ae20e1c970831b186e652ac09d81d321a0c6c7da94d7070d6a9ea2389d121721f64c36898130ce6514b25877d3276237c28d9aa731b20bbc07a922d0a9e604c8759883286a209cb3b90732cb623fca1f5aa7b17611bc17c9623139665fc896831b3545619e4e8986d2172619c8c989c8a3db5c1c4e45839b02660e487591ecb29734cc88594b8b0cf64ec85c9867139e511c237962305f241a485283db2cc2652c18d90f8b0cf64ec23789cf05f24b2c88390a507b65982950cf8b2c3563aec9694cf169e63acc9694db31b962d6c5a92a0b27742e4c9d986713a261b4c6c855128662724cca9aa6b0cf2734c9d90b930da27442a89433139253e44e59a73288e619cc0e93cf329620bc3be93feb0cf2744c36855128660be41d987d911be146cc33992f2369619e4e480f52c9a5e9c1ee83db1e7a598418c8388a36b2734c8a89d10fb226048da93b930ce50849738edd123a5d72ca5c0f530da3ae4b26994aa9f350cc4e48981084e62ec07598c3360e5094bd3911f139e23fc1ed8fe12cc253e2c9dd0b930da2744b9f9433139264ecc6c9995354d64ee4e890b930da5cfca1989c9139a237c88382f9220a64ec883986d3176273c05080a3349d64ee4e586070f4a64eca8680f50142028cb518ed933de3a5c846964d2eba) (q (ReplayFast.packedGroup 6 0x4f8c33799089f5b05c44e6533f9ae25cacb36933eb423275c0bb986ca213352488a947ea34361b44eb89d3234205dc4e79109342205c44e6817d02f6274446b8fad2fb60be487d83b3359a272c3cc860729822564b6380f91f164f9cc788e8322ce4b4c13e99ef211a69fc9039a0129526304a0e8fd31f6a24041a783151ed55b1e98a8c1926764684884986d13ae05c44e68177139e3eb487d96c7179a5634a589a7126fa33846759a9f18b26844d6689cb185a308461b8cf719fe2f7cd3a99a526c6372c4e9997720965614aa38efd1a92529c6d39339267e62ac8ff54c193a6275cc368171139a6b344e5860702ee273c3cc90fb05f246848849a1102fa05ecbed94c101f23e2c95098f11d06459c45f99ef2932423494e9a012952593cd0d54c1a212468498a8c19267661b44eb8171139a05dc4e78fad21f65b1c5e6958d296269c49be8ce119d66a7c62c9a11359a272c6168c21186e33dc67f8bdf34ea66949b18dcb13a665dc82595852a8e3bf46a494a71b4e4ce499f91ff31576b348d0910930da275c0b889cd02ee273cb638bcd13a6684462c8c2d18323ff4c555acd93a60ecc4eb986d234205dc4e791093422274492c817d2fb603ac21398c32f4e6c1c47f9167359a013cb009253200e3b74a6090d9133622c445f929d1046207c7d18e812d1a1a1c7eb50d9a2124684c3689d702ee05c44e697db21b2662aa60c9d313ae61b48d08177139e4424d088fad02e2273487d8dcb3186369ca60931518324cecb638bcd2b1a52c4d38937d19c265dc62c904b2b0a33acd4f95471dfa30b46108c3717c269d4c7f9af0a3433eb44eb89d505d2445469a9315183265dc670986d02ee31648259109139e05c461689cd02fa28946a4933b2342272c5ef9ae513a65acc61094b134e2372c4e48bcd26fa30dcac29b2d34ea33ac885933319ee33fccd28d3d1aa23f748a783c9323a51aa7fed04d1ff946867d689d713aa445469a9315183265dc670986d02ee31648258171185a05f46a4933b13a643ec8d08dcb293a3eb44eb986d02fa27544e98177139e44248d08dcb21f633dc88a8d35262a3064cbb8ce118b2412c0b88c2d139a352499d96b317c254e461094b134e230dcac2961722164d14997914f1aa234f4d0699d2a93b2f349be958d19d63084a589a71353e6a7461b95852a8e4ccc8a78d511a7a4134ce951a187924682884d1091f5a2d3c98a8c1926765274c3697db13ae05dc7af8171139a1e644e983b305f260f4d5b8bcd2b1a52c4d38937d19c265dc62c904b2b0a33acd4f95471dfa30b46108c3719ee33fc4e490fb229a36cc6b8979b209a66949b19adf2cda409c99e920d13a631644eb914d1b66630c6d38dcb2b6548367fe98ab241a659c6e28dcb2391442687d931518324ceca4e986d2fb6275c0bb8f5f02e227343cc89d31f5a0ecc17c983d356e2f34ac694b134e24df46708ceb353e31646168c21186e65dc82595852a8e35c482689d5222a34d48a68db31b964422826cb4f16c2559c826549da93a30644e5931517c254e4610986d13ae05c46168c3719c233dc99d94b134e2585ccbb93212b0a274c0bb8c59139a43ec8a68db31ebe35c47d6962d341a27245e6937d33a65304c618ceb2a8e4d8c9a18da71dfa59b49069647204947268e49b20a93b52744e95a0d97c2272cab39a0ca93b372c4ea8fad1f5230b44eb8b4f262a3064cbb8ce11ebe527462c904b2ace2d8488a8d3521f645346d98d711a924cecc3689cb17c24114d068c21296269c461b958531aa442c6759b2d265e51fcb369027299651a4d028da71d4e65a27afd86d139e05dc4eb4fad93a23eb47af95fd1e8e4732cf3c9cd131668048fc8427292252bc9d4982c9e8f61b40b889d6abfb61b4bed8f5f1f5a275c4e989cb02e205f44e895fd360e3d1c45f88b5115e05c44e681770aba5f6c3cd853133ce635c95790df2c093d1e4e989cb13ae459c0278fb7084e03acbd389d3139a262c2ae89d111ae679c7a396d907664ab487e97552ec957f6c3697db1ebe3eb44eb8171139a262c0bb855d13a2235c4e487812bfa5a8491088bf27e548864e889c912ae133c46b922129ea3c347a38fb4aecb5d944e84f5fb0da5f6c4eb817128523d7acd2cc19325a6694ce951218c0244827afc9d313ae61b498a8c1932ee33847af8c592096272c5f09539267652c4d38958502e230b46108c371f5a4f7467b961722c62754699962d22164d144e48bcd31865304d3a8da731fe674c69e8d71243267fcb36986d13ae05c461689cd1ebe3164670934326ae372cb20516399c2272c98a8be12a7261b44eb8c19267652c4d388fad1ebe05c49ee8cf72c2e2734cbb8c59209656146168c21186e35c4ab39a0d31aa674c675954735be39548b1854f0f0258b4a428d351b96369c69e96473069458e4e48bcd318653049a18da71a7e591cd0b966d1b964cfa9eec9d730da3d7c0b889cd1f5a5f6c9ee972b13914f763c093dd0a9e458a7afd86d02ee275a878d1151d7d3eb6c3689cf02ee275aad1c5b52b45488691089d0ad37342c686969b1f5a43c47af89e2b0db61b44eb58ab97be272c67089d119ee4d0cc558e53292a52ca798cf31315561fe28d987eb1d733dcc75598f985e2d3c5b0904f331d42e68278c36b1d733fcc755aa3837e07041a3586db0da6a8c17c99dcb547) (ReplayFast.packedGroup 6 0x153c4e59a550f0218944e9997f0f3a490ad2acb4f262a6b94a05931d17be272cc6a82f9342235c46a489c9179a69d44e9921d2dba65fc6998c5934aa0f4c1e48db31b4e2d848a69567209e4e5498f8e911832520cb4b9afb33e235c417c89c9179a68444e9921d2dba34ccc6a997f18b269541e48da707b60f745b0956713961e747489afb169e4c54d72940b209e4c749ca931f17be69d4a41969718320f4c47f99eb072e0e344ea83b30a9e11bc0b893f531924d9407c9ae727ce3eac38887130e0a020ccaf978b2bb2578449f93a922f2145c95559f1985a3ff4d4f99332216591c99e930f1d6e4c4481097c52cda51fc98d94bf30d2572ccf85365b42248744e4840b179a35245a783f521d6108ccfe89e12b0e086cd4f99332216591ccd7966d26ca51fad7dcb4f262a6b94a05904f263a4e5498f8bdf34ea272ca419697183235244e68c2f25d244acd4f99332216591ccd7966d28fe4c6ca5f986933e33544ad399f09d2368441e499eb29e65b744ea997f1396153c3be8e912f1e146ca1189813126620c9d487d10dbe6bfad2ada1113a65b744ea83b333d627244e598d505f25cf484690fb27fa686c4e690070f32475cacc9a55212963564e798d513a6693c88356699b4e5a6a756c9cf05f205dcc6490ed3122493423384551d595956d0883ff2ca96356d0889cf17be6b244e58b4f262a2d84ab3904528164c7462d82f91ae235248a698d52462640c9ca931f13a65b74cf591071a66028405191672b5a273461692dd2fca43ec6d38db32e3659a45e58ce32d4a46ecd969afb27b6442cbdbcd51326a5a6ab34da1105520ab4b3497b6b1ab68444e789c91d725d02d55c5b50b216c4eccf9b1335566352952d9f731e9393ea6d8e4f254949766a4911513a64874b9050f1a6ae685c878529f89924a7ac4fc8ed313d6b76a3f931b1aba357ca5f8d51113e64c4d6e98eea64f6b3c99359079dc6641a98cc74126316af6d5e89d4b393275444499c8acfb30bc4e6912b209167ae17c98beb11b27544c0988ca0eb27544c0981120e949b62ad9430aa6f273482b80cb2a6e49b2899d133139566c62d999b0ae8f6bec9ed58cb879e0bfcc654ed78aa23b5a998d3312e8e6082915c8873189610682f9840b2bf16d4caf51ada35a295c9155313a0424c4ccf5501b87a60ecc80d9106a8b3478c3ce9458b0cb1e2cc4c57d7af8a5f5c6d356d5a22a4cc2b08c7a50aa25bc4a2190a9939253648548fb4a6674ccc4ea569bacda409c99e930f2d363adacf8d31731dd5faeccf9acaa24358d4890532fae1e0ecc997587593aa3ba477583b330ea61e2997d6d3070d63cec7989d4a6671f5c44c955aad375f148109310a9073064a419722a62f65c4ac38ced262d58feb1f94cf2d3547167738eed2389599e1d182232ccd54e698a953935c96b1e9919a8d358d4c4e6e29312a237371488d50219b8a4082d4fcced353d4c3e6e5930eb0436084999510ba2164ccab90d721265d4cc6c109330a09f413cbf55903b2065faac13d82733e164b6c968d3eb15f62bc4e95483a90658429a8c6bd26a143fe2da90feaae755ccb6a54d3a9a62722c54d8a913ad60a620f9828b0e71e04c395ac3b586619297ace4b25e9520e8229482b0db0c7cc9b580db01a273ac86d5352e1603040d85af7aeb26bdaaefc8272f4561564ea898130a93a164ea88d1104e15748cbd88330b161e6c3c89d4a24344847d8561d83460674b0e553187a654c2c17c9d5130220bcc174e73b26e4f9c1f85581ab0239cad5ec7d135795daed0888df2ed567f65f98bf533fa465a7c1c9d513923e0c3c086251d0a577a7a2cf4526ad4076050901cb4ab0a64d2a52a789ba4762b6ad6d5254d50c62619430a3430a6479e5045a08a6b9280dc387054a406a879c4c921e568464e989d134224684c86919313914b8607589cb1f161df42a794a2b21b275cc8689d134224684970877d0a36237cc36854f310605c4b9589cd2d9641ccb3e830924b96436c3689d702e23384c3689d713a268448d092e1321a0be42a7943326fa33ac28d88df0efa620cb958db307660e1c6e58d71262a62ecd72940b263a53dc62c904b139635244e69b090f32528c9ca94b71f165614d4f9113294e6ba46d396cb22963ed4a34911f353a3cf418c8d32b21b61b44eb817113a268443ec91a1130261b428d92e129ee62ec4e589d70efa5f6c2ae923b11be620c91b89cd2b72181cb65863132a259f4c868fb51ede3e2c4e888bf2b5e2564a96964ca9ef61b40bb89d6a5c3273cc36817713ad654e4409952b42368444e792e113ae275417789d1234253dc4e598bb2aae3e2cc36854f224a05c492e52e1b422273c4ea89d70a9e5cac17792e1234261b44e8817124b94b86d088c5919c24c548d089cf31766b94a05931d2096272c6e5877d13ae34d44ea986d2fb64b842a78fd734be5fac7c5937d272a529cac29b2d1b4e442c8848e5526724cfcc3689d734225f6c8d089cf3176272c3be854f34be4df46708d3518b24c54d72940b25c25fac9ca9b2d13aa4c748259585221639547eb8f8b294e2744ad58bcd1d220ba488a8dcb2e564684670931531766b94a0592e12fd64e54d96986d16c235248a78d511a7a0ecc45f88b911623eb46708ceb234262ec4e586310c661e742a78bdf13a260c49f69135277254648039a4131d6))) (q (ReplayFast.packedGroup 6 0x273c91b89cb219e1df4d0889c908160fd41f991f9349623fc41899511fc66a04c5386df208d41fed08841f20fe0f4c83183012d75579e4e6846f3422579c7269083046e4f844ea845b218e0ba41ee89d3084e415cc6f946d2c0262747cc8a33009e099c0389678a7c3273423795e71c9a50cc9f089c911a21544b8790053132420cd0889d3084e415cc91960122fa60640279b2aa7c308dc8f493e113a5579e4e69a1113a6579c86383db07ba5e12af3c9cd08de579c8be9622abcf579c1ee83db11fe50cc8d589d328f227544688d33139648c45a793152ace2d84822940b2af259f44e6912b185e3064a2f98fb263e501c7fd9697342248745ef8da71a924694913810d01ea55ec8308bcb349a33dcd4f98f534926084c778d51326a4ce4cd790532a024d547ec995932da3b5a913d5e707a636cc1ee83db11fe50cc8d589d328f227542a888d12e1e34cc4e59231169e4c54ab38b61208a502cabc967d139a44ac6178c1928be63ec98f94071ff65a5cd08921d17be352491391f934c6566c67b8bcb21ae692484f910b18b6446a913d5e711fe51e44ea91a507a636cc1ee83db286646ac4e9855111a25c3c69989cb24622d3c98a956716c24114a0595792cfa27348958c2f1832517cc7d931f280e3fecb4b9a11243a2f7c6a49ad918b65efcd4f99332216489ca3c89d528661544468970f35b23ae4af35227979633dc88dd1a528661544ab38b61139a44ac617914d1b4e35245a7931731de3544c9a9339267a62bc9aa90532f8a408488d8eb7244e370ca5d930b19c659844ab90af1fc1579eaf389cca8f368444e4971b1d7227344e480f513a66844bbd842321d6651407a9a1105f264e489698c9071a6582c98d355113e64c4c5751ab939a11bc8d598bb28f208dcaaf99d103420334b1083db2cc146ae8d59433139a6844c3f90c707b60f74bc289d2b0ff272c2f6878b0aa22754468898131325824c3f970f2752610447f906f21ae45e4a6c895512a219142fe96cd235a1d04bc0584193aa1544468970f0f1662649d489810a36272cd0892e330821a7c2fe97412d9a1b5c8058fe5235a4c0c930500b939617f4468855128621e2cb0483f12f3247e4c4593b92016468c2cb90aca3572734d0891ab218e0f6c1ee978513a546ae4e689c9041e03d4d08840b08de50cc4ea88d10a3626048d5977b34960c248c581a5034e564ca809166b247040c8bb9923285947ced0b9313a37a4c4a8d0d66d2a175f148105aab89926aaaaf3c1832a955d7649f89cb0aa21e94bae91791f6a55c426d88f12bce3c1c3579413a826542a8d5c3f92356692aa19da1113a65b744ea94332eb2272c8d0923128661e043128bdf207254e4d729a1113a647cc87d8db32dba2754cf596d3220e6c7c69982f9076660f490e8d712ace427c3ce970f34be444c7f697931b4e4ea472d88ff3592640c9ca931f30f6181ca518cf725ba5c5c61690d10e2645f4bc595d9350561ee4e5923135ca2f7ca9c9ac9320640e49ca931f1b4e559c4e68c2f362a4344b4b917d234a573ca6c87d120e233dc26e97ff2e2d396ed0889d32dba27548d09433213e0be41d9983d33d65b4cb878781139618943ce8fed2f26369c88991f32ace2f7ca9c9ae521f636cc8839b1f1a6648746b893fd34aa30b4d848c19272a40ec67b92dd2e2f2f7c4e58d49169e2d84d6494833492442cb23933d261e3adc98890212f8a59b4d67d47f26366b3cb8b51a1b422272420589cb28660be44e983b3307a441c3ce91a131965e4c1e49aa52f72030cbed80f91cb661ea8d0d56717be2d3c5e69a75139240e4a9c89cb286643ec6d989d3220e6c7cd0896dd1a662754cf583b3243a0be46b88d491b4e45348d08b61209e4e5498f98d518326beca69969733e22d3c5ef9539179a559c17c9a1113a60ecccf596dd13aa43eca1991a107b60f745b0904f2072441cd8f9395263e69d44e598d529a65a5c6b8921d1b4e34cc4e48c19071a51946a4817108de63249b280f91f5609ec67b9a492216591ccd7966d28fe4c6ca5f92a4b0f761ec91c52a59aa2569c95298eeb1ab0f741ed88ff1b4e68444e4840b13a650cc8f996dd13aa67acb6982f9076660f428d877d246e2604c41913127524ef4bb58ce32b0a635430396cb294645e4a0187d730666232c6ad43334220be44e983b3307a5b744ea976b19c663547ca99eb2da61df428d988322624ea4ae99567179a27248f99107363e34cc6b88d49139a663c0b890d108de6cb40d081a50336442cbdd964701f218d49f399af1f566444041966d2bb21b5c938947f1f3a3f7cb4a96cd229546864e5879d139268449fe973d211a27348eb9a1b2b32401c92991a1212950ce87d9a1113a65b748839b1f1a660be46b88d49169e4c544e794332fca05dc05080a316c2369cb5191672ace11bc82289cd185a502cd4393db36122f2c9ca931f2376040cb2a8eaca3774534ab38b611b66684490e8b4f13962f7c91891bb19ee4b74b529a9f2a9263d488598ef2f6d50ce4e79a11234e27229edd71b342165bed0882f9020605dcb30923331920dfccb7837ca07354e481c5a9b9fce40e2a9cd53935356b9ed639a9aa627409cbe295f5262569563be9a1128365c647eb58d5b4226354d2a89d32dba5d644ea596f876a0eb41cb996e9d235f149895a3d87220a9cd1e5a55b1aa) (q (ReplayFast.packedGroup 6 0x68444e9921d19ee48c45a7956716c2411498a940b20fe6c246168bdf350e35244e78c5b272a4c7c96e91051b665a944e79a111d725c6ab52cbcb2d4a656c96898f5250e60849aa8d3328820f6c1ee9784a6ab33dcab38b4f16c25a94c7a9a1113a648748a68da71a9263bc6a8993526724cf49878eb726224084be28ebf20a6572c9aa9959266662bacfbc2f9342227242058bcd169e559c5b09045262a502c83f9b09185a579c4e587a5350e50cc2a8914d1b4e3524cfb88ff07b60f4c6d989d3243a692cb68994518b24e5498f8cf725ba4b848fc9403261256e47dc8c192c2a3ff496898f5250e6084a5f8d3308b64334b338071221267bc2339905267254d499e9601261e566475b950726224084be291bd325a0ecccac925524b2539c80395d933d23b7445898daa5c32d3cab38b61208a4c54a05907f3612651462c9395350e4c7ca1995e734964b7467b9a1133ee23fc1e989d3243a36cc4e4840b179a30b44e587a50c0e45346d38d4925c250ccaf389cb0c0e41fccfb88ff07a6274cd089a4b328a668c5a7956716c2411498a940b361231649ca9a87263e4b7467b921d1b662f344e48c2d17be45346d38d491e7a108c8e890cd04ce67bcb678935344e5d7483d98dd1832585498b98af25a24a1cc10992d23e54b861fa8f8b25c252448a08c192c2a56647fe92d12c0263d4169928730424d4ca3f9339267a4c3c75b931120425f1475f8d51076663bc9298d33200e59aaa5fcbcd13922f7c4e58d4931de3544c9a9339267a4c3c75b931120425f1475f90531aba357ca5f95cb326147465a7956716c2411498a940b36124e54d43931f28664b7467b8bcd139230b45ef89cb229a369c6a49a111a66474460c96151ffa6924c9c98f5221663bc6a8993526724cf49878eb726224084be28ebf20a63574ae5986926aa5bccc575945b4966324d08907f13a62724ca28f772ef6272407a9a11081644b4d1e8ebb25b14746c1790cf322a3ec2d25d4332bce41fccfb8eb9139167de4e488d113961e94303855134226064cfb89cf13a65cf488292cb249a4234cf7845b3346686ca4891412a824ee480394ef2c06566436594fd0a2e3f8cd2591d0b3ef2724ba09a10a0ff0be483f5ab981f26844ca29a63357253c283fd43311a2154483f970f08de579c4e5860725964fd447f91a529b267dc9e3909f0c4a435c9d48fb52ac229b4ae784dd251a1f447f187052b0167deaf389cb0f4a50cc2a8907f11a211bc96588ff27ea0f741ed9a1113a648745ef9ac9169e559c5b09045262a502c918990319ee5c3c7d48d33350e369c6a489cf18b661fc9ca9483263e5a5cd24910b1d722f2ccfb98f531de3544c9a9339335e414c99693550e2e6564caf895721ad56063859580a0ff0be4af3943311a227247d489d320fe43a423792cb3192462c22a8fc907ba0f6c47f93f513965b443d28551076660147c580f927ce3eac04195e125562584c7987a50aa255c4caf88b10e225bb2c79d8f3130a1c4c38b92a1133222c49ef58f3abb224fc9d498f3115653f2c02d4332bce3ea44e983b31a922d3c98a956716c24114a058bcd209e23444e4907f3422102c874846f259663248c584551f9231649ca9a87263e4b746998cf717be6b244e593f511fe6014a419a49221648743038da707ea47e421190291396181ccd189c908de50cc46887a50aa26844a48957132be63a431888ab11623f4c38b87112c3a578c9f78fa5126a45b41b595cca05340a4041808122ce00ec96c991328fe4ce4cd78ebf1aa263bcc7a99f71e82394cad399fd04f65fe2955c9cb0f4a181ca489029abc20d1c803941d20521c3438b85170b664aaa7e4c8ff2866272cb689a110aa2651407a9a631eee08e40df977b21d665847e483b13546401c15f8f592e9624f449f99d722ce45e473150e985f227242378eb925954cb64e989cf08de272c3d29661265a020c0df90e8a65b0ecca1988d10aa25c3c4e5932d068e3f94abc95d8a65b50cc46885512e1e0eccb308347215e4cb4aec5579a8f64ea2999d707183163cec7993331f69579e4e695e71f522752af3d5e7139e55e478f962d13a53c7eabc9a11139268fc4e95579969e4c54ab38b61208a502cabc95e718b24e54d4789cf286615444e6912b185e369c6a49a1113962f7c3ce9ac91e3e48c4d8b8fa92d2e34cc4e9921d19ee692488597ff18326c64c7a98ef1aa264d499c90b91a922d3cab38b61208a4c54af38c59351e502cabc939517be6b244e594331e3e6c5cb4b89cd1f5234cc4e785510f3a275467b9a492216369cd0889d3243a48c4bff8c19363263d4c778d51326a4ce43c095bb1336266446893e50c4a51ec237840b05f2552c9fa99af11fe573c75f94150fb2633a85ccbcb315e4d5482982f9335d633ec679352afff27544689431305e5ffa78fc9cd1e3e2d3cab38b61208a4c54af38c59351e502cabc9395139a44ac6178bcd2172524cb4b89c917be6b244e58da728663524d0889d319ee48747d48d333492442cc028c1925d26afcc7a933931de0be46a89237335d3c7e7d489d4a46f3afc82994bf30d24d54ad398aeb00b3ea44689a111392102c4e789cb0f3a15442379805246e2604c178f1f32a203c47c580f932224bdc83086df2f2a23fc8c5906709ba06940d0917920e21ab493c5951b05e260428d855111a2) (ReplayFast.packedGroup 6 0x55cad67cd33359e2752993cd3313aa33dc67194c731de354475f932720a56a1ed4389d6b15f272c9188bdf2ace33dc5a79959315e464c60c4e4fa9b6533c7279ae2a4db234493656838efa5a0ad43da11350e3e4cd4383c926fe275486389cd3422274cc659433139650f4bed817d02ee6adc4e7543daf266a1a9bfda1113a66a1c1e4937f2fba50f44e7537fb4226a1c4e998cb079250cc4e5937f2fb605f40bb8171139e6adc4e6537faf266a1ad5bc55d0f326adc9bf5a87a866352498a9a111b4e4534d4397db02fa05ec0bb8171139e31644e68c2d0aba6c24c5d8c19267665dc8d889d51a6a44544e98cf731be487472996a734b24e5498f92dd20da515c3c09a3f346a2f2c5f0958d34ea517ca4798ff34925efca3f98f5267263bc8de95f527320f4c6d98e90a8af68444e480eb28ae567ca6a548fa926523cd895399a73255d28d8da8702ee273cd849a112eb2274ad84d433350e05dc4e7855d02e230b44e68c59342205f4bed914d1b4e272c5ef9ae50f3254e481c9b09356e4e544e48bcd26fa4c7c205969713a633dc90e972b25a236cc8d883db22ce4f9c01d8e6b1832586cd438171139a272c30397db02ee273c4e991b1087a10fc0be94330aba1e64d5b89c934220f6c9848f3d23a20c54af08fd3355226245ef953935ca6c2481c8c59272a4c7c9be969719ee4b4492e91670076102c9f38e6b183247e447f972b1b6648745e68c2d229a369c7fe995f31ea4a1c8849339267a4c3c75b931120425f148de992d076665641a89259200e68dc7ac88e93399586e4ea8d3524ba69248849339267a4c3c75b931120425f148de98ef1ffa63d28e8da87286605dc4e7855d2fb6272c0b889cd0f326adc4e49a1102fa46c48b383db13a64c242118fb72e5636cc90e8c5923a146c6a199a87139605dc4e78171139a1e642ae97db356e2724d0889d32e5636cc90e8cf702fa102c5ef953935ca6c2481c8c59272a4c7c9be96970c0e45346d38d4929025c648469a7f05fe4e6413e91b11fda4504b0d89d51a661e1cacc899b3492405c885947f26724cf49878eb726224084be28ebf1aa20eccc779095298e0a746715991a936435a978d63525e23ec27b0c8ff28816a1e8a68da71a922d3c98a9a1116c2559c822940b350e3d844ea8d3508b60ba488a9991139e3164c5d8c19296240ecb108fdd1f524e541ee8db3185a274c67b92dd31be4874d1f906d2d4e2f2cb91904d34925efca3f98f5262566467b089d5350e684408189d3084e6644919942d07ea101cd28835306ae3facb32946335666242d28c9d3084e68444ea82e934a201c48b3804f2c020a6cd234f6185f26a1cd0889d32eb26bdcc488427139e664491983f5080e63244f09a4f3055637e4ea82e908b668444e9842731be3d847cc82cd04f6099c0389601009e59e2d43cb4f262a559c5b09045350e502ca1995e7229a369cd0889cb17be181c3d29ac933ee275469a845b05d2599c91889d319ee640c90e990d11fe0f6c1ee83d31b663ea48c58c2d33de6034d08978513a560364e78c5926be6034d8b86252a824e5460c92d1349251ec98f9ac3264a49748849339267a4c3c75b931120425f148de98ef2a4e22e4a6398f52bf2338cbdf91212a3257fac86d9f713aa0ba422d924caccf67dc4ea911505d2116c69a95e713962d3c98a956716c24114d43940b28663524d0889c9179a102cb33904f13a6643447f83db07a633dc7d4918b33de119c94189cb13aa116cd0889c92cce102c3d286070aa203d41079a63126a5074d1389412eba3a22941cc59272a4c7c96e906d250647e4a0193092b7201c4d289905065e0ccc84c5283969e4c54ab38b61208a502c82793951f5230b46d99a11243a2f7cd6489cb0c0e45346d39433126a5074d1389412eba4a0c60c948331ba41ecd24931722124c4ec779312b21b0ba422d924c9d133a24c8692831ec23efc73093a9212e43d4a7e59f785f26844af399f713a6487483f8c2d17be6b245a7956716c241144e5923131a633dca19931528166c24d438d492d4a18948828db3328a2f2cc66976f263e4b74d22963d2866579cb529a45139667dcca288d10aa25c3c84f93a90c4a5b4430387a513a66ae447f943912c25b6c89088ff286623442a8970f13961f44ae7917d231667bcd3595d90fc253641d99728b57341fc6168bdf35922d3cab38b61208a272ccfb923131a64c54a059b09328a2f2cc66976f2bce6a1c98f92dd28665a948828db30c4a427c2a886070f4a2344d0889d3243a33dcb87914d1b4e3524c0c90ed288267bc699954135724ee4a1895f91df254bc97f94e119c669248a594c7221651fcb8d5ab9b572435ab1ecc592c7a6c5ccad92d131ea4a1cc1093551a66116cb1088ff2c515b6e312878109865b6c87386a129b216e4c7e5439a13e4f1c46885512e1e272c30399a32872692ab8dd8ef2672354499e8ebf1d216ae69819602b28b272ca1995e733ee5a948828625213e154430387a511a25c3cca289cb0c4a68444e987a50c0e6ae4d31971b22ce668cd6c98e511fe3ee475c5945ac7a6adc366994511fe58a2ca2d08d33764ccab14c9cb0c4a274c46885512e1e1e9430383b3117e22e4afc91210fa258a495a94d9200e5ca2d25c8ff1396189430399a335b23ae4c725333b34660ea75cc7e122415a96af389cb33ee))))) (q (q (q (ReplayFast.packedGroup 6 0x5b5c4e790cf279e44dc87788cd0ace1e74bc79383255e471c7f19855358a231437a88f12b054b2617497e5139e51c44e589d3218e433c3ce85672d164b241ed83dd26554b26174846f1392440c9648185030e0c7cb4e8e831f6e46faae0d3892fca273ca389a9313956716a2280f93389431e4ea82e913a6431c1ed83dd2655431e86389d4a13b1be437a96e6aeb71e748c384dd11062204bad9a6ab0db685cc3652d5a5aa64daa07d0cf255962b6c7a98acb0db4d5c75f582799ee692275fd3391d7d62b694398ad304d4c664c193189ce7102c73983fb30da605ace2d22f338949e650c9278a9032744a408e9d281d4e264eb82f9271139ce4e4830f05ea0bcc739567187925b7cb384ebfa67a3afc84e5389a712538c4e9538993ae27444e997e5139e51c44e59389139a4d7c4e491732b826454adc93ed1f7a44faadcd7e5139e4e24a3889cb2b722732ae0d7e5139e27449c49471139627349af89d3139201043cc86bd13aa499cae0826132f645ce1ee9172b13f266cc4f5a2bac8e59b49add33d213b5f14a0dd30f28354e269c494e313a54e26bf289cf2712266c4cc909d1f52274c9ad89d113ae11bcd15947113961e744c08399300e22e41d99a7d214a54f445497cd1d3e09f4891973d2f664514a33538993a65f944e789d128e2272cd8789d72e7a0f741ed913eb45727444eb97e5139e51c44e589c934560f6c1ee913ea28b272c77284db228a41c2a0dd02126223ada9adc9d12fca273ca38909d104e4d6c4eb83c928364e244e4541b939e159c4e5877b2836697a9adc9d126b64274bf289cf13ae51c44e590cf1302274c7d4936f270e0f6c1ee913ea70f275c23788ef1396272420588272d3a0fcc965993701f250549c38fbd1f62461c43888d1224541be67b9328a6b74274bf289cf13ae260441389d11f5251c44e5877b0bda159cd2f935b0082102ca0d88ff20de3d0c28c9192a6b7272c4e786250ef61e742b3947b34be23bc2f689d7219e209c9ad9073283623fc8378f430a32149cd5e918731654e264eb83c92d3a632cc9b80f904c64e22d15c9cf0ef6159cd159a5ea13b3ea44ea597b88165f944e7953d05760fd43be8f8b249d4c1ec7a9747315a63baa23c8ef0aa2587abf2c9d32b522754bf280f5288e275c4c09a7d294d511e4e989d72f5a62dc4e895a92fca511c9e789d534fa260404f82f921f253cc1ce930701ea65ec4e58217213a43ac1d9860722321af486790ef2da2159c77095ad11fe5b5ccba97e513a656a44ea89d7288e69f404f82f921f20e3c1ce98b72f5a03d4875821707664c1ccbd846f030648b4cb082093036588c0df8ec535ad65d67c7962523f2108cd018fe3226a535cbf690071f6a650426d997525c956b64e890ef2f3256b49df5119afca274cad489d513ae511cd3e809f05f243e4a7998b713a25eb498380f532f6272c10b909d0c0e4464a7492f32f1245a47db9513303a22d445588bb1fc65894d4b9b2523f23a52c0ec9d32b52275cc5b981d13a15e264ea898101ea4234bcc97052f12179c45a8fe32ce63bccb8e57e59392274cad489d513ae62dc4e897e52e0d41f64eb818320f94c1e04f997b1396273498389d703065cdc10b80f5041208c411c89d3288e43ac867948b13a256a44ea9a7d2f5a0ecc17c846f34ca4f3cc0d96ef2a96588c76297b32bc2401c0418edd3451606e4ea936f130227444e590cf30ba159c41388cd293e606c89b93ed2c4a51548fc98a72221522e4eb98b713a55cde4e689c92e6e2754a4589d132d65c1aa45c9d3316e275a9adc9c90ef6272c3128ee926b55cdead489d2a6b73bb49ad91ad1e8623fc981530793ae5adc08689cd13ae060c834937522cd43c64ea8d3531de43c29a0c52d25593d0e4e586250f3a51ec86793a929b23d0c9a09070a637352469989d528fe4c6c98393529d4b3a94b9b51e19b4e646a7b4cf691391606ec2e981b255a59347dd90cf07b64782d49d0cf29ce6a4ab1cd63913995e264e889d50fb22604bc494470bce5c12a53d4a72916593447f965ab23736cc8a6969aa77f27344e587a5335a27444ea87d9119a26049e790cf226e5e2494e93bf1fc6646ccd18923258d64d64e888cd0fb24efa9d8c8e933d13da62668f68af1327444ea93cf2fda23343ec97889fef27343d28ff6a93f260446687d9293d3e9e4e888cd0ffa1f347d356398f4a58e2979c9cd32f6272c07a821725e64274bed93b0b2f765ec4eb5b11b3fe6c44c9a57938af616a28e7c9d702ee6a1c4ea91cf104e23444e58551332a274cbc99a1102ee6a1cd319ab32b46554abc9c9c92f2661faaa9c9d50a366a1cd0897412aa623fc83a51cfa036275aa2cc5fd127e1a7cb66501bb50e275490c8d33169e2f7c81c9539139668445b09567332a44ac80d98d919c6274c67b921d28b227245e59231209e473c99098fb2652585cc999b03235267fcc7794c732fe316ca49501bb50e272cbe89994a35346a46d9914d1ae2369cb4d51a9b4220f4c20f94772b2e46a480d545993aa26040bb9a110a366a1c8d397412ef651648ea88ff3052153ca4490730766628ad59c20f01ea6acc8f455a3a3c65222734da87281a39a2931d2632b45632e1e49670a0a72754d43917920a54dfed2797592165414ec5e9052b5c7559c5a78b6132e263bc67b94c6a3272234ab95053a0e6) (q (ReplayFast.packedGroup 6 0x23bc4cc899b0f3a67a4a44972b24f61d84ba09a63286e23fcc0892e71f6a626c3e599ef311e3ec293dd35b3422275cd1f89cb350e66540b899c50aa223bc4cc899b0f3a67a4a44972b08166444881927b25ce443c2f58fb50f965d6cbca510fa6b668444eb9a3f13966a1ccca99c5122a45f4887568f939e060cba09a63356623fcc0891e32912626ccf7968e9f0f3e1c958540fb50e539ca074f8993961e74d4399b309ba54247c49070a2074d6cd0889d7347e272cd43999502e223fc2379102a8b3275c9ad9a11347e272cd439995338a4d6cd0889d7347e272c3129a870aa21e74a44972b28b2194c838959926be5dec97d974120325d2c47f97f131354d7ed08935b347e4d7c4e559c587926712a2cd35b3422275cd1f89cb0c4a17b42a89a8711de26644cd879d33d252243be972b08165164ba09a6311fe46b4d6c891525ce626c4bb86fd282a3dccd609808a8b3189486799110d8e22fcd4395f927725e9448a8fb50daa51629adda8726b62754ba6888d1f1a6bdc4e589c9239e273c312851b0f16275c2a78fd7284616cc29399b533624cbc7cb88dd317a4b5c36886d51f420c2486493e92ae55d369ad89d535ee272cd4399951f1a4d6c4ea8d3335ee473cac6518193aa26044eb9a871f6a41ccb5f87d706124602ac6c9cf0a9e6a1c90c8c59169e4c545e5958d28166bdc5ef9a751392272c9189903272a4c7498f851b0f165d346719585139e1894a519b15365a6c0c6178d7113ae2d84ab3909f26de05c48e191132e8e6c44b3690272b3a51dc6d997d7267a506aacec78b34225cbc201959d333a4ef2d7bc9c90f16275cd089a871f26109cbac9af707ea5e9c4e783f10bda54ecd27937f11fe05dc84d89cd2e86478c4c59a890a624ea4aa184c930ca3ce48cf535b9f1a5b74d084f8d93921e2cd088f8d139e29ac4cc899b26b62754b0497590b66272c3c589d52c126a1c413926d11a2146c4e79a6f330a16e4bca91ef33922584d6c535ba6b6272c7c689cf14d6275c7348fa9139939a6d4388ef1cd23a6c8fa4ee79dce43ca9adcf8d26be2722945c9c9350e626caeb869f0fca4a2a9afd35f1f52273293dda8707f649ecc14989a9f1b27243c589d7350e68447c6935b13965f74081855122ee465c4eb935b139650b41ed8103139245dc2a894250bda1e2cd4388ef2c3251bc93187652a8a2732b0cd35b139627243c59a1113ae040c21383f5350e23bccf097dd22ee05dc2a88f8d1f52273473496191152508a8cbc9d50a36260446888273116465ab0cda87139a58644c5853111de040c2a893a930064b9c37286fd0de63f54ce192c31f6a49243f187cb1eea3ec4bc388a3236d55160819544a6b727244eb9a873422154447799b126b66a1c7d49994a6b727548e7898130ca5f74c91589bb1366a1a7c6c8ff285a3e348e75907b50e3ba4c8354c39b4e530c9ad5455a8aa5f9486389cf28e2272c4e69b0f27124d7c4e489cb139a1e6435e8607335a159c20283c907e648bcbdc8f3b01f24fe4830899b35fe272c86789d50fb24f3c87788cd139a1e6435e93b91f623f8ca6b8edd287667d480386e923824ebccf789851256547444a98c4b5ff27348469a02a8ab431c4e697e5139e51c44e58607361e27544c093890fb24f3c46687990d7a66b4867913728aa3ec47f1913528761bec3789aff123a4702a2ac9cf0ace272c4e687990d7a18cca2a9a03249e4ea437b86ed2dce248c8e05b0fafca273c86389cd28e2272c9af89c913a66c3c1e4944529fe03e4d525b0fafca273ca389389218e6c3c53589991336272c4e68f8f0c0e1e6435e901f33de47047fb87272762273c37986ed0dde528cb7388fb27d9407e4e982e9203e0f6c1ee932aa03f0ba48765b0fafca273ca3889cb361e407c1e497b8a03f5f944e794711396431c4e687990ace3e3cb6886bd203e48ec3bf93b1271256d430390f733de47047fb86e70dd6558a87bc9d305d20ecca8a809d2b214ec69d890f6b4575b54d0b9a2aa18f431c1e4970d2fb6552a863d7e5139e51c49c489cb13a65c34863984b2956274cb86846f2fb60ba488183db07ba4caaa55c46f13021f644e790ef0d8e1b14bed85670f3a0be41d9906911fe5b5cb2d94ab133622c445c9427304a67a49e454ab93021f6446689cf21de44dc2b3879d2f1e3f8c462942733ea23c4a55584b93021f6446690ef0d8a1b1c89b856713961e74413984b13361d6cd2d86c50d8e44dc2b388cd30961d6c4cd88ef293e209c4c087d921de5f6c4e5879d2e0e4ab4cf499b309ba41c47ad8ff12cee1b6cb8293c912b223fc96a83fab4b76124d2d9825255a5c14cd984dd129e451c83850c79f522752b86d70d27125f944e794711396274c86395c1219e4b249e7913708de26043ec90ef119a1e742b3968b13920ecc85282f925da23fc1ed96d7227e505c87c839d2706266c45888b933ea4d84a4d99e9213a493c31a863327da43acb12913508466152976c2f9139e433c9e7913708de26043ec90ef119a159c3ce92cb030e4bb44cd88b1117267d49b0949b33d264d437a909d2e664ee47479851230d64d692786350c665cf4b2693b932694bb69e789810fb2273c3ce85672d162724bc793f9238e4bb47f1964d294e3e9aa55d4d71f6244d47da90072956136c1a3889d1fa6404c2d75855b28252aa9c1c9810fb2) (ReplayFast.packedGroup 6 0x6a1cd088fc10aa6406c2a88fc0a037672c80d9ad533293f064eb99e1139e3f04c419af731065b74d085af7b5ee406ac41cfc10a3627243c589d733c2273cd439a1111a2209cc41935b239e5f744c099f332454d6e7e089c9350e4d6cd089527288d3f064ea9aab350e3ea4cca5aabb422272cd1f89cb3422275cd5585530aa2672cd7b89d4b557272cd7b9a1113aa5b744ea89cb084e275ccf089cf02066844bee89c92b3617b43c59a8711de6aac7e0851528865fa42d99423320e478cc5e936b11b6232cacc92692366432c73390572cc657eca0a826125ce3e4449c90b1139a48d4aa25aabb50e23bc4e5842713ae67844e7810334222724acd85ed0f1650b4a1283f511fe0f6cd5586fd283e4ea4931954513996aae4e4878b3556600c7d489d4b00767844e79a111396040c4eb842707ea5f74a1688ff2752600c37986e5080e50944ea845b02ee6a1c4e6898b0a624b149618fdf2be649248f8804f033e416caf6926f27556786d0899e1273e433c2a789d51302146c3be8e693162102cb6558b1b3c268444ea9759239e4e7c9ad854f13921894c584e69b3c268444ea89d72eb2473c734840b2e5667844ea8981273e433c28d877d26b66a1c8aa98b12f1e5f64a01906530225afc8294e698efa4e7ccf09a1113aa39a4bac91cf26b648ec35e89cd1a665632cf0ce692dba68429cfc9cb1cd26844bac96dd13a939a6734939f0a2a6a1c4ea888d11a2209c8af4e69a73e1574d088e69347e46044e54e69a73e2724d438ee31dd23bac73499e126a21df4312855d13ae273422d935b310d67869cf8eeb1dc63ba42ae89d713966784a069a8711de4eb2734d35b1cd269cc9484e698aba275c4e58fa91cd22732948cfa913994e7e9cf9a11347e272c9ad9291239e1574c17978f312568aec9998ef34554a469489a11273e102c2ae877d26b6275cd43972b1f522734cc999ed0c0e262cce786bd0f325a0c96397d928061f94b215291a73e6844d1f89caa73f27242ae935b273e2754b1689cb239e1894c58539f939215749ad9a11350e23bc9cf95272c3d4e7e4eb89c90bda15743be935b05de4e7c4e4877d26b6275cd4388ff07a64a448aa99952e9218940b8940527521b1cb37928aa523275c1e483d311fe68441c882ef139217b42ae877d26b6272c2138e69281a27349488fd92d1a53ac4ad895722ee5dfc9d2938d24fe1b84ae7941524d6543c95b845308723f441ac9536a523272c4eb855d1cd2273421383c907b623fcd08839113921df4d5593a925225dfc1fa8f151ef6573ca0a938ea73f4e7c4e594412b754e7ed08973d13921df49ad89d71f26109c9cf91fb290e1b1c8ee955928de4ee4adf568db50e23bcb46855d127e24f49d4984d22f213243d094129ef74d6c8be9886a523275c1e493a911fe68441c882ef139217b4b97840707da600c48994eb22fa505494883b31396109cd08839105de0e247bd8e6d22ce013c9d58e58a6b7275cd08935b2d1e273c8d391d4ad1f153cb4789d726b66844d1f89cb2c125ad44ea877d0a2a102c4c090cf2d9727547758ee31dd26a1c2d9905333664192b5ada873422153cb5a90f533615826b04968f1dc63bacd438ee926b668444eb9a3f13964d444e68a6b0efa5b2c41392470a2a5ef4446840b338a5dac867902b282a1f449448fb131120c6c7db9a9922cd5b2e9ad9a11347e6a1cb478ee31dd63ba44e59351139a3ea44ea5181b50e1e74a2156f1a3c65bc44e6568fad1e4d6cd089a3f239e273c4e591552d1e4d6cd0889d7347e473c62c9ae517be27544e791812d965b0c9ca89cb292a6a1cd0c85fd2c1235c481c98d919c6412cb95921d20de36cc90c8d3316c26b249b78171362a6cb4d8194c3079259c49a59332a98731645a79ae517be273cb6596c3272a6cb4ab38c2f13965254d439a191dda369cb2394c32cda6c44ba382f934aa470c47f8f4317994556d43854f22a94cce8469332a3035a3cb0483b3230158264ea8981350e63649ad9a1113ae68fc8e789cf0efa272cb95851b081629ac46888272c125f8c4cc899b1d0a5414c41950322a23e0444585fd23ee685416a96cd0e7e47bc4b0907512064acab47da112d1e5b72bb5c51b0efa2344c418981350e5daca4699aaad1f4d6cd0889d7347e5cac4e59a870aa26654b47935b3422275cd1f89cb350e665447785512e561df44cc899b0f3a5224cf499c528b254e42a8935b3422275cd1f89cb350e23bc4cc899b0f3a67a4a44972b08163e2c3b2875b2fb2500c1fa9437350260a4d0f87e51f6a626c34087cb13064624a2792e710da3e1ca845539aa72146cbde88272c1239cc9b7898111fe503c93382d5332e6044b2d896110a24c64a845539a6b668444eb9a3f13966a1c2a8879d29126654477972b081605c4a9c92fb0ec25d04d319a9311fe687cc0897cf1fbe3ed4c4d8fc533de454cac88f5d2e9656648c45539a6b668444eb9a3f13966a1ccca8d352ace2d845a78bdf2a7251645e6904f338a369c8a685510f3a52243be972b1b666b94205931518b2615cc889a8f272a663c61786c72d2e503c67197cf365a44e4d819103292a33dc8e1930732b261b2881d35b0aa268444eb9a3f13966a1cc8886c7220649ec867879d2912266c4cc972b1f6a626c4c18f89117e5e9293dc9d726b66844d1f89cb350e6654ce290cf0aa2))) (q (ReplayFast.packedGroup 6 0x3d44e48103139648c45ef8bcb1f16678460c9a87169e22fc46096312e1e40b44e68c2f22564c047619a3f0216043483b88b502ee65546d39ae4a05b272c4e485310c0e1e948e28ec72ca240b4a6c92292c2243fc9d4896312c229b49285ae5b50e275490c99e1183268fc07a89c90206272c9188b4f35ca2f2c5ef9a75333e4c5499d94b135964c7498f8b612ace65c4b4b8d33304e6c0c086810b20fa36cc4e990771f164d5c62d9aaaa62f3b0c4ea9a3f01ea27246998f1b1ae24c5cd1f80f51392274c78d99eaa62f68fc07a89c9350e4864cf08c190206272c9188b4f35ca2f2c5ef9a75333e4c5499d94b135964c7498f8b612ace65c4b4b89d3363e609cd8181770216043483b9a11243a453498b9a3f01ea27241b89a872432678460c8103139648c45a79ae517962f7cd3a999f262a4ceca589acb263a4c7c5b0956732e25a5c4e99b1f2b0e609cd8181770216043483b9661342233dc9839b112d625664b7f995523c15ac60818f8b2d625df46d38ecaa62f2734617912b262e43ecc7799551b666c44b344ecba1f6646a761c9d3342268fc76183db07ba5e12b8fd4610d0a5c7a761da3f02ee50fa773cee51dcd3a4e7498ec31d962782d11c10b1c86391cd114e879d0e5fbaa38d47133c159d64ab96752c99696699d94b134b25dc4d3b521ba9e60e5490d89d4a6f327541329378a43727443ec97a0afd73064d46933b264652c45ef89cb13922f2c91899bd2fd553ee08394faa093412498e921b18324cea93cd1d31392088493c96f8aa572724202952aab871164ae14f8393aa0e54a6f5471afca51c44e75a3fa1f668fad1ada3513994a2ed4393a92bae1f949f689c90f024a2acacc9d5350e209c4688ee91dd661e29abda8713aa48646998cf7229a4c1cd888ebf26ae6564868917d1f0568fe17c8b4f2ace68fc4e599e116c231645ef9ac92906273c8aa931518324cecd7294b1272a40ec96e8cf73422274c90e8db3229a6a1cc9c92191fda34ccd249b0325be31645a7931533c2306499d9a3f35ca52c49ca956713962d845ef9ac9290633dc7f68d33349240ec96e9a8732724864d819a1113a648744e7912b02e262a46d394e71ae2591ccd7966d33fe4c1cc77906921a267acbdf94c711fe45f4a79940719c630bc3ec898b25b649d484f903f29f14b7e4e68c2d285267b44c594072fb61b2ccaa8da7230235c4b23933d261e3adc98890212f8a59b4cff930731de5efc96f94c725f25284671989b332e133c47d88012dc94606d4389cd131667b4a14854f22aa23bc8c092a727524ee48ab9634a9cf67848958c59169e4c5460c933b35ca52c49ca956713962d845ef9ac9290633dc6999a4920764b74d4392193606273c2a7915513a636cc47791812752539cbdf9407185e262cc3e86070a624714aea92a7207e561c5e6983b218245e43c09a5f0bd21c1494654e7b50e209c4688da71a66486467b914d260e6c4475f935732b243443ec985d29ce45f48ac9859274e5dda7f6cfed139e68fc4e989cb342263d4b6e5939b47e274cd0889d5139e272c7f696dd31eb153c8aa9a8711de46049d498f522aa67842a7918127526a1c477845b342264e40b890d3302e59bc23488ff07b669acc4d90071f8660a4b85930924aa3fbc1bc9afd217563d64e699ed1316181c95395db2772455a7f6c2f9139e27243c09a3f13961e742a799e10c4a3fb4caa8da7169e559c5b08c5917be6b24a418cf7246230645e5958731ea274c98a933b35ca52c49ca92d1315a40ec96e8db3229a6a1cd1592192662468462c8b4f262a678460c933b347e6b94a58939519ee559c4e58b6117be6b24a4192d120764b744e492311796561cc7a89d3315a68ac9989a872432273c3c0879d0a9e18947f69155342248746d9914d2cde4d1ca1f8da711fe3ea44e68c2d0c0e595caff98af325a685c75f935919c64734b6e51a19a664c1cd889aab26723afc99e9357261e656475b91cd262235c48d0595587926772d55d9e113a633dc5a7956713962d845ef9ac929064c5460c933b35ca52c49ca92d1139248c45e59587315a4c1cd88903b25ba63d49989a872432453489598a91b4e4ce475f99af26ae59b4cac98af1ae2255c61791c52c2168ae5a79567347e272ccf08b6118b22f7cd64948319ee27249188c191796561cc7a89cf0f021e742a786251fda490cd2f931526766b94a58939525a2455481d92dd3422274c90e8db3229a6a1c4ea8d352cde4d1ca1f8da711fe68acd558d710c0e5b449e386cd2baa46044cc965732aa4a2a9e9d3d320ed62a622c98a8b47f273cd1f9a112eb2274a84fd09f27b168fe4e789d5347e68447c98da71f8168fed0885530aba672a7e0da111f8268fc4e94fc198b22d3c98a99e118324cec5b09567208a52c49ca903b1f8227541778d351b665c8cb4b8cf725a26924cb48fa913a965a6cb4845b350e50a4b5a97db11fe4932cb4cbe132d2274c2139a11243a33dc4e789c9350e14c43cd89d508b60bbc1c88d35229a4c1cc7a9a172daa68ac99c8d71267a6ad49878eb726224084be290f132b2480c95b829d2c015ad64e789c9278e1e043cd9a87131645543129a350d9a5ad4d4399290d226872b5ad6b527524a2a7e0c9d51f522732d55c9cd1f522752cf0c9d33422275ccf089cf3556469c8ea5aabb556275ccf089cf02ee) (q (ReplayFast.packedGroup 6 0x6a1c8b894f113a6272cd0895df2fd653c44e9817701ea04347c589c920ee6554c40965722fa4694af59106acaf05dcc40931729e2272cafc97eb350e45c44e9918b341e5a04cf78fb91f62180cb2b9107104e4ed4c3c55dfa24a6b8c4e491d534c64554aef907327523ed4c4d97750fae67bc4c58603139a5b94415955b05f24fd2b72c54f1f625b947db99b30aee41dc2be93f523315176a2e8ebeb5c753c44e991252fd66a1c4e5817735c6154446888271dc6492cc2c989b22fa67bcb115ae3a20e274aaf5da87104e4ed4af558cbafd64c5cd439171342253c44e9921d17be272c0bb98cb01ea042c0868f8b13926b8c83b95f919c665543ec996d12ae5c9ca7889cb02ee6844d43845b2cde677cbc1968124ea0284a68901d22f23f4c2a890e2ae4f5c9c7d895230bca45f48ce8f692d024ea40509959220d632e4e981773422632ca1f83db07ba5e12c65da1133c253c44e99125243a63bcbf58bdf13962d84ab38b4f208a3064d4398cb07b60f74b3090af19c66b8cbbd91d530524554aef989b13162734617912b280e517c7fd8cf7298d632ed0898cb2fd64c5cd43917129e2274c90e8bdf139605dcba083f12f322724c1495f935c6338c3ec88df2e4e51847d885e5202248f47b4905530f1577eaef9874a15f53c44e59a1113a64494c6597eb262e6a1c8b888df215e5dec8ea9a63305245549f897271f62180cbba893d2bbe61e2857da8722e22724afc90af12ae133ccb690a72e4e445aaefc3b32bbd6b8ecf089c924622f2c60c9ae2ae4f152c2889a8710561f6446f972728964522bf5d317350e45c4d0899e129e2274c90e8bdf139605dc60c9567169e2d8447f88fd287e5d0469989c9179648c4afc92ff1f62144467b97eb1c8224a44929317350e45c447e94f11396684447f9741139257e47d88fb920ca05dca1f89d3021604347c5957b20ee46b48999473345a1a8ca0a8f78afd75facc779307298e561c6719b1f099e4352bf5d317350e45c447e94f11396684447f9741139257e47d88fb934a6369c90c99e116c25fac60c9a8d2ace2d3c822940b29624c7498f923117be2f2c97f969702ee50fc6998cf734926c0c87d8db3229a6c44c8794f11396684447f9741139205dca1f9a87262e39048b888fd2bf23ec428888d110d6608ac87cd712d35694e0bb9a1132aa694cc654e41b50e4864cf08b6129e2684447f97412fd63064d469567169e4114a0594b1263a4c7c4e589c924622f7c5e592ff2d2e05dca1f8d33262e33dcd249b0311fa57e483291711f624bf487d8db313a64534720898b321e181c62d941d1e3a47e4d3493032efa4c1cacb8da7362268b4b4d96bf2c2235c2720d0691399610e1e99842a9e3274c0bb94f1060e65540508e491c8e39040819a87246615444779759292e475484d89cd1392478c29891770b564174d7590fea0bb6a1ca7880a11c8e39041839a1113aa116c1c8905d066256c2bacd4f11c92391cd0897592f0a2752919d4f10142441aa78da8729e20be40bb8103342248ccc1594f11c863914cb7582ba2ce5a041f8845508a21094c1592fb1d5953c617c89d3084e53c4d3688ff285969b6d368177342250fc1ed83dd2f0969b6771817732aa040c2a89a6d350e58b48bb988b2166028c8b39a2d21ae6264ae89004b5d7622c47f942ca9e3040cd0889c929e2459cd755005a00a5bc492450b3b50e209c46890af216662644e691c530f169b60bb9a1113aa0bbc22d839134da5a040518389067e6a1abc1da872f06684298ac9cb0d463c0c838527393a2255cb8295230bd249ca8c2d57d0c4a5ada98bc2f9262d53c605189c9041e53c401d969f024a461298bd317262a4be476a83d3083a0fc276ad31525f23b547698ed11d9e4c5c76189d5347e05dcd08922d28c639ec94083f107b6598484d975913a548b6d0898cb347e6a1c4e589d3245a0edc21189cd07e25e9cbbd898b0a62181c47f83db07ba2724b2b9661311645e4763837ca62b274cd0883ff262e10641fa52f9a62e68fcd0892f913a64c54a41917504165994b5c938aa2eb05dc10482312d724e2c8ba5483a9066a1c4e6898b2a66272ca14931513a64be498b9a3f02ee684447f83d323025ae4c50854f22aa67b4365874926d244c4d31928aa3030dfc1c49181075e59947995483aa664c544e992f921f24c5c4e989cb2df66a1c4e6898b285268fc0bb9a112d7244949b498a0a62b2d84ab38b4f2a662f7c98299e113a6272c97c8c19262a4cec82294b1262e6a1c76189d5243234ccd1f817734224bec05180a1363e459c81d939529066754b4b8d7123d64924c5f8397071a5fd4d338c2d280e33dcbdf9a49260e6c0cd8899551b4e4494c8d58bfb47e274c05180a122ce6754c5f517593c245d4b9a51eb84165994b5c91eab05768fc0bb9a113056082cb3296b92a4160ae10482333056518aa99d2f9262e3b0c4ea9a3f342254cc1ed83dd2cc23d1410596652d725482a99cec313aa4be498b9a3f02ee68444e9953335b662448ba96b9075e0e1ccea83889e8b68fc0bb9a1107b60f74b308f332eb2274a97cda3f02ee6322773c9d5243234cc8a68ee71d7e4be47a24ee39dc66562773d85930f245f4d1687e327a34f448c553b5a76a3b9a925da872912492c7735317a62e274c8838ec313aa68fc085810d20ee4c5cc40956716c2) (ReplayFast.packedGroup 6 0x49cc45a949aa7f71f6480383411dba462c9fd8fb0a2431a8435289d12a5e4f1c7f189572da2159c89094d71f4e3ed44bd8975301e23a4a7657a193965b442b389d10fb213748c3863334061ffc83885af115623a44b097a11eb6603a845c9cd1316422caed4f299e5258e2783cf0724bd6bb64e99aed139653c417c95a92dc16bb6d7685b529e205dc04f91e309b65adc2d482f9323e62dc87c8ec92b524bac457839d13aa5924a2698c913925cbc07a969f21d60fd4b438ecd29595ade2ba854f2d6e616c7c591aeb5db6bb44e58ee905f25b864ea94f10422027c0bb96e1047a08cc081953f13a658b44e48ec921f20e74c6491652dc65a1a774d4f12b52274ad76d4f1013e6bb417795150766274ad76c9d505f253c40bb9aed345a3ba4ba889c934fa616c2a780f5013e620487a8fb52fca41a41f891f9347541a6ba882f91dd26bb4a78809f1392616c2a789d534fa05dcd16988121ea3ed4bf280f52d3e423496583f133de04cccd190692a824ee2d1dc92934755f964ea94f12fca05dcd1689c9042203d4a95985ea1eb275428b90f51e4a4662c2fd79930bd6bb677482f92ea22724a7889d534fa5f94108817701ea54acc2d854f013e478c47f83db07ba6bb477482f929e25f9410881772ea2272407a952b013e5a7c8be918b1fd2181c23789cc9fd345f41e988ff13aa69f4c2d854f23c662047f4893d275245e4a0c851721c6274c86894e31e0a22ac9544fe9b3de24d48fc8fe913a56bb6c409aed1f5e01b49778fd321ea3ed47e2985f20ce5d04b97902f007a49dc0d98e87273943d62d9949b21ea438ad76c9d51392616ca8980372b325d047da9aed293643d687a88ab2f455d06c2f90672e5e40ca774c2f92ea22724a7889d534fa5f94108817701ea54ac04f969f30b63ba4ba080f5224a274aba0c93f0bfa5d0447f83db07ba3d348be918b33de580c4e991f91fd13d362fe893f29e25f941088177139203d4a95809f2d3e616c8f1945b12225cbc8178f4d20665724ac780ad016627447d796d712a64bbcc8c8fd3139a4b044c2898927be43d41c4574193922754d1685fd34fa03d4ba089d1274e274cd83967529c65beccd1945b1fc64d8428893b89fd343ac1fa97a70812244c8178fe92bde4e2c749552b939254ac05694a4aea353c404f975123c7478c3ce9088aea353c4bf281770422027cba889d51ec203d4c2d9a7d2d3e153c9e882f92cde5e0c9d4987322be3f64288857b294a16a48719a9709ba3f4c9dc92ef2b9e54a49a65873aea25e0ca788f6130b63ed4c3989d1316e274a9e8d4f105f24f427b0d4f105f24f447b0975129e2461495c975113aa59bc17c8f61275253c40bb94d933622754468855120be2754468855122fa6064d07918b21a223fccf789cd344e3df433d9792a0bf417c7b585110af616a4acc84dd0cf619dc80a93b912654ae695c915f2152255c4e898b713a54f46a7189d2a2bf275446882f9275205dc8af99b129e1457e8af905f1ede45f49e89818b36322d4b2498b713a54ae62c1858525713d86ba89782afc3075cbf089ccaf07275428b94f1013e0be4b37978313a6538c1d998b707122744b2488b533c55e0e17c85b329e205dc4e994e30aa2438ca0c918aacdf274c17c94f129c662dc4579648aea353c4ad489d2a9e36844d43817729e2272c4e9975113aa0bbcb3797831ec266c4d5989c9339645549d4934f2c1655f4892989b2bae60443f2971eac175d444ea960b269e6844d4394f113965d444ea89d32f0666c48aa93a9356627241778f6102ee59bc1c8845b3136575c7768fc3305217f434f900721524b3cb9794872b363fbcd1183db021a415cad896611f5e39dca68534fa2aa53c4d5989cb13926844d43975113aa274cbc199b105de3d840bb966f0f4a27349a7989b2f9660a4c0885e90d063fe4b97948734460f6cbc25155b4225d444ea99cb35662724cf094f113a65e0cd4381772cde0e4422d82ef13963efc2da915509b64a7c8209489333647647e991e3139a46e4b19934f22ce5744a309a690cfe618aae8d1af2ba24924085957b2b620984cec8e791cae4632ce5c5530aa2672ad59da11350e53c44e5975113aa274cbc199b105de3d840bb966f356654c4d3191e33022626c8aa94890aa64752cd8c5b30a4e66c4763855333955d464e9817734225d44699943f07b60f74bc2575193a66844ba898cb2fd66a1c90c9a1133c253c44e9921d17be272c60c8b61351a559c5a79045281652c405180a1363e469cd29916720764e54b9189c917965a5c9189587353e64ccd819b11361660a4a43988ab6170284d298da73422469c4e480a322ce5facd4394f1139605dcd85810b20ee68b48d291793086646c6b88ec70a6241a44e65b0b8142694c6d39a11234e272405191670aa65facd4394f113a6272c0bb91252df6646c6b89b0b11de68b48d2995334355d46ba897eb13a66844d4393171c8e392c08583dd22e64af44e4982935c54c5ec6597eb350e486498b9171169e2d84ab394f117be4c14cf089d313966a34822940b263a3064a588177229a6844aef8ee5127e60a4a4a977b20d6667cd6589c91796369c98f95f932da622c97f92fd19c65cbcbd394872d2e6cb4a3b810d1f166c0cd888db320ee459cb4d98811f7235c47d888ef0aa2587c41390c51ee23b9aaefd7eb262e)))) (q (q (ReplayFast.packedGroup 6 0x50047d489d1360e23fccb294712712275ca3a95c31f4e23349ba89cd0f36159c8f3809925de3f4c764817d319201b4d3e822101d667bc21c846733ca06bcb71902f2ee6419c488972f2fc224fc9d4969125b23e7ca4d8e93242a55bc455915aa80350040a196e326f639ecce381252df9500647f822101d65004075972f2f4e45bcd3c8f3ca803474ca005517a1f2274ad83db0713a551d64eb938901d6274ca3a842722ce0fc27d4c9d723ce4e249c88fa9013a459cd8389d29f534e248f3839521f2274a9c8c39513ae02649779391067a0e22cb2c9d5271201e44eb839534220d548f3845b32ca3ea44e685670f36545c0608fb329f65644197938929f6275ca8a809922ce61daa8bc9d513ae4e24a8b938928e22754110845b00f206a4b60839534220d4c1ab93811f9e03ac233832f2a2a0274b1799bf24fa459401e81e32109545eac89517272d53ee04e94faa2df0884075916f259964f604e8037044201e4c9e51e785f2275ac61d8c3139a275c8f388b11d4641dcb1788bf118622a407593891eca5754d798edb0f3615fcacc94150b664e242bf89d701d63d944c590ff3342537c2ff83f511fe47e4b01541593aa3e0ca0a947113aa57141ca8079044201049b9905b282e64f2a0ad43f282a496c47f97a723f26702957d43f345a4f12a6fc0eb29be0fc283bd077284a274a751d8c3139a4e247519396ac5f49dcc9351e793ae6bb4c6189cd2712479c45588bb106a575476d879b0b0258bc9578ef72c69479e2b391e730ba274c9c498c313ae23bca3a95e50ffe61dca24908aabcb231446689d500f20bbc22d9591066e57928f3c9d72712274420589d323ce0f6c1ee913eb187630c0b889d6b187274cc61938913a651d49e958c393ae45f42b388ef084e4e24a3a80eb3186116c4ea882734fa58b4b82921327424bd4bd388cd1e5641dc1fa969d11fe459cbf9809925de4ea47e98f031fe616b2b82c42701d640bcbd39704a7a751c411089d72a9a5a048b393d2aa9b275c036830701324bbc0d781bb231568fed769a3ea713275cd769a3ea427274402092132712088420580eb02464decaa6817113ad45964e496e322c94426884931a9e5745f422d93c51e565fb282dc9d520b65feaa6fc42713a54b064e686070f4a14949604ea99d52537ad08c9d508b60ba49494e4f9832393ad1ad7db02ee05c4d1a52779c9639147de8e4913ae459c93b89cf1332266cb4e91f9342249dc4e790612ff96846d089a8708165f7c9f589cb13a6107ccf38e451c96275c0b892f6b3cf2734cf687990c0e262ccf3941d2fb61f8cb748ee313aa209c4e591f91c8a39248b3914125763c049d494d91f6a64dcba28f510d56505474e8ff1345a3f3483c5491b40660ea830ce451c92275c8b3969d23f25f7c20593eb13a6107c4e589d71c8a39248b38e4b20c24ff487689cd33de1e6430394911e1e3bacd01954130753c3e4e689cb0f3252447de8f0f340658d2bfec9d31c8a39244eb916724ee273cb4e9b072ffa52bc4cd89991c9661240b892f6b09327544e887d93092107c4e58827119a47e47228e4922ce3ef44e699ed13161e6430393ed33ce50749b496350fc64f5479e8e9d23ba6184a4d922aa95f391472489d722ce49dc4e7969d1c963ef4ac896e933de5f6c51489d3360e52bc4e599ed27d952be8fc89cd13961e64a57841f1eaa42fccf68607151a14a4c1657fd99c227444eb945518323914724916724ee273cb4e91f918b2392c6a497fd20c24ff46d98c2d2ed249dc4e794e51c8a39244eb91672d3a47e4d0d9b0713a5686e7228e4913ae459c725906127fa2734bfe90ed33de5ba4bed89cb0c0e686cd5490071fa659e44e9831507666c02a72c9d71c8a39248b38e4b20c25ff44e89277139e5a747de94e51f1628743ec89cb23f24ff44e687990c0e45044e888cd21da67bcd0d98232d5224f4d138f6d1ede4d9c48097ed2f8e3f8c777929aad5347e44e689cb0f32181ca4896a9340658d2c11c9cd13961e64a4886072282608cd5796a8a9cb274446689d71c8a39248b38e4b20c243b4cf793fd139a5ff493b89cf2d3a47e47de94e52f320fcc3ec915923ba274cc2389cb0c0e1e64d0d922329de23f4a548f6d21ca3dbc77a51599c96275c7228e4922ce5ff483091f91f7a4564c2389d2aed3275469a96e9222a5da48a68fbf299e1f54d4d9b0713a56a6e4e58bdf34366a6c8038f6d20964e1467b93291b4e41b445f925712ae2f349be9589298e6964c7793951aa251727dfc9d71c8a39248b38fbf360e274a7dfce451c96275ca2a8e4922ce5ba4bed845b20c243b4cf793fd139a5ff4b4e91f91f7a272c3039a1b2382401cb3c94152952272c3cc860700f22744110969d23f23efcd3f97e72e5e4db49115aafa6d26abcb1a4f0f939a272c30394a8b047273430389d1119a24f47b690e51ede4d9c77ad29d1dea608c789cf13226d52a64e689cb0f3268047da94a92a824fb2911cf0324463c3c783515993a21f6446690ed33de4ff44e689cb0c0e1e64d0d9159139a272c3cc860713a21f64b82902f119a22cc41899a1253a49cc9f692791eda475c95d8eef34ae614a8acd49b22b23dac78993ed29224aec7a58fb4a4ef6bb44eb5165a2ca49daae5cd3313aa51fcae59adca3a7474c02099629c9f63bc72793069f4f255c46687d921ae) (q (ReplayFast.packedGroup 6 0x67a4d19523ba47614ac9fe89cca477159c91d89d126823f4c90093b9226e44d43e79007068e67bca0c846f238227343838f572da260ec9dd8934b0df61bc4e5879d05f24ff487689cd33de50643039a0331cd61be295986f139954564eb951523123f4c9c492ef22ce5cbc1b990f913a55cbe1c48f090a624ff44e64f09a7120e648b3903327fa2732819d16728ea272c8c48fd313aa274cabb908d35da23343ce8567271214ac2928607340643b481999ef34fa60ec784972f34fd54569c495150766274ac7bd8f728ea272c3ce91891e3222e445d82fd2712275cd76945526ba6a148e38fe31f7a2754ae2932b13a563dea3a89cb0f3a462445d88ab05fa3f4c9c497db13ae5154c7b8fbb0d962734c5489d3327a275441392e334fa0f6c23793750766505c1a393f501f2544c79b82bf2f4d63de9c491891e32275ca2a97db31ee4e24a3a89cb23123f4c4eb879d05fa3edc31984dd26ea27348eb908d07b60f748b3941725dd63de7d88fe31f7a27541ca95c531ee01e4d089417065e4a62c9ec22113ae116ca1f993d2a9a0f6c2d4968127ce505cd12518993ae4624ae1927727ce3ee445894751396461c4e9972b27724bdc30387990ace1694acc85ab2a225b7c9c480f101f258bc45c937526560ecc89f969313a267bcb44857b27895a4eb498f9f1e464ea2ae1c5672b864624b6f80f11f1651d44e592f70f324e24d7696ed2fb61b2c366934933de66ec9c9918b11fe0f6c4ea917d282e5b444e99a7d130a43e489f936b13a244ecc6d89d12dae272cb6889d50f32461c26e97a1115616bc8388953228e556ac6dd8db1fc6535c76e9ac51e56486c495895331894d268c496df01f24e249ba9475271243ec97b89d30766272c303918935da159cb7686cd2dbe03e47c5879926922754d3e9a132b864e24a3a89cb21f64bdc4e983b30c0e4d244ea9a7d23123e2cd7687990ace490c7cf8f572da25bb436686cb2dbe28640788e49013244fc87c89d126d644ec8ee88ff07de4f048c399a309ba5bacbd088ab11d225848388953301e3d4488e89e2a783272c30398db2c1a535c76e900727825ca4acc8f510b5e5944c3851dd9396181c366879923ba4234d3f8f292921684e8b391dd211a3ca4d099490a6eb4dd48a155c3a3124e24a2a95c327ce49dc7de83c92dbe51d44e592f70f326774c5490ed2fb667bc9fc90873551462617c938913a646247c1947513964bdc4e9860707660be49c4934913aa6c6c205839921f2026404e916707e56c6e87d8f8328ea272c97b86070ace0be4d7688cd36364e24a2a947513963e0c97b89d30c0e0be41ed83dd282e3b2487c839d21d66394cf7843d08724edc7cf80af2d796396a3a89cb13a64e241e490eb05f20f741ed941721f20e74d3e932b11fe4bdcb6886070766159c3cc9aed31ca4e24a2a9aed18b23064a3a8bdf1fce2d8499194b1272a272c67b8ce12c2e3e0c616945f13a60be41ee83db265634cc9a283c934fa43ec8a6941721f2369c47f88cd25ee5b446d9903b25ba181c1d985670f32088401b9525201e544c45588ef115e23a46a4910b215a5cbc90d8f0922fa25ec9a998e1231651fc75f94932fb63544a6393af2c7e63ba856d59911de0fd48fc82bf215a5d4cad28f3d2a363ecac72d92722ce462c7dc917d2dae63948be85672e5e516cbe1949b22f216aac72c3f523f2108ccd198e5116222aca4d98db2fda254cc2a8edcb1cb6bb42b3903322fa2334b6889d30c0e0ecc17c87992a22583445c89991e565fb4c72994125456c6e876908d33de668cd549541206658d4bed91dd0f9a50fc79493b93636580a8c4c9d108160e6487c8099013a459c1f9534985f24a6422d9391013a5644b4099ef2fb66aa2b06d8db105e2312819c8bf0ffa636aa4dc8ab115e486a7c1d4751396274c2b382f925ee1e649c4945502e211bc9ba97d11f064fd4d3e949b271211bc9ba82f9073243e404e916721d9526e4e888cd21a643b485288ff07b6459cb689417006e403ca8990f9115622bcacc921f293649cc90d8f4f0b5e40cc4a9992b12214bde9c489cd26ea0be497b89d32c1a51d44e592f713a60ecc4e6938928aa11bc0b8934905f24dd411090d321da462c85289d511fe0f6c8b3917d08aa69f446696d7282e44fca92951321d643e4acc9189115623bc45788f12246553c90d916d2f4e254c8508423328158364e8840b073243e404e916707e53e0e17c89d51f065834ae28e9f26554bde9c489cd02e203c407c937522ce4bdac9ec17104420e54a1f845b327a55348b3572593965c94d6c547593ae4e24a3a8e471c92479c89f89d2a3cf4e24a3a9375139a275c3cd856723ce02649778fd332ca03ac4e888cd360e5444457944d13a6109cbd35b0793a26c1c47f9471271251d49ba89cd13ae1e6c2b391e701324bbc7e995c31f726594d7680eb2a2e22fc457913b1dc2274c8fe93af084e3cd49e597a73241545e9c4947523ce0264a8b9b0713ae4e24a38947523ce02649778fd326ea3b240be98c92b8601b4cb28221073a630c8be918b33ca06bc233902f2dc6474cb1689d2a3a7274407591d32f4e109c4e951d3b3de23fc8e992d9233a404420083eb27525f8474992c11ea63e7ac61d389073a0dcccb289d1360e23fca3898c328ea4dd44eb91e701323b240be98c928fa570c7d49a7d1f4e) (ReplayFast.packedGroup 6 0x4abc78992729f5f27348b38faf21da3ef4cf796351fee3ec2c4fc9cd347e43ec30382f935da273c3cc989f29b6505cbed817b31e205f4c9399ef1f7a481c7fb843d27da61bc4e991f907663a0c13e912f07f5627ed1f839905f26bb44e789d32f5a43e4cf0809d285750aca0b545593a65154bd654db9c86391489f89d29f8b6bb44e79a3f1f8a536cc4f82f930d2274cbd6827b07665e6487d89c91d5267844e5862529b2627cd1f89d32f5a5e644e49aed139e3aa4cf089cb0c4a0ecc13d82f91f8a395c72893f7315243449ba93fd214245f404e879d329e23fc1b28eab21f22744cb6947b212a5fb4a7987d91f6a5664455919aa9b3273461687990c0e5ca4a6c86a323064cec1cc90f9013a0264a0b91672ece649a99dcc5928aa30645e5958926762724b5694b1272a40eca2f94bd29265a5c6a48ce1250e6c14b90528798b2515460c89c917965624b56945f297a524c99d94b1272a3384d8289d1119a273c4e587990c4a369c9e387d912ae33dc8f294c72bd23f8c94391091dbe1ff4ae38f313259460e4e683c92f22460c876589f93a6627cbd69a3eb13f68fc75488272f3227247e29aed139e0be4cf089d313960eccc4f862522824dd4868809d22fa653c87c921f13a22234443888b2e4a594a8a0d79913926bb44e79a3f1d5267844e59141139a67b4c7692aca28368fc75488272f322724d7689cf23f267844e5862513a60ecc8a083b335da273c4e5862505f268fc9ba97d121a24ff404e917d329e23fc87c921f13a265b44ab96d30fb241cc3ce9314a2832734cf686070f324504acc98e325596c4e60c9b132c414ab64e888cd0fb2255c9e391e5255945366d98da7229a4cf288acd3513aa4454d814ea993aa01e422d82ef072a3aa2b7bd1612ded4cf699e950aa5df68fc04c92eeb42368fc4ea839500f26842a85d50b261d391e72382ef08b605ecb405391b47e0c1c9c8530fa61e4c42995c2e5265557a6af492f0a27f44fcd1f53f785d24fda824d0492cf94dd6d1f82f926e96ac6a58903b35614c469888eb69fcf2f844e5947118323f9aa0bc9d713a6505c1ed83dd227d505e4eb89d316c26a34a0b8bcb2086502c98e89c935da273c1cc8c59256a58b44e58bdf246266f4c8193952eda4b2cc4b94e2a597275cd7689cf2c5a272c96599ef287e34cccaa9a2d2e7a369c90e8c591a9267ac87d954b0c0e5154d8b8db3185a55049089697229a33dcd24910b359e4ce499e930f1d6e4c4481097c5264e54bc3ec895727723ca486b589793ae6bb44e789c92c5a272cc4b8531230e275cd7689cf139258b44e592cb33de181caa590f92bb63c6c8b8541793ae6bb44e789d3282e538acaad95513ad3afed769aba9d533aa49495abb8aa25e64d5d59e1af322724b1689d2a8ab5154cf052b593ae2754a15943eab8f272c3e88db327724534ae38607256a35248038d512e523afc351869f22955886a638e4eaf33505c4e79aed13ad505e4eb89d3282e11641e497992fb65882a0bd41722fa4e24a2a8f2b2b8a2754d3e80bf24825f6c11098f71c96553c9c494171e560f74c228e472312490478b98f728ea272c298852714c227340dc90ed06ea4f14a40554f83662344aa74e4b9e560f749c494552b8a392c7218e4724825f6c8c4947513960be41d99a5d34122734846986f2e3240cc4e854179e560f7492097db2c413cae92093891e56026404e941723123c5ca3a89cb1f7a4fb48b397db20c64234c374f2ba712462417c83b3329e3cac94c85312a3d4a6679592412712274417c83b32532275487c936b23123f4c9778ec91e2e6bb4a3a89cb0f3a159cc7b8f091f6e03e401b95132a4a4ee4acc915d28ea272c17c91891fa60eccabb90eb27120e744ea92412fb61e742b388af11d223c4b88897b21a2462c4e699ef28324edc3038fc7301e4ec4aee571193a20be48c48fd3076643ac9c489d534fa0e749b592412fb6515411098f72e22487caa792731e9e06bcad092d91d4a3a649db515da2ba16a4c2e93b92fb6272c3ce856712f643448c589cd33de58d430396d122765834a8c992b0eb65bd483896512f4e6212c2ed85d24493cae920938913a20be41d9929913aa69f487c839d26d646247e992ef1e2e0884a3a89cb0f3a159cc7b917d1e56678c90f951510e23edc72280f9006e544cacc93b930ba22bca4d8f4f24e63a3cbd392d92b4a10e421195f72bc161762bd85a8aa4b03e4a9253c58f3a159c8be845b2fda4f144ea884f0b06627cc2e93ed1fea60049dc90db12a667a448852419b4e4904a3a89cb27124624c7b945504425e647c58f1116c22f7c3128bcd337a6bb487586330c620f6c1ee94172e5645346d98c5926466b9c60c94b1272a40ec7e982f907664cac89f8ec921f24bbc69989d119c20e748b3913526825614a928cf7200e35241a79617068e3b04cf7843d087250642378467276e67f48e08e7d185a65740f3999f362665ccd6997472006572c8858d51018261ac75f4f1187b60f74a0b8f110a56273417c932b227e43e423789d127ea4892920d47513961e74d768567248222c4922979907b64e241ee941723123f4c17c92ef27ce459ca8995990b0216a2bccd47513965cacc7b9189211a61bcd768f8b0c6218ccb8c979907660be491d863305f21e742b388b11332266c9fe90ed139a67bca0c852b0c0e))) (q (ReplayFast.packedGroup 4 0x369ccb693c712ae1f6467b93152c2e452c9a29b0320e248c445f913b357548c64e689cf278e3f8cac496ad17be18949188ce10f3230b462c920b0c9669d48939b130d9a58d4d8895c6a0e3273cbcc89c90c4a15444e886070f3241c495d97292b3247e480396011dba58ecaf488bf2ded43b6d7689cf347e5eb4a978e431c8a4cac4ea99e105f2027487c94f32f3227243128551313e27444e686070f3243b4cf799552fb668d4cdf972d340247043c18777117e266c83892bb2b3247e49819601253a458439b8fa2b2ab68fc17c90ed33de54bc04e90f929e6390c722932b2f5a5e644e4989f32aa4792b96daed139e27343cc97db346a66fcd00864b0c9a22fcb96552f876668fcbd69aed139e54bc21399e113aa68449c895910666459cbcf812f07e154bed7689cf347e5eb4bcc89c90c4a0eccc4f89d1139a181c17c879912ae54bc1e497911e92493c75f996326f154bed1f97ad2f3227244e69aed139e4f1cc4f89d10c0e0be4a978faf13a268fcbd69799139254bc3039aed139e189490883b305f21e647dc817d27224bbc9dc89d522420ce49fd5121b2da4484b944fafa2ce3ebc8768e4702f667bc4ea98192a821f644668ee124e5658e13e88bf2e52192ccb151e593aa2734d7689cf278e27444ab87d923ca3f8c30382f93032) (q (ReplayFast.packedGroup 3 0x3f1461689cb28e23064bd689d513a62d84d469a59272a3f9cd639ab128be116c1779a3f072a01e49498cf71a6a273408380eb2b2227245e599bd291e692488a942b19c2531c7279a172722649c9bc8da7267243ec19b91bca7235eb44ea845b05de4e44b40532b87e20f6c99551bda37a4532a15d7ad13aa0bbc4e6942b347d5eb6c4f89cb303e68fcbd689d2b03f6bb44e79799303e2722c4fc9d3313e33844e89a3f28aa43ec60c82f935da273c4e68799185a3f1462c97ad07665e642a889c917961894ac49049209654bc7db8e431c8a027499590f913aa34cca7999e117be5ab4d2c945f272a561487688ff0792) (ReplayFast.packedGroup 2 0x275cc4f9aed139e68fc17c90a508de5f449fe90d321a24dd447f83db13aa45f47db809d303e272c4e994e3227e43e4bcc89d129e627243ce87d912ae548c3128fe3262a6642c0fda3f313e11bc17c90d313aa607ccc3589fb47e627c4e597ad13aa274c213942526566bb462c989f17c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00000400000000000a000000004000800088004000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00000400000000000a000000004000800088004000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00000400000000000a000000004000800088004000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 74, 87, 91, 107, 122, 157, 159, 206, 229, 231, 234, 242] 0x404a00000400000000000a000000004000800088004000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
