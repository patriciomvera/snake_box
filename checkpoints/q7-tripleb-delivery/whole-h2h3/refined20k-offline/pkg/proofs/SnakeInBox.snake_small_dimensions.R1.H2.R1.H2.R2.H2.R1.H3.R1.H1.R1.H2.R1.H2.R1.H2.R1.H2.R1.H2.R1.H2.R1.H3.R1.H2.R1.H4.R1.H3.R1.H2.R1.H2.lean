import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x176ee65ca)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842f85d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22e454889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13e2444788b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a895) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2b9)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e635c698c3)) (.fork (leaf 0x20220438841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc48831) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc39833) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1558fa)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd219c31827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021c436869) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x16224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc53837) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x5)) (.fork (leaf 0x1e62d459893) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1538f6)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1c61ac33863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43b839) (leaf 0x12689c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc29833) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15787e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee19c23827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2744d895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da394668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1d42a835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1762cc5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1528f4)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x104177) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2f45a895) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x63e)) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a433849) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35469855)) (.fork (leaf 0x14624c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456891) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61ec39833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x16a25449815) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x620bc1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(finish h)⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15687c)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61d439863) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c72869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1762dc59833) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x104147) (leaf 0x1e634c59873)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1548f8)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1c22844f891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x10d18f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1922a444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc778df)) (.fork (leaf 0x1762d459893) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a899) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18ff1862e)) (leaf 0x2023045f8b9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61dc39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b232463889)) (.fork (leaf 0xe21b43582d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x73066)) (.fork (leaf 0x16a2cc52895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822f45d89d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1776e75cc)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f821) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15e27c4888f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452835) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2bd)) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c69853)) (.fork (leaf 0x14622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622b454831) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1857032aa)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x14224446889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15626c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1d439855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e6f52a6)) (leaf 0x10f1bd)) (.fork (leaf 0xe619c31823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e42c839) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4c821) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x15222414809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x102169) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0x15226444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a815) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x18bf102ae)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13a26c4681d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61d439833) (leaf 0xca58d240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16629c51883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4781f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744680d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5d03a)) (.fork (leaf 0x1722d459895) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023e440879)) (.fork (leaf 0x1822f45d8b5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17aeee2a4)) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b875) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18628c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc31853) (leaf 0x122894))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x10f1a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744c895) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45b839) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1887092ac)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee1bc33827) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43a85d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5602c)) (.fork (leaf 0x1e62dc59893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20238440861)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x181efc2a8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233464851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1822844f821) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b837) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61b435863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x13623445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc60881)) (.fork (leaf 0x1762d459833) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x123896))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e2644b893) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45a839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b5)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2844e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043c871) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0x121812))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x10f18d) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2d459835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1cc33837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023846e8a1)) (.fork (leaf 0x1722644a889) (leaf 0x133836))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 2 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1776e72a2)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f859) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1722d452895) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2bb)) (leaf 0x1a631461883)) (.fork (leaf 0xe21a433849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2844e88d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e22c457831) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a3144684d)) (.fork (leaf 0xf61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744a893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x184f022aa)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc3585b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1d62ec5588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1c22844e899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x85)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2ec598ab) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17def42a6)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43a859) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844f899) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4780f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19224444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de344678c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822e45a839) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 58 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1578fe)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3946686d)) (.fork (leaf 0x15629c51883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16625449883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5b036)) (.fork (leaf 0x1722d4598a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc39867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023c440871)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a6ed2a4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x10c177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1822844f89d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a433829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea35469855)) (.fork (leaf 0x18624c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe618c29833) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa25449815) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1568fc)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee1bc33847) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1422744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021f43d875) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61d439833) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227448821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a228448889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4d897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ea1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0x10c147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10d1a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1816fb2a8)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1762744d81b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d632c5586b)) (.fork (leaf 0x14227c48821) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x11018f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ca33462845)) (.fork (leaf 0xf61b435863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b23544a855)) (.fork (leaf 0x11e23445883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x123816))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e2644b893) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x20230440841)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2b3)) (leaf 0x2023045f8a1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043f871) (leaf 0x128820))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a899) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1101e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x10e18d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x79072)) (.fork (leaf 0x16a2cc52835) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x152874)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc3382f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e27c4888f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2d452895) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bf)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744681d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c456891) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b452825) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc54839) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x185703604)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae354698c3)) (.fork (leaf 0x102a03) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844e891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x16224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xba1540e815)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19626c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x87)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1d439835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x101147) (leaf 0x1e638c59873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x154878)) (leaf 0x1141bd)) (.fork (leaf 0x1c61cc33863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844f891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235462855)) (.fork (leaf 0x19226444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x1aa2744a815) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x1722d454839) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18c7112ae)) (leaf 0x1141bf)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c629c51883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x16625c49883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2b44680d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x6a054)) (.fork (leaf 0x17a2d4598a5) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21dc33837) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x153876)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43b859) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14227c4e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x18620c21803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2544681d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110a1f)) (.fork (leaf 0x10e1b1) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x114a27)) (.fork (leaf 0x1131a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744c895) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x188f0a2ac)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744d895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc31833) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1131a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15587a)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x108a0f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x14224447889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda1341680d)) (.fork (leaf 0x17e2dc53897) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa3144a855)) (.fork (leaf 0x13623c45883) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023f460881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de3446784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2b7)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2844e895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c69853)) (.fork (leaf 0x20220438861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc54831) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2644a893) (leaf 0x130830))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11318d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x202384688a1)) (.fork (leaf 0x1b22644a889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10815f) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5e421a448f82da0982235c86d12fd119e4c38c3f1309116658e892912fd10ce5648acb086307445b7442f8f9e10b64868907044d10ae4538abd11f110a658e8b7a884f15c448688ca884b19745b444238816101e27e84d28803263c200440587b60f04201c37506ee084a0fac1f512ce10064c9822687ff19845b443fd89fa0fd604e825687c7049c0948222879f215c5328a3c8777249c495821683eb2ddc4b181f512cd0ee61b6836904250ede04280e887670c3416c437186e60dc410943b1868e0d3411143afa0724122164c2c91ced0e9e1648e74874b0b2473943a3859239c21c0c2c91cdd09de13b8d8886ff09dc6c3437d84ee36121adc2771b050d5613b8d8082ff05fc6bd433382fe35e2197c17f1aed0cb60bf8d74865305fc6b9427f84fe3572191c27f1ab50c8613f8d58860709fc6ab42ff84fe355217ec00b1a990bee15c8cf485f30ae467942f7857233c217ac2b919dd0bce1468cd2855f0abc66142f1855e3302158c2b119690af61588cb28513329415e8289192d0bbe15e8c9285db2d8c36542e596ca0b92167cb61059d0bae5bc8b1d05d321c452942e3963a2baa16cc3d307810b5e42a8a65147d01d603a821285a304745b542c99cd6000473642bb923e24845c342b5839a2dba156c08500f50a865118a25042d0a2e6658ccd012b175c04a8b7684ff354411e8d5282ff35bc6b8817b82f61b8c0bf8b7882f72dbc0bd42799abe2f046b042779afa09346bf42758c362dd2083cd3d1a76343c5dd8d1081f3349407c8d268017002c69b8d251a4e054c00582b7057234dc0838ce519ea341c00582b9051a34dc0838d391a3a347c6878d111a0633cc1648ce282a733e45dc8cfa820f349c6928cdb175e3372005c2d1020e0ae467b82b719d20ad466c82af1992054c13b827904fe0a2c13a800b208e411462c400b8016319a13ac27518e90a2e1508c7e84ff0a2c646427984fe327213bc2771959054e1568cba820f0ae415b828d055e0ac46858d0d19f233ec67a8ce519ce336c66e8cd5198632d4083828904f2325464b8c91190a054c6414107994a327c650810705750b4615c82b7051a34846918d0f1a220afc6838cf519ce0b266698ccb1752333215fcd111a1e33e45da8cfa857b0af4640822919050af613c8c84857719a45b542b999d608fc67642b7851a0ad466b428d856e0ae4146828904f2329c6548ca1192a325c6488c8502a2320a15cc2b1196d0ade1578cc4856b0ad415882ad19710ad61578cc6856332bc0018cb0855f32f411d8cbe855b09dc1468caa84ef09fc13b8c9a84ff0a2c13f8c8a85170a841458c7c85430a8415690452086315a156c00b18c90a8613a8c72851b09dc1448c9884ef09fc13b8c8884ff0a2c13f8c7a85170a2c146904320823152146c00b18c50a2e13a8c70851309dc13c8c8684ef09fc13b8c7884ff09fc1449041207e314a144c00b18c109fe13a8c6e84f309dc63b827904fe40f481d8c4e84ff002c62e427984ea31aa13bc27704f240fc81e8c5084f3002c62f427798da09d65b28c6880172d8462d400980122fe4005427380122fdc005427180122fd4005425580122fcc005424f80122fb4005400780122f6c0054005800a2e5c003424d800a2e54003423f800a2e4c0034003800a2e44003400180022e3c001423d80022e34001423b80022e2c001422980022e24001422796ce2d8c5c1422396ca2d845c0421796c62d9c5bf421396c22d945be421196ae002a107cb330015083644280068417220c00342099102001a0fac87d000d07ce422800283db20ec00541e78dfa001a0e4c6f7000d07163598002836b1ab400141b38c06001a0d8c5ff000d06b62fd8006835717e400341938bea001a0c8c5f3000d063e2d68006831b16ac003418b8b52001a0c4c5a7000d061e2d28006830b168c00341838b42001a0c0c59f000d05f62ce800682cf159c00141658aca000a0afc563000505562b0800282a7157400141518ab6000a0a7c0070ab200120a6c0070aae00120a5c0070aaa00120a4c0070aa600120a2c0070aa200120a1c0070a9e001209fc0030a9a000209dc0030a96000209cc0030a92000209bc0030a8e0002098c0030a8a0002092c0030a86000208cc0090a82002a08bc0090a7e002a089c0090a7a002a088c0090a76002a082c537001103fe29a800881f7143c00440f789420022071c4050011036e201800881b30bfc00240d785fa001206ac2f90009034617b8004816f0bcc00240b585e20012059c2ef000902c61768004815f0afc00040ad857a0002055c2bb000102a615c8000814f0ad400040a585620022051c193000902860c78004812f0634002409383160012040c189000901fe0c3800480f3061400240778306001203ac153000101ce05b800480e302d4002406f81660012036c0b1000901a6057800480cf02b4002406581560012031c0a900090186053800480bf0294002405d80ee000202dc07500010166038800080a701b4000404380c20012020c05f000900ae02e8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x30636982f71a4e34940a982f71a4a1bbc36980c10562345c67e82f50cba0a2c17882bd0d3a0bbc6478b9d19211bbe17b8d250da62da46888d1501820ac20a9cd0f1a2a054c15840c199f2030467d46ed9e56166c79646eb96ea309c3f941b7836e2db2374c3150636084a373c0cb0192084a372c3df13720f0a22cc87108b11b8e5b781a302e60ad2370cdbf0e7a370236dc9ef1116240208fc11f16d51a7634e8ca285ef0bdc69746718ce2403236cc67120151b4e17b8d3085170a2c667465d8cba337a368c1e30e862dba367cb7710b2273c4b146cb8e762dba364cb7707be1b1e42c896a8d733f9c5608fe8869f3b6c1a78edc839b08ec1b681cc8d6f384c3df8e148d6b3cac4ca8f2c8d670274358c9eb16d51abe1dc83d7078d1ab63a081f7044e001411146a79ca20aac72746a59c42388c7098e151c0e2f646ff46a39db6243c76e46a1877e2ecc1e4469f96d203a45d880e68ccb05e421e45938806137a02bc0570b262daa32ac42d0caa089a0eac1d516dd17262e385c90b862ddc5b483d701d118ae1e28bdf077d151e494892d080f101c5bd443996d203c45cd80ec85fb099412f42f9879a0fb41e442f3892a066c23b42bf8e121c4410b42ab96ea0afc155882916dd0afe4168b6a857317b433c42b78a8e2dea146cb6d01f20a440db427f830e06344624279873626545bb42778e421c8c10b417f88722de20b1c71d0e2a085a07cc1630d8e2db207ac88d154a233a066c933125e085a005c2790d3e09dc0bf82af1ada09fc17c82f300160a3415b82b91a9a34ec6a78cf9057e03d467d8cf91a7a34ec6658ccd019a18ac5b440f599a6339c07c8cfb19f234f469d8cdb19ba03d43328b6a81f333d46718cf31a12347407c8d3285e70bcc68182fd020e346217cc2fd020e0be468e8d350016353a34fc66d1b2909e66d48da70d3e365c13c8d988d3f0abc6b4833306fe0c8e3368d92855f0c8c34f82f71a6a0abc17c8d1e8d3f352c17b8d2f1a4a349c6a48d3d177a34ea17bc2af1a36346415f82b1851233fa157c28905e63412144c2f70d3e1a8415782b10d3a0a22350c28b19a11a7e32e8ce08d3b1a745b58c9f0b26328234ecc9f00ae328234cce5d000e397a34bce97000a3a6233bcea511223a9a33ac67516d63d941fc8f668ceb3d944fc8f668ce73f7c5598fdc8ce3402427690068cdf40a4139902a85f740c4004903285f30bcc68482fb0cba0adc67242f385f219bc14582f28cdf1974671428b99960a2c5b48091199919b66c5872516e9199e74488731d1519860b781db03a9197e5b781df008e10c232eccdb013e33720e8cd3b1a7a1aac3528226839b021c03d407796de073403b81d08cab214c4674653939627145c3464989da2b5c26e46459222245c113464382f6027c3d482568c7f3eec2238fbc8c7b28fc61c8a408c730d9c3e885068c6f25845bb43678faa1f64216436186ce0d8411145d582e21752319cc291539136626c8b7a8c632dac31188270cf118be5bd8b1d142e2baa316ca0f1422085a30dc70f16e913b658084ed16f5064e5b5867d0326185634482268c2307e40fd82128c13201414a8b6c8c0b21c44c446038cbe2da2300cbab046917fe5b6819b16da05840ed81bc8bfb099c0b082368bf70f8c111803901e517e6277826b046517de0fd807a8beb227c45282168b2b02fc5b540578b2a015c5b745f38836106410945f188f211ec5c245ef93f22daa2eecb7710b226e44988afd0bad17665bb8967187225a20c9cb6b0cfa064c33c45d792c62dda261c989098625fa2eac26704bd01e612b825d00f2172e13482228b73023c07445b78d4e1aa45c345b594ce298c5308a65044e1a843518b868b673eec5348fbc8b6326944d382268b5b08c45d282348b5710fc5e284388b5327744f68b868b4f171432c45a58e0e2dd22d1cb1d16f212822d0c893042d167e30789b28b3b2dd441187670fe5166e4d1899d044d16663828b748b2f2f0c0e9458f8a122baa017c02f0a7e2dd22c5ca1b1432085a2c0c895118d15fe6e28dda8afb384c1368e148af727bc4d945798c7a18bc29e856998061a0a2b3c989181a260a090c12116d515964b58b768ac721c456484c08ac3262460789868abf2dbc0eb8bc50861157652b8c3d14b5156e28388c88ab33fc412a8ff2898706ac261453390e22c74299412382462daa08ecb6b175a04722abcaef18662bd22aac3c317ce0efa04fc09f0bde2daa2a9ceff1e2515467b9824f1ee9152e809854a8a9f102c269454d97d2136a138c2712039152e138901a8a93298c5308b868a8f13745e984d28a8b29645bc45438cfe3004340454189d221645bb453f8e1a2db229ec62f0c7a19fa294cb1d0a5114ee30485ba8a6f1b04113453593aa26fc1e045338a1225fa298c4e903fa1362296c4e909b114ae5b78495086114a6438897e8a2b231c62088c484e3405c13890188a1b14345b5450b96d6164428545138ee21dbc10b450992861422288cb6b0c6e192433f450f967e2d6a286c679182219ea285cb6b104e183433c45099282085a0ebc1d716dd141e484890b170d13fe5b68c210e5113ae58a8b1b170d132e4c38c471301130e1068226898323ec62088f88973216457e8a3a83eb07d45bb44b78ece2dea259c70d16d912be26b8b7a8957212c46344a196de05e424682b4893f) (ReplayFast.packedGroup 6 0x2da40788ba701d51f665b48141011603b23ebcf951f550e8e7c38f5b07451f567988f448fa7199c79047cf9e0e3c823e6cf071e351f267708ef68f0f0bc476547739d6e3b2a34cceb71da119de34c86768edb3864717476b9c3238d23b4c6711c051d866f68e028ebf37b4704466d8cda376a17fc2ff1b6d1d3e6ce8db68e9b0bfc6d847499b3a36c2353c6970ee63cca34bc6670eda3c72333c6670ed63c22333c3810ed23be21c0c32d0d4e3b8a196c2f10d2e3b32178c66705e20cb41c08e808ccf199c75c42f18e7e0bc43af8e468e7f1b243a78e308d9319cc3a68e1a8ce719c43a48e048ce319c439f8dee8ce319b43648ddc8cdb0d543368dc686ab0bfc1aa8db2855b08ec009837105590bfe19482ff1b3d19be38b8b748a77250c2e1823b0ec217a429d4527969e29ea22ac52708a90b5629382d485130a243c342bd851234ac15e86731a850ca614483290cde34b22acc5590ce11dfe3bf86708f0715643c147c58efe1e0a3e1cfb91f991f067db8fcc8f7f3ee47e547b59f6e3f2a3d9cf8f1f451ec67c78fa08f5f3d441d347ad9e523cfa3d5cf271e7d1ea67948f3c8f473c9c79e479f9dfe3c523ceced71dd91e6e76c8eec8f333b64777479586fa3b0a164ce3b05911e4e71e82c88f233844712478f9c1e38923c6ce111c4d1e2e6f18df88017002c6e94789801637423c3cd2b06510a263c382891a011e1e67e8d1685f7408417d437fa03e0bea199d02120490c8e80f9024818303046dd42ef818236e2005c0c1001636f2157c2ef1b4103063c3832306fe0ccc06082af1ad51e1e1778da48f0b0bbc6d142fba0460bea138d01504e119c680286708f07400c33846d9a0021b623c0cfff0db115667ed85588eff3f642ac469d9fae1a7233acfd50d3919767e8865c874f3d8c1d343a59ec20e922a8cf5f0aa219d47b645518aa23dea3b9cf190edb3c143b5cef50ed33b7c353cec90d2f199c75a437d9d0e0df21adce8506b50cbe741832e8cef39fc1964667870219dc34b8e7d0cce3a3234bc6971d3519de33b8ea88593393416443039c960c0a17ace4905e91a6672282f087031d7c1c086991c861a9c72946998d3239823afce2d0e9f385c3a6ce010e9337ac39fcdd90d93370c336cdaf06ab0bfc6cd43299a820af217fc6730cda0d541948d631a7e0bfa336c66d1b1919ce694866f99fa344a145cc9105150ebe647828a85f70ebc17d866f205d0bee17d9036875f0ebc339866f205919ce17d90348ab315647f786731fc915662ac8ff88d3b1a747f686731fc51a762ac8ff68cbb19747f586731fc119762ac8ff4874f0e9c33a8f70874f15447bf43a5874a19d47b743a58aa23df21d1c3a30cea3daa1d1c5511ef10df61be83a30cce3a521d1c6971d450df633b8eb086b70d6c1be86671d250df634b8ea086b719dc757432f865e0d6c3338e9086b71a5c74f432f8cee3ab2196c32d065e199c747432f8d2e3a72196c6771d550b26164832d0d4e396a196c6991cd10c0e1d383030d4e3962181c6991ccd0bd61d282f50d4e395a17ac6991cc90bc61d182f10d4e3952178c6991cc50bbe177837d0182359c19742ef8cda364215ec2bd06b60cb41818d64857b19b46c7428b85ea197414582f1057a0bbc34e44118822282c5bc46ad89fa14043028b788bef08ec04e85f682af08f40d1817302ad196e000889d10d6211a2f7c3d70d9117061eb8b7715fa1b222ddc23b0b8216ea139c273166e2d5203dc23b010601ea1fcc65b07f217ba32dc9a90789180611d80bb013a01ea2dbc26702c218042fe45b5847617da2d3ca6114c616dc2da450f93ce27d44f98595078d0026004850e8af315e45b5453d96d2184c2d34539963a2de4591849e89b714f45b5442388462dea251c73f03e234f469d86950d1e1ab40a08b68890b121412a844306a6128a248c49100120fc4290853883772da432d8c0707fd06e65b681b9177e06ea26bcb7b09b62fac26b411d823a048205cc23f01711d1e26d8b7a89a7134c5bd44dd89ba2dea21ac43516f1001e0038840870f0e1c5bb47438002211a39ec25515a91cee52a8b788e6329745bc472d94ae2de2395c005110d1ca65298b788e4f296c5bc452f84e614ba076c0ed16d1196632c8b688caf195c5b447258cb62da238ec7f316e9181e11f86068e2b25a45bb471192ca2dda160c00105811c3e4b38b768b5f000c2d74709849e2802381c23d02ad0e261c48b7687170e2c5bb438f871e2dda204c24f08110e361c68b768e0308ec03d40e781ce2da2078c0f116d103a60748b6881d703ac5b440ef81de2da2016c2290059074e0e98b6e8603001418046ff886e2de221fc43f16f110f621e8b78887710ec5bc4195849a065237ec2550945073e0e78b6e837f06fc5b646fb83722db2035c00300d51be60dd8b6c837b06f45b642b3800e0aca37bc72916d91bd61398b548de72bcc5bd46f180122d6a377caeb16f51b4e57a8b7a8d072bc45bd468195da2dea08dc11b16d5135626a8b7a8cff19fc5b5467d847616ea33dc68316d519e633c8b6a8aef1a045b543218cf62daa17bc67d16d50ac6004853882a7110c2248b84807f00fc2bb8b6c81830c840608d451a8e34f469d810702a603046a281071a7634f46a3868f1a4e34ac68a82b119f209d467d415396d204bc6928d2b1a2a0ac467c80c719f5))) (q (q (ReplayFast.packedGroup 6 0xd5635c828b06a90ca635c828b0651041e35c828b020d19c635c828b0ce238223c5c00b0f151f4e35c899f05161f4a3e2c3af0f8915661d785588f070ebc3c1469d875e1a7233ac3af0ce91ece4ae87b28f6325743d843a593120e921d3c9891ea60e9a59fc95d1f152cde4ae8f8c966b184c30b82169667274c37a44898a0612241fb82a70a420ac2598cb69025200dc078417782ee1c0a597c71916e92ca65bc8b2782f2097a591ce210af92a7e54f8aa3170d2c665b581490b0a064a589cad108122e12077c0ef173203b2588c86b13611c3e3888c350e1d2c3649a8937042d2c06068822295eb073c5e581d680672da41ed803301d12bce2c88ac911f12bc670982871c292bbe184830f04252bb65bd876716421bba575cd3d0d1e34ea574ca05107a2902573cfc71f9216cc7d38fae95cb215c1134ae39f7629c47de4ad985161ae41aa857f0cda1b846d64ad5941a2d143694ad3852203a2568c34906962e12567c9e713652b2e04780910bad03ae5b480eb174a03ba560c08904d208da55bcb69007a0f942dc4ab582f20752554c34f1d9e3acc75d4aa184e21e042a58a8887f327d41fc83c901861fca447c889111e085a54bc52516f62d1c5ba4a9394d211445bc4a83954a2a723c4c9f513ce1552005c6b90f122a4c6d58a011506002a549c2ef001528064f68d9692bb3e0420b8f828d73357c07c8d60875f1ae45bc8fe912ba28c2145c28b14022da42ba83ae93133d5c7aa8989152327545b44a89a04e0bea541c2af018129f6245847694f71b846cc4a77891610d2538ca7714ea089a24dc49b091a2a72536cd3d025e34ea535c3d70795297e4268a3a809f013c52ec0310059296e33f81810cf12966113884510aa082c46748fb96d21a242b788fb14af30143924a558d161a345c348fb91f62da2529cc070ac929465b582270b0e064a524c16316dd28de5b586870bc219fa017c02f008a00b2519c48d08ed28c65628b6e945f2a6454a86ee89ff2db455886c509fd09ce5548272945b2b142c888f894570b841604a29806a00b2513cb6b0bda1432349c6930d222e1a512c42d044e2154467407d813201f2510c4ed00f6020c120823280132c6c0044a1d9642286e2f6897e8f8f3ebc7e141ef9b7e07bc6e042bd9c261f1c70a42898dc236b43a441078512041c15e4a0b81162032500c3af007e0a2a4ffcebb1d9d27f66df87451b8127ee54c8a950d0127e67dd8a771f79010e076804301d127b66df81e31b8127a62f4821693c72de40bf8bdd087921767cc8fae85a72ddc42e8b6105a5277e6f48df093bb04a45b549db944626c23e5ce130f9638522d8cf2b0b623cb2004cac3001127662b281b10bad275e5068859154a245a4d8c84b0e8526be24d8b6e93570c641898212934f026c05c48fd91fa30ec47f49a59e063c2a4d1c047039d267e73c885b1cf5267658e850516f126267aa83e91ead1ef64c481ab12fd041608282b48f6f1edc3de49998d86299c51c499790b203d24c2cd3d1a7625f60a08147044525ee2438b848f7b1ef45c349799e463ce203ec07d0e0125d61f98b6a92e30144414496b830e05f4190496987ae0f024b3cab1084d25967d98fc692c70fcc350496190e22af4481427984f2088a4aecfe709363fa24adc7c50cea09c43c083230a960dfa4acc869109a283c3a149578f76089a4a9c3c517c20f024a8cdf11c0d25363a586f69293232461a88ca928f171c33e45638b22158a356c1ab0d59248e216822710aa03d2490c5d112d9247e243843c923b2dac4f98b6b0bda164433c491b8b8619f248bca3b03ce290a488c67b181a0bda484caa5120f21640c5c8c70316233a47dc56f0d12180a47acaa514062352479cb6b0d0e178c33f48ef89d21352471cb7710b22c3c2eb48db8ae62ac446348d78bd219f246ac83d10891b3e5bb8b0f0d9d22fe06180c504250b3642e82cd16ed22e64db89c30a9101a6037806901dd214655c8a9f1539196e428865a84bb096c5e1825c916b030c062880e9167081c10287f2915f1b0c53b8a38914f2ae45508a9c914b2da401b814701d5221e611871c910b080c10087f28c13182438e48838e2e1c4c10b4881833e084a43fcb690b4e20f42b681ba8abb15745bc487d8e161c1c10b487b806216e243cc2130c22218220bca2716f6105c50e8b7890ef0aac04f867890eb0574431c1750e0520565b480c3102921860ae885f832e1c0a3efcb770b8e2c3c3ef4853961e216451e47df96ee21643ef4847844e10b44328902908b290c52088550d86089a421ca071412085a420c84d0e8520c65038830907f084c3088156907b299453382269077066c30d8b6c882310442058aff0d01025604a8b6890730aac38e459796da077c01d81b888632dbc2cb8430906f13a42768680906b0c3406288009063213c32d45b996d20a442dc482d853e0a945c24829806203140cc802c90432dec274820309b1206e5bb84e9010e0e1a298c53116f5205e1038205042520565b48291010603a2409c81d0fea1c7214ec29d0e39203e20a8413042520360ed81df044516ae2d58b789017020c2da480996da0a440ae81b6900b2dec57e8a0d0d01200601981a500591fde30e867c87d30fa44e78b768fe70c7418f82128fdf284c50a82168fcb284c3f0c8690e851f7e5bb89b90bad1f763828b748fb7) (ReplayFast.packedGroup 6 0x30ce0f081dd1709305e506851315ed302e2e2867c980b25fc622898097ff27d44f383c88173088c2e5808d00cf019c5ff8c0501712f967918fb31e72304c5e04bd99b321d3c5b68dc91b9627b46d5874897570fcc4d5855496530c1459440cd909603343a14ba19046183433f446b928211aa5c8cb790dbe2afc3944b51811e08ba5a7c85712b52cde09b82be96530f4c1e448db909a236a574cb0d14452b9657e883d15d22e443608ae4944f2dac4f98a26846b08d45d582368f232ddc1c68bab071d1e363c8878d1c2638547058dff17b11ece4dc8931136506b639281ad0cb11ec62768afd17ad0e9e1d387b2865f0e9c3d842f585ea0cba177c2ef1b992b360608dce8f672cdc3d9437d966e3e7a1adc35b133e0df476249af86b63b02408c35b1d7d0e967a783a485332b344d74295852a2db414c881116d129260a28a48944704ec5f249478272251a4c4c13f1446262258cc13b169d1d56494875485d30ba45bc4b1196422c744ce8b2895ab2b545bd4af5828a2c62027c0bd009d276e4448b1092b322544ed4875912a2562345c60d103a1a2c17b465b940e196a409c81316e91f964a087e48fef1d642e387f69003065c43a431186222002332cb7909fa1992156c00d05590c5618a8c1693e3013460541f7927a07da1b0c91506c224645a8444d9f763ef431f844c90c7103c431470f8e1e2dda443caf516dd00264f88008886f221c5ba40b396f202cc06b84368bb71d642ed85bf0fed20c64978830859f216c167474f8f0a1d3a455cb6b0136047a3a9c753174122a645588a9042d30c658e86d2985b216455288c6984f2c843414c25881a103c1094c218eb61a0260fcb7b0be6135260ec56f1199306657e8b7a982f10345154c139e9a0e92233c92b0bd2119a608c0510059303e240852e978b283457e86d2973724a45bd4a49907a1b0c51e4a2d96de292451642eb942e2af41754a4990d229223aacb030eaa2e6a5d0c5c7178909d61f983ca818f031c13a8b6882432dac08f8ba102411ebe3d787b0981702f40cc8a5c98130d54336857f13da36aa573cae70d6a2dda603c9bb16ed301602f806304652cfe79a8551967e3d242a84c01804200642e5809b04b929be5378fbc97ff01b4039823280cf019c037823297f72da42128bfb0c051d8e3b28763042d269e010801f0032172c4d34ae79e560e8479641338042007c69e8d3b130a04cc5b48aeb16d52a267c88f991f6a1f0c3e282711512152c3c08ae70ce92fe64118b6a96132c2437a4bf79db6243c76e4be58c5a213c3a148999db62f9476e47d58faa0e8a2d0c8990b412fd65ba88190ff21c725f9cb6b13de19e25f6c9ef137626ca215c87108552e7e5b681bf173e06f25f4c7530bd6246a174cabd05d103be0778b6897cf1b145538a3a928f0eec4a34be19c0e38725accb691a222d62330c66116dd2d8e5b1880c838300dc0ef81c0934f0f8c4d345cb84ce172a5efcb69007a0a440734bdd86d613a426f4bdb886a02dc21e487b96d20f5c5b480c510f52f5e5bd84fd03fa135a5e5c939127a085a5e2c93d0bd619f2095c12b025a054c1f145438a862daa3e5c2c706610af615e87cb044d11362268b84978705740e040bb817602f41094bc1966e3e725decb6d033e06da5ddc49505691ffe3ff8aaf0de9177604785dc9773173c1134bb596f2123421a4bb196f2123421e4baf889e29a45bc4bad8c4e189410b4ba9813e25fa431c1a310c52e9e4e089b907152e9607c8a38973b1d9c5cdcb2115ed2e5e43e8b74849f093c5c34049809204725c8cafd140a2e4204ac7fd0ba61962048c091012906de5b6847d036d2e56538800304452e4e3ad8b0315ed2dfe5bf8b6e972328f460c8a42971f1d9c58f8af6836f00f40db4b8d808e088a5c5c86d0e852e2657f8af690df21b443749dd84be2eb412d41d396de074c5d081d48c5318a44ee80ee97070574148822e859b0b3442783869703224c420486f90de10d2302c9e70c09297e10b87ef14bd2dfe0238b7d85460ad25b9c62316d52dc65028b1d15ed2d865028b6093bb186431189dd16d12d9e07c86f896cb02341c54b6385a2018408d43b38a460eca5b0cb1d0a122bda30fc6a31dc9082638c8b6e8317233c0c58209044d07de30f88d683e336fc6e081f103ee088a30ac6870c2902060db80810df52d7e5b582f7181615da049c22f012608ca5aec59105ed2d6e095812d170920865bd8b5b083620842f94b5b96f613a43a384dd04020dc2410c37110412d66083832914da34925abc3b912d12d56274838696a72dbc0b781db03a52d461268226969f1fbc4204a539392274c5c3498990b6223c3a1495b96ee294c38843af875e3ed43e18ae712b50abe35c8dad16de2db46cc89ed055e36d46e4495d875e256a3bfc3af0efd1ebe4c487ae874725744c483a28cbb0ebc32e4551931215423c2c6b90f0919de4cf867685e31ae44cf828b05e23b42197c99f065d1b2635c828b0d9238d21adc99f06b51e564cf879485df1ae41774b4d8d720aba17fc28b0d720bfa060c6b90181199e145899f0d72199c78d432d8d72267c145832c8f0f0a2c35c899f0f0d1da635c828b0ed119ce35c828b0ce51a5e145899f0d721a5a1c0c28b0d72267c1c08ef68e9b0a2c35c874c8e7f1ae4145873e96830a2c35c86c91c5d19b635c828b0cd9)) (q (ReplayFast.packedGroup 6 0x1dcc3e4484b90962e2a610c9930e1d2c0e5bd8b03184133862fa8ce099ef1c345ba4cf596d627cc2f6867e8adb026c11141bb8ada1a240dd4cf390b218da605c765181527de6d589f716dd33c663689dc981330245bc4cef921223d23f0c5f50fc1302e2f58c0a93ef1d344fb4ce38802173c2ec47e1909e283c3f04ccb909e1f82664c69d1541238e2e988e2998b273442c88c698f324a463c49f78afe29ec1b746f193ee1bc2625c9251895265e4e6842d132d29460a48a5084c3099413045a98b5226ca657c8590bad314e42b8cc483eb263c0fa4c0382ba314a4cec99d09fa1b4a57acb6b104e0e0233dc14d0296185433d8c03146d0a0e70982831c29161630a8af50b0a3036606867a915322a44f589b28abb2de441e87310aba219436b8226945b17d45164c7b82ba1c0a604cb2b05d12fb636b855c91df2dec1b588ee8cab25242b7865496b308fc1134acd91422fb2516c9f31459267e494886d12b11e1e3c387c8922b2de467182168f0323fc60189028e7b245411346d18f02152a35cc5f50fc91a9e368873c875f32bc5ac43a399960df463d83ae86df33246578c0885170dbc6578cc9159a0e8c4cf828b0d721a9c7a24a8999962a2256cccc9195e2b624aecccb12b91f261b787c885e333246578acd05e11b266578cc90d911e7e1b7879e8aa70dbc2a942ff995e0bfa333c36f195e332456686668f0f32bc66487868ed332bc66487688ce732bc66486728d2f0dbc6648caf159a1a5a3a6ccaf0e991cfe6578cc90e7d2d066578cc9168119b66578cc90cd90d566578354820f32bc083457f999215fa338ccc9195e19c23c5ccc90f15002e664800b1bc637ea3e9c36f199232bc56687d284e3332c138454b9996152a676c36f1df533ae6648de099d333246ef4ce786de3bf2672c77104ed238e4e688e29897228462545698ad219fa671c58b0dba1ca2670c9f30b1a23e231cc8710e6110be31c842f0a0d2f565bd84dd17aa13525dbcb2d1809255e1e08bb707911b565bc86d514ce30fa3dcc7b912ad337e01a8c8899bb1b9c1df4c4b93762d2c30c8ace87032dac30689f311e62942196ccc906de32bc19687c911320e02550cccb0f062a8243bcc7f047e29c22eac17104ce175443b825a947b03e451e8c4b1749336e57e808f16ed336663f86fe92632dec498880499af3324657874d0afe2804336476b8ed60bd266ac03f01cd334e5bd8aff1841334640784de999f028c1114ccd941a2a0a0b5c16b02b21c0a44cc8991d8d332e6658b79201e2cb48084ccba01e1414808436f9de20dbc778892d1de50dbe5bb836f1de51a9670686a492eb2dec5a38a170de50ffe2128bfd07fd0a1e063860d12ea155213fc27f031a310c4664283850e0a0c111471f8e3e06745b74cc99baa07fc6eb4b239bfe382c5914c939f5e3cd46494cc797823eca451c89d1146085a662ca65148522060d08880998316dc6604cc38eda19da660c5cb0446023411b4cbf85222b025f1c3c717c60f1265ec3f3017e0f0a65dc3f3017e0f1a65cccaf16d6349c53683548e87085c5e58742996f0de41df4cb5937e27541e44cb3995e2dac6928aeb06a932c62e58260865332bc1948b58995f33e40638cfa98fb37cc7038c7c995b16444f98904995720447694ca996ee27342e98636994f2d6c08e4ca587ae02fc1e24ca3912a226c10b4ca1954a290a64fc7570eb2085a13ec3b104fa2b42194c329020e2bac6934c3f8a8a30fc3934c9d81f228ea64dc1a3034a100a64cc1a1033e100a64bcb7b08162f5a3edcb6902521f6a64ac2f51c3a38ca1b0cedb06c23b72050c0a10445324e2a88f9880db0e1c036838e85eb2b3417a4677959a19da181cacd06051e4e566879285932b34164432d959a0cb23c3cacd0f0d0e06566838099232be452a4bed8c1e2fb2647c60f137e26ca646c3e516ed322e50b8abd15393226065804d0059321e28082e894170e3c1c582cb1415139627084e518653216272852e8fb72da401b87da80bb016402e8256990705e42204c8196f62d244efc93b0ddd255671086a50d6e277a4a7c1b112aa253c0c54c7f975e2a4c111474b9b7e1d2c6e049199db6246476e4c7d9c3a15f263dcf911f312e565498b94923b24744178b6a9893139c297473b96f21ca4624873a98f32bf45b841f583ea2dda63bc005044d2e565d78b9498eb0224079407f80fe10fa639c5e90cf12d3e5a4851316e107d65dc81f4934f02244d3498f96ee263c5a74c71907a219c3984a7794ee2de2637cb7902f22ed2636c26b04ca2e12635c0170022100a634c299157a127a633c17b04bd16ee2ef85ba98cb099c0b889dc98c709dc5ba4c618c4a09da62fcb790932127a566ce41052a38fa060cacd01822f3c6da40c1818237325e7cdbf1b8236b45e78daa85330a6455e8b7898bb148c62dc36b12d131663628859147328e46248a3a8d3713b457e838a8d2b1a5434d822698af18345b54c5589da129c3794c5383f2103c0bb422d811e0a441178bd1045931465b6803f052206fa627ca0d106d310605880b507192e9e06c80d507191d764dc89c1174e03441c343b796d2084c45f83b685bb0b74160454f8eb61d745bd84fd06d6148c2a7449f96f213f424f4c3d96f60dc4477404f8342013a05dc0bb055930ee51e8c37148130e65b7819b056930d630e8621042d) (ReplayFast.packedGroup 6 0x106c2f984031b011806103860085370a6c64249219326248268ec4e71a3937164218b81042d370e58e85010a5936f6373827483cf2acc23e8a431476079c0c547158b9e1c526ddc5cf132625b2601c19f1805365610b88430d7e28ea040c08104451ee64278b8a8f2f1d443dc87968c7313b457e84d486ff2de458e863886470c8c1bf46df96f21b7c6ca4db98b8a175a1d1cf391e6a304c1d14db79a7a1a5469d409596d227342b580949b6723bc5f7852c9b632fbc26a469f941e332a0d4c1a90abd085614882150d3d36be08387489b533b4c6d3cee919d5369678b87cc9b470dac1e989569ad7100c203452d86d614b2607cd6b1e150fae27383eb181d10be05f842f0781368601e83db01d1367e274808f046534762718b5a944f1ec42eb46a98c8a1aa2417c3a5074d19765b58591105e289a1d1c551074515667cd8faf1f9219d42ac827105f6347432e8fc51b3b3e443eb4d9b9d66363a6cacb79165621c439d4d4b9bd237c43af8d4a9b2721a449a4d919e4a3ce26c7c6990d4634d22a5cfc30a95363627e81fd17ae08844ee4d8b8c4a36126c4cde90ce6330c2be436786ce1e021fec20707f91aa635487089adf13a45eb43639326261a1aec4f309c6135a13ecc6d06c60d7213dc27d04f62b423f0c7210fc209da1fec2a307f9302e3098c0a9abf324c7e14ce79f762e547de4a8986fa2a22315c4030c5528ae1ba8a2a95d3049413b4a0b96ee0f94505467b8cf62daa05dc013002a02ea3c9c137027e2ba2066c893027e03321adc79306b50b26164835a8f2b1e4c3ca433385921e52138c27106650c8e13883228f3f339c3cf4d5d99ce3c42675cce71e1d0bbe1778cea8183030467543039c720c0a674cdcb19d12d3e49d8b4e982f2d1c60b4d3f9a7e2dd2657ccaf16ed340e6ae8b74837706ec5b44cf99a062dda665c9271995321e67c8b7a850f18641434c3f89fa321a5d0c47d1566216428a4b3797422daa58cc125166d29260a58a48944704dc5114947824a251a314c6190c522da24c4c13b131126ee09b8b18890335bc5ba43d989020f624accd5f16e9238e4718b7687ff0ffc5b4427f987e2de20c3c18704fd24d649a89588d171a2c5b542e590e60b92176c0f905d91db601b812903be011c03546778eda19da367c3d70d9d162e2c589ba9b0f0dac6524d8593722b3a024cb6b025201226c1c4e90459360604186009ab334f469d8d59130935fe07c8c4297f30dac1eb8952975702fc5fc8d5e839b1b9c0e68baa9afb2de461f81b50c790b6e79c8f171e450b0616d82c09af70f8c1684cdf861e337a604c0870bed1b765bc86dd18112c26102820715dd20265b68197101127464e88b088c872de461f8731165a190a6bcc199032e084a5a0cb410ced337e0cc8cde9a173ff46854d7784ae018c12f4d699c3a1daa6b2c36b1ac931f66b48c7c839b02740e6435d86ba172a6bac5511e6a35ce78b8f1e8df3100441e86f9044d35c62898c78945b2dbc5b58827145933fe5a38c788b0b2dac0a485848d9300142e542d986d60b6217ac6c905e9025604a8b6898872a9442c8a3a919b233462188c499c320f43984a3790e23382433cb6b0bda2de45958a370cfe296c41e8c3f0e621b5c4338614981b27ac67f4b998bc6181a0c9cb6b0c2a30340c94b29921a1624482495d8f6a25724ddcca31096085a38ac9930e2922a62bf875e8edb1da43b6857c90af0dac594459f968a225c4f5859e8e5726ec30788a88df3219c42b872a837b06f45cc86f8855f0abc6744bd997b233a2676cee719d9351e55287210e46328c6a34d6f8c1a208c69f4d6d87c602440774d6b9d76353a6b4cd5b1c39359e1ed83309acb0f4c1e34a2995de28a236cca0d1505152e2ac865d04e21b64199854b05f5358e40e8d5e99df2c3c6774d618e4209dc65189b09abf30ac38e4d5d985634fa6adc6b71bfd246648c86769ab3001434a4d57837e03e451d486596f22994432873082370a8c08d4d5586fa3eca48ccd210ed91cf676d8edd12321cf26a9c58716bd35466cc8b6d16de36b44f68d328c3f187c6764d4f9d9e34d26a6c4171505352e2be8e1c845f1324256822e9a932d1c14c8a0d111a2a0a6a3c62d1a59351601b81be85fb0a7c17e4d439c6e0c0a6a0cfbb18fe3ef269fc7510ffa1c721ecc51907b2312269cc80f17ad175663285d4875f0ebc3a44d379b9233a269acee519d90d761ae8c6c9a671d242bf4d318402080c1094d2f853e0aca32ac9cd0ca934b66158a9c9a5730ac6844d05911a34125dfcbd104b108c61188bbf046534a62bf8df29a4720745b54d218afe1d8233dc5e10cf5347e32e8d1d8db2152a68dcebd1d9d058e0b18b6e9a333b946768f0a995f2bf4657454590b2328215ec83d0a890a0e14180050579345e38c8b749a2b3c7c59f4d1395fa2bda686ce3305e9342e33a8aa09a13280c5414c498526312239fc73f0ced150e04f854292cb1ed45e0895d92ca257232ac42d0ca9341e2b788c89a0b280c55e8c2b1505340e42c8afd13b10c467dd88771f7902f602680bd062110be4f8840286cf0d9c2174d01961e23d267fc9b9112e26ca4a7c3db154a2c3c36785ef0b8e328c4a74cfd842e1fde2f487f699f721645528b0f147528b65b58b6f145a16444f98c729727285c5a38b1d172533e627a84e30e8d29163618a448f93)))) (q (q (q (ReplayFast.packedGroup 6 0x3a8e47d82269d430b1416e4bfd97fa232a5b2cb7709de0e745b24a37957a28da74fcb7709d20dac1c34c0d924a303265cccb916e93a760fe82fc9d0f3a1c5bc4e33886207540258e329d3721cc37f404183aa010415a4e99850a3a5e5e481ce884b1ff439284250ade173441e4cbb87ae32ea74ac17b05693a3e7478b7a9d2707fc3ad85fc97b3031c30c8ab6825f19e4097868485130a245ec4e9196f62d2449d8e8f984e31345764e8d810a1802745cdef16e93a265bc880f1d0f0b7c62f427b876209ec742c08d04613a0e79287ad0f5e1ed43e282710da219d47e38fb31782304c740cd731e7539fe55286329a6734dc3708bd88e371c6c5ba4cad9b562dbc5b68d970dc234ca03fc07f086926864cd89a1170d2b264268b8a8ccf2b24656428b8cce1f541458e7d8d6a3c0a161c2c305b934363388d0c9cf7279c2944ba99752048a5c4cf370aa10d96165833086bf1d6c5c4427d84ce09a413e835f06ca088a1a8c35118d9371e6e3822296a30a445a84e7996de2034111816f03a5098e0bc82a304c539de40681d49ceb2da40ed880d07c61ba604580ee8d831ba43604e739566396a738c1db02da0752737c08501dd39b60cd871b16dd39ae155829c9cd32bfc49d8b7090332dd43fa88190e39399e5b7819b092a392a569c619018e2b4c5b44e0d96de125402a86e285131e145b78dad1b6a0a224aacdf1164638344aa46df96f22b2436f4c7d93ce228443888f8877f27d44f583c480b7016402d83be8ce30ca43c28db51a6e37cc3388c7d0afd103e207840d117d399655984b89cc719d45504e618dce302213ac3d704e9397e5b781d51cbb2f6c4064dbb939a36ea72dcb6d03be00dc6ab4e59939e0f5c0c54e57911e332a718c6110b9638c260ec90d18390bd633982f4968337fc5a0411b96d6027408d41bd837a2db272ac3f707de30ca644c2130fe63222729cb6b1a4e29b43a647c99d661f22550c78315421b446f783228bbf177c33e4d4d882e310a548c40b1a991f7e5bb89330fbd0f7e1ef8a90908321ac42041f18e1a06745b641ef801a0dc4043870083d336fc6e081f116da1b845b781ef03d139463b386ee9c9f2dec5a2893b0c5d39264468abd1c91167e4df893b0b3d393640e8b8699032dec58e8c809c97077c025843084e7201c57d8272976f21c45db4e4990e227cc47c4287862e0a1a6a5cde91bfe15f4333489d913a2eb22bfc3290f0a36d469b87490afe352c6f486730afa1daa723c9f507e623ca722cca31446085a6cec69d1b3a3f12721c88108fa11da720c819000d38fe63282229c772dec57e8e3a9b0b222c6c24e3d8e16085a71dc7ef0d01162e1dd858a8a3b147427d8dd087230e641c8455b911a156a142c2ab05092c465bd86810da607fc5884e398a261a026d0cb6905223682140caa714060a0271bc5530f452c5e58b8a54869b0f6c201827484f70d1c1a6827a9c6b0aa41584e3382da088a718c09904b90d5e2e5835718d938be0cd8e2d901a0762360c04f042518f645f83c085031b04533863c84f70a0413d46b180aa1ac2371c2a30dc5338e4fc8ce315c51ee650387b89c4f05ec39d4c15961e305262cc2df044514de41e8a4118a614da60acab118b1019e2e5806704450c862bb8c15064128564e685730a291af655886bd142a12e22d1c5a30545309e5bd8767184d38965bc817917610fd6399821300a212820f4c1e904450b5615183f484c30a7c13041e583ca2e12169c2d505a52f1645f83c681ab03540588e248a072f145bd44918a060a942484e2596f205e421d4e238eb631e2701c2a309411d4e312875299fb0eec67e4733834a380a142c17b0e660ad2140c2850502088a70fc5f308ed2fee1518e049003080440042898512280469b412d825a102243fc87f0b4e173c5fd4a6f94de3eea70ec20300f5386e04480f092c70c5c4b14e198d82299c51f42cf859e0b5616a82e680cf02240334df9883637e270bc5e912fd384606885ca9c1f015c02a86789c132c3c6ca4e0589fa05e412b4b2789fa2c9a5f0cdf117c234326bdc47d05e50a263a78d37051233a215cc823057101de5b580771af533761f98cdc9c07068c1094e01997e088a6fec863080537ee5068b9c9bf322fc2024def8a4a2d1c5bd4ded96d6049c45543039c3a0c0a6f5c761065235426f3c1070652349c2408d109b5320446d44de580ae13023cbc1450d861e5a6f1caa5111a34b204acb690c2e02526f0c68f01e532e63068d0299532da46888cb8988b31146544ddf9dd21e7a1d1cf1f0745219e4338b6a8db3223436c46b799861adc6c44b9f83b62e7a6eec65d1b59376e42c88c69bb3216446841b796da0a440db47c99d8e1a8c3e44dd787b6255a1e8c3d107de0f126eac9cd0ad61452515c31314550bee372818a84e309c417d4c0d9696188c606457b969215ea6e9cae70fa937460ff875b09a5009e01280270239373e5b78b6b0b2227cc6394dcd9b7620f2433c9f310cd179e2f386789acf07f45ee456393e6158a610cb0f18412bce43889f315e5356e23e8d6685eb1dac6ad82f498e7209c3898883186a31ca6b3c03d1acd30862e88c20831727640c585648b0b05142c2457b8c4615ea1d2cf3507492ab65568a61148509d605f82748473091411c4dcb93ea1eca6e4c9af1da5371e01b81b88d231a441134c8583fa) (ReplayFast.packedGroup 6 0x1cd441e827e9dff3cac1cb8f2c9aff2cac60589149733173c5cc4237846608dc2768d7e9dfb22446954c5389f6127624e82b08d232dac6298a43122e152440e8a5b0d2219fa4e1cb77011e13a475546f596922a8c40389c315f61bd277dcb7b0ee2393a60dc05705321ce415a476b9486306c51f44118be6105c5bd8c81169224ec20847698ed215f43b54abb80ae0c82488c91116d51bc6592882b15761bc277cc6870d12295458388f49dbf3b7c5bd448f84ce123a4d0c9a11e5915fe4f6857e8dab2afc36a4c558a0a3152255c9cd095517362e683fe836b06d41dd41eb83d62e1232cc5c30cb13bde4a188d697331a1c4c98b989deb15ac6164ef39e2e1ad478f8f391e6a112e6098551074e2a22095c12b088a112c5ad4de796ea250c4a08276986f1c345ba48c9986e23222acc7c30ab110462088b789aa3379c6a84ef196da11f40ed81b89847308c37b4db396de06940268db293bf2dec21e850513bd3bbe63f8ca09ddb2dac4f982b894331744303484b9432212a5d1cb6f03aa2e8c0eb4ee783fa16b212ccb6b0bda27ac41186230cfd0186030806f04b12d664fe8b5903d13b963868b748e87085c43487429dbf283476f4ee396f22af4432416f8dda000c13c40a1814205bc1114ee18a122e7271dcb7b125238ea76fcaff0de53b761eb86e885430a845bd4edb863e27c276cc48309262e1276bc41b0805292e7d28a4b1f4d3a364dc8dda98531c7c14c8c291b09256e388895b012203a273dc09f0bda096a738cb79157a0dfa72cc70d060e2db24d8c88f136138ce030825c986302fc0754bbf977e095a617cb1d186230bc3774dcb8aa236966d28f36913f2dd409b812504ed0b4e05382d305c91a7e44f869e9b632dec6d884d89a2724a45068d1297fb21f45b64b8b81f212e2582cb0514c630ea596c75b0ffa20e2572c36b04e92b6602b859116a52ad6151805503b11ba65b483e30dd2088a4fbc5c307fd27665b7848d1569267e5fe88ce918f2dec284862e9103066c51946b3865227da1b7cad906de2db2282c505165a2de22f7cb770286052c20089290e2111660a6814b14da36dc5b5405b88162de458e840b00b624a45bc8b75133e2bf460b405b9252016c0928131111d016e237805a835706cc0d5832080b721642058b79082e2dd402d8459168e2dd222ccb8b1ae1016e26684cf0836106445f85ef0a46102c5bc8b7511020fa41eb8caf01221c0402d8b490c4e1acc4d9405b80b627d426684cf0836106445f8701013e102c22c8b7891030f046e586271cb117be20d8419117e102c5bc84cd0a46084c11489291ce20f6c1f48859118e0f5c1f4885915fa27642058b7915ca10645b6888107ae0fa442c8afd13b2105c2f78b6d03ce00fc71948c7954a231a738cb751cb30f045a488411ae12b96558857115c938ce1468c429b970f041e58b491b952f3604f8e7a85df0bbc6df80c1169a36646cb8bcd1b8138c61ed8e58929f253c5bb407180e22da26c6ce3316dd362e00a8e3085eb0bd42bf434d860a0d321fac3f516dd34366c68b7a991324ac6c5472b924a1caa638c3f313ea21c42604671881631c2336c66d0ce11cce3998c8899c719b4686479799c62dda2d1c5a316dd053e0a78796842b08545b44c7398e62daa5d5c0c717552ba609b8ae89c972dec1b5852309a50afe09f82be9177279c45d4a37824a28da701c12504ed36ce7018b6e9b0b392c5b741ef840607ba6bdce7116dd210650388408dc7281c564427393a609ca1f5c6e316dd0f9e4928d8485730ae45b54307860e35ea14dc3e705350a5e14b83ea8a5b14b45bd4d819b662dea6adc30d1ab51c5638a8b76984330845bb4d6f8e322dd2699c71916e90d761ae8b7a988f35bc5bd484b924e212a5c9c929172505de20a820502ed15365bd854d09a51bce5bd86f3188e1a022abc55716f525c61b98e8c86430c845b54319863225c218dc1fb1b01013e18d804e9457104c5154c0b9256302a3fbc92b0fed033609b80cc84f309e479542899a660a22618cc3116f53b46291830d1b45163e09b813f16f62c742c74ecd803a00640f44ecb8046007c0f44ec98556208c12b40af96d22db44048815042502ae05580af0869334e01f80e896e70a8c5b9883895bb13b457f8cdb170501d65068e7e805302bc01480748bbf283466945bd8b7a177a35dc1ff09da2b7426a46498d7630ea280c5010c913b1678187cc9d573aac5bb4ec3940a30c2570c1ff0a022b842694e519ca22dea50dcb2b14353afe12686ec99232bec6484cad9d7e2dda4fbc9f7195921fe43f8b689c7338e45bd40a183aa01040504537954e14da760cb7b1a6223ba75fc4e903fa33265bb808f070e0e2c04980d100cd2f1e7e18ffb199110fe5bc843f178e10ea75cc7f318b93ade18b8cba8dfb31b42f88c330df91de64a1894104ee2dd23bbc7790eee0ffa15fc2bf16d916be48685ae9d6b0f541e68c32917727d44f9859517c506b645d842d116e06b2758c4f704b1065613381db032931c629184fd1acd09e67968ae704f1148629083f1079105260a6814916f22afc6384eaf96d6185411385e30aed3ab60cd8b6c9d570b1c1c34b0184ee2dd2297c51b0a5d10363f98213081a3a82038cb7707ae021475380ef071601c45804ea9974e310421d4ea796ee0f5c04283869d4b10b44468d071245)) (q (ReplayFast.packedGroup 6 0x1bc64f58e1685a72d0c37840b181620b4a420c895109504c60988a36857f04dc701413982720afa3eec88910811ee649387b8859327ac5e589b2851338a4194878501822dac6938ba114da0a245d482c91a86308c66b836f0fba3662371c89312721b8a567c88b159d335e6d68b6f16d6349c5368cd69aa30da464645df968e177a65ccdad05de0abc5d48e290592350c65c8d5118452fa64a18be89a131e346844da59a860b22684cf43059132e66fb8b2298a3041c3c24c239bee37cc352488188162202604cdff0afa382a5d4c00b1bee1e325d0cb6b1a4e29b417f4b8396ea2d064118cb893070bbc6f4800b1bea1e32389cc2316d91ade3868eac8ce71c4c5b74669957a34220b3c67302cd06a65b786e91cea0a8c3ed8047035117be1b68c0881db2da41f480ec893b0c5c65e411b96d60fcc08d409381262da430b87210a12184c10b888f10e226ea0f7c01303dd11ae5b782ab02f63a62202c3051ac90fee1ed830d0785024e5a38092832324a411384010bde06444c14165811e13a42024093940a21c46828093163a031c3868b6d0fe205943908c790a122ddc1af8af709da336c2028eb90c4a3712168c2d113ea2ea2154c2a907f61272202c2011705059e35b8b40812710140498b7702ce11aa310cb471ae111ae5a388951ae110161bb84050c422dac06380830bed10160498b7712522c7457e87b9182d08be186840482372dac02a811a81272234006801306e2024c11d8b1d018e25c45b5862317f20f5c1df8abd04ee21ac334846a8127031c26380930c1a2dac04185f68127024c3868b6c8127285c25684c709922c740638093142e37bc11d835f128209da049c083052208bc04980f90522020c55284b916ee01c41eb80428cd7023c5c146698cd619a447c45ad98a22e840de40a3814616b2158c493056133ce155843698d31c8c5ba4a3198d228c2665cb6f093205e47b482a300aa3a5a4d1cb6f0546268a618cb0f19e51c0e5bd89291642155a0b4c15b02d2106c381408196da0b2c23e8080940f3d245bd49db9e061f3c6d2490396d222fc73741f3940e332c0f989da8f77240c47c46078ba21eec4c986068caf15bc0c3865696b330c45b447419f763ef453a8baf1b7e37047668b5906222db43a08f6d93da2dba7b5c9170315301e1dd8dba928b25145bd493f914224fc1b58c07136533b627485230816137a3b9cd3519da22643b949c396ee270c6984c8d991a3aaa7b4cb6f00aa12645be42e196f20b8462f4f6796f6250c7474f6596d2020c6d04f638e1a2dd2380c0830e020c6c04f832087f30f7c4e683f916d13d861b6837718322dda7afcaff1b61398642682168c930c7473087f28a5f299c32444f187320e4c619429389e20a4c1ea852e9ebb0c3429184768a57015429540238336008c00f801b091a39e27adc41b18f53d6614885fc94af023c2fc460394ae180a579c891062e2bca429c6bf10a53d5e09b812517f93d565b78b79091a26827a9c505163a15327a8cabd16f20a645628b6f05462fec0bc810f1e9f3a5c15a4f4d883610643734f4b96f613f46f781fd0a593d262058f089e1f224473f4c8f969627ac44b8c8f0e423c3a773c1611dcd270e1f289c286a70d4c1a84f47811e04a401b80f28d0b16443424c75824e31d27a2cb6f1b561b847984f4392aa350a2c0caa5109a16024f2c8950dc51a3634689e50aed2fc61ef8952895f13645f884ae9777066c5dd4f3f902e101a05cc019004202e2359c6b30ec1252e4a58c9c8cff19fc5b74f3d882e141425e85569d7f3afc13c49a196de2de4332849f016e018a40dc9a11e550dce5bb83731035200620a88009da70f5c31e479b89d21a7c5bb47998f321e6c44c8ed29e6f26ac5724b5d96ba2daa6bfc88d16f221c44258d7e8ccf21c4333474986521d2260ec5ed0d0b27cc3424b3b82f22cea0a7c7fd0ba62c3c0a7462b8a32147c5c243e199be18aa1c6cb7701160e541f0838c944b10b46838a2496fb2dbc0bc8b7c90ab2154532876a91933074486856f11913cce426876a96c71fcc35041c7838e2d8a798cdb51a6d179e5b58c350bce085a797ce291a853ca6494899c99032814640495b96ee15944e7895a913b1894313889d0e8504865b5812b024104be5b4812f01d9177604885dc9e4f2c744948af68af7222c2bd4e5196f62d1c7284f2196ea208c4ac4e21872a1022705ce0b1c413c7644b8e7e9e3727e40b74d4f9d8e1a8c6a749d795fa275a77ec3171df92d663a58b58967327041c6473f9bd215f439f4a5182862942331c5d30cc52cce42c8eee900f201c59c8b3294a30514528457f9b5a2dbc5b68d990afd173630a85cc9e3313b466d8386909321245214f15912e3422788cafd0a893b265b582f70aee027c7644a3f81f22e946268a3e8daf1b5c5bc467f82da076c5d141b38a0a25fa050cb6b0bc619fc0d9898080c705e40208b271c0a018c050425782f2381412b85050ddd30be6178b7a8b9b1ff42e64b3b9e222dba4e8cb3b100e27424dbc9b7170d37ee5a38b7a92070614481472d968e37ea36bc6d716f2299c501872c9e272dbc0ba8f1189320ad20a3c14701cd3c3e3918bca934b1ad44d24e17927a385a784cb7b09fa15326b5cd6b16f50b160b9886085830b1416046d58daa2de2783c56b19891d160f1874516d93c165bc85850e72) (ReplayFast.packedGroup 6 0x10944ea8a5312ae348a7b7c41708ca11ac1744e979a6a26ba730c61916923a5a704c8591c1107b60f68f6e93ef299c3b54725917e2fe20a8ca03154a1ff439289f7084a05443b587211cc13e0e4df889705913e0623984a0878b3c5c1e28f0b0d4634d271ac09f176d048e5b5809b00c2048a27cc4f907ee38d27bfc70d16d936f61e983051b792aa66e48aa89efb3aec7b64f7b8b1a33f27bcc9f507e61eec4b0829916fa2de20f5cf2b1e5a3afc1cf839703d53d166948f449eef34a44544ce196f21ef46704f75830605f437b4f7395fe2d827b8c69f19f93dbe5308a630b4f169c529860699ef05e424c80e0865305e42508cf71a920ca27b6c94f15113d7e5e58f3e8cc706040be86629eb7208c6bb4f4f818a00ba7a4cffd01263fea69ccd3916f536ae55e8daa9113222438d47cb88fa0f4c3e54e9792763cfa21ac0a7086924fe4f3893e9b5723945bc46b796de1adc7b44b8f940a2e3a251cb371b562dbc6928b691a1e2bac3a684a2857b102c15e482f9e2e1ad478f8f391e6a20ba48ccdff0afa2462618ce971f312aa66d38aa918612f862be8be09e8b381c70dc57d1929376e6f48e9889e713e42798b8498fb2da40938e1a96ab023c5aa4439957a31f2078cb69087203c4076803f1bb538ce6518c2c997b01bc71949f78ffa27da104c4990411198e3fe86628bb30fcc05f8d87197a32dc1ef85d897032dec6988d8090db085c5e5886d170107060cd81c08ca3024432880ec9437031c1e0486b90d6250450d4f43801e205c0ab45cd8b9a2da250dc9f314353cfe4df8ace911f04ec09f888f0e35064658e81909e333af434c4f0595b628e2779c8ff1dd305f44654bef861a0f6c75345598faa0df47d9855888772de437f8bef08753a9e291863c9d0b1c3418c8b6c9baf13b47af4c83891a320a38dc84d0fc915b62b68cb0834f069c38d8b6e9b7f2734657497b861a375a251cd291b8236fc5b58d25094625ea2cbcb6d033611f42cb4e839f7629cc7de4e6d88fa3d726b1cb7b0a123a3a576cb7b12822bb2684cddf14f61e7a674c83b16de1c147368b6c8ff318343fc8d6299b32ddc6198eb5072a0e2a5e7c0c316ad2f261938f451b312d9e1348e84966f36ac6844b099f4e3a0a544cda7186229ee44c8ece80932dac1f98048949f0a445b6870d16e924de5bb89371b7125ee6948a7b0e9d239614c8ac516de0a8c0bc804701c1186e382861b16f920565b483d70b711c065278cd88787239446f88ce865303845b640d781b2035a193c3291a6e33a45e78748864b27d42878beb0785089638c8b74820b089411580e8814b2bbc5ba80a504761c8c31640a595de2dd411d80a516ee1a7c13b40a5861a2dd408280a516122bbc1878403061222fc7748b7902f213f403e823b07b602141928aef04761a7c13b43258e1a2db401e8327064a351c5528387053213b45ed82770e3e20344268b6714750f167c88f230f5a1ebc7d383c4814b0294577830f080612a43808aef04762dd434f82768e030c9475343c59e3e3a047418c131f763ef44fc8a8915263a5a14bcf0116ee3c2c79287ad1de504165ba871916dd03867a78b6e814b2dd47748b79061222fc187840315de2c2444883db1e0a2db401e807b01060c6c1488815052e027c5b580f31dd627cc34782ab104e208c3808b6f00ae05e4593826b014a08ec6258b7706e6360442d87e504ed02961e280e3014a2f240828c32814b2dac4fa80e10d1e038c7758b3705562c9c0e780a5092e25ea620cba718821bfa15acb6f056a10c41528f0f89e22032782c70d16e93bae5b580e901e6183434785689dd30c345018abd1bc62dd276ac4ed15fe1362761c50509fa1cc2756ccc303d2348274cc8a9192a15f274bc55102de3cd2737cb6b1a4a2bac3a64e579a6e28040834e179a4228043b0443f96f2122c21f43638bc60d8a5c7cafd12522e3a388cb77161e1c42358c81717f50d666658b6c86af1ac4707435186a20d642e5435186a20d5a705c75f1645035e0a980d70259380e27e81fd19d937de4f98c049beb1d246904df390b226e4467471395621b142b881830e2536962468e2e9b1737fc2be8e070605277e5bc81790cca277a6aece57042d041e0838d3719d22f3c6d74d0998a236d46748f451b3236ba675cc4516ed1b863a78d291b321b847b68d96988b21645878c4511c5335e3c58d089913002c3af878d16463692640c7371e0906460c88b7685ff314417f4c319dd633aa4d7ceeb1ab91e7e775879e93533ba46ae4799935e1e624a7c9af1da92046408879885df0bbc6fa490385de37da060c0c11be91d7e0608df680170304005436f86de1d7a3b0c36f0ec11d3e1b78df286530ca43a7478586521e12083c1070e9d10962128b688ed30f5c4a743f993520fe2031c06316dd19b633687689147005448146578cae2da20e5cf3f16f5071e0e581c68e87228c3a149b1827e26c2611c0191b150bd633682f49777222c6444ba998622dda0b4c1a302d11a363468b6a96870c5c787452f941214ba585cbbb16dd14ae2958b6e833f067c7ad4a379d862dea05cc01f0171212e6408b7a8fff2bf478c460796161ffa2efc5df16f516ee49585ba8bdf03242f745e58e1a2dd22b4c56916d50bde2f28606822b015c155811505ed008e0118b6e8c07180c5b444af895e2dea162c1f90589))) (q (q (ReplayFast.packedGroup 6 0x173420b840688432d2c5d683e6870b1c345b641018b9a2ddc01484171e1100a65528b6900ae1cac58788591886245c5f380f916da00a41b5837918421ddc2b0402996d217343958b0f0a8a2a9442c8c430d7e2f9c5b686ed16d622346d88d110f0a3664193875f13da32a469486a500161e347148d4306b629b405f8d270d6a3c5c7fe8f9100ae1a8c3b98f4107a21edc2058fcf1a5a0a6439c88f7149613e46d68ec719c61e746e48ddf0f461ebc2108b69017e0f5c1c28d8718b6139407780fd02020ab4014855e88433c046d38f231e72304c5e0895d1f76108435d82a28f6f17342034561954a22342168d2d15722b0c47588f10ac226344c884010302060c0be8dd91396194c3db87f51c811dde26e8dfc8eeb2c3c42c891713722494483892114b11dce5a5889d07cd1d5e15186ba8e5717345bb8d8084eb0c5c13a46ed8d3e3dea0ecc87504ee30d411d88d7053a07622e6cb47164228341af8943128209da280c19b1cd9137618f8828849739ac3ed41d9842600c42e441238246001c0f687fd00ae05e425985010f86092c30686190c2e184c35d8b6b0c5a33ac44685cd1bc612340d388b309ba0762280c4b3154a001c0bc84fd0a02183430b861316d618b415186bb19d62234696840b0b9a392a280c12303da340a091c2b3000e015c27e81790a02031c30686170c262dac1518123096618b435d8de3091a38bc2058bda8d77015c14c873901c1173638d82768a03001c0f687fd0f86140435d85cd161e35343bd45cd8eb6173235dc5010eb61ff40f687c3000e2ddc6c045cd9e1231122c5cd771c5915465a5872a8a9f1c345b645358e1a06745b645018ffa07b44ac42b38a020acc390869f1669147666f84028a03001c280875102f213f43ab81ff05662e4c34f8c9f1ef608a45b582d5101e3432280c1ed0ffa2562159cb77000e0acc2a78d048567001c1598093111a2af4695840b0ee90ace0f687fd12b1001e00382b316f2184c30b8aa510823822234ca0910a50ace0038b79108207b43fe89590eb209da137c26f05650ece18b8554800f2de41d980071bde2dec3ad862f1286250413b43b3800e2de42918d04857b1dcc78541519b6a395a003c0070c261d640f687fd12b1001e5bc800716f61d6c57f8b1d12e9001e5bb836b16f221c43518d0511263d0478181ed00ae12cc5528a03157a22344f6819b02a207fc3ad8ffd1f2221540038ec7019607441c08ed11d660af420c841b08ca11bc3738ed30f12255c29a85551a1e1eec1e683d511b60fdc37687371b3210c419385631a4e38a41aa415196f2341425989ed111a280c5528b7706d61a8c4498f411e063e4442a81511d8e17347fe86bb018e18341d98d271c523acc3ba8419083611bc76985351a1e341c3bb81d10dda0bfc72b835511b6366215ec2a306d6015c6e8851d09ea30fc0bd8735110e30e475a846912ad032e5bc8abd14062a9443881450296293436185010b160af2003cb79154a280c682885506d607b418b80cb000e163420c841b193e337442689f707010d567d28b790b663c5c628800b0ebe1e34199879d0aa61e8c3d787b506aa1d3c3528d431956369c7918f3918262f047d98fc715421a747e18faf1f32154479a8f1f1e1634d47678ebb1836338c36f8dac8eef280c552872114ce3ccc59a477586d62f5427446bb83da1ff44ac45cd911e09da280cb79149a14046b5415196f234140f687fd050e2562003cb7901960b4c259819b14060dac18b82f9092a0a1c3ad81ff03da015c35d84d50a3a001c27289630d4210c47238c80819712cc1b5831705f21d6c0ff8b7916d60fcc151887112ae155462983d50192032c39b85f3110e2b8455e873a800f280c55288551ad618543fe85cd02a21ddc1ff88d513a6272461d87750306001a713cb471dbd2b260a685cc910f015c0bd8735110d224e5bc8a03112609da3eec9390fb9224e44989391591341e0c28d0691b7236c43e4d6b828a052c46a4d2399be17ca60dcdff1e8929365bc8871157a1cc40e482e894831d3c5008d28918f05740ab47eb9a4a041c5b58aeb1966314470584f313da365c3a78d8a800f001c2a447c383fe256239bc4e5186613d426c4537940614da331c75b169239a22ddce27110d162e2828a4d1daa2902279cd291b1510965bd840b0a4635aa0f6c7e903d90ca65b586e70236084a0f6c32903da37bc76f432983da148c19443c59f223c5c0ed81df04f21e8c3d78fa71e062ddc6e48da71e463ce460983c517823b3c7d98ebb0f863acc73183d31f8e3504274808d16ca3362194c73703da3dfc1948def111a0aac02b817901c20a6454886d9084a3114623442596ee311a194cd0516f107b639b82ab00ae12cc0ce8329094207b43f6815516f2084639088c683db0ca4259819d0e6e0aac02b84a116f20ca40aa87eb0fda12cc39b80570e422a545478f5f09e63dbc2378465042211ac13f81ed084a33aa279c72116f205543f584f3139a198c2c585bb1a0113ce0aa87ed0e422de45bb836b1ee62f542744329896606743f682ab111a13cc1948d231522306c0bc4d239a0a2de2279c7ed1dbd0ca61948c4516ed0ca61948c471a0a2de2194c4b3033a1cdc1558057065234145bc44dd891a2dec27c81e103ba102c1b5888112ae11ec1e684f309ca1372212ca6114c60dac20c841b1da6) (ReplayFast.packedGroup 6 0x46c66581c71af22ad22e3c9d30c0d16fe39083bb1ac1164e0238da48b1320b44ec458381f205da2b0c00706e1157e20d8f428a9f3acc76386a31b5114be75d8d4e89e33eec7de89f908a235620a7c14f0ca9128602b85910941137645888b70ed5124e487890d0eda21da0c2cb3d03090a6e23d829a82b31d44411829c82af084c2f9815902ad07a64fe874b03d111a65b4860d02962b22231c9a914f626ba22bc021003e00645b480bf1db910f669e86ab1a7510865528df2842b2b642ea410596d202fc01e83db16f608547b28105101e135a0e4cec71b920e8a0d6c8ff0e621ca40e481ac88233af4767861e87d71a8c3c343d19c2a09b470943cf80520d9a1d1c6a31b4d0e763f7870286e300a41b3cb7b0eb6389a1aac4f1141507a663b81e885e71fbc7b5424b9d66366c34c89ae844b2ddc10083711385022e5bb8c3309ca2034045839d071506164de860682fb06140be88c483b73c5c7b68f0b1e4620bc1d141c595fe142439641c398263ff44b2410396d20f5c085810301de02445e581f710ea09da03bcb6b16d201dc12586e8805300a40fe41af83862f0a0c8c2ab01c1060e7658d58830322fc03e415f891a102c28040a191ce23dc54e402980522de40508d0482ab290470340cb8ea22eaa050c02916f22da402b80a1032206040c281831a7a37040af85890b0e032c688878516d22e846938e5716d63b1c5bc8e2902aa279c0ed415589ba055478086b516f230546cc81af168e388a0d7cffd1f222de44388b69017e3d040cd814502861cf46888355111a3de41fd8eb2832300a40508b79038a00a45b480a1044a06bc714819100ae2da411284dd00522de405081af02aa2dac1b58b6907ae22ec0f9887110b22c3c2c687f71ef6210c6ca823d0d7e14bc2348aaf079e100441e85e305e610642f98ed31146224434a8df714322c94523836685e73d4c4c041c5982a2db20afc17d030a216458781c51d0a057c20c841b1dae22fc5f78bf11199057e72c8aa51472076446288410d7e057a0e2c859137207120c8c9ed1d8e2de47c88c151b3206440f9887110b22c3c2c687f71ef6210c6ca86bf0a5e11a45568aaf160a100441e85d10bc618dc45688b70f022b1c34982f30ca506465b58d2707a22da45368d11064e3c045bc88710d6a1a8c7a08859161e052c0a68c21032224b47fe897b1d660d521e8cd0116f10bce3e88a1882ab2da46c380bf12e205544638eb8835f21645878b791d0a0c5c17983171d0a015c5fc836b07ae0be40618521035d0bce1798859161e105c20c841b1dae29246508ea7080220f44e785d117510bce55282f3062e21645878aa51472266450188f510820b4c07c86bf0802174461085e3186a055c2ec8637125a272c4e283f90d210bce4cc88f516d610042e885d8844b02844dc8859161e00a449289211a022de20edc88b12c107160c2817d154a225c468415f82be0fa467e849d16d5032e3898b6c81432ddc0148b69019602841798b6916ee0dac06580a103b6124c14c83d700522de44388f530e76089401480a116ee2da41b580cb03b6161c2c68b7707ae0dac45d8b7910e20a647a9873b07a2281467081c50a110f465bb88ee844b2dac05f82a312ae0f44443845703ba139414d82251db10bce5b687fb15621b147ba8f5706d6076c14c8b791ea621c41eb836b117623bc5028ce10b4a1422112c4f509bd076e20c841b08c63b4a050c0a10e1a2db2050c05716d213740658b7706d600a45bc8871044a015c06580290b22161c5b48b7707ae0dac0508419083611bc31e40a1833610c40ef81db04f227b468887851b5a36d469b8b6916ee0f5c1b588bb16f221c47148f410d463c0c7a985011d66280c52682e91dc636dc0bd8285044e03841518d250142031c7a489531d8e3e441aa870d1b3108965b580bf194a25c40aa8eb9157a3d4c1f587350e7505565b480bf07ae106c2f988a301fa0ab2065c0290e1a2db402b8b6909ba1c840aa8b7705e60dac13a8b6b0b0e2de45528a0310aa2f2c43680cb04490bce3908b79157a280c445836b13ce21c433187dd179621b43dd8c61193e08ec0658411108e153435685bf0cf908962ed8226835f17cc18b8495044a10840cd82f3035e10c2210c70d16d906be23d81af09ca30cc0ab84f50b2507660c28ee8805310f40ec8859161e00a40bc8aa516d2310c5f3891701f21afc5b684210816153a210c17909fa151c3b4885f0d3e1bb42108b6b05aa0a8c21786bb0fe6378a2a7c6ed1bc61d5c5b5443d8052105c50681d9142205e43768b6b1a1907662a784fd16ee08ac0bc8b69087a102c2098415116a378c35d82ab05462dac2c6872116d2157c3ad8b470a1207622afcb771b0110f644684fd04560dac6eb8179154a015c6e8854d168e1c6c38c849b01c20a8c5b585870b1a1c841c2c21716c214242ed843d14e22112115c417141a1532080cb47141a1d52014caa50b9a00a420b8a03141e28440808b0f10b21bb45b5855f06f20e142b088af09fa199426b8497090e09dc5b480bf0b8e1b3c1158d1d01dd15861ba837706d60de41c28d79184228445b486ed16d6223442c8417154a1da42c1862d06d60de4610842d16d62c3c2b0840102fa252466f84031001160e1bc836b16d202fc114858308061004113816b0e2200146b645618b8e24ac387455f8052)) (q (ReplayFast.packedGroup 6 0xa41b380251c5214943868d99169a22345528633055e1d7c0388b231a863c0c3518ec719721e742a98dad013a06746f18b790936147c28c8f4113da3f3c0908d251b5e306c09141c59d66153c75d8d4f1e163c9474087ad0896276c3e48f9116123eec7de89f91d06113c53a8a93130a19dc68885c70c1a0e0452a81ed03fa3b22055cb7902f213f45bb82a312e22df40e9804d0d56203c0558ea11462397c04580a70719048e01e8b7706d60f5c5aa832b078a06e2090cb7902f213f45bb836b07ae0a8c4b88cdf11ca074c3558d7b101e02ac16182c704460e34045407180520d9c0128525111a2a943198723013a06743908b790936147c28c8b7706d60f5c0e2812116d62d041488c4709d2023c43d880f116a010c2da807104a235ea090cb7902f20d9c27e8b7706d60f5c04e80bf054625c45be81d3009a203c3328bdb1cbe39d404583ef01362d04090411f8532397a012c02906ce2ddc1b583d716f202746f18299158a047c27e802502460d9c5bc84fd16ee0dac0f985308247048c45a8d6682472dac4f98367013a2de40bc84fd024622345bb836b07ae094c38d819d0e4209dc61a853b0bd2023c33c80ef18820aac030425396f213f45bb836b0a6101860308e76804b2de40bc84fd054625c46c3895701c202ac012810d102e203c358840703e71cb439087230a11047e1b38b7706d62de46eb81fc819702fc06380cb1dda1ff41e740dd86d62d1c5a58bf916f2031445a82e1039502763868b6c805b3acc29740298052148c1b3402986ce03740148417005a21645878aa514761afc04e8e8516d61fdc20c841b0816100c45f8b79023e3034159411f823e16843ba411f97f22fc42e88ca319dd00b61b3809d16d603742058b790ac23922014c36703e6125418b811f16ee0f5c06e8417013a2dac014841908360dac39288bf077e0f2c13a866307da0fc4016819b06320a6c2f988170e6e01f4156809f064218c433c82ab1746363412980051daa2a946b586150d2a228a016c09d16d62ddc0f9831701ba106420d88bf0e4a047c24a841716da1fec36286e315620b5c17d81a500a200b401f84ff0dee2ff42188745127a176c17b42fb96da17cc11d887c85ef15c411341f3823e07cc014836683e7027408f8e4916d506ae2f48576823f03745bc840b06cd037604e8b6b03561fdc06e884104ed03760d5809d16d61fdc5bc848d01ba3a141b3849f05c221cc40b8547023e28346b0411f86ce205c2a387f7084a08f43918e4481bb047c5bc848d154a1d2c0d5809d03e60d9c446849f10e619944948859161e22bc06e83711b7619520f9c09d16d607cc5bd41ab83560bdc3ad8aff168e2dc44a1894104ed0bde5bb8b7b06d62f5427442758c46286a0d5c27506cd03765b589f301ba10b42f181ab099509d65bc8b7709fa359a0f9cb790246123424f8873151e055a0c5c3190e1d055e4f984c0829f0aac355411f8e1a2db206ec9f3120102761b380bf05460bdc270811f1db63b5c20585610be602743008b79082e03740a7834d111a258c5528774829f21c455e84c0823f053c270802904ea047c76d82f703e61bb455e840318e21a843ef8276829f047c19282f709c221645878b79091a05e427e8aa5093e19945ed8873115e048c5528179091a216415180bf111a053c0ab8ccb07e601545628b290dca38bc11f892282af13044808a8709263282091c12306e1053e4fa89e70f1232dc17d411f89c23b6c15180bf062e053c01486ed0fe6100c04e8601085603764fa89f31176037408f414f862e0c744598891064a0bdc27088591db6066c58780bf16f212340bc84fd154a151c24f866517b621cc0ab849d029e30841b8818b0546124c5ca8901024e27d44f988aa831722bc5d2818b085a05dc480840307f10c9627080bf07b60c343a5834d16f215844468abd10e20c9447c44e18e1a2db2192c9e706490bde5bb84e116f215841b3827587ae0dac13a82f7117621c455e88f889c30d9c39e819b16ee05e4246873905460dac13a84e107ae0dac45d84fd081602fc38c8b7d00ae1d54459842b1ea91d5662e86631cc2115c72f44e186d60a6c205819b054602fc7848bd5116613845358e550e3227623a5c15f06cd1cf63868b6c8e732ddc1b3849d893a0f5c1b588bb0e722de42b08871157a130239cc36b1c0517464c985d118422ea44968bf0869b3a1472c841b0699127618b83d7093a2b9474842f79122222c4ab42b39d0a0c5c72c84191bf106360c6896b1291053e0a78cc50c8e0bda0edc6b51e02154c2a787a91d663aec6a781da80530acc014472b80ae0382389cebb0e25162e391858a8e27353c7854711806231f2127ca6f1d06093c226458b979621d410b457196da15c44a6419780aa0a8c5bc819707fb05e41fe41979d122de4387817909fa12640cb82050b151c3e5bc880f05c2084a0abc2a309fa05e40cd848d0d62205c04d809d0b16055c5c64099813232c2376c205118d0ae65b586230571075e02381d68013209400446e98b0e1a2460e46cf8c323cfc49c893d04ed1ab630989468d5713f40bc88171c0a2684031880f00a63102349c499033a3612348c05119ed194e3918a8b0591181e3fb869f04ed1766605869f04ed173630687231f050aa65bd85ef09d234e20e3c4fb0551046e5bc849916d60fcc74382e102f2) (ReplayFast.packedGroup 6 0x18343744069808e0b42014c2ff1a6d00960148d0500d2181c012406986ce2dac5bc802500d20a8c0bc84fd0bb21a7c13b87590d5a027c5df4069804a2c3c5bc809d00520d9c03b8319093205e4042881701161fdc0658beb01c2351c390872307762de427e872304ee30a454285bf00d221bc03e880e81970d9c0128077013a022c3fb80ef019602741b3807701c2022a077c89b194618b435f8cfa8197032c0128367013a01dc0458c0d17f2174418c8085102e21645528b7909322c3c08083df121203bc20b86650a8e22bc7184101804a0d9c04e8077011630343fb831916f2254c4968377101e317c4398a2304ed03be48b8a588117021418c8b7916d6022c19440e1804a1fdc04e8367010a2de458780c3116a22fc6bc8c5f047a05dc43980f90e4609dc31683bb109e288c53f8a3a81bb0aac7ad40cb804a0d9c04e8077007a0c1406587210e463dc2034c277109e1c8c3168d611dde3a6a02fccbd00d203bc02f825c819702145bc8b6b01162dac373832903323042045c0bf023501de012869f00ee1fdc13b407796f205e41b384fd185602745b582a3154a223438c807707fa07f460080cb082e2834686407781161a8c7638c2b1a2200a41b3809d05121e747598e290f0a27b45d08d370ebe223438c8dad1ca634a43528d431956377c5528b6b054602fc5368d2716f205e427e80251f9e040403b8f4101ba2fac148831b0e1a36646718ebb1a9e118c0708417101e1c4406540e196f23ff4623829681bb00a4012808b00ee3d040808ffd06ce02747148d110f0a27b45d08d370ebe1c646d68e531a521a946a18ec705121a8c3ce8b6b14da349c5bc84fd1f9e07f429681db19c61c346cc408b813a2dac05f836716f205e427e808b03fa368410f89dc81172dac04e802519be0d9c5bc84fd0202041203bc753011501862a987a8804b0d9c04e80251696018418c8b7900ee03740cb8b6b0e42173206ec09d16821c645b58cca80ef037450780770eb209da03bc0dd1422283c5068417004a2d2c38c88a100ee188c5bc80610932027418c836716ee0dac09080dd1422283c20b802516961c6403b862316f2018424c8b7707ae02741b388230bda05640f8835716a6038404e849916961c6431181f1104617b41ab815906320d9c1b580bf08ae1f6c73c872304ee040c11d8f13042626ac16040e19dda09641e783bd114a1f64070412189fa02143498c5f1d0e205c0e5833f077a33dc1558535053a1c8c13b8b53059207dc1118cbd0ca10386743822281bb009406e875901150376012802916961c6403b862313d62de40308499013a0c641b38b7706d60f5c06e80e1010a2a9404580a10bd206740a7867881c300a45a586231dda2a9405040dd804a00a45a580770c4627ac04e806106322ddc1eb8367032e0564552808b014207dc04880dc80ef00940708a11141e2eb404e806116d602fc1b384170632065c3a8805507e62de424c8b4b16ee0dac1eb871902422d4c03b82df0e4609dc5e5823b0bd619f456780911d522e9c3ae81750b56129479b41218e3e027208dc415023503860148367013a018418c8b6b032e1d445bb805507e602fc5bc8499004a2d2c1b583d713ce1c64070871f013903865a98de3011623b411d8625127a17ac33e880f00ee024416f8ba7036616aa030cb7716f2018420b8a0d188d03762f688230c460ae405f812e80c32a9401288a116961b3c06e862316f205e41b384fd0e322ddc1b583d7013a022c24d823b0eb207dc0ce80911882038445a880f01de00c42e4829502b22dcc03040e1805200945a588a110a22a9439080dd0c46378c32989b5158606141b3808b0eb2204c5c38b07127a176c5bc849b1462277c4398a7301c222c4522842c81c31b6c2c3884481bb00945a586cf013a00945a5871916ee0d9c5b5897105462de40bc84fd1142115c55280cb082e283462340cb96f2126c0ce80e10157397c026880e81171c842c54025804a105c5068b7716f2311a042cb7908260b82038c77b0efa28ea012c02500e22de424c809d063200a41b38b7706d60f5c05584fd154a22345418633033a30a404280c3116a062c7448c5f040a05ac0318223067a0cd419b833f054a32f435084310a323884045408596f205e424c8b7706d60f5c5fc85190a3e032c5bc817909fa126418c8b7706d60f5c1898339066e205c2188c5f101e021403e8c411019032e1e383ed06860cf459d843108760a7c0a9808a815702ac012807100522dac4f98b7707ae0274411812100520d9c5bb80250196147c28c80ab00e22de424c809d1ade2a9406e41218e462d04552888d1506028439088df1dda179c063884d119600fc2dc40dd96ee0dac1eb80a11dda0674063840507da0d0c218808b09ca0d52065c36706d60f5c0658952815700940388b79013a0d9c5bb836b19762d0c665407186ce2ddc54b80dc804b2de40bc802906ce13f4012851f0a3214945bb836b07ae0274552888d1bc618cc24d8721033a1c8c03880ab16d627cc090875b15fe1314264871b134209dc61a82ab0bd2296c1c24121813a27b4038802906ce009471485250e1a22345528633055e36646d68b7707ae0dac28c851f1bc62de424d819d015634946d78c1b16d627cc5a6875f1646350c6ff8f030d463b1c65c879d0aa62b0c428817909fa3d047e78ffd038a))))) (q (q (q (ReplayFast.packedGroup 6 0x3412085cb7516f20b240858b79163a280c5ba85cf05460154682871908660ba2164cb6b11121c8c390833882172dd438c8b6e82132dd40848b6b16d2208c306810a841b1c8c164410b96f2280c55e886682132dd45b4810916ee302c5bc884104ed04265bc8b750212042c68283f3062e1552085cb7516962de444b8b69137e042c30689eb0dc626cc49e827682172de45ba8d0516f22cac68787851bd2176475985cf021638a419989ed1a4e0fcc0848a030b663e945ba80c116d20c5c4388f910dae2e446d683531be225546a188111e2e101430c820c880b3d042aa8b771e021ad438685530f4636643d787490f6a376c75d8f7d12f2304c6638fc7080a182c7cc8b3f1e3e3c2c6c78d891dc607422aac8ef1e9a1552106cb4b16f2280c36e87231ebd042e36f8b6e82132de45ba8d0516ea173c5b4810b02120832085c31716ea2de45a38b8f16ee0dac3b38b1f01262da45018b6b07e632d46f389e504ee2af444688c90b7a1572084c59f062e2de45a38b8f16ee2c7c1f981030aaa042c0848871072e10ce0bd8b0a8607066c20c841b02020dac5bc85ef0c921b9c15185f30606013461984330b7518c65bc8a6717d905665bb892902b1082e5bb89cd10b22a9448488cf0802082c5dc86368c3f27345078a11042e328c77a412196d22dac5758d251a1e37c401481208b9f12cc5ba433f8c16101214dc5cf0c6d070e5bc85b31f4a3acc34c861f04960a740e187af0d6a0cfc781829a8c172de47d285b30f8d014e118805304b917863068f208a3b200428e45af9a1e34942e88e1683772da430688030375164e00c85928b131dc44a186ee878f0f4c1dc83c68b0f364c2da439f9e563cb477f81e5073e16221bfc60d0c6108364f985af041a1784305858d0d0e15da106cb79163e285c4468abd13e621c41bf8a4d0bda1b7421689050b1a161c2848227041a262a329c7bd098610b42c3890487971a241e546518d12354a318c8230cf516be5bc8a1710d61b7419c43cb8b0e16ba181c3ef0795075e0ef81d683d31e146f480c11b2e0c9c4aa8df116da172418181e90266032a04cc0990445181e69387608c0337a46cb80cb192a15f22dac60d0e4609dc28985b48bcf1c8c0e544ab912a12aa2e4cde9115217222acc7af0ab1176e1b98212876737bc5a483f30765176606082928997304c6638f1709950cc601a8ad1066113fe2f5823c8713216c048895f07110f2e1e683ca85ef118c14e82f709fe26944bc45cd9a1e17345b4432d9a1e2da45b58d25065917466878e6f16d10cfe5bc8fa5067d158e2b18d268b9b2dac6928aeb0d651726181857c873b2bf41ce45c788223c2a225c797089516fe5738d408b6b171477b45ab80063aba2d0c4e909fa0dac668458b940a33822b8c859156228522b0cb6f0e322dd21f8c3f10809152e30688270a9512967e384a48a97178c3438684865b2bac19642759f4e1f047d78fc904ea09c46ce826e85c7281417142e1967e3e447cc82b90a6a0b841c2cfc70b660e1217fc2c105fd0fae76383ea8a6b0acc3e085338b663e9a16cc30d05b114be5a3862e89ff3c5c14e8f1f054a0bda27cc785179113864818b2285af3ebc1388fc905ad132e7e38f1f192612961598bc685a32e247cc8faf1f9209d4138826f0d3a3f0c1688dd31a810bee6928c5102a20bec01444a39b920e6214dcf0b18263c7c14d449d96f624ec5a28a17185d124e78586a31a690d56144835488af09bc138444f8556383a225ccc71f8e19d43d48b3f0f5e3e641608faf0a950d4e1a9832688573f3c33a44058d3a0d421f8c3111d7e357a1e7cf9110b90d461298350878b3e4419e433f998e16cc19f43bf96f205e427e866517b6333a1cdc6a313510e663518dde872f2a545478728867b3c5c7d38f1f054a304c66387c1070a0cf21c6c39307322e1219fc7b5067d0e167d38b791f8e3f247dd8fbd13f23ebc2288c3086fb3c0c5bb8b3f17123cac7968ae70f9a0e6c75687c886e31e943d3897e80932dac05f804886df12645a943139e2e0c4a17fc28905fd0d5616b827086a7280479841eb84a209c20f2c1eb0006079219ec25906790d4612883228053041c5008028869b18647af41c38f4625e43d781c2867f09647e3833d866e0c8a19cc9f313d214ca170c28905c10cde33a8250866b3e6415643299d8e1a8c3ce41e59e563cb413c839f072e0792192ceb30e250c4e14e8f1f0f5e0a6c3da8c130512331c17fc2711f8e0b5a17dcddd1a210bde3d78c130f6a331c1448fc705c30c8c16bc67504dd0b463eb8fc485830df43df42b986fa3ed2159cbc10f7d0ab65e08fb4854b3c9479d429d9e461eaa14dcf231e75002e005878e852f1e2c3c7429380161e32147c78b0f190a267fd87c484eb3fec3c1426f9ff61b4212ccffd0f89094e7fe878284a33ff4368423d812219f2108c69316dd07de3078f8283e3141438041db91062dd20e5cc2b042107160068a288367186449f41a986161f2a0cfc013179d065e3ac86ac830b147c27c417596762dba0b5cb5516ed05a667b8b6e82b336fc5bb414f86a60d4209ec13b136104be0068c2282471c845ba412189462daa08dc7f916e90416100816882071c645ba40cb81960dba080c47b052503be100819e81c32aa40e440cb864e1d3a04ec0bf0351022e0ee828f053e04f413740779046) (q (ReplayFast.packedGroup 6 0x6546098cc70f82096413882510cea3f1c571831116fe0dfa0b1cdff12323d443e48d251e1a1f4c0ca8c13074e058c262888904ee397c28985e91dee0aac2bc883882c73e440b140ab96d602ac5ba8d0516f2105c5068bd68157126c38f84fd02f22d9c2f782a301562df2104cc0b1ab904260848a0316f213a420b8a0d09ae13f2084c0730a462dd40848d0516f1079655e8d2c83871f3c6e541959ae60a92084c88d0211058e66383850f82342a090cf170539042e0b081948213343c3c28de90bb23acc0398e290666148c7e78b750a32147c5f584e9154a149406085cf16d218cc3868d2d0e4208245b78dad19960abc6cc872313da17445b58d25024225542e48e9915d607dc4088ebb02ce3d044a78d091b36092c08585cf154a01cc29185250c66332c5ba8b6916d6183469682090a322fac08488df133d042e6238f9102c630a438f8b6f10b621644268f0304ee3c2c11d880f00a205a4218829f03c207943d48d910f5e304c085853504b209c412886751f8e11346a083cd00d9058e46f899e82170ab47cc8d73167d04266658b6b16de05e440087230e3e13a442d884d145609dc289823b1dee084c048838900a208c413482b480e72da40398b77139a2164084829b00e63c0412186a31d8e3acc68787851bd217640608b6916ee15c46cc832712aa1e543ce85530d6a37c45ba81090386362c2a787a91bfe381c6258f410d3e2a9442c89cd0a2a15d42b081790b9e20046ea888d09fa15f408582d51e2e38a44bc8c95182600b41d38f0b048a058c1ba87331f9e34141e2410b80e63c0412186a31d8e3acc68787851bd217640608b6916ee15c46cc832712aa1e543ce85530d6a37c45ba81090386362c2a787a91bfe381c6258f41111a273442c857d154a2dac6928aeb0ec235a40168f0b1b22304c1d382c916ee2a9442c8dd5111a273457e893702150b260b18f9106f23dac2768c971f9e341419e424596ee273442c8afd0489090e5b4807316ee273442c810904860a6e20b861f0f62151c6dc4243911a090a139c385066d09165bb872104ee0eec6dc42438b9e2dd40398b7716d2042412189cd10b22a940b183791ed613b464b83c31a59090e12187191995090e5bb8929139a216457e8565131e28345528b6b0486225444d8c1712de25dc48b81f50c2a05f4190424396ee24a44e6885915fa28345528f6a80e73acc08484fd04562dd46c08b4706d633b4039870d1b32343c38c8dad0e92173c2b089ed1bd20abc6f88e291bb63aec7638785018225546a18cab005a118c35185d906661e741cc8d051f4e1c8c38f888d0e421b6456188a71a923e445b4827309d215f444480f50a2609dc6ff891904761f242d08f0d039a2da47308f411c521a8c7e78b471d66343c5b58d2515d6161c08d87d31e06206c15283a5167e1a5c3d48558839b01345be4073911a173c08484fd04560dac6768b751b022d1c6b38413082a07345b48b6b0c1a2a946668243154a13f41158d81168e0dac676863316de05e439187210a121c7c6b38413082a07345b58d4909d2216c42c884d0a2609dc11d8ef70bd208f42d08389046201cc74f424391be267a105c231071638441c3407380a201cc1ea82b4839b073478e8cca83872ddc55288591baa302c34f8721042d058e5bb8859154a36c42768917041615120abcb6b104618347708c9119e903d63918767168e09cc5068aa511123b842848b3504ee2be45fa85eb14a6156c2838b870cfa03d44f0863b0712266c384414996ee264c14d410b96ee216449482f28213173c5ba81090ac227b45bc8abd0d463b1c55285b31f4a3acc68787851bd217640608b690afa05245bc8871157a34145018dc310ca0ba45268731021614b447784fb09ea119438c830316d60e040ab805708d505265bb8f0110b2210435a8571189637546cc8f411afe0c9c6ff8c091be2381c3ca8d8b0f3a153c2a987a902921c646d687491a4235a40168f0b1b22304c1d387b51e8227b45bc85b31f4a38a478b89191e3e1f2459f87cd1aaa1f547e38f9b067d05265a38ce518f1042e4388abd111a2a945a38093111e339413b87210e46250c2de8b61107a10b451a8ef282132de45ba8d0502922ddc35a8b69139a3c040858eb31a1e1e146f485d90182042460487950afa37fc5bc85b31f4a2dd42e78e291a8620442a9816313da1c347c88d99064e37c47038c951d763df43d487191b5a399c3a489191b363c2c6c8832f0f6a070c6258b7683872de42d98fa51e82304c78b8cc71e3e3f1c44688c907e1058e5bc814916d2280c5b786d516ee21044e68859154a3a9438a892b02c505260858eb31a1e1e146f485d90182042460487950afa37fc5bc8b750b9e2da46e18f17080a27b47148d4310220b245b581211c0e325475d894f1a12070c2e784050592042c1b5852d09ea13ec5bc8dc309d22dd45b4831703361254080814904862da45b5860d16f226fc5a588970dc627ac4d9893d04ed090e17c8c330862014460f8087048608c20e1cfcf029236b42e88919191e3d047c881c28487091412181d482932dac3068b7914062afc36a8149104e064c2c28735044e1cec47488f28593173c202810b16f22dd4164852d09ea13ec5bc8dc311de21c438c8302859310cc1648b4b157a3c52219cabd1df910165ba871916dd0b265bc83f30aaa) (ReplayFast.packedGroup 6 0x28347c881cb04e50a6e76282d084e72dd40318b7b111225643b882768397343c6928b6f13da36b45b48b6b15d6338c3c283270ebe1d2469486a51a863acc75d894f05261e544088d091bfe19dc12581210f5e366c733849503363c5c5ba806316f60aac3f687e91af61bcc13c8aff15fa25e46f48f03182615f4785832d03861f347cc87d5057209d415f81ca84af2d1c5bd42458e1a2dd2104cb6f054617bc70683f480373c0c7c881210f5e3c5c7598ebb005a3c2c0ca8f1f048a0824609801b1bde0bdc78d82e0848b06546098f171e3e04843d782091bde0bdc2df82e084873134341423186d20c52104cf1f024206543d78c13198e1f041c2835483e72ddc57e86c683cb17a428641c79e063aec7be8ecf09260c4a0d6c94113c9061e7d38f9b1aaa09d20bac65116d5058e7dd8d41083e35da09ccb3f1cfa070a04ac4691d45018e0318c2b16e901ce3ad8613128614ec5f4891b16d6027c5fd406380c61c645ba4063812a018c5bc888f00e62dd43ad8aff16e2250c13b406380c602540398b69081613f429181391acd018e5b7807316ea02545b4806302c62de458e817482c71d6c4448a0d02c61c8c3908277166a142448d8b2d013e095a0bac88d16d21ff45bc8007012621c407a8abd142e06b20b1caff03e505666878b691e163c3478187c90ae2330c6cc8760828b15bc1e5413996ee174c0ac409596ea1c640318ec70d4604e47148eb31a1e1e145b78dad06a61d7c14983330f3a0514781855316ee2da45ba8523012a14fc4f680730e46058c7a0888d1f9e3e446828aa513f22de47d3817509022dac6238b6f082e126c38f8b7d009a0aa20bac4e11a86153c09087af0f6a096413882510cea3f1c6638c13032a3c2c0168c1b0e921c346cc4145812a01cc0a5814516d234046758b0f0d862de46a68c46812b2dd4391809482c7048c1a64095827201cc5ba85230e42058c5b48095161e2164603899682c72da46828b7919d6311c291888d154a1c845b78d0516f205e45b484b317d6146428f84170952126c38f816308d22dac5be804d0551058e5b787fd085a28944cf89d510b621341c7806d193e2cd441c8f0f03a904e668b8b6f16d201cc675813916ea018c0ba8871157a1c8c390834d02c633ac5034163800e39242608b6b13ea058a0bac07316d233ac09c8b79140d058e477846f0aa904e65ba807316d233ac6828b791b0102ae446866880c7018c0398b75012a2da43fe89cd01562db42b9853d16da15cc09c8aab0956085a055c0ab16f2018c0398b75012a2da43fe816281572da40398b7500c61c646658b6b0c1a1fdc055416390b22c3c5b489cd0ba62a94420865714061dac704892b1b9902ae42c8b0f16d227342e98aa50156187c51d89170d7e1004651896d185a15ac1dd40ab96d215bc0c3860280c72dd438c8b6916de02ac039806316e902ae0558b7702c62dd45b78b6b0546069c2958523062e0dac70684b3057e05d4390834d16d105d60e382f919ba139420c8bd482c72da45ba82bf02c6048c0fb416396d201cc0558b7716ea148c1b58423050e0c5c0b18b7516d22dbc00382bf0ffa069c5bc82d309662a9450189d513a6272465a895713ea1a2c2a484dd0ed6213413b8c9f151e170c41c827f07fe05ec77c86a71745058e0398b7508d22da4055852316ee0a1c1b5842316f22a94501885511f623541138ed50a0a293207ac88d191502ae5ba80ab0e322dba055c07301562da4031c70d16da1c7c39187210a121c643ad8aa5141a2bfc1af8b9d16c214145bc8499199605e46c28b6b0c1a14ec596827700c635dc42682df03e21daa055c4b302ea2da47148d0f00e602ac6ff80f51a4a2dac57589ed0e1a1c646cc8dad0cee3c0c759857d1a1e1e1403980ab1bfe002c07a8d2516d22dac57580291c161e543868d990fd620442a987191b5a27b43368f7d02423aec391872103ee3d047e78d9b1e16065460983a71a0a3e9c7c88cc70f82058c78b8f1e82eb1c645b740f58546015438f871902ea34145bc40ab96d2079402a82a31a6605a45bc8b2b16d234cc02a82a302d22de45528721140603d45b48d3300aa0a8c0b487210ea234fc40c88250f4202aa0f2c48116d503d63098ca303c902ae5bc8a03154a2da43fe81e5157a328c39385c314c629842d383fe80e701cc2928d0f0f0a37a42ec80c10b9e3acc5b480ab16ee3c0407a8ec70ac21a8c2b889ed1b320c9c6f889550f2a1e742a98523041202ac5b48b7702122dd2104cb751c521c646ff8d8b1b5a15f4703854f0e92325448c802d0f923c2c3e782a516ea34147d38fcf154a2ddc42c89cd1baa223446486b518960e947a087211f220eec22541098d3e302c13b40f5815601cc5ba8b7716d2273442c8aa501ea148c084416384b23e44139827082130f0c6f140f596ee273442c84171406187c5bc85c51256289a055c4e9154a01cc29285cf0a462dd42b0888d0e3234145bc80ab02121a8c7638d0f0f0a37a42ec8eb300e638a4199879d01822dd42b085250a461c646d6835312aa350c6558ddf1be234147d38b790b9e27b44468fcf17d613a45528b6915d6183439180f516f2105c5068bd681eb1c346f188a70e42126c6cc8ac30e3e07dc3a48f411d323aec0168463024215f427e817916ce058c5ba872303ee3d0403b80f504123c0c7c88f0b0f5e))) (q (q (ReplayFast.packedGroup 6 0x34942e881f485d32dbc24c8b53089e19820b1cfbb1f7a27e40b18a750b5508c61638230805300a427c42e396da2dbc011859704450b8601a8c10830f3b1c251402d9e1634540c3401b803607f45ba836700590b5e2978b7a85ab0aac1518c570f850b26446890b157223f20f9cb6f1b5a07ca15fc58b16f10ae65738b3e85372dbc5bc86910e1d095e1518c571071090e5ba8123169607da0f5c2590cea0d446f781ea841b36b45b78b6916d62bac2d741f59bb627b430041f393da37d2016cb6916ea00b45a586191e7e24e449e827683972d2c390820c82b339845bd402d803607f45ba802d16f62d1c12b402d805a1c645ba402d9c52343c3c28de9018230246a1857d1bfe2dbc6d683531be2381c64a8eb31d76253c0e5802d07362dec0ac85d9066620446848f4116ea006c0ff8b69168e28340f981f50de604845bc84ed15fa3c0c78b8f0b1e3e065460983a70486092c38682c91b321d241be424b96de05e415181f917a207ec3f98db3091218441dc8c251d42008c0cd81010b26088c4ec809b011a3ac466c42438e1a2db20e5c15916ea2dbc02a82a3039605a40fa8b7883971c345b64159848615f46ff8e291bd234945b48b6b15d63acc5b78d0f0f0a36b41a98df11c0e325475d85d11c2e330c6c78159018230246a1894f04962dd42ec8333102234245bd8f41168e30dc5b68d99024206544f68c13074e072a121cb7516d2006c0ff824305172dac4f98b7b111218345a38a0d154a223413b86f301421b6442885e90aee2b0c648424396de12547598e290afa37fc6f48d0f0f0a36b41a98df11c0e325475d80c11812350c4a78d2516d22dac57585d11c2e330c1258d8f16ea176419988111a12006c5bd8f4103fe2d1c5068c3719d21bcc5b68d991b0a048457e89ed065a3c0c7c88f0d0f9e070c3d781951f32304c3bc82b90a6a0a6a0e3cb7b04861bba031c1c3030d006e00d806306ce2dd200dc06316ea2da400d8e6116f5006e5ba871916ea006c0318b7b0e422d1c3918d62830f304c145401b857e1a8c7638eb31a1e1e146f485d901822dbc6d6835312aa1e543ce8df1030e018c5bd8a0d16ea2d1c3868b6d13da36643a485c91956377c454871f0e42378c14c8d051f4e2de47a087231f9e37fc2be81791a4235a400d82a31b5619842b688890a12008428988051a823e440e3401b9d663b1c655818700c62dd45b4801b16d50a2e1d3828a803700b41cd8d051f4e2dec7e7858700350a2e7c8828a857f018c5bd8b75057e28345a38aed1ece09da15fceb31a1e1e146f485d901822dbc6d6835312aa1e546f88d8b1022018c5bd8b75030e2d1c50682bf0de62bf478185531bfe381c2be8f411c5230dc64a8b6d1b323aec7be89ed0e92048448c8d8f1e16065460983a70592070c1968ccb01562de2164cb7b168e3f3c7c8828a857f018c5ba8b7b0e462224289418796d22dd40c380631cc22dea156cafb155e201a145cf9905720bfc29a85b305123e9c16b416d82da042a13acb7b168e3d9c5768276848b2dec57e8702830f061c38c8b7483e72dec5bb89cd125207cc42c8afd126e091212bcb7b0ef23a3a122caa5100a140c3b7897319463c1c72241cb9e2e0c9c3a48c1b005a37fc33b87c91e1a3c7c3518ec71d6637a46a5857d17120a2c7cd82b903ea09d20c3c06316ea061c5b486130c2e072c5bd87ef16f62c843bc8e5083972da45ba81870c2e184c0318b7b1112144c0e58b7500c6095c5b48b75030e09145b68b6f033618345b582a3091a008c6d981790cbe09ca12bc1f516f1072e5bb8b471c75061e7598d0f0f0a09146cc83270ebe0a4c5b68b6f13da36b43a48d290d4a1e5478b8f4116ea018c5bd8b6903963b1c351879d030e2ddc7808ceb139a2bf442c86b5052a154c6f485c9126e1e8c454854f12f2304c1d38257055a0e7212bcfa71e2e37fc2be8d211c5235a4661802d0f923c2c3e787cd167e1f546aa8256855b2a946ea42579f36095c13a4187830e2dd40318b7b11122d1c7b38b00830f018c5ba82ad048a2db45b781870546066c24680231b6605e432f8272855b07d45bc429596f62c745028afd1252155a139cc030bde15b41dc840c830f018c5ba818716f622245a38f6704ed061e0e582451e822dbc3518ec71d66343c3c28d99064e1d7c1498b6d13da36b43a48d290d4a1e543ce84f31956377c78b8b6916d62bac6928dff0cda00b41cd829d00c62dec4448b75141a3e443d78367168e1c8c6f4873f0a2615f43e486f31e1a2bf471481951e3e1de4145837d18260b8c0c341f596f62c745028889168e162413b41cb848a2db45ba806316f62da45528a0d03ea09145b6806304e609146cc8b6d16ea072c0318f41052a2dec3f387791d1d07d65bb89cd15fa2164494898f03e6155c4b78977163a2de4665891716d607d430a817d0aed0a567c88eb31a1e36b45b789ed16d22dac5758b750ffa37a469282f51d761e14193875f0e9234a435285c9129e0a4c3ca88111a120a5478b806316f637fc73385b71c5215f439f8279065a366c12587a31e1a25e43d78f1f18262cfc3bc8f99168e0ae429a87e305373c5c31788051f4e0a6a0e5c24516da018c139824500c62dd45bd8f4116d6072c3b38f20839736640e58b6c84e72dbc5bd819b00aa168c7b482a316f22c2c438817b072d072e714806316f6) (ReplayFast.packedGroup 6 0x15845ba8da311220f4c087870d16da2004106823b06e6216c3f28c6282170784506856111422d140118b7900362da45ba8f630c321bd43b38b6d17ea24ec039800913ce057c4d98851136d01ce57c8b1515ed00d65ba871916de2da4011810b16f207842648b7500e605e4151801b0976082401a8aff16ea1cb44a08276806b0ff46bb8b2704ca00d2085c1e10046148c292856102162b1436c410b96f205e415181e10046132425d84c5098e12b401d801b16d20f4c2f78b750e1a2db45b3880119be2bbc43c80011d421c84391871f04ee2cd4284810b1c7e131c2568767021e13fc755420d95de368a104c70d16e907860f0871916e907860f08b6d03e31c345ba41e196f200ec5b7801b19be0aa20ebc70d16e9064e391872100362da430c81930c5a085c3a1800110b6176a0c9c23b0bd624f43b28213047a3aaa0acc27716e904d6401860d16321d8c790410f9252283457e8b47173900ee5bb803b124e24ac13b8b74807700ec5b48b7516ee302c3f0406b931a27844e386a8807700ec5ba406399ce050c3cb403b96f2008c2b082a303fa2c9c27e81791d3a30041fe801b0e1a00d61358b7902f22db466f83d910021474407821315de0b0c2e5880d0076011c01a851f04fa01ac09a862b090e1c644d1403596da07f427e84df043608640ce81be80472dec5ba8b47004500b60878bbe80472dd45bd802316ee24a4402869f0ee209da011cb750e32343c3c283031bd203045b78dad06a625546f88b7b16ea008c3868d990e922db44f685c90bb20d6c03183291d8e22a401a8b79033a1c843918d630a1237fc2be8179054607cc78b8d69030e3724085802d16ea05645b4402d9e8238a448c8ebd0822118c0908b7b0e1a2db47e78d49111219842898279100a25e4016410b83ae2dba031cb750e1a2db401a8b79199500d6011803516d22dac57583031a4a343c5bd8b750e1a15fc3c28de901822dbc6d6835312aa17646f885d116da27b42e4835b0652061c0c98dff1b321cfc75e8ec71b92104423181210afa3f3c71483eb1e1a065404c8f030216018a0c9cb7b141a3d9c5768276806b008c01a410b96d205645ba403596ea1c8c01a8b6881331a7c2da403596f60a2c444851280472dd438c856100360c345ba8b7916f600d40bc82a31b6617bc61280230e1a2dd2011cb6d0b2e008c601887907720b0c50682e30136042c04c8e8e821709cc5df81ff0a0a3154689824a81331de45bd402d9e0600b201ac035186e2db2031cf4100c5021e3868b6c806b00d45b589f316d22dd4306856116f22dec0cd80870ee2250c2f48ef7038e026415584db04ad0266250868d16f60ab408d82c8810f2dd45bd888904ed01fe4448e3c806b2dd438c803480b31754111403596ea00d43868b6c806b006c1868b6f03362dec5068b751f22093c3b38e6716f2300c118820916d61dbc3b881ff09162da4386808703e211b404c892915fa3ca42a881e100fe3bc41b78267067600d412e821300b20f1a04ccb6f16f62dd47c8824f0ece006c5bc830303fe021c0f8846d05562da4118820916d61c340cd8a0d1cce300c30681790ee20f4c04c820d049a3bc4085836f08a200d402b821303262a0413b8315109108365bc8c03020211f424881ff04620c341e981e109da0c545b3827b0426088c01a836483c32dec5068b790ece300c0bc848b0da6267417b8bdb10e6088c09782130452144c44a89ba81331de45bd408796de066c5068e67180604040bc849104620f4c33f8ba307ea07840ee808706da02641c68021068e0b7c165869b06022ccc3c841f19f222dd45bd824f0ece0c0c5b7801b16f208c41048b6b1cce09d4186819b08fa2834601810116d218340bc849103fe122c1e9829f041a2bf4794850305d2008416f81f10a890836155801b16de0c1c1818de91a1e1e146d683531be203044aa8b7b16ea093c3b38d8b1bfe381c2be8b79046208241068d690ba238a44f689191d7a253c2ec835b0f3234241a78b6916d62bac692870d1b320bc469a84630242399c0cd81010c1a05e424881ff1e063c2c0ca832f0662042c1b7844504ce107c1cf8e7b06ae0cb2198c3031bd22dbc68787851b5a0d4c6f880c112aa2dec5ba824f0ece362c6ff8e070afa006c5bc8231041208346b485d11c5227b448c8ebd129e17641ad87991a120d3c5b48b6b15d634943868d9905e234d423181211e063c2c0ca832f0556399c13c815906590ba62e583311cf627cc174433184462d9c097838309de0cc4109432d96d22dd45b5860d1f4e3d046098f17198e3c7c59f8f991f5e12944f98a51062109d63bc8b7a849f0cb41818b7b00362dbc50686f315fa3c0c6f48d0f0f0a36b41a98df10182255413a8d8b1bfe381c714857d192a2de41188209041a330c75e894f15120d3c4f68b6916d62bac6928b750c1a300c1e98e67062a0fd46798d9905e234d478581950bb20d6c3cc855302421244080824f1282250c13b424f838e2c6c0ac8f410f5e2da45b78b7502362dec3068c371cce006c23e8a0d0de62bec7d38b7905560a7c304824f0bfe09e40ac8f4109950cb661b8b6c862b13b47b0831284eb2dec506827516e90c4e04381fb04150c0e1b38b7485ff2dec4a08a130aad0b2616484ea85ef126429c42f39f763ef44fc8a751d5d07d66f48b6f1a1e1e146d683531be2)) (q (ReplayFast.packedGroup 6 0x26429289f307462944479806115c61ebc3da824b04e2094412c8cc718263c5c4bc409980122da4011803516d6081c7a08aeb1c5207d46878d2500521e14644875f1646350c3cc8dff1b5a37a40d9857d1986095c0258b771e02014c7c8805905561ad45ba860d1f4e27cc1d18a5111e6018457187af0f6a092c191825104b2331c6098f1712f101665bc8b6f0d6a07f40bc84fd1f4e097c6bb826d0d462e646d38ce700c21ebc3da824b00b23c5c4bc40599826331c12c825106461494138405380962ddc5b4803516d602645ba404b9a1e1e145b4803516d62bac69280290ebe00245918e291a8607d46ff8dad1bd206cc2be8cc304ae32243cc8b6f00462de40fe8b750c1a081c7a08fa7003613a40508525027227b45b381f11b32059c02583eb13e601641038f411bd200d46928d0f001215f47148dad1bfe2da45b58aeb16de04e44f68023014214940f88d9902ce1e14014875f1646350c0fa81b31986095c025801b03fa13a45b38b750c1a27cc02982ab11e60d8474b83eb03c206546098ce719121e647d380991e0604240e183a71aaa0b0412c821b04e2093c7e18f9110b901666238f9101b20aac4798ce706c2016206cc16317ee016674b81e1032a304c663825904a209c410d87b502121eba029cb6f0272008c0508b7909fa05e40fe84c509d22d9c5ba871f1a92397a025c023001207f4274813916ce081c050851f0a32006c1e98b6f16f213f40bc8e9d006a2dac5b48b750c1a126404283050096014c004802316de07f4274813916ce028401a8b6b16d22dd43068b7909fa131474389f3033a0162029c053075a27cc38f805901660b7c21d83450892110c06c81150d1e2c4a029c4e903fa13f40aa8053048207ba025c1fd16f22dbc0bc84fd04be200474e8499060a05a414d8051009601741e385cb07da0cec0a9843a827307c45b640a1804613a4687878516d200d45b58aeb1a4a00a43af8009164638a46a181f51bfe36b46f481b30afa330c12b8c890f3207f45ba860d040e3d045b78fa700363e4410682ab0e1a2db46cc89ed16ce059c09c803516d22dac5ba8b79004607f41038d81041a006c1558b4709fa08ac42b89f5154a222405081e504ed04e61f589f311e6339c1b08f171d2e078409c420d80462de400484fd040e07f45ee84151f22006c1e9836b1a1e1e145b4803516d62bac69280290ebe2c8c7148d4303ea37fc6d68de9036615f4661825719121e645ba860d1e822dbc7d386a30e1a2db46cc89ed02ce3a5c12183eb13e6058c0f08f17027306546098cc704b2083478f87af0f6a086c191824f1f8604e442e416396de05e47dd8163083a1caa121cb7916de05e427e829b00ba254a103cb69006a2dac5ba8723048508163fe8b6f040a081c38682d505362db20aac3051a7235e417041038e1a2dd202ccb6f101a12642188d8500ae016201dc02902a9002600d800900462de41418b6d02be040c5b74009807600d45b4800916e90a0e3868b7484bb3f0c12e41099e2e083201dc10916f2008c01d8d8103f909ee71b82571b4e25e460983a71a36346478f8b3f1aaa1f041258283064504265b48b7702122dd20acc7b51a3209ea01dcb69006a2dac011852516ea183401d8b7902b213a477688f711ce2a445eb427b8496065413d415996ee05645b442899aaa1f041258271050709441e7826684f7304c13d827082b32dd434f8158807700d45b4865d16de006c5bc803b0046057c5b6870d16e900ee5b480350cba00ea13dccc704eb096412842739e3e0a946098cc70a6a092c191825104b2099c67382b910b9059e17a81671d7a0bc20cfc00d033d09ae3c2835309f1054659b8c5102a1099e7e4842a84bb3f2434e42539f8e094a12ccfc70855095e75e894e849f3f3c68f424b9f9e0962118cfcf0511086e7e7877e841b1e7c14e41eb8aa60a720f4cddf0f45078669a8f0c83af334c5b441cb85d62de20e2c31316ed06ce2d785cc830f16245bd41859c2e1aca0abc37f16d504be3908b748243125c0c2410b802e157a065c021025d00ee01d8b7516d200d4004cb6b0c1a3bb42c6800910462d1c3b385ed13e628342ce872109b6055c77b85f510a100ee01a8b6916d62e0c01d4077805236b43a686e101962dba01dcb69006a2dac575803b1c5207d201dc0350216343c3c28d2516d22dac57580290ebe36b43a686e10d4a00ec7978186807700ec7a08d0f0f0a00d46928b6916d62bac014875f1b5a1d3437086a516de3f3c76381d716ea38a45b68d9900ee350c4f68dc91b1210441cd8121038a3c0c34f81b2838b2da401a8b6b06fe2b8c7d38f0b032a304c1d387b503d63f1c7c88cc6821737a468787851a4a2da45b58aeb00521d7c6d6874d0dc21a945b78293021e064c715807706fe042a0d9cb7502b3302c0ac419386b60ca2087ccd70651042e2e48ecd13da0a0c0f440cb91522804065403b914200d45b589ef16d2183c0118b7916ea2d2c0d9882300762ddc274810f006a2da45b5801b16ea183c5a5870d16de2db401d8b77004613a41e98b79100206cc7768057077a1c7c085410f9b6207fc2f085ed0a22072a085c1c5032500ee5b58b7516962b34499892f04ed00d601a871916e900d65bc810b16de008c1fe801b007613f401a8b750e1a2db466f880f1acd042e0f0810b0036008c01a803b16f2) (ReplayFast.packedGroup 6 0x7f4004883d044e1b24091402380ba2dd4011892915fa002458e869f15d2305a011c009000e38a468787851bd203045b48b6b15d6349401489551a86335c02e86b51f4a2dd42d98087189637fc7a0857d12a232543cc806b1e02008c0e4806100762dd45b4805d154e27445b581bb1006002401181310d3e2af44f982d314061834140840108ce085c6be8a6514c2298c43f8381138e393201dcb6d1b3227b4659891900a2055460983a700761ed40ca8fa51f22217459f8f171e3d008e5ba805d00d63c046878785000e37a40608e2916d22dac5758d250052335c4aa8d43010e15f46ff8951192a1e640fe8c4b1e821ad47d2801b001216cc1a7870d16da36644f68cb31f22246412b81c300c21ebc3da8103000e37a47148b75010e343c5b4857d16d62bac6928dff00120b4c3068d1902ce2a944468dad13a2152c011410382aa304c663819510ba2cfc78b8f1e80d707f40048abd10e22dac1698a0316d20dac2988dc31bee3b0c5268ee30bc6298c41e838100d6207454f89d10a91025644f8b4e810f2dac4f98b690c1a00245958c0b02ea3bb40ab858d108618c42ae88dd0df101765ba808700ba006c06c8b771da239845b4405d810e2ddc1b5801b07a60364186800916ea2dac1698a05163a2ddc04a8b69149a3b8c7388af507020aac40e805d0012298c5308b4716d224ec37a88a1117216a202ec3c900ba20ec06c405d80ba04c444787210671021e0438b7516ee0282043cb7516ee13a41b5801b07a60364186853117aa1194238850516d600245018b77012a2da45ff8c3f149a2af4432817b07022bd4155828503aa015c0438eaf03c60512050c4e906d62f540c1870d16d9025606c801b16d2031c30c82d8800f2dd40038b7b0eb6179c0044007800e33ac5b4400781b2040c04a801b1da2028406c801b000e057c3868b6c800f025406c801b061a0dac29183d317fe00244388b69000e04bc47c8a9b01b1040e081871916e9040e00481030939060e06c801b0bde348a081c10316de2dd404a80d90012006c5b4843902be001a091c27f1d86319a081c10316d9025604a8b7481930fcc06c85230036396466f80c90be502560c18b6919d600240f0801b01b2048c7688b6b05a6148c42b89f516d20a1c5b787fd140612cc0af80070d162a9442a81e900122da45338a61012907a63b588c3109a230432c8276812b298c529809482472da46758719024507962e58e7a8247078406c852301b207845b781ed00360c1c20d8419024607943918b6903d207da0f2c1e516d507b60818b6c83d32a6406c41e586d636f20f0cb7516f61d6c2f3800883972dd4012871916dd03be2a68291011e13a407741c381c222646d340ef987a057411c80ee833b1a7c6e7419584a609740ca404b9c6e012a0cbc0611b221ebc60987b5198e092c12c819584a206161918e8b04e1060e38c8b7482e326e449d8bad159d05a61b18a7082c727d44f383fa82873c046a1835b065238dc0e4897918260e9c6908cc31f22050a0acc5711a21036e06d8b84829731fc5bc89e3087e05c462c40918122193c0eb41439e02350c0e48b7700a209cc0a581430b62016201acf7d12f2304c66387c104960c8c128825904ce1d0442e8b3f1a4200d20aac6b51b2104e63a68d2516d634840c18184806b330c01a40719d8e3724038412f957a002208fc83d147904267bb8e1a80db25e40ca86b500d903660048d0516e90266609809880a70b0412582711f22014a050cb6916d6183405040c9802603241f0400b9bfe002c2be40a18ce628b2025c979009502661d3828880e31a8c0f4405d83960d0c1a08e9480971ebc609804a80b33b1c0c986a304f5008e0048a030daa199c3228009157e2da401186151dc6244c58b4053866a09d2025ccc70566012a028cec70b8d012e118825908ad008e438859113e62d742bb82ab1066207c2a4864280132de4004802316ea006c0258b6f02be1c345b6404b8e322dd201acf19057a3c7a004cb750e32008c0fe8b7500962da43fe803516d6183400482ab12b21d6413b87230c5a2a94426807080773d046ba8d5480132da40258ceb16d200245b7802300962de4702809f16ea00ec0cb869f04ed00ee5b78059006a2da45b5804b16ea18345bc81790ffa3c0c01d81ed0d7625643ac8d468077081c7a08b7900a6008c04c80091f22343c01a8d2516d22dac5758b6f1bfe36b42e8803b1c5201644f68e1b0f0a00a43af8b231a8608246cc867704ae0e8c644879900362dd4306817909fa097c6bb852500a23b1c68d81090f5e27cc7d38ec90d121a1c179836102b101465bc8b6f02f213f424c830502d208440288343077e203c02e8d6481332da40258ceb00462de402984fd0a5901b67818d1880b32dd43868b6c80a72dd45b4804b0ffa00d45b5860d16f22dbc0bc802309fa006c29d875b168e2cb42f2812f0e3a31a413b8b6d03da14240ce805309a2133c25a820513e61a7c2fa886916ee262447c83d300da047a029cb75168e012c5b4803516d61834097853b04ee0024596802300362de427e8b6f02f2097c110821f0d3e17d45bb836b0fca0f4c166404b8012343c5b4803516d62bac69280290f0a38a4644875f1646350c5ba860d040e3d046d680231bfe3e9c6f481f50afa06cc3cc8cc304ae012c5bb8f010d6a014c7c880590556)))) (q (q (q (ReplayFast.packedGroup 6 0x2db200bc05f002a148c00b801b18d62d8c4fa840b01620c7416e8b750e1a001c3388b7710b207f427e8afd1252006c5ba848d0a462db4148819b141a2234552872d0206327472d83c1085e32fc11180c7042a2daa02fc67116ee24a400d8b7503fa05e424684fd0816223402f8b7502be1c345b6405f9112017c3388b7703fa218c07c8aa5141a12e202fc8bf00be1c345ba405f96da0a440cd8859154a2bf402f801b000e2db4148867116ee24a40fe8179091a13f4205808306ee17dc03d807d041217f45b5809f10e627cc2948df717b62b7c0be822280bf084c506822900621cb407d81030c42355c4e6805f1cb9035600d800d0026030c11740b189fa102c2918d6702f2123427e840b01aa04c45bb8b750036026c42d848d0816148c1038a69088202c4195897b19363d72098cb7716d62dd424684fd08161a7c33880d502621882104c4fd081631bc6418a69040f280c57e8aa51485035663780d5014e0b3c172413d942621a409e4205972a28fa0fdcb7b16ee089447741f796ea01943868b6c83eb2dac6438ca683e7144c5bd41f196ea01943868b6c80cb2dd4032871916dd07b614881611d2620dc11640678b960a44773806683c307fc3b38c6483af06840628a5c83a702fc1488b77023e0f5c7a3418f88f63122074c0f30d1e03a20c1c0c5005d05f64068291033639cc0b8c291033617fc6e3411f96ee0f5c6564095818a00c4148808f1bc221ea032c06503fe07f44258b79091a2dec49d8b49038e07e40fd81e11cc2177408f8b7707ae21ec30883b9184a14e40538c4f070d019604a8523022a025429183b507520ef4745806503c2001c5bc848d02f22dec49d82910bba39842fe80430446074408f8c411e7a3aa208fcb7b1112222c4f387b302e22eec313876f1c7504564388b7b109624ec44f876f0ee2371204dc8311692227c6b84095812a2de40bc848d000e300c4508b4b00ca07841488aa5022a102c2078b7b127639842ee85fd0136047c5bb4115812a2de40bc848d000e300c5a5806513ce0784148819b023e2ddc04783d70b6e23bc730871910f60ee4754880d0446074c4ec84310c52028408a8b6a823f24940eb83e681370a441eb887b102a010c1dc8183044631040e88f3c812b2d2c0f0800705221b8c13b80950e423184391823b1df62ddc7af809b10f617ca04dc09516ee1b8c13b8efb0ce22af443889e7012a1b8c13b8b771df624f41eb836b1b8623bc6568003057d02565a58831177609da032c9e703c2001c1488019003e008411f8ac100ce13b404a800703c20a44560815d0032008400f806704d205e404d81e100ca0c7c41480571db6188c0bc800700320084148801f00ce13b4134811f09d230345bb411f96f624ec5a48a0d162226741558e7b17e5026e5b58edb0546026c212856d04c6129c748409596f221c40be818f09d22ddc42c8abd11421eec08f406583c2001c00c80210522007c03384ed158205742128065000e07841488ac102ba10945a4893b0032008400f806709da07b2032c21300ca000404a4065800e07841488ac102ba10945a4893b0c4605e400c8021003e019c134808913ce084c61281f1176a21cc05680a7143a096c1f3857b00ca2ce20f8c93b09da14142538ad483db030c03e8403141a309c4ce80ca831f2dec5a4818e82fb13b424a81e106320c5c003829103362b0407c815d03da07c40be8ab3031e150451c41f182fa063c2918e1e83db030c03e836d08060a545bb418f831e2dea0f4c019003e079601080668077001c1488b7b0a46079460f85f3007507965bd808306ee030c70e8233048e12ba0f0cb7500121b8c00d800910962dec44f85128037148c00d41d796ea18943f0418983122db20dec99f03790626619818882b309ac0ac82ae83ab2d145bd41d18d3603443ff41c395f22dea0dec1d7119506ee5bd86d3146e14e416f8b78832b24ec5bd418f927628da07fc0071bd234940a8895101fd05f65a58b7482af05f4365818f02ad06262f881bc80f3088c03c84bf011b2ddc04683a10715060e01f803d1d1904e6692813882eb17b430e8765181608f4074405b89c613d426f805b09b1059e5bc84fd17b607920abc1891189054e2d68b6c81db2734076414d89fa319206bc15307de035a0a3c03f0c9e31f2097c057009a1a2c3468b868253148c1fb84fb056100965bd8add146d001e0128006824700ac079410387be0f5c07d8b7681ff32541e840fb90b23daa075c64b0141036e586880481932d1c402402f863e069401740a3817e31d2050c037028d025e094803705222cc407583df1595021e5b68b85186611fc0dc406b812e028a02ecb7707ae05aa012c02516e9008e07d80ff01b5006e00d871916e9006e06c802300362dd45b7815f0e1a2db2011c56116ea01740118afd1252002458e888f15d2305a011cb6900ba2dd40118c0b00122cac4388abd0d3e2ba448a403b858a100a011cf9116ea008c0508f011c52343c3c280071bd203046048d43054615f46ff80091406017435a8fa501b2006c2d9828f16d221c455e8c4b1e823c5c04380c91d8e064c71b87af0f6a00ec3868b74807736642cb832712a2325407089791826331c0ca885d167e3c7c0288cc303e61b54035803b087a158c3b0408796ea1c345b6406b800e37a46878b69029a152c0e886068077) (ReplayFast.packedGroup 6 0x5c45b6411f823e006a09ac13516e90966642801a83a306bc0e88b7a814302845b44257949e0362129c4fd1e522dea128c4e9189e2dea035c06b003502c6058801a831f145c0c741d7863e075a127caa313a10296052801a825f04bc2c7424d83fa000c64341d583aa24c2055c4f10155092e45a801b80360362123c109181e005a0c2c7b50482096404ac095030908161b4861083630804201413d9b5a2dbc003898281b736b45b780071bd20bba055c5b300110256137800304a101ae001806a808b01145bd408d96f61c8c5a38a0d01562a943918721168e001c5b58003151e02343918721168e000c06d813d0a2502365bb83d7011e023443489ba811b144c61a8277145e313c11d8505045a05743f9808d04760f5c5b5833913e617a45bc8c2503ae025455d408d811a1414439833918dd023619c89f30bd23bdc7128987036202341dc81d706323792046c387011a216c10240ab81561b6442880051112144a0f0c1e116f500ee001803a83eb000c0fa41978006065a064c0c916f5090e06d8b7a806b000c01a41438006050a04cc0030131016600180588483000c12540538006014a03fc07f16f506b60d68b7a81eb03d45bd423d87662dea11cc92916f508be19c8b7a8457000c212422780062e02112c0031a7108864448b7a843f000c7a5421b947e2dea10acf3d16f508463ff8b7a841f000c784420d80063b02104ce9316f501d603a8b7a840f1af45bd41fb999a2dea0f3c6d916f507960018d8083a7000c1ae41cb8006311a0dfcd4916f506be66d8b7a8343000c64b41918d362dea0c5c003183d06060018bd682f7000c4104177926a2dea0b6c003080d05ae00182b682c714e45bd41578a122dea0a5c0030e8d04c64a08b7a825f287c5bd41238ee22dea085ca0516f503ee5068b7a81a32bec5bd40b98ede2dea04dc0030845024e20d82c480f3264c2008a71049a114a035c06b09662dd2039c12116b62d62035cb7b00e62dbc0af8b7908fa066c55e8291007a148c0fb80d500d621c42608057106a17cc0fd8501111a21644b087bb117a024c03c8403035e2182049c15f16f2066c01e847d0a46202414684030c7228e203cc97b09aa134c5b584ed0a0a14dc2f18c0480e71c645ba406b93e616540b140678f0a382c60484f90182001c6f4404580060a52002cb7902f22b0c14c8a0d168e001c00188050dde1a045bb850509da083c66d8afb045a05745bb83d70e422dac44489f3186a09dc11d85e9008a0f5c1488369077222fc0188004808b0e1c02283d7052200c40628004808b084c020c0a90869001643d812f03223baa001ca0d00f212c426684cf00062dd43868b6d01b21c645b7800705220014035809b008200745d78f11023d00160498b7916ea000c38c8b6f02f22d1c03c8aa50e4622343908a91053212c426684bd099e1c345b680d9000e0a44453816d0dfe21cc04d8041003a001408f892913ae3c4425c879305da144c36680730a4e29e2020c09316f22dd4001871916de05e45a38079154a1c8c446870d16da1c7c3908a910532104c06c88b509621334267800710020a44033880d006e010421881bf008a03e4109823b1442297a04dc01903c901e65ba80030e322dbc049809b0172024c5bc8b7500061c645b7817909fa001c0fe8b470e1a2db440080d905220f5c1b584e9011e360c6b38b6701f2146455286d91a921c7c25c8079146205ac1c58037014e0ad445f812281732ddc5ba80030e322dbc00381fd0e1a2db406c829101262de47888aa50e3e2bf442c8baf08a2396c64e8e0081373524332409380062dd45a380aa80f3000c06c829106d6360c5c5811e80d3022465e80f280cb0fbc678405f858a062a02ec1810425005e78b86b51a29000e5ba8003002e2de44478afd19ca017a001c06516da006c5bb836b07ae005c5bc8a0500f2001c0cd81d31b0607f4274808f00ba0a445b5820b071602e442d8003003a077c01b817d0df62b6c56b8ab3147e299c2cd806880f3005c5bc8b6f16ea223c03c806516da2ddc1b5801b0396074a03ccb6b0ce61c5c19c406990e2159a032cb7500ca1c145b740658a46006c0328b7706d6017442d801716f22c741eb8a0510e222ec034801716f22dd444480fa80d32dac05f897b12ae0214448810b1562109c07c8a3f1c323c14261400f801e004418f8ed280cb24ec00b8b79163a07f40328b6d16ea2d2400d809310e2026c44f89e716ee0f5c1b584e9011e3a7c1c580d10cb6144c21b82ab00d221c40328b6d0de221f2034cb6b017e2f3430283710e0a2dbc24783e300d201e207dc7070e160ce2058c377063502164b88eb880bf285c5a38f26802f07f427e840b0a4605dc02f8b6d1806148c20584fd002e006c5ba81f11252017c5b680b101f62dac0988157141a216457e8ca113ae052c042871916dd052e18b863d117e084c2e0807d0802000c0a5417796ee359a0abc3170d42283442c8afd0916003400880c503ae068418c8ed31c8618f45f8833b14fa2dbc2e08cf914ee2acc41389d70802079c0bd8a8d02ad04c602f8b6d002e148c5068b7500360c5c2058c9914fa399407c817708060c6438c8b6e81f7005c2918a0d0036258c0278c9908062a942c184b881632dd467f877104ee2a6c3dc405f8e1a2dd200bc01716de1c645ba401783e22dd400b815f0e1a)) (q (ReplayFast.packedGroup 6 0x1406c894b01ad039635a82da81bf27fc68c80e1032d03761878f4e81af13a45a840d58e322dd205dc89708420012046c08f07ca03ca026cb6d02c22e7a013c80102f22dac0fe84fd0296139c0b680bf0242100c76d804d13e234141d5802703ea04ac48f407593ea27cc023cb6b054607f400180bf008e0a9c094404796f237b420581a109fa12340bc8bb109ce2f6c095811d008e01341118105045501b60038b6f0e322dd2025ce9700d901067818f1703d500ae6ff8be0800b00145b6870d16e9008e66b86a30f3900164468b751a0a00145bb84e916f2008c00a80110449008e5bc871f000a010428c8e8b16ee008c5b7800701b2059455288bf16ee0dac5b7800709d20f5c047838b052232b40e58179003200dc20b80f3093600ac15a4041800a2ddc5ba81fd03ca34145bc40238e322dd2006cbe5030900160028dfb16e900161108023000a2ddc06c83d716ea03ec39181f30de60844195808f09da323401e800d165e2dbc020870d16e901064048213047609da011c88d16ee2dd406c83d70522023c0fd80750e3e1c3414c8b6f009600dc01181df02ba010400088bf01e600ac218404196ea1c3403a8b6f0e3e0364025802302ba07ec14c8b7707ae1c8c006800504ee07cc11d82130081012e5ba8b7701b20f5c39180bb1c523acc03a813d0666036c5ba80fb0e1a0abc5b780071bd225546a1881103f62ddc0468f4101b20f5c552800d052200147818001109a03546ff857d0c2233244a88f910b6e13b464a8c9d122e290c7be8f17197e05bc5258d41009502ee13b81f300ea2dbc00381fb05322dd407d800d01b2001405d804181f603642f386f3030e2de4108850502f2010206acb750e421c8c6b140bb8522184466484ed0de5023606c83d7011e01ac3908ad3175a26b45ec803f0b01003607d80bb154a0044114800d01b235e444681e701ea01d414c8b7916ea1c840ab808c81772dbc4468e7e811b07340464005928a00145ba872310ea07ca002cb7701aa00146fd8b74800b251405a80fb01b20db41b48b75017635e416b8b79037e22340f388510e3207340028b7a81ab03ec5b780d5111a39fa06acdfb16e902ee1b4894501b20ee4308866b04a237ec5ba40b58bbe2dd204ec83104ed026e1558823164d024e5b6829102ba2ef2035c06b032a048c43a827680d722844f38b4b032a26cc0358e4f16f2024c07d8367100a1a045bb84ed035e026c38c8b6f137e2704450822d10f605741dc808d0eba027204dc70d16d9024e0358195169603ec1b3880516ee05d43868b6c80d70454004406592fa193407340638e1a2db4148405b9b322d3201dc1fd16f213f40a584e702f20bf4004824d07b600ec0a68c0113ba048405f8219043a09f42fd8bdb01ae121c0bf8065170a02d4096403b8076001c5bc8b751c5207f42a384fd02963b1c2768f91041e3c040bc8fa71bfe37a42be82970d6a3c5c6928c51018230246a181931c6e018c6928f010d6a3c5c625824f131e3d043d7805b030a331c609897901c232544a881071dca3662031c06312f201ac5ba8b6b182630347a0406b998e0cbc6888de91a4a31440608c0916d615f46ff81850e8202ac03587191b5901ae7148d250052254464a8b6b052e1ad478b874d028630347a04063800e37a46928c51018230246a18ec71bfe038407f87191b59016e5b589f91d0629bc1c0881d105603745c389c700c500ee0fe8b751cb201aa011c29103be3512001c01b03ee062c5b680031db6008c1b580130109008e00d818b16da000c76d819b004606c42018ed702e631ea011c00303162db401180030a46006c0fb8b77017e0f0435083e90036062c5b680031db6216405d819b0a4607f412c805b0c7239545528a03193a054a011c0b101261fca001c18b16da2dac001831f110a05f4011801b09d200ea011c02316ee148c04f89f3176e11bc0b54023824a1fcc049400383162db405d819b00360a440fb8523036605f404d80030222044c08b8119090611e40c4888d08ee057420c85f31da63a9c45f8083154a2ddc06f80e501e1000e001818b16da077404d801b0522008c06f811e8047062c5b681dd0136148c00d81f7036605f414883c1019e047a001c18b16da006c04d803f0a4607dc5b581b302fa1a844fa80d50046024c4468003185a10641ef8ea68047148c00d8b7707ae023c274810102f6008c1c5411f84ca34ba05dc01b07ba063a04dc18b16da006c00382910336026c37d81df051a06cc0be8a0303fa00ec08f84ed1885026e0c58b6d0036148c0fb8b6b036605f435089f508ba000e291818b16da05f40b585051406223455e80bb003607f404d803b000630fc2768b7710e229346218545036a194a0d9c18b16d62db400d83191052015c72441378a46006c0cf8136824b049400d418b8e1a2dd209bc52300360dac274800f031504960618e1c81ab006c0fb852301aa2dd40fe806b0e1a39645b683190be502ee5ba8137024a09da009c01b017e148c009817b12d2329475c888513ea38d405d4085803602fc5bb8013010905f676b84030589004e009836b09d2148c100818a82eb023c0f68b7a827f2db400c817c812f2da405f8096827704ec09f86b916f5025604a8241046101961fb806481df24ac0ba400383fa000c077405f80be0022081c3db020504e609c81b282e3) (ReplayFast.packedGroup 6 0x365a00fcdad02b1004e20b8003000a2dd40098de3158a36b40ac806d001e2de47c88b75000600a47a080051d8e004c3518e291d66105c6f18ac5027a0ccc3ce80111e0237a406d89551a86153c03087af1b5a2dbc7d3800b1e2e1ad44bc8c13198e06143e087411a820254133885d002e34644ff802b0212007c125841703fa000c002801b052201941bb808300f6092411b401f96da365c2b883ae80272dd46158012801b000c00286b51e2e0044780806d1bd22dd40148f411c52043c4aa8e371a861ebc0e4800c8027006c1ed806d001e2de41258fa7082e00447808de916ea000c0028e290e1a2db46cc8291007a2d340608013021e25546a1801f16ea003c5bc870d00362db4058880f13e21c645b7401f96d6349438c87210e462dbc6d689ed1b5e04240e48061003e014448c80ef1ab9007e5ba800300523d040028155002e0262009cb750e320aba007c0031a0a2dd2001c1a70026148c5ba801b001e2ddc0018b79081613f400f8e2518de12340bc81fd049a06840b5854709da0ddc1ba802700062de4205852309fa007c0b5837506ee0684276800f16ee07f42a38c6f10e605e4712801b11220c3418f83ab107e21e403a8047154a21645d28b6d12ce05a2013ca33156603dc01982c500be0a440af8879117e01d41728027005e075c0188edb05ce172c0b3805708aa026c1908b7710b222344ad818d00f100ce5ba870d16d9008e63f8a42803f2dd438c8b6e8007000c5b7871916e9004e0098b6f0e322dd2009c00316f2102c2468012802b21644868907139e06f2009c49f016e1992008c00f000a006c1eb8b75011e004c5bc8011111a005400f8b6d052200cc20b824b0826203c698823b154a21646f18023037a09dc06b88d3144500ce0098b790395007e3868b74802b006c062800f002222340098b79011e00141eb8b7503fa072c38684fd043e2a445b68719154a216412b8299006216e45b781bd0e3e33140bc88d911ba18d432381cd1d9100465ba801316f20054008871916dd005600780050d3e2dd40098b7906120c3c113871916de01b4031401396ea3414007c1f70a460dac00d83d7001e00544ab831d044e2de40098084802b2dac1b5801500062dbc0fe8af3026d00565bc8e0280230dac00d801103ee148c205800f00ce0832008c0070036023c274836b07b6002c014870d16da0594148803d07b2005400880c50066337c0cc88291da62f140468b6b009a037402b851f13ea038c347801f04462d7c19082cb0722027c04381fd02f2098200ac0070036023c274836b07b6057c148803d07b200a403480150406030c0f78f65033e2f14119808d013e147c4fa80e301fa3bac2858b6b055603a419081790bf231b402b8c33090e073a031c01b07b62fac386806304ee2db411d81650e3e2bbc2878069007a023c062803319be2974046861316d6015c34781aa80d313a41124023800e008a033c30b00ce1c345ba406796da11f4291888100062de2014c00516960f9c0148721000a02ec3138625175a18b46a388d3019900a603380c70c321c345b68f6500ce1894034802916f101a604e80048053019c3118b6b0e1a2db438c8b6f19be00a4400821300023182033cb4b07ce0012032c413101e35e47a740618d6a0182014c0290009002e005870d16d900a603587f103a9008e38c8b6e803f031c3068da08017001406c800b16d6049c00f802301120a44051802901da09a44d381fd01e626546cf823709da216431b8a110aca051c4958e32805302fc06c4023800e1c645b7401f800a2e6c05a80051736036414880230191002e002800b1736007c06c82910192008e06c8089000a07fc13480fb046d007e0028b9b1bf6001c58187f716de19bc150400b8016001c38c8b6e8017002c411800501b237a40148aa510b201945d980bf018e008c00f89cd111a33d477688e10c8e234200fc00b1bd200a406c800500ca2ecc05f80c700462164552882301b20a440448021003e33d40338021003e03644468cf51dda23844be8cd51195019e4be8bde8047349462880c109d23c047c880d901122bc42f68823000a30347148f411a0a3e9c0998ae7047e008400f8ec70d4627cc3cd819d19ea3bb448e82fb14b625f42c6895500462b8c3b18d431e42192c6888bdf00ee3acc64a80de80cb00a45e984ed01b20a44044800b0bda208c00280651816019c01e83db01463baa033c00510b22a9406c82910c3e32745604065800a0364044829100522f4c00585ed10460194093806f028208dc5088a0f186a15a2032c0d9011200141488aa5111a03c2014c0d9052203ca005c0d90016035414880f2801700140058927125609da005c4ed1a0a2de427e8005181a38a47a08fa702662b9c11f80d901120a4413481fd09d23e44780800b000a34145bc885903fa036414884fd007a0f6c05180650052031c6828b7903fa09a427e871916de05e404d8e7b0ad100a6034871916dd002e75980ff1a22019c6a180d50f0a37a411b800b082e28445078333186a204408281790196026c6008e7b00be34947638bf7005227cc0158a5b15c6037a082c71916dd035600380d516dd03fe002885911c6273411b85d70b8a187a032c03d05220224010801f12fa01945ef86410bad03d6299809881e707f40f440a381b200f414883db0145039e14a800481af))) (q (q (ReplayFast.packedGroup 6 0x294c15d88c4806f00dc73388270dd61cbc0758910807300e40048045011e0f5c5ba80250522399c0508043104e031c3978910807300dc06a806b013209da01bc02900122de41eb8007063213b4116815d077201cc42d808f00be02ec18b852102c2004c0808291041602ac1118611184a01240278395014e2a9421f8b85088e033201acb75006600d40008276806b00a4004800705222dd418c81ff14ae0044080819b092a0c5c1eb802500b200a4004800716ea0c6401b829103fe295c0478069006a040424a831707ae00e402983b9042622fc31e8521178a01f41f68223186602ec03a80b101722de4282845b02f2121417e8b8480b330d401d805d01020024014800716ea0c6401b829103fe295c0808495062e023c1eb815d058a014c660823500b200c42908ba7029e022c1f682f90726116c204870b17c6002406780d3015d022e13286fc81030ee410988bf0a422f1440589f507da027c61984310fd2383a02ecb750066220a01bc029001207fc0228317011e0f5c01282911cce00dc02e80010072014c1dc8213117e0edc5e2880b01d218344fa854280bb00cc441405580120f5c18c80550c220b1c0fc83b900e607fc5ba80d1003e019202ac009000e023c5ba8f5900aa0ec400580090052001c1488a5702020f5c18b831907620d241a5804f197e2e140ae83b90a410156004803d06320a4402a870d16e9015602a819b0352356c049859701020ee402e405596ea007c00280d10e421c8c05b80331ab9013e004808a809300245bb808f07ae2d9410285f8808b0024014804f1d6e0db41b480590c22002402986c0804b2dac024802516f21c6435b4025801201245b580bf008a2ddc04d870d0052002475b805906d217bc5b6804f0d8218440124049800a035c005804880a70024601802516f101265b58b79012e004c0688053003e094c064804916861c341ac404980122de4024822305be2dac1f9871916de015424c817901660d12054cf41005300a45ba401d9926025200cc01f188500360048019003a0032025c001014e02a401d804b014903660ad8862805307c401440ab96ee0db40e2400996ea0364004802701aa0264055827681b303445ba40d78006039a06ac00308510116001804481a3000c6fd40cd8006086a064c00303c102ee00181d08173000c0dd40258006009205bc003048502d6001813a80ff000c03f40b180060bfa055c0030359029600181c68147000c122409d80060a5204dc003047902660018186812f000c11c409580061292046c00305a1021e001822e810b000c110408380062bb203dc0031ecd01e60018caf16f501de001821480eb000c51b407380060842037c003141a2dea035c003025d01a6001820880cf000c71c406580061bca031c003040d018600181be80bf000c0c840598006251202bc00302ed014e00188048097000c0b140478006055a01dc00303e500e60018130806b000c25b40338006048a018c003173500be00181c2804f000c085401f800603ea00dc00301a1004e0018c188023000c05c400f9d8e3acc35189ff009500365b6880d02e1000e5ba80130006001434f801116ea1c8410b823b001a34145bc800f16de006c40083190e1d004e3868b6c80231c8c5ba400f8e322dd2006cb75000634140018027003e001434f803316ea2dbc0368de91c5200340078003000a2dd400f869f00223444605827680232dd40138dad0e921c346cc400f821227b43868b6c801b01b45bc8f9116ea000c0148f41000a1ad40088f011e2e009c06d8de91c52007c34f8033021e38dc3d78fa712aa350c005800d0e823504673863f039225e46098cc7005e217400b80111e020144001800500361164036800f0302139c3d881fd03a6009c6d68b6f1d8e38a435188591a3227fc75983db007200c468880731a4a36240098d98806736b4157815104d6349c09a8d10805f1f041338094803f009c09e80db1b5a2dbc00180050d6a3c5c007806d03fa15f40088f011bd22dd40148f41001638a400d8dff1812350c0c98e37005e3444135802b039225e460983a7003e3a2c01980031a0a2dd2019cb791f4e00ec3d885471d663e4442c8059006a003466187491ca627e46a08d970156025c09c401f8006001435a80111e023c5c013813d1c52036c0368c091a86064c71b8de91b5a00bc688826b005607244bc8b7500523d0460983a71bfe15f400f801700a2330c3868dea805f009c5ba802f0e1a0aba017c02f16ea000c682402f9f4e2dd4001800b00da009c017800f1f2206042768005002238a406d8de9005600346738859006327340a4402f80062dd46828b78804f1c645ba401f96ea000c0148f41182603d402940138e1a2dd2007c003082e2dd4036800f16f2105400980a51bc62b145b7802716da27b46cc8f9100523d040028ec70d4638a4759813d06661e740088f011bd2036c00f89551a86153c03087af1b5a3e9c0058f170d6a25e46098cc7030a1f046a080951b56099c692885d1b5e091a013c06d001e2de47c88b75000600a47a080051d8e105400980a50d4638a475984171bc62b1409e83330f3a00447808de901b6007c4aa8d430a9e01843d78dad1f4e15f4005801b0ae2344478b86b512f2304c66381850f821d046a08ce7012a1164133885d002e34644ff8c95021201dc3a48d251b56) (ReplayFast.packedGroup 5 0x7fc00780f90031003e000800900da001442c8291003e2a940e08cbf0045003604e8b78800b004c00040038036001c00080a91e2e350c0c980e100e203943d78c13198e0252000cb7500021c645b74001804a2dd40018e29000200ac00682af0e160214068802516ea00ec00180051c520004015800d1b5a05446938d2505460abc2d28087008e2de40528179091a186c282802c801b1c645ba400196ea1c6400e8b751b5a00445bc8f91001e2dac0068d2501a21c34000401d800a069400e40018afa009400380090152006c0018dff052e0014714802f1a86064c78180e100821ebc0088fa71e2e00045bb8b6d1b320a444f68daf007224646098051198e3c7c29a808d0f9a1f2423e803d156e01340dc827903c62cfc42e8095028a0c42006c009005200140008b77030600845b6800d1806117c2308b5680431c345ba401d801200a4000800516ee068c23a847316ad003e012857d000e006c0548b75000637fc14b80051c5200bc6a181931e06038402087af00222de424681791b923c5c0078b75004e00cc0428276801f3acc007871913fe304c00e81a716fd0076014800916ea00145bc87191b660a8c5bb85ef01a205e4001800100420a8c5bc81791f4e00140fc80d9003900863f98b570d5e146c2398f81021a27645df84f71caa12ca00ec0a9198e3c5c0018f030d4609e42b68d1900423c7c6a0801c804f00245ba800516ee17bc05e801f01a20194276803704261c34049401196ea021401380d1002209da017cc09005e036a01cc01b000e3c0c0708dc91e2e003c4bc804d04f100465ba80d50131000e5ba80d1003e01ec04182768003001401c800316ea002405f8b6b13e616443828c7316da000460188be800700245ba80050072103c06280c316ee2dbc0bc80030e1a2dd2001cb6d180621e41dc80d116ea00240008005007212345bb83d70e421c8c0088047007601cc00189fa80732dd401c8b7901aa009c042809904ed00e60688b74806f00245bb808f1aa100d65ba8417184a08a4033402f804a30242cc805b018100960368de880373b1c003c00716de1c645ba4011808e012a003c00716da1c345ba400796ea1c8c5ba801f01a2001c5bb801300ca00ec42780b4800f2dd4003800501a2007c009872300ca00cc0088d5c800f01bc5ba80d116ea00d40328039001200d40328045011e0f5c5ba80250522183401b80290012001c5ba802507ae00d4032831909da08b40ae83b900e6216c047805f01760c5c2908161003600bc00981010336015414880d500d602640ed8b971cce088c11f8049009e0e545c285f118662a9412a86fb019a0b4c08d803f107a)) (q (ReplayFast.packedGroup 4 0x765b7871916e9002e00f800b000a3bba001c00300c22dd200dc71f0035000602b800080271c8c5ba40118026004437f4019803205e200bc72116e9001e003801a8023007c00b80110031006e00a8b6c8033004c5bc401781a22dd200ac70d16e9002e001800b16e9004e00180d716e9000e0018b6f0e322dd2008c001000a094a006c8590001001e1488008800700045ba809d001a11b4002800116ea00340188b79010a000c031801501a200d2001c00d08de0014014806d001200045b68859006200345bc840f082e2a9464e80130782000c1bd822c800715f40048025000e2dd40548001000a003420b80111bfe38a401782971f4e00c435a8d9916da066c42c8c9d036e3e4400982911cb6021403b8b79081e3c0400c89cd1a220c9c015832501a2005c01a885d01963504001401980120a4428a809100f100565ba823b00fd004e0028009111a040a008cb750002003420b80a2801b2dd4006870d16d9003e5ba800101a200ec05b400d80022dd4006800116ea0274000800500122dd4068801f04a612340bc82c510b20a445d88c6f17b6003c559845f08fa290c44680110e1a04fa008c007001200044398c7f10ee02240ec8907121a005448088bf015a0fe2007c00116ea0014068801f04a605e45d88b750002001400f80d100ca) (ReplayFast.packedGroup 1 0x310e600040098017001d000e001800b154a007400d800d000e007c00a80051cb60022005c00d0015000e00180110032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8200080a0000000080000000000000000100840000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8200080a0000000080000000000000000100840000004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8200080a0000000080000000000000000100840000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 86, 91, 100, 171, 205, 207, 215, 229, 235] 0x8200080a0000000080000000000000000100840000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
