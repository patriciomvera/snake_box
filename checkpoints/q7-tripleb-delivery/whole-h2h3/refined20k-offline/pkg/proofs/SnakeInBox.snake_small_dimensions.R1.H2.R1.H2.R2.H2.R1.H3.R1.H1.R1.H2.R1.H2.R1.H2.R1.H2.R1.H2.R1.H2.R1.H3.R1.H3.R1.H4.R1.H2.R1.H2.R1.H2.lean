import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45b899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdd5b324a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1181e9)) (.fork (leaf 0x1722644a889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc0d7a2f2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x6b056)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12d82a)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239462865)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x122814)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x1035ff260)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12f8ae)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb7d68236)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xee5d53a8)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10aa13) (leaf 0x124818)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x152874))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2444788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1111f5)) (.fork (leaf 0x1c22844e891) (leaf 0x143856))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb836e)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc4581300)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef25c)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a25449815) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11a804)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xeadce252)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x123816)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16224447889) (leaf 0x13683c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x128820)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10f1ed)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcbd9031e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x420740c815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1005f93f0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbcd722e2)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xf25dd256)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12589a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878))) (.fork (.fork (leaf 0x13623445883) (leaf 0x133836)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0x10f18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdedb624c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x610a212422843084)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xf8dea25a)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1161a7) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1298a2)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c244)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x131832)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x11518f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x10e1a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe3dc024e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc9d8c240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xf05d9256)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd8daa248)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x153876))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10a60d264)) (leaf 0x3b83f0700dd1b43506605c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc658523e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfc5f13e0)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb5d64234)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d22c454889) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd55a3246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc53837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10760740c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xe65c5388)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xcdd94242)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1025fd260)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d88a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0xf45e1258)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdc5b124a)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x10ce12422)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1722844c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e80c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x79072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0xf7de825a)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1111a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd0d9a244)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x103e00260)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11018f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x120810)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfedf625e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12b826)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e638c69873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd7da8248)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x15224444809) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x144681286))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b9370)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11f80e)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf025c)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12a824)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd45a1246)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53897) (leaf 0x151872))) (.fork (.fork (leaf 0x2022043c841) (leaf 0x106e06262)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac668cb)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe5dc4250)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1161ed)) (.fork (leaf 0x1ba2744d895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x121892)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1308b0)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c64869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12c8a8)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdbdb024a)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10c611266)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x11518d) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b736c)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c658ab)) (.fork (leaf 0x13e2744d893) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc56831) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12e8ac)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xe9dcc252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd259d338)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x105603262)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x12223c46889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be35c678c7)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1111f7)) (.fork (leaf 0x1161a5) (leaf 0x148689510))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe45c124e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10d19b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcad8e240)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722d459895) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xffdf825e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbbd702de)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf61d439863) (leaf 0xf15db256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd9dac248)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10ae0e264)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12789e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc758723e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459833) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb6d66234)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10616f) (leaf 0xeddd4254)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd5da4346)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1328b4)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3a472865)) (.fork (leaf 0x13625449883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1d239c728e3)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xe6dc638a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xced96242)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x102dfe260)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1101e9)) (.fork (leaf 0x1b22644b889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf55e3258)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdcdb224a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x10d613424)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdd5b3364)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22644a889) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc157b2f4)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x73066)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xf75e725a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10d1a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x122894)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1035ff3fc)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc8589310)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xfe5f525e)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb8569236)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xeedd63aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x124898)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1528f4))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10960b414)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe05b924c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xc4d82302)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d459893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfb5ef3dc)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb4561234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xeb5cf252)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x114a27)) (.fork (leaf 0x14227c4781f) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x123896)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2022043c871) (leaf 0x106605262)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1a233c668cb)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1288a0)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1121ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121812)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x130830)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbd5732e4)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c828)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda19431845) (leaf 0xdb5af24a)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1338b6)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0x11218d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc357f23c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xf95eb25a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1171a7) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe95cb252)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c336)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x150870))) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x1318b2)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c71863)) (.fork (leaf 0x11718f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1111a5) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe3dc037e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xff5f73ec)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xf0dda256)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd95ab248)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19226444809) (leaf 0x10a60d418)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15629c51883) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb6565234)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xed5d3254)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd5da4246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x132834)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc6250)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xce595242)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021e434859) (leaf 0x1025fd3f8)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1e9)) (.fork (leaf 0x1422644b889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbf57723a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x10d613266)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x134838))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12689c)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11e88c)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xf85e925a)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da39462865)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1131a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x129822)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd159b244)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218f) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f63cc5d8b3)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x144858))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x120890)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xfedf63ea)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12b8a6)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd85a9248)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x19224444809) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x10e1b9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11f88e)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfbdf03de)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb5563234)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12a8a4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2844f81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd4da2246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x107607262)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224446889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5250)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1181ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcd593242)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x101dfc260)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c54869)) (.fork (leaf 0x115197) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11d80a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xf3de0258)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdbdb035e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19623c45883) (leaf 0x10ce12266)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x202384688a1)) (.fork (leaf 0x13e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10e1f5)) (.fork (leaf 0x1822844e891) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdfdb824c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xfadee25c)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb355f2bc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xea5cd252)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2844f897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd2d9e33a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x105e04262)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x112a23)) (.fork (leaf 0x1171a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe45c1380)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x10e1ed)) (.fork (leaf 0x1422744d895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x149862))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xf1ddc256)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12581a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10ae0e41a)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc758730c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1e62d459893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12f82e)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11b806)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc568ab) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10a16f) (leaf 0xee5d5254)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd65a5348)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda19426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x108e0a264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d2394628a5)) (.fork (leaf 0x13625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe75c7250)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x102dfe3fa)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161e9)) (.fork (leaf 0x1422644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc05792f0)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x6a054)) (.fork (leaf 0x1da2b44682d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xf5de4258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdcdb2362)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc54839) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x10de14266)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37c40e78df285c714ec2f042d78eb20b5a170c94512c5041e08381be85b7260c412821285af1d5c0ca416582ca25d216ac105024a06fa169c7250e4e2642168c6a510a90b06351871485730c444f0831282b305640df41a1980e068460442a58e2e28cc38a41fb854a25fa044c08912f211cc4c041f583f607d40c9407f80fe11744bf42b793021a9c3cc42b38f4228c43cf415f82be25d2158c82d105e0652157c7290e4606fa155c6db11821c52154c4c312e10a9e1d9892912f10a763d4829c84d309a41358192854b04fc3c0829d8f5a06fa14ac4c712e10a4e07680ef03790a4648d8980851f1cfc3a18194827f25fc3be813f0f010996133826503250a360e1897300ea01e40de8021004603a2144ce131c4508161028c6a850308146344271840a319a137c20518c909b61028c6283ab07545bf426183aa2df212ec1d516f509560ea8b78849f07545bb41e183c22dc2125c1e116dd09260f08b6c848f07845b5424583c22da20f2c1e516a509060f28b50847f07945a7423d83ca2d3211ac1e5169508ce0058b42846307e4575422f83f22ba2116c1f915cd08ae0fc8ae48453079c56441ed83da2ae2113c1ed156d07be0f78aaa841307bc55441e3953608240f18a8c844b0824544422392d61a4a110c96b0a4d087e4b78474843725bc210421992d61012109c983123608463548854841f038c4b9420598be0004630415b82b625d208dc96d0232046a0f8cac1158607ae22d897683d311c44c041e5968e07145a441e196ca2d9c08cc1190a7a260a08cc975023225e429f898283bf2d544e58b5683ab2dcc0e48b7483a712744bd40d796662cc458289c5160d02ee58d80d71639002e0058b2d16362c7406d800b03e607e459680bb15b62bac57e800b03f2079c59680bb165e2c4c58a8b05160e2be4574820f15b1036e57789c315e102ee58e8b1b15a226e4569400b842202ec0fc8aed03e62b7c0f88acf03da2afc06d81d503be07840f281d30016388470f8a4e8017002c52e41d383a629aa0f2c1e914e907860f28a8283bf078454941d583aa2a8a06dc1eb156102ee0fc81f303ce07b40f78b0116062bbc5788aeb15b62b745688ad315962ae455580db03c6077c5458a8d150e29ec05d8a7881b72a6c54a8a9701b60812108c1f903e6079c58b8b19160a2c1c1058afd15d62b74107cac9158226d4561420b960e2c1457789bf15e108261048a77038229e2104c1df14f5081626c897283f32b840e38ae283e7079c0f88acc83cf07cc0fc81e703c6077c54e8a9f152e2a2c5468a8714f602e453c41f983de2ab20f9c1ed157507c60f881ef03d62aba0f8c1ed157907be5528003154d07b655981c3156907ae0ea81e7154107560f081d5152107860f281e1150107960f481e514e507a60f481eb1c3e387452641eb8016296a0f4c1d314d1079e0ea81e3151d07560f081d514fd07860f281e114e107960f281e71c3a386c52541e7801629620f2c1d314cd078e0ea81df14f907560f081d514dd07860f081e31c36386452441e38016295a0f0c1d314c9077e0ea8a6d03be078470b8e15148907860058a5283bf074c53041d583aa077c70c8e17148d077e0058a5483ab298c0e9c96d14bd002e4b48a50801300244fe800a83a300244fd800a839f00244fc800a839b00244fb800a839700244f9800a800f00244ed800a800b00144d08006839300144cf8006838f00144ce8006800700144cd8006800300044cc8002838b00044cb8002838700044ca8002838300044c98002837f25bc4b5898c837b25b44b4898a832b25ac4b78988832725a44b689868323002c4b38008831f2584005418d92be002a0c5c95d001506264ac800a830f24dc0054185926a002a0c1c9310015060646c800a82ff235c005417791aa002a0bac80f001505ce406800a82e3202c00541598d76001a0aac6b9000d053e35b800682831ad4003413f8d66001a09ec6b1000d04ee357800682731ab400341378ce2000a09ac667001504ae332800a8253156c00341278aae001a092c555000d048e2a9800682431544003411f8a9a001a089c51b0005042628c8002820f12240034105890a001a080c47f000d03f623e800681f711ec00340f9887e000a070c43b000d037621c800681b310d400340c98866001a062c431000d030e2178006818310b400340bf87ea000a05ec3f3000502ee1f8800281730fbc00140b5800e0fb400240b3800e0fac00240b1800e0fa4002409b800e0f9c0024099800e0f940024097800e0f8c002409580060f84000409380060f7c000409180060f74000408f80060f6c000408d80060f64000408b80060f5c0004073879e0022038c3cd001101be1e4800880db0eec004406b86d20022034c365001101961b1800880c70b94004406185c6002202fc1f3000901760f8800480b707bc0024059837e002202bc12900090146093800480970494002404982460012022c1210009010e08f800480830264002403d812e0012019c093000900c60478004805b0234002402b81160012014c06d0001009e0358000804b01a4000402380c60012010c0590009007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd964008980819b17bc2f985f50be20e5c34f81bf08261c641c28398819725c401d80cd019608744d8837286bf0ecc1b2898285c3260c2e585c710a90b7e17082df06bd0b863e082ac80eb070c04e808700e9002600482e086a325c424a835085e3070c17844858376196a241c9710982281414a448192ee170c50385c081c7038c0734391872226121cdc39b130911fe2f4897888fb17944bc447b8b7e25da23cc5bd12ed11d62e1897688e7179c4bc44718bc625e222fc0070cd509ce139897e88bb000433c41cd839a236a22dc8571305114642f8982889321644c14447800a1af2221c85513050f1e42e898283a307441e340cf819e25c2220c4bf12e110fe25e8970887b13044b8443b8c5e25ea21cc1c7091510de3c1897e886b1e844c044338f362602218c7a3130110be3bf897e843f022410f41cb823225bc2a041c583962042085c1c5021509d613a897e84f709ec4bf427984f225fa216c1c300e9034e06989708843032c4b8441f819a25c2068c0d112e105860b0897482bb05744ba40678006019a0ccc19912f1066e0cd8978833b06744bc441d83a2256a207c79f1301101e3cc8980880b23bc4c244038012258a200c8e713090ffe2dd897687f323b44c243f791d2261206fc0df12e50e4e1c9898487cf13d44b942b38566260211fc1c3088508b6277897283df044408f81090441028e11f80a316762cf45998b3101ae08b40518b3b01ae2cc45998b3d0a062c745908b0b03de2bbc0e98af0845b25c407a8b1b16422c2c0f780db95de02a457840a387ce08b458e8b1b01b608b458d83f707ce028c0f78b0d15e608ac1dd81f1044e08241eb8225150a269c54343f7845a2c6c1f38971160e2c2c05181ee81b72c1458580db03dd028e57780a315e10fd669383471a510fce4bd8a1b0c5d0fc605680ab03250fbe4b8863708b20aa21f6c975022a059c0b2404d92e606d402680de87d72ecc2c68bb481cb03944b943d787ae2a62116c22d16490bb61768de687d30bb46f243e7845a2c9a0f8c1f115890eee1dd8ad487cb25dc22b83e392ee17cc2df43e19176225c0bf871a87bf37044628dc2849b334c1268cd487bb301c2fb8c0887b7349c3d78d2887b300140de4233988a06ec621422f982a305c6038c0917f627645f9422999a61cac66a420b8bc225e202ac055083a25ca0b1c16312e907e647b88f5132107ce15689e483cf1eac3d3899083cb07641d3830c837725ec0f281bb0ca625d20f2c65712e5078614287af12fd077e2ba8577032907562b88569032903564bb85c3142a16fa05dc51d0b7502be4bc85350be21792005c1df07b207540f081ed16c6079411782290016079c0f981f916862cc45a28aef041602ec5788aef16662cc45608ac3015e12bc4b840bb95922b7405d8af115de2ccc5988ad115a60354265897281772bac56c8ae915fe2c4c05d8b28845308a457c823301ae2c3a117c23301ae08bc5898b2b00162d121ecc3cd1715077e5ce8b9b07b2077c5c643d983da2d7c125826104830f345c441ed84820f641168b2b03da08bc58a43d9968208b45928b1b163a2cfc59989c7166108b60f68b11161e082c0f7c1e315e907b60f1822915f5078e11683d907b607b40f783d703c50f6e0f88ac687b30eec56b43d787ae25cc54a841d152d0f5e54a8055152d0f56628800718a50f4e6468005191d0f461018c9c85ff0bfc4b98d5705be356217fcd5705fe35621d4cdb7069a36e2176c2ed1bc60ea46f042ed85da26121e7ce0303a23812118ce0b00123832117c22915fe08c41dd81f315b508a611783cf03e208a21e7c3bb15b107c65608977158607c403f8970879b2e042bc897a8797260463f86ab1901065e0cb8978879325e429d86490bd10ef64ba816b008e057a1ddcad101122b4a1dccb311666144c28681be876f33346708ce319a6335466389eb197d0eae0df83a1838e06f21cfc5f30be20aba1ccc73713210e5e38a871f08260e140df872f13210e163968384872b114c2e2438f9b360c6c6ce43858e6606fa1bfc1190112177c0cb43798ef625fa1bac5b912ed0dce12d82530379067e0cf897886df0e5c4c2436d930a246c41288e686d7207440f819486b325cc279835906d313f40df4037852600dc06643678c6e18ec4b8803b01990d9635487a286c71b4c36c819486c302844b94055883e01544ba435f85fe25ca1acc97309e603ec27743578efa25fa0acc9810f4605643cc43559b3621ac6ce43538f7a1efc0df41a9980e06a46044351889a12fa176cde11bc60bb447f897e868f1eec3da81be868b27340b0434385ae239a1a0c79d13010cfe414882703290cf65dc8bce86771fec3e44339940213e219bc7a314121e72073c0e712e50cc63c2897e865f1e8c50587a0865b1a9c0ca432b90b228bc42e43299b9607346e6415981fa0562193cd9b1b3a21d443b81be85df2604354891b05dd03a64b981b501d10c66074897281c725cc4db80e283d323ac51388f0811302240f48972862f33dc68643139ac6072c6b243039bda0c0a184c5eb12f10c1e1738392860b260c352813705f5073e0e78df68607073c6fa427784ee25fa180c86510c6264217fc80513010bf648b891313210bee42d898285e3123422142ef85ae1e62171c92505c509de13b89e104f10bb66f083ad1bc50b963db8990839f)) (q (ReplayFast.packedGroup 6 0x5be5d9816f1769180e064871488cb260414e833705661a8423281be866f0cdc4c046019afe36422fec24104c117ee5ee8be48bf320c42f345eb980e180c60443539a4e0d4c69445e988e604841054009918e00222f3c68108b9179610682070325178e01481928bc31c64516871a8bbb31b40ee8c6e8bb7301c3068c088af317bc2ed410392f217c42bc40ff96662cc407f81030379176e2fa89908b87347c699407780ee10b22e0c9810d3a10c40a7871e8b7f0abc0df85bd8d3a1c7a2dccd830b6f364c6d145b58d52230438f41e183c206f22d9c3b30732073c25c8241060609822d8c5f3037d16be15689e6882b1054464871a8b5b113c11f45a9823e12022d3c5f308ce11ca2cfc44b047d11fe094812308fd164614e81bf0d1210da2c6c97309f611941f3435792fe1a3c48483568b0711ac11f43ad92160eb44bf44638e721cd44c840a788c625e2052c0a5014e064a2c0c8bb1132225a2bcc53508fd15c646384028adf22ec2b5c89b112d15a60b383aa8307060c4c8414d828e27240a6432b8656260a2b1c82b1305118e23185f30abb0c2450b84728ab7219c43481be8a5307ac4b84345837610ea0dbc975068a057a0d8c1b1036e263a0edc97f03b622b41118529116915660bd81790325155e3238631087515560d7843a8217045c08545538286273c0a2455182ce05ac0de454f807205ac0a4454d893e08fa2a5c6a308b9151e67d8d048493157c4bd40d392e2034c4d9841e845712cc2658c130a620814612822b0a66135c5ff8249196a0f442778c1504da337c29b8317185233cc683823d04aa32dc6658ce119ea342427b8d210a0a34cc2838d430a2209c41d98d77039e360c1258d930462368c1818399097115166be8d8e84df35cc6a7826e8a8334ac69e44898912347229fcd011a3914f66808d168a6f336467742338466330a1e8ccaf198509b66578cc8849309b41244227844e0f42299c26d07a114c66068c208a5f303461344b5879a2fda259cbe117ed12be5f08bfc846b08d45e74037806e2eaa24ecb911755124601b8ba4891b2e445d2448b891212d468c4489891212cc6814489879612bc67843cb848e127466d42478466124466242338796089c123823318e90f2e1e58cb0844f121c113848d1871121e1eb848b18450f5e1e78489181d0f3e1e6848717f10f361e683d717c50f3611a83cf17a1093e00086a50e3e1b9433c423583ea0f345dd41f5806e093c5d34037848a08d45c9401b803600644b880a1006d003e007800d03e90eae12d87310e76094c1d5452b8cc614ba215c663085511de4048476881b2024206452990121a5a214c8090851149e49789108a4b24bc2a2451f925e14aa28ec95710f910964ab84248a372554487451992aa21ea25fc9550d290eee4aa8616876b255429443a992aa22ba194c9550fd504761da811c83c7078c25f420983c62c8410483bb167109160f1824507522c8a176c32905d912ee19484ba87670ecc25d45179b3236a228acd971b51144e6cc8da68a23365c6d3450f9af23622283cd791b0d14166a3828089fb349469c44f99a4634e227bcd251a6d13d66918d3689e733dc68744f199f23432277cccf19c913b66688ce489d7333c67344e599a2339a26bc25d197508166168204899f30bc10244cd980a3062265cc031831131e6028c1a898b2f5c5f644c397b22fba005c00b178d13060058bc4897f2c8412241e3897e078c57b44bf95e62c32118cdfb046109866fc8230849737ec6ff42419bf237fa051c0a3175d08960518bac8017028c0058bb083db08945ca40a3897e0904130824b014607b45b044bf844a2e6225ec225172d08c66fe8230839f37bc0e742ed9bbe0bb225dcddd05d90fa66ed83e8897337641f443299b6a0ca21d9cdb306510e666d783b2862736b41cc42819aaa0a02138cd5304e10bfe6a8831305fe3572189c3131ad112d667f84b399da12be66b849d998212461e58cac84bb31f412e425598f60952124cc7904910f4e63b824887a331cc12343cb84660f441e98c710796320a1e9c3d319210f461e88c9e840b3104102423d987e08f2115cc3d04550f5661d822a84db30dc1134233891a09b41ea8c350466311a1eac3d518a9123660f848b981612265fa848797be0f5e5e683cf976e0f365d1824f846a2e3a122cb37041108d61dd83cd049e09145ac8b3504690f361e68b8287772c7c1d4caf3161107c654381f085132a140f84231851208c41e78e08846308c4708428985120ea41e78e06875308c47074329865237241d48dbe86530ca46e943b38766371c1d48dbc87670ca46e84399873237141d48dba87330ca46e7428185020bfc6b04281862635b2138c27105fe357a138c3131ad509be13782ff1ab509be1898d6684bb097413783cb191509be1e98c9884bb0f44653425584aa09741e58c8884bb0f4c64b425587a23292124c24904aa0f2c643425587a63252124c3d11945091e123824907963212124c3d31925091e1e88ca0840b08141238233189d091e1ea8c5c847b0a0411e8233189908f61ea8c5a845709c41158233189508ae1ea8c58844f09bc11382331891089e1ea8c56844b089412e80a316ba0922112c3cd170d08261048255048e08f45ad4209879a2e120f8c22b077607c41138209044a0f5a1cbc52512ed0b166a682c51a95) (q (ReplayFast.packedGroup 6 0x195c6ce46fd9182260a37dc9770b3623f422c81110c6e0ffa2cec59d12ed128e24f84a3032905b60b68169131d1bce226823e8dc726442fa890308f51ac64c08407147210ca350ca19112d1a365c6849d177a2efc0b78b9f091919c609281be83ab07544ba452393021d5c15b450f9a5e34c41ed8d130a790b963d882e48a0f260c29d88c308850cc63468330899b260414e81bf0d4210c2263ccdd049a12820c5c4cd098e301c6048bff17e627645f84101887a040422041838316060a06dc9731636036c06b43978a460e5c290856902910a06140850e87ab0a0428343d387aa0f4a112c225178117760518bc28a1f19c428742ff8ce2361212ec2ff1a56350212ac2550bba097465e467384aa32e2321c255196d0bfe17f867284e3351413841af92ee190c0d789708d2f024c358409181221a5a36fc09510620d8c0ee845c8d7f25c4077809d01a10c1609b86a5060a285c228462f812618ba108c2111305179e35f85e68bf31b2c2fc45578aae25ea36ec599089e1532364c3ad1219107e3a9841e885f1cc41b9873b085d195e192865680131ff4004422383ba088a24ec4bd0939039e2c980e68cb319644bc46c78b360fda197c32f13011b166a182708d2b158c41283928c5f023c39f86a70d6111a64ba84690c5d07163ec81c488d31a8c23445eb85d20bac0c941d392ee1a541ff40e7889e17aa054c0a903a625c2072c97301ca26ac07342c5858a141a359c35513051abe35786b3131d1af60fa8235067a05bc5cf428b851626041ed897e8d771f444bf46b992e603944d683188d6f34bc35ac6731a7e0bfa2d0c5a30b420652145cd27051634a207bc01f003a2ccc59880ff01ee25c424989728d67334c12c8cd48d630dac342845c8d5f335466982568a83334c4f58cd484df150413746ad8eaa2602355c4a9094e0cfa2dec7f50b7918ce4bd86450c6610ea34ec6c3069a225a155c6a905551a6607a850d12e10eb61d689768b3f164c236859e842323041084497892e112c2c985ea819f033c4b84697851e16b234aca1f06e9016e02d81bc8d2725e45f883dd17f63042299c971160e14ca2dcc6710b7106a63fa8980834306a40d0898e85c70b8c4bc45ff8e9e1d4c0ca45eb8ea611b411f422f982e08bc5f88bfa8bd317fc2f581be820f301c3088c08813f17a423981070681027604e809f0325195e1918983037a21d432b46919a66368c6a18d9304e21a2e3388d8288ab11540df46878952129c0ca46838112101a33fc7f5080d19f64bf827b136609d2105c64b041514a631b8459088101fe03f85288cf7166c47e88f28b4b169448e88f28cf3166c4bb4657800606fa328c6a708b906ce4ba8047036605920b1c8fb11e505864ba81611356058a31dc6a1068118d640a891b11e513ee40a84fa8c2f04440a445838c6a18ec0a3402d841e00b406f44fb92360b5c47944a1997e337466f822919560f4220fc4a10b0500ce2108033083d0da627d836881e70514024814681e303c4079898e8b67017c0de4307930a0e9c183453381ae091413c8b1a885f07240df43df83ba195c22e433192fe0cc421742898512185a0f6c3df174225d45c6816f03da2ea45de4505851216ca162c2c50a0909be32882c504dd0c4e144831285ff0b1417f44bd87be12f21ebc5dd0a650f4e2ee83d283e30f7c0f883d7184d09562ee825489af177426b422587be089233bc3df03d900de0f883df006d028e1ef80a2848f0f7c2ee81f1048d089e0f885dd07be089a119c1f107be177411944b587be07c425a43cf87be07c41e7448b83e217741ef848a879707c41ef85dd079633ba248c1f107be1242243c3df03e2121a33ac1f107be0f5c610423587be07c411a41f587be07c40fa424587be07c412240d787be07c406b422b8ca2177414482c504550f361ef81f1079a2ff2262c00b0989130e00584c289130f7c2ee81f109110ece14483b285db0a2417644bb851212ea1ccc2890731143e328850e8a0f19442834271858a09c2140c2c51a920a02339c6511ae919c63288d768cdf125424c8194883b1f9420e466d845e2f6c5f2466b913222744c846118c2218340df4669930606fc2ad869f05f5033e06889a3019d179e35285e68ccf25cc05080e48ccb334c1d58cd48cc7106c467871480ff01fc4bb465f83fa08040c9450388ce0d02249cb330a062cc206dcaef15e2036c24989708cbb26040df869902b1196e3fa87c88c1f0a246ca860f0a2e12ec1cc863d839e12e4181863c8cb311c450f820a8caf1afc36281948ca70f144c2894f12f5130644f889680170f7c260800b02de2e7a005c225001519466b785631ae10f7e5aa811116ad0a261ef898283e30a2401f81f08c7f0b344b8463d9c0208c22c8c59112fd169e48e882511e5140633d869b08b909e659980f51661053e2d389788273053c09c843083d707ac22c827889ff13fc280899086632814198435992e606fc209835888d307544ba42f188d20bc20c0c98311720604228462f9192106c38a412587fe049423d42cd859a1f8c4bf461980be0a2c0de443f81c2037421f4077810601da004c919001103f620385c1086203f40df46179b2a145c2d9860f9b4a362c6c8460b8cfa1172303c25b043917fe60385ff181108266828d1b1a5d078e4bb8479142611ea06bc1e301ae0822302ccb3198d) (ReplayFast.packedGroup 6 0x202645683a90a85201e2a881648f4f15d43d381de900b1ad42dc4803867a12ca400c3d10e2e14da137c6c504dd1fee66e879f1a090bf617e88f28ef72f9c5f8869317f61dea3fbcd7f1a361ada3f9cc2507a51fbe19e8be717f51fb6582897112e62c6c24984b48fd7368c1cc863c8b6f16dc28247e785d6197a3f2c323064a06f2260c813118228742604447853a16fc0df82af145a1a2422345bd8e6216f20d5c1ab028d179e41385e68f8b260c35483a5054e1f12085c17902151b7621284088b2b23f42ca446b920e240c4c84469832a106e23586dc845b25cc4ba846908361ffc11647e3904a253c48d867a8d030f4429b46038d021942266c6d5130224943fa86a90b6a180c26647df8e621d1a0acc15908a11b1e4c288fd0d8d1f6e1b187908e5f261412f872e8fa7301c2fb8c088f971ff40f3435f86ca0d7a3d3c3630f4d1f1e2b2897a8f8b048c228469b8d36182a3e1c0890d61105618a8311075a1052309c3750c2618244c847258e4e1c92281c9810f5a140a3ddc5a30f751f062b2897a8f7f21d422347af942e1eba154c0d9055102ee48480ba8f7b1264337828f0a991e863d089828a970d8c2a547bb88da1bca2a5c685103a152a2a6c6850a950d5e22c8356889b1134235854c8f6b17dc0de47b19006100a26ac73d09a91ebe04d80b306550bc622682f08f4f1a14352845c827704ec3a347a386c6038406181df0d4a1c6a195c9830ab61144195869f0a6a06fa234c36308d11e8649282108f2b23f44bb44698ffe11a22fcc7410d4e17e23adc9830f2a06523a3c71b14021c7a35ec6bd13011d1639881be8d7b1aa435e45d38ba6173c22146bd93021ffc23789250d6114ce25c830289e31d1c299426384c61d1427845b98e8a16e2137c74504c609ba307c75b0e8e1af2144c745051117763a2860e8a0b1d14282453784c614da0f8c7470eb607c2279c26309e50c5e1318316806f1d1c01b42278eb61d1c11342338e8e1d6c11944b58e8e1d6c25a43cf8e8e1d6c1e7448b84c61d6c3a385dd09150f2e3a382630eb60f2a248c7470921121e3a3875b090d19d63a3875b0ce908d63a3875b0469035e3a380d684571d14131822a867b1d6c19e43cd8eb61d1c1e644c58eb61312005c75b00162f5c5f7448984c61d6c3a385dd0911073e3a281ce86071d14181479f84c633ca3cec75b17a91e6e3ad8bd28eff098c67a43578fba0d5a26ac6d50efd0f9e26884d50e290ce619c83e68f331ffc20985be8f2b0cfc29c84428f231ffc20b87148e0b0354382478f887e0a740df813d086d1e2e4c1892510261e2635484508f0f04641084393930a0e6c4eb83928f0b249c3584369891e0da42644783824a07ea09fc13f05a916c62f885b08e0b11ec24083ad0e09047e4c1877d06ea049c08f83c68f030c3420ac11107fd08de11b873b08291dfe3e889530936196a1acc973091e1ffc2c683588efb048409482fa848f1d6c1318747048e14dc3af83ca8c7b1d1425d863c8ef7304c5ee84b28edb14bc1e94145821a0d2c0a2405b8082008c02d4767869608723afc541197d1d164c089831bd2249c6f5426399d2098c67489810e8a33aa131c97f04c633aa261c75b17aa130a117cc01045d1d7615489ff052917de2fb81a712f115ce2b9813312e90b561ff82d508f5042e086810a8eb72f242ce8bca8cdb25e45f98bff0cd910664c283a704be0e4a183c9850786097c1834391811a106419b436f930a0dbc1c846d78d16364a368c6d10dae06523aac53107ad1d4e0ec83a706291d3e60381a5181103fe07b80ff0aa2043c0a441f58e8e25cc58e827903e91d260ca85ff08b90cde1b185e0843f0cdc10f8340848b1d1c12285328e8f2bbc0548af086272f9c5fd83128b3b16744bd473780fe0aa2399c64319950de64bf87dd08b20de2397c3a705ce0c1c4eb839a8e5b0afc05082ac8d9f1b2c367819486df27d41b747278b2e16640ca4245848a035c2498b1c878f0bec51883c6806b25c407780348e4b25ec31b83f28e47044423a472199a60dcc66a471d99c20edc6698cd507d232cc39881070e330f4c6088c248e2f334c2178cd48e2725c4165803b03b203cc065467184da131a11cc05504721c521f1c3e30ce11c46086830c807b09cc01e827a87a717741e943d78bba0f5a11ec5dd0479133e2ee84ce840b177410242478bba091a119c5dd04650f2e2ee83ca84571774115470f904a1c2e46088968b73362c4c182ff1b260a2428b8d7f0a0a35ec1aa8da2874b2604153821081a70e940e8403592e200d406944f1996633341db84e519ea13c468484f51a3e0b1469985110d8a16e42824401930a25443a884008bf7305411783dd0bf50e7e4bb839f090115164c0892508da1ac21f4ccd30e763352189cc1317b612ca176c983088628f422d426f8bba362c4c184af182230941e98cb3198e33746798d051a3634bc35a82ff1b26145c259853107ae0f4429b853d04de36046c88da507320bb40e785fd06060fa41898d9f1b420d546bd85448e13366c6ce88770dfd1c16088830c8b23026c059859088ab11544bf404b80960c52116c46b0459115622a81fa8d7306bc1ff433192fe1ea419845a7810a1ae22cac5950b4d1c0e1d683a70809177661981af1861028e2ee80a30e022ea2051c0a317811c065d98bb5174227545cf46ff9b36)))) (q (q (ReplayFast.packedGroup 6 0xf1410081fd13ca06441358d1101c210343d040e197e60c4c615823d0c8603844c186a90f22106c1f3845d0aea0652070c973163a03843be87c50cae1c12070cbdb096625c431b845913061f8c4068cbf09aa2c140f8880d197e098c070888284c7332c27289830fc6375c31b84591af6135469d8cab1b160f6c6d5884d19f60c5c60e883309ea309409a886707a6142c2e5826283e32ccc24181f107a609bc06e80c10bc109be6bd8d3b07b6332c2728cab19660edc3bf84f309ea0b145ed84b31bae362c6d5884d19f6219c1318d09183a02cc6cd8d9d1a3e041c1928d3304dd06464b8863708b20d2c4c186a912f224943d085350a72174c228832d07de120c0bb80b90fb200fc45685e10dc6087445887310756064428e832510f1195e437836e84df199413745d38c6e11641a589830d5224943d0859f0a6a14e422887a302ee0a7445688b30a3e07bc23a852d8ba615e4212c7f10f4910362ec8830881325c44bd863708b21bf4101880d0f4e0d2c11d898113061aa4438886b0aea15cc2bb820103fa279419683450c1a077c34d865107ce14b42bb857512e218dc22c880d06961e8c16a89070ee214a401f82190812103421288b5115a20bc1f0452d87de120c3b8803f023e0ffc10e81110c2e08840b3852d0756103443d85e087cf25c431b898307ce20ca306c63708b2070c3dd819302f21832196c9710c6e11641a589830d5225e432b87a1065a21cc1f781770ca21f843b888ad07fe22cc28f81ee87cf25c435487ff0e8e0f9c3238655055605fc1f784e10fb21f843b18991122a1e9232bc63708b2260c3548979124a1e842cf832d10e614d43d181770d3606fc16a85090a16053c483864d0dc518364bc834b13061aa40e185ad0a76022444087e70336105438285f70c1a195a3d3c7a712ed22064c183c708a2249c1bf48739306249443947a792f626044b8898310d61bf44408203101a065c2cc87a687970ee408383ca90d3375c434419793061aa431b84590c5e077c08bc9790386045c0bc865e822f25e448481c3083616b432f89730112045c0da81970b760a9c41d84509107030c2f0412f825e04b40c9419f8cea0f5a0cdc19b033e04641d248819306167c3d3487f8c5e077a43ec983124a0f1c22885390d4e19ba43dc0c1043120164028d9a865b260c492859f065a1142439c7bb0eb521c62b6897a90df05ec2f5486d983a1fca2fec5fd1c02194c118484192f22494324884084d709ac4364031832e00c40ce486d84d217ac334486b92f615b44ba453b88c216b20eac97512f22494324853b03aa19623b6cc110ed921361a5825f109a0bac2f583f102f60d7c1b787c505390e8e1d1831286bf07cc1af836e90d3348469986c5050216e435a8d2f0c9f344468d422d92ea25cc327822c82b31f140ac48679b162084670877f1a12347c69986c5050216e435a8d2f1a3634143cf8cdd198e32cc1e9852f180e30242fb86ff0a2214146d18d930d1635ec484884907fd14a6294897090c70e9c132839290bf1b0c2f0485d8a722162411c7f50b691f6e35487da898f2c144b888230e9e131a42dc0bf0329214e6858d0710a518ee49285b1053a18ea2dbc5110b6d216636786030329215e2f58392909b26141d38393109a0c3242ac33d095d214e68f82179a3634cc10b484f97b619d2426c10d04c9212e1b281f283ab11b40ea45079306249435388270a0d210629d86588297052c4d18148906b07b43cd469f8d1a1e6a320ccdf0f3d176e247864b1031143642488351019131e66e84c70cca0f5c2ed8530883b2f6c4bb8537048e334c66a83e90e62041a1d1c69f1821094612881bc869324f4451864108390c561e5853716662cc407b8cd319aa1434217430f862a272418742c78a8212ca0e8c34907460b1c0d681d0907f0bac2f2406781de05ac0334839875a0e9c09f4833943a10ea418ca1d10311b1e4c2894f0d8d029e05387eb820606fa371c6e312ed1a7e1ee8bf28743366c6ce8327064a0c8c1d0413b93061a7c09d84508fbf1a7c3ef47b5834a1ed2334c12d021515a640987a68aab06d406f43d987ae068429843558bb60ee204dc0b5013602cc334430586460c520d3c3d70a62301c6048107034e06941ec41ab9b26177428b8d7f1af60d543f541458d8a1a2c2ee412792ee163c4c1849f09460cfc352869b0e8e117439d83050b62120430b81270ad103ce4b8834b03fa00ec1018573143a0b0c3258555028a03cc32f80a50196070c3a386a503bd05a60b481aa905b0bfc6c945cb9b363674439817713210b464168983087615dc0ef85cb0b8e0cfc168482f80aa086a416c4950de6172421d473599a61cd466a482b8bd6106201ac03b069600d416581e50ea61d9c019810f00ba06f2188c31113ea0c2a411cb8d0ce2208c1eb80b1016614c41dc860f0965208e5c6867119ba0f5c6698cd50a6210bc25980f70c1d20866698cd507d21d12338ccab0ce10aa61548440901f21dc32b4541971a25d45d0816f101d12863cf854109411fde3fb85dc8277055409d481f985208f240cc58f0c6e10ea408cbbd0f35168666e879e85e319dc051879d17d619b411785a117ce0bc4407c48d06790bc606b84f105e22c72406ca1d112d130636184c0900b1f946ce42178d8a34bc402421599a6199410a821702ce0522405c33d17cd) (ReplayFast.packedGroup 6 0x1e745f5818b045e133c26b8c29047a190c66584e512ee1c743bf84f313061aa4688819707ae14c4259854101b606d427183ed086a0eac3b5811e822f13c416381a480e325cc58e82790142035c2a08313096630941e98cb300de2c1c33a83d70ce20f443cf841d1a16341c27b8d211a660f540f381d106de21a403883af1a7603c43fa829b0472038a039c073037d03ce5ed8cab0cea0f5c33883d10f3e10740c8406f92e60284100826b0dfa15cc4c189770fc6375c65f8dab09aa116469d806f06be0dbc0f9876f0ec61dac3e2836503f601ce39d85b480c325ec50e898112f6036401d86fd10d621c411d80f317e6080c406834d058608746558b8d0cee028c261879d03da1e6c5f5818b17b62f9411784cf09ae3074614823d0c8632fc66584e512ee2fec38e877f09e6260c3f18dd7174205bc6c583db1b5615cc08b8d7b04ba21ac0798979130225ec06c803b0dfa21c411d8bf3040620341a68201058608742b9811704d635ec03481fd19562e3433b80a309861e740f6879b17d6062c5ed8be5045e133c26b8c1d185208f43218cbf199613944bb8bfb0e3a1dfc27989830fc6375c6d584d508b218dc69d83450c1a077c34d865100c210ec4bb89830d521ffc3a386550aae08e41f683ab023e240c483846280c325cc58e80a101ae150418984b3184a0f4c659806f03a207cc688807300c20f640cb425d960e13c42a08313096630941e98cb3034a25cc58e82790cea0f5c33883d10f3e10746858d0709ee348469983d503ce344468d8d2f04e21a2c2dc8d930d6a145c69d85050fea368c15585b50192096c1d0425182f205ec32f41e79b560a8469d86c50d1617746bf86b51a5e344468d41a58ae620341a6898312ee1f8c6eb8cbf0d5232ac6c583db1b561ffc3a3841b0fbe1cec12d81df020e0e84328853107ae19c41e8879f1a1613dc0d08d111a3e34cc1ea85110a0a368c6c9868b0d8a09c469d8d2f0f92346c3b985468343260c3548d8b07b636ac150829f1a760b1428883b3039e17f418184b90732368c6c9868b0d8a34cc6908d051a0e33ec29b87790eee1c4c10a81af023d01be4bb845900d2307403783bf1a22065c1eb8531180e302408381a1034a17dc0018250832f260c3548cab07b619c41e8879f1a1613dc1628d1f1a661b1434585dd1afe1ad46978d1b1a0a341c67d85370eee047c10a41178dfa20341a6897912ee0b0c4c186a9032e21fc20d844f0b5a14ec08b8973011206bc2c180a1036a00cc0ab842f01be07161b285b481e732ac5c686770146130c3ce887103da1e6c5f5818b17b62f9411784cf09ae26044bd898312ee1f8c6eb80d9058608ec65f803b0d522e84435816f07b61bf46d589250f420f7429a845104de20341a68177043a0c546bd80f312a625044a483c504ba1e841a689830d5224942288177115a22cc28f81ef12ee116431b85d308ea17bc2fa857903ce118c0e2425d960e13c42a084af182230ac11e8643199613941e585df0bb20d041f3883281e71bf44c0897b01b200ec11d8977062a35ec137880d13061aa4492845102ee1e8429a83dd19562e3433b80a309861e7443881ed0f362fac0c58bdb17ca08bc26784d70fc6375c65f8ba110d605bc1ed8dab0ae615dc0f88651183a03cc4bb863708b2260c49286a910320b44319864d0baa11ec48189070ed610944c840f398522c1c27880f3047a15044b98b1d0c8612bc13c83cf19961c74608852f0a6213943bf83d307ae13cc659867107a21e7c68584f7042a14dc6838d211a660cb41ea825d17e2177c2ec8833056e0d0431886390f9509761ed84891a5e09c42dc86b504ba34ec24587f519f61dcc3e443e78c62079a1e5cd3b07ba32fc655898317e212cc29783d319660edc3bf84f3079625cc58e8279090e344428183d709ea208433883d1058a14dc3cf885287971d1c32587df0e76029a0e2c7f103890cb66d582a11a760b14362868b0bba35fc35a8d2f1a22346a10ac665021e085218ac2c304de20341a6821d13062494354862f03e2140c195873b08221782137c9830d521b6436981f1930624943ad80e188da16b206cc98113061aa4438886b12f61bf43d3834b04062034070859d12ee1f8c2cb858f12f2080413580d912820f140f840d999562e3433b80a309861e7443881ed0f362fac0c58b05048a15045f3822f099e135c070897b12ee163c4bc8bf3062630ac11e8643047632fc66584e517b612cc4c089830fc6375c257859904061e9c6bd897109aa34ec3548ba110d605bc6c583db0dfa36ac0ef8c1d0d361944612871d07a61dfc65984f3198e03644f2834b197e25c426a8d3b0d5232ac1ed8dab0ffe1d1c1558413020e14c41eb867107a21e7c68584f7058a09bc58289711a0a341c67d83150ee62c6c26983ee84df348469986c50d16364c28b83b3039e17f418184b90732368c13183a081b32c74263879f1a1613dc162826f12e225dc31b845917b62c146828d0719f61dcc3bb852907de047c06c83ca84df348469986c50d1634443fb42638072181a0f8c36f054e0e943e28451039605dc40440e181c225da0c8cd0b1a0e21a2070c6fd12f6080c40687a7069608ec6558b8d0cee028c261879d10e207b43cd8beb03162c14122854117ce08bc26784d712e226044c186a9174221ac0b787e308b218dc20489411292)) (q (ReplayFast.packedGroup 6 0x77a030c06112f61b1c4bb406190d605bc655897b130626041ed8b8d0cee028c3ce84c30dfa36ac4388ba103da1e6c5f5818b0d52018406c803b047632fc0378b0709e215045f3822f099e135c038894f12a625041e2862b0c3a375c69d8c1d058630a411e8643199613944bb8bdb095e1c743bf84f3040620341a6821d040202ec406834d17b625dc4c186a907b62e346d589250f4214d41ee8451182205dc41e8d7b115a0f2c45985d10a3e01ca05dc97917e609441898c2507a632cc05d87ff0e2a136413580db06dd02ee5f98973163a09e405d80f281b70a9c35840bb9a2213d2039c1ef090101c66558b8d0cee028c261879d10e207b43cd8beb031601bc278854117ce08bc26784d7160e25ec06c823b197e00ec0308ba110d605bc4c1898107b61bf46d582c30ae615d42bb86270c36188460e8c29047a190c66584e512ee2f6c3f184af1bae1c743bf84f3040620341a6821d00e2036401d86fd1302260c4bd806104760b0c43586270c3625dc101880d069a08742b986a90ad224242c0889d0386113c23d83ff0cbe20ec1cb86170f1611442da815302a225e44938921122a1fc40bc89910c120672038cd7b0176080437e880d069a260c4bb87e31bae2f6c65f803b01521aa40b78cab07b62e3449287a10a6a0f740938215182225cc58e8c2504f20f3c1e9853119660f5c33883d10f3e14dc6858d0709ee3484699832d07aa01c42ef826b0a061ac4266884a80e336ac0a780710fea16f403940bb92f22fcc1898c2507a632cc06d80a90d521fd4252829b0b6a08e44b9825301c606d405d40db9a76036c406834d130625dc3f18dd717b62c1c65f803b0d5205bc65583db171a36ac25187ff0e8e1f7c328871504a61cec12d84dd01fe041c1d08b1b044e08cc12386710f3e342c68384f7034221a206dc973163a09e433a8d1107ae13d433883d1058a03cc3cf841d1a16341c68f8d3303cd02ee1f6829280df25ec03080a91302260c354887110d61bf426a848f09320804037894112920f1431580db12f2045c40680bb032209ac0f9406f99562e3433b80a309861e7443881ed0f362fac0c5806112f6123c58e80d70a822f9c11784cf09ae03641618a0f092a08ec65f803b10d6260c4c085691af615d40ef876706c6307434d865112ee2f6c61484af047a190c66584e50e3a1dfc279806f12f6018424a898301b215d41b18bdb12ee26040ef8651183a189c438848f163a035c2a084b7141e1aa449287a107ba065c1eb853109662fc42ef85d108f61dac1a04197930232ac5c686770146130c3ce887103da1e6c5f5818b00c225ec2478b1d01ae15045f3822f099e135c4c180d9183a30a411e8643047632fc66584e510d61bf424a856912ee2f6c257871d0efe13cc2b983dd182230941e98cb30fc6375c2ba836303be19446bd84d51a7612dc5078dab1a22065a037c97917e60c4c2598c2507a632cc128806e81b325ec03080a91302260c354887110d61bf44b884d5091e126406c894112920f1431580db12f2045c40680bb032206940f940d9930225ec4c189770fc6375c4388b05048a15040f6879b17ce2f6c257897108b232ac5c686770146130c3ce8beb031608bc26784d700c2123c58e84d51a76283c24a8ba110d605bc1ed86fd1b5603645f98313096630ac11e8643043625ec0308971092a1b4c0ef421b90fe189c0ef8d7b183a1a6c3288c2507a632cc1db8ccd0efe13942798d1109ea0b1410d853106aa19d210dc3d70ce21e7c6858d1f1a661b1434585dd1afe1ad46978d1b1a0a341c67d87770476049465f83b907a210720d2c26b040106461a6897306ca0b642da871502fe015406488ad043610ac45b40bb92ee116450780bb0f79045e24a857506c5036e4bb8459141e126424a89830d5224943d0887d00d21d6c1b1862f0ca220341a68177115a22cc28f81ef03a612043b5852c817702ec4bb40d9930625dc3f18dd708b22f6c2478b1d09aa34ec5078499092a1aa465583db171a36ac49287a10b1e21f429a806907ba1d6c1b18c110c5e1a6c4068c2b1af60ee41a68177047a0f3c60e86430a5e14c41e983d7196619c41db8ccd0f3e1dfc2728d0b09e613dc16280710ba211ec240890702220884456852b116d01c669d8bf1048e341c6908d330d8a1a2c2ee8d7f0d6a34bc6888d1a80d3260c29c87a080c321ac4bd898313021bf406c803b04760b0c4bb87e300c216742cc85970b1e0d8c4bc880d069a0874100806912a60f14038858f12f216642cb83630b3a260c3f186a90ffe1d1c39d826b06de0a9c3e2846480e325cc050826b06be07cc1b787ad0f520d943e2807280d332ac5c686770146130c3ce887103da1e6c5f5818b17b62f9411784cf09ae21ac06c898112f625dc030858f12f23074614823d0c8608ec65f8ccb09ca2fcc5fd871d0efe13cc01d82c30dfa16642cb8363101a0d3410e8069040228842ce89830fc6375c3548ba102de0f6c6d5856903be35ec34d865104d601c437e857319562e3433b80a309861e740f6879b17d6062c5ed8be5045e133c26b8c1d185208f43218cbf199613944bb8bfb0e3a1dfc27989830d521ffc3a382ab04721cec0838c11184a0f4c6598117183a260c4bb87e31bae1bf46d584d508b234ec65581ed0f362f6c5f28bfb182230941e98cb30ffe2e3433b80a30986) (q (ReplayFast.packedGroup 6 0xfec294425588ae119c21c406380c6263a096c81d0259094e07a83668497035c246424399c20732120cd110a7908f6043842c8473168432083e907a2041c3aa42378666006a119c983124a1aa4176422b9a4234ca113c9230ae108962ba854b03bd088637d830c843712543dd421585b2082e13481f2840b133c12a41f5840a09520f8c4cf09ad07b610284d6839f073c12541e7839e09020eac77f09e507463bf8d0a839b1dfc68441a1844a1e72051c0a30f39065e615823c83232efc3cd41578f1e25fa0a9c82b130905464318984829320644bd4143906225ea096c73f0a99049e05a8590822f023c34b410b81261b7a07fc093012a0f7a07cc5db12f503ce175866881b70efc0e840d9906625ea065c35712fd02ee3ae897080e30f1c4c1404f8222088200dc97b0aee006a01ac7e5062100ce42783d68037006c4c0898312f600cc02780350ada25d42b981c30fce042c32f405d863a0c7c1494035806a25da027c33f00b900d64c1898112f2249437e897b003601c42c7804f0d861aa42f3875b01f202bc01a8941129218940a7865908e60abc11d85b50bc21fc42bc889b101a214406c8446806b2fc45c686770146130c4bc83dd09961e7458e80d70d1a1e6c5f58bff182a133c4c0898312f602ec2a0877b185608f412a801b04522e8401a897304f201c42f381d502de125458384b50a5e0f4c33984ed09821f8c6eb80cb07b636ac0fb8cbf199633843bf84f317b6307413c84b51af634ec29883d7196a331c66e879f1a1613dc16282330a6e341c6908d330d8a1a2c2ee8d7f0d6a34bc6888d1a81b303140e640d1867e2162027c979124a127c027833f10b9032e35584a9094e15d442c407192ee25ec50e80708123097c396407180e226044bd801b006a1bf406580f300e2006c4c0897b13061f8c4c286fd0d861aa42f3857501a200d44b980a10ada032c4ba81b50aee077c39381c3012203642b1866901b60a62079c577171a19dc05184c30f3a1b0c4c186a90bce15d40688b1d01ae1a343cd8beb03161f8c4b980a101e6307410281b504f202f465f822907b60654393853b012207c40448bf30cda01cc6148729047a0c9c12a84ef01fe0f4c61283130a82183c3928b0681ff25cc0da80a11a7632fc6eb8985130613046bd82291b1636ac3398ccb19c21dfc2798d1109ea0b1428885051b46364c34586c51a66347c6848cfb04be0e9c06c8563072503ce2b6897481b702244b980a1009a064c0fe40d993061b0c0448073101a1bba068c79108d1032e4c0801b13061bf44bd85e70d5225e42c781f10116077a038c243130225ec4c1801b00e200d205ec7cf0cb501c62f381df0ada25d42cc841b06c2022c03840bb92f2168c236864905c502de29c804e80e3024420d808908da25cc0388978806726144a785f900660db2038c2d90aa9018612f82bf0b5d01762ba857710b100d600d897b130626044b88035092a126419f857510b100d64bd801b1306179c01a805d12ed00d64c0897b0036260c26086a912e21f7403080350ac620944c2897708b214a41f783fd07f620e419f830f0de614ec038897708b2260c35486c30dfa049443b806f1206241c22d89210f2e20cc09a82d30b6a08ea038c29d055e06fc34487be80df04842d44035930225ec4c180351236253c3ca88f2806b006c37e86c312f620341a680611302260c26089710bce1aa43ee898512ee14a437a86ed03be25c43ee89770a520ff422c89830de6113429d808912e601bc17482eb006a0fc403981bb106501be4c184150e0a1df414e87bf037d01864bd89710c6e25da02ec9710fba14a41fd8726809f25e4237820a806b25c40e186f3011225cc16c82e905d617ac1f8804f01be06ec41940338b56077a00dc97b130626041ed8b8d0cee028c3ce84c30dfa36ac655886b02de01842b18813104a20a44138d7b130a375c4bb8bdb17d2062c354806f007608ec1018cbf017602a433786ab09462c1c27881f50d1a0b0c19e879b0ece2f9c11784cf09ae006c4b9820100760b0c41289850ac619a4128826b036a197c0e18075010e0cfc03980bd00e21c5405b83650ccd006e4bc8693003624942c78c2b078a189430e823d029e040c321882109de01741e5833f17420e4411b8744803732ac5c686770146130c3ce8061130620944c28bdb17d2062c413897b105202ec33784f10d1a1e6c435816f00de2c1c25181f5067a2f9c11784cf09ae204c01d86ab05861d9c4b98d3b01520d2c11d8cbf040625dc6eb85631b1626041ed86fd1b5625e45f886930b1e0f74615823d0c86332c27280cb09e21a343cd8be7095e0b0c054803b171a19dc051879d17d235ec65584c3035e00cc01a801b00e2307467d880519aa08aa065c05d067e02f42f0873b0e6216c4382807f08ae0344076842e80bb25dc4bc858f1306249401d82c30ece05bc5c681f5067a0d2c4b980a904761aa45ed8d7b07b6070c22780f90cbe105442080af025a043402e8ba102920f2c0b3815302ae0a64149820e817726044bd886b00c2260c412898512ee209c2b186fd017619a432f81c303bd02ee4c186a912f2163c2bb81f080e717842da805506ca037a038c76704a60d2c01980cb0aa2043c0a1406f9306018441289850ac621ac4c0897b1052209c4b8806f12f219a432f81c303bd01be4bb866f0b3e) (ReplayFast.packedGroup 6 0x136438a45a5821a052a1b0c94f06c219ec4bb429389d60a4a2aac45d10861692287c8c10885128619286fd00d5118e29f850e8443246c4c0411783be1c3c08b810b069a08821f3c09505ae0f9a120ccfd0a7e090222bc971014a118a21cc5550e29038e22b85f30f5a10e2011c4a10b410086010802301c50a0e36a86ad04be1aec3e4427f81561a0c21641e9875a0e9c0f4416d868e26020aec28304fe05b207bcb33166203dc34c871682b705740ad42ed919619544a582ec888f1a2c22345d38daa1c2a1f5c975173e0fac2c345cb889e207a2adc55b1305160e0da85828117023c04581de8ad715e42b58226839307240f045478a8e349a2e2c9810d5219fa276c81502c5139627284ed0ebe332a2decbdb089d153636189830d520f1c2a645b984360342246c2450919098631b8459121209822d5c59d078a10ea2d4c3bf0782263a160c2df06c60b02105c2010415169e36185be8b47126c0a44591816e17fa2c3cba91021160e349886c8ae3375c1c68dd48ad719342bc4461930611844c0445b92361d0447942c18ffe0b04204444986961c4432f426d93061124520845a847309b411c453997fe305211cc539047115a622c84c88ab7156c035455d91821b5440645538222154a0a3c03902d6051a2aac0c90e3d1536492821b0eb5152e4908655117e1ec2133c2671309151e23f8d288a83112c220441f8896107a15cc3a70fca0c1415c810f03790c160eb83048a7715944bd442192e206bc01d84208a731d7c2d044018802260a29bccc70a0b16842828cd4895f2f6c4bb8bfb095e2fcc1e5c3cb0a8110163e98404888f364c28984468a63014448d836e880b0f74083897900061d3c0de42558b620a7412a81be878f209c20240f188ce1eb43d2406b878e260a02ec05d01e1018e03580628a5f0654351874884cf206c133431d863a2602296c3f500060782133c8fb04cd14ae15f84648a4301e4040842c842b260c46082148a3b07dc155450b811e022c0ef45058b4208e43988cd285cb119c17287a489e7341424544f18d6a09061208d30825b1b4c096446592e20a4c23281bc807f0a5401f44eb821e059c0a544e3930a0b5c1b640519306249c4c0404380a2010c18541a183422ecc0518677171a274c5da44d792fe0aec3f444cf869a22b2255c0a90955086601f8218899b18ec4c042f181160bc21d1c56d12f508d611a83a28997077c4bd4333866625ea130c0b504c10f9e04983e685c70b8c4bb44a78116129a1efc08b03bd0b3e1ef89728253048c09440bd8e7a02f2069c2cf01a503863a180e0883715b44bd44058e7e180a1fbc7410fc50d6e37e835a84cf26142028a3b07ed07a60f4898480eb099c03a434991ee0d2210dc74304350b7e3a1841a8093012416f41e183c2349a1a1c08f012a261448d8342898f32ac37744c382fe076a25cc8b90ad511162a8814a85fb07e417e4161888a05820e4c1c907e90a4614884308227044c42d42bd857a0ad40b641018dda0abc374810083c334a414581e0896f25cc16c8053005912ce4bf82bf00f609ca253c8c10fb50e461c8897a86a725d40dd811906a6128e1fe815d939e057224fc981124a119c358407580f601d2248c9790af2163c1bc448b9a4213f416285110766073c29983991b46364c34586c50913193c69a448789060a5421e807f009209ca23fc7b30f7226421d1c3a30fe50cbe4c087f5065d11f6341831888e334c435a41638b36058a1efc1b507bd11a603f827288cb01f4067446380f6033a230c8fb0ea218d21fdc4bd12ea2e845d483fa889f2f943368c010bf511363fa86d50d521c521e6c3650ff20ab213ec1d904f90e8e12284bd175220445f383cd074625da223cda303cf0e640f3419f97e6067a164c973010e155211fc973163a09e424841e7897618f429983d903cd0586230823e80930b2431f4043808601240b04435930a25343a8836c88571b0c46084148803261448d8400884b0d9438a441d93021aa43c244158d521ffc38a40bd8d8202f2068c28f01a1103e02280430621012e025830c87fb06ec1fe42ed92421ec2094c12905da11fa163c817058d10364c089250a050f5e4c2859b11fa0f5a073c4a701cd1026147846880a30114028816087fb04642c3815a87f705bc40843f988e211f4512897887cf0ac432843df92e603b42d343d9878a253c4c243d787f2290c1fb42d185a225da1e9ccbf09de13ac6698cd507d2332c39886430bd20f4660881968797035c1228b1d01f22c1a1e3c451142e0bea05bc979124a02da1dbc6dd105d098604c852104c10d4e4bd835313021d0c39f81de872f0fc42ea884b0d6109764b8849904b90e46247814286f315744bc43618e9a1d2c0ef435f94720de21abcce103a90d563aa83dd12ed0d4e19a801a867b25dc25a833c868b08a4655433d87ba1d5219dc6f9112d05360a686170d710cce3378142865b025c1a9423180fe074a0e7c1cf04610c762078a2d068106b60d68976862b0eb447e839286271aa43ff86628613129419d42719a5e09c2181c673199501d60bd8074835b116431b812481a706b406942ed94160c22171c58f0b621202168c4590c6e074a163c6850ca109862c785b10b8908564c1891b0f11079e0f38260801f0fc40078214854f185c1ff409b93061ebc04d426f8d261fca12ec9710fba))))) (q (q (q (ReplayFast.packedGroup 6 0x237c47088fb01fe0c3a188c04101c9091e24688030eaa32fc34080f7048d05c60b8834084d31f5418d425b89462602120c4630481094e1ab81b103a909160c883eb1719073612181cd03631d7c663419d88e60ff41fc419986c61a82034c56300d10646122881103221c04246415d8042260a0adc021130505360ad8974822b2f6c08a897681c725dc2c783e504a6038a08ac71907be0f745f9880280ef0d2c0a640578042260a022c15d0aa100d60d78552804325ec010865f040209a424e81c3130209240ef402193020d2c01d82c308ba087425080db0cbe0804134849d03ee230412881fd014a01dc0e182030d5215dc19f80210d520d2c3a3831306e6096c12b825912ea043c08a83110fca015c18f847d00d606c40ce402180420d9414c89770e3e0fdc1b9825b06de043c01a847c80431aa41a588c112e6008404384a706e6043c18887e500ae011423e806b0331129e4b988c100e606d42b6897489471fd407e445d8cbe0804134849d0386117441381de88bb070c10181dd0aea15dc0ef86a508ba0a3c4c044a18cbe0804134849d0386077c0968980893b25fc0ec83a7096511f6028845088b7186413a44579a3e13f416284891a36122c3628d9b1b3a06ac43b86b50a5a34ba17fc16f102106ae17f81aa889305bc401435f879a19b2190c9810ffe1ac2186c753009616ca15acbfb07a1035e06b881103221c041254121824207da065c0cb12fd048609082b481971a3c484835f01950bf6158838b02172c740858b06856b307418682b5079e2f6c26282fc856b19dc5c682b517410c361e583cd03160c3209bc1370641073667181cc83a3338c0e841d599c60752215cce103a1108633984e487f719cc66643f38c8613921f3c6431999065e609819687bf304c3f941a183422fa21e7c1a117d5002e0d0800a8147028c5f443cd81462faa1e5c0a300150f1e3078be6848b091424e438b848a12f206bc0d709390bc62f884cc8127024c17843878026115a1bbc6d10a5d003600689808523209c14843718b4625ea1b4c63708410ce619c897281c7119c07142c79292152a124c6cb078d088e04684a6811f023c1ef41638e7e0b1a070c59301c10486124812102c632ac11183fb0abe1a7a124cb1d01ae0fec2af869e844718a44c08983048a2c1c247863701ae2c6c06c84e9085507d63fc85ff0f9104861118b07048a04841fd82490d3d04861118b07048a12f40518beb183a04840fa881f17b6113a1b0c45306d10c6e360865a8447088c2478b1d01ae12f40518c1d063615841fd812117d607d42de881e8637106c1104223983a18dc1118361163a035c25e80a30636163c1f9853b04410d8660e80f90636028c0d086771742157c5c6431b82420c6a111c53b0ada20d2110cba1034220d40908c1d03ea207c11083cb04450d563ac859e85fb062c17e431b83ea088440f430d83ea2f6c2e542fd8b9607d2110cbeb0cd9058e1108b8d0cee028c0b18c1d03d9088611081a117420ad62af897a8563035c25e422397d62f9c1174221983a058c0f641b392f22fc41ee853882c7002c0c58bdb17d104860058beb031500de4b98b1d04f200da08bc97b0217192c1c8409f8e822602036c56712e901861e7806080c732fc663802280a725cc16c8052801b1eb407d831c80130dcc3b340078152088400689710936125424c81f70aea001c1c5838313020b5c35482b1042208544608363024603f41b281f2800f189c110800d12e2125424c82b10c5a26042ba82d711e60eb40ca862103ee1aa424d8a0f091e02a40ff88c10ada15941b1829112ea058c08b870f02660d340c4812107820efc19083650fe2001c08c8210800f25fc12f89810d52042c4bb88f306c61c3c0c4834d075a0c3c14880091182018c25c85010dca0bf419b800700aa01b415a831b042901b64ba897304f600f402f8551013e06d40b240638e2225fc12f830f12ea25cc15d865f04f609cc01e806d00be0094111855101ca00e40d980630ecd04864c086a9021623cc1d683630e1e0d3418681110e2225fc12f88c10a1e0aec105827306ca01fc07e812108e90c864c086a90e3e093c2e084c2863725d44b9831b06460c844c781b9005a201a148c6d30ca109fe3f2821484cb25d40dd8119094504a607985e4813f017c4c08979094206f4001809f08ce06fc4bc81290a6a09b2006c00d03fd04e603f872281fb10e407e400d929e260410185750e1e142c16b862704ca08844c08139104a00341b0897f03b21124175865e82c7253c4128981044215d428582d702c625da132c8450c69088e15c8214833f083c1b2847c8273253c4128679075a1c0c22d897e80c30d540cf400d801a25fc4c083f712ed014e4b980530591003610181ff001a004413283710386260411080a900c20dc44c0822302720fdc4bb41398386260409c84a904fe00340088265074e0774259427f87ce077a030c973094a018415f83cd1182077c35284d90a45088e05484a509be137403082aa827301d44bc894f04fe20941b881c313020884054806101220d940ef870f0d4a142c2da83e70eae155425581390dca088c25f84ac84ff01ec006801104ca0dc40e189810442126c247849912e6080c04881df0d4a0d941f38757052209fc0ee876f06ee12ca1b8c98112ee0fdc1b8838712fe12cc0ec44d989b6) (ReplayFast.packedGroup 6 0x1fd40d480bf0aca15d40ef836b0bfe0ddc0c186a30b020aec3e4832f03ba1f5c3e6847f0ad607aa013c49b12fe242439e87d104c20cc41ad8454804b00340ff8979004e00944a989810ac603cc4c185d3011615d442383770386197a014c1d9074e00f2013c98109aa25fa012c979001a254c24d81a9074e11841c9400d837600344bf81d9074e009c325897300d20aec12f820303ee07f413d803d075a04dc1a5830f0e22012c186805f0cbe0fc401c8029004a0a3410e413784be26042b182eb0f420fc44c185350baa285c15688c10d520d9421c816c80d3009c4c081370ac6260c3fa80690f42022c35485ff080d04de4a9834b0936009c325800d12fe0e9c0ec81bb00aa1c440d482bb05460a6c32f83ad004a037a013c00d12fe0e9c0ec8cfd1af607fc655858b174212841588ba905fe25e45f9835f004e0544006897f04be25e40138983130204dc0d682510a61054615d825f04f600f40fb8cbf143a260c4608bdb02de34ec6c585630b162e8400584a105622ea417f83cf031607c46d58d11130206ec02a80bf0aca15d40998c1d171a0fb440f824b07e60b3440183171966073429b8d0508ae375c2b8837d12360b5c109811906fe059418e82850aa104de02a82eb05d225cc3f383f105920a6a028c97f059601ec1d6402792f200344bf83a703fe260431b834b01e607940888027130600344bf825f00aa162c4c0800d12fe0d2c09981bb09361f041d38393123620940d6897302a205ac3c38164804f0aec12f820303ee094432f83ad07260e740e1802700fe253c028898303be0ab41ff87c70e1e23043ab829106ca23dc09b41ad8aea260405f85ff09ce138420f82b703bd05464bf83a703b213a40c18275061a0aec01e406f86060932006c1330019015e65981cc801b00344c0845903fe36ac2c58ba109420ac45d482ff079e18dc26a820100ae2fc40d9898307ee375c037825f02a232fc0fb415199f6162c5d0800b09420ac45d482ff079e062c65581f11a760f744c083db1af634445ed810d17ca13bc5fd831707a213d41628c1d001d01be4c089830d52003449284d50c9625cc037856305d20bac1cb87a080df26044c1800d07ee162c5d084a105622ea417f83cf0c6e116426a820100ae06cc5f881ff1b5601bc65f81f680df375c4c0858b1742002c25082b117520bfc1e7818b195607c469d864b12e60f741a583db1af634445ed810d17ca13bc5fd83d10e660d5c27a82c500de07641d3870507361c440fe85c9083a0fc4425406f995634ec4c083db183a003a02bc5d90b9a09ac3d08563062a11ea007cd8b19f635ec68889810e66090c68f8d33042e1b142d0868b198e16dc6598d9b1b3a1c641918875080900364c1856512f2260431b84d502a200341358200801b26043548979035a0ba42b189810d5223041fb897901e6162c02a84e904021f9c00783f1030615640e182c90406015c1b7853106ca15d431080bf03be120c1d2847d08720a3c006806f0cb906b64b984e1064214c4128415180aa18dc0dd858b130211644c184d51a760fdc6eb8bf302de12845d082b117520bfc2b28b8d0496202c5fd800b079e062c655835f03e225e407983ed06960f6c6bd81ff1b563444100826b02a20c5467d8bdb07fe06b440181110cca065c2a783f3062e13d416283e3197e07da255c31507260e9c3c143e399f6362c6bd8d1113021ccc1218d1f1a66085c36285a10d16331c2db8cb3100a1f4c3b6419991820662086ccd319aa1cd41f487310e7204341f14385870a16d2254c36505b216d44c144a78e7e0a42022c97f03b20e9c13d803d00890ff640583fc82db05b421944078baa175c20344a38ec20fba231c0c308c5128658e84e916350a9e01f82a688f323ec27d403f807600fa239c7d90dc511362ba821b051e0892207c2df01a1102e31085e703c5090668f8240880303cc01042198432013c28f840a813f253c04f8594830702e40c141cd87f607321b9c7dd06e50ede5ed880286bb063422642fb86060bea134c5ff04d10d6e06180c106e50bee28882430801060e06083b6823b260c25c889708860bec451818282370bac38840658696103c1d387530e22019408d811d06ba0d6a231c0c10529117630b8474889b1984242427b92fe07641d3827a888f0cec10c840b0406149c44b81890d910cee370833a876f0edc10c43ad92fe07641d38272827325fc1a581d9074e079409c827283d718dc13a81eb075a11ea1e9cdd7000e3752141c7fd0fe212420f1c1df0c3e1bca086c64d0c8a11aa049cd3b10260d2c655833f038620a4147882707b62e3433b83cb104a375c4c28d7b0ac615b44488975174220d46d5816f079a024c0c581f103ee197c65f80f3021a25e45f881e5043633ec583848d12ee2f6c60e82cd101610241ee88551006207c659830312e62c741e98253039a14dc12384f71a0a0b146908144806b25dc48480d503c600d423c41a983520a0a10bc97f19f60f6c682821688070f0c397424d84860932200cd1f0d22079a1fecbfb02290fe668f84f7048334cc16286c5088d05166bd82410a7e1ad469a8d7f02890fae2b1840087cf1a9421c42cd983a25d40b78835101612bc08a427584f619f413a897100fe0b3431b844087cb230422643df99660f9a1b9c6370ad10c7e1d38392863722fc49084028627)) (q (ReplayFast.packedGroup 6 0x41c27a82c50a22079c6d18d930d161b146998d1f039a32d41db8754809b009c4c0800d130618dc2b284c1026602fc31086a907820efc4f8897f074e260c2c581bb00aa0d2c0ec82bb0ea60eb409c827b0052011403f812b061a059400181470232031c05d84d1020a20bc407842906ba09b2018c803034d00161ec8981130615d4099862107120dec41282d7000900b62ba84e2804f07fc2ba80bf1302009c147800d0fba02b402685630d8618840dd8055130604dc460840f081625e44068973011203cc17483f101d2017c03986ed01ea14a2013c0550b1600343118621017e04cc2ba80ad009a009c4bf86c30ac6260413489830d52230440680310f420b842ec802d04760402018c0ad009a25e4018817b0fcd00c602a81bb0b162604688816f0c4604cc60e8dab001a188405f857504d22e842508565171a092c1588ba905fe0f3c405822f103e02b4026856312fe33f412f8027130613046bd897917e60fb45fd81150442108418b80310d86230440688a305d60ba4354836f0a620ec41d783a508fa0af409181cb0a9210a407f86550c8e139c270841303ee16d42df84330f6e0b4a07fc973105e0fc406484a9055900c66c589831bae34ec0b28119042214c40be8bdb180e200c3aa8cb5039a115c682806303ed009e2b1898105ae0e341be800586921b0c2b789810376260c10a84c11182246c16d88f3023223d40b280050c8a19341aa84cb0baa009c4c8400582d6048c08c80310396154413f8543000a146443c40ad930202fc311857509c6260a026c98101fe00344bf81830aea02fc1478621130604dc0c3840f081625e44b9808904d602b414b804c81ff26040068621017e15d412f80ff051e060c0c340ff801a03fc08941878fba0d6c22c89810c6e04dc2558978830726041fb89828227260c260841906960e9c12f81d905760eb410081fd0e22178a07fc9810aea02fc16b800d0d86188431189830982230448d882505b607a42b7869d11e60854091830501fe191432683550996175401381f881ff00342c581bb00aa04cc08c81650aa2071c0b581671302246c2ba80bf05ae188c41288f311ea07a4354825f0aca18dc0e585430a920eec1da8477009e060c23a807f0896044c10f831301fe116a0c1c97902561ed430a41719302153424c813681eb03d41b941518df214a209bc9831182260435481bb00aa192c492854d12e602e412e80a106e603d4107831906ca1f0a094c97307e2017a080c9790c9625cc45382e904be076415d86f906a604dc0f540538d8625cc1f88075010e037c0298101038900b62c5898513060ba42b1825f1302015413287a1042225e42988559040100561d0880508720d940164013802a004c32f4093872a06fa038c5a103a1012637480490e3d01a637f84f280bf014c094404b81a20a3c37940418d9a07d201fc985074e215a013c9810d4e05c42914025808209da006c981001a260c4c2894f06da20941a1875903bd00364c180251302009c05f844d12fe01540068025004e02fc2c58981089a04cc1e083bf13e206ec15d803f008a059201fc8c1023208ca013c00d004a15941ec89810b1606ec02a82a1004e01540dd858b13020034012856507820efc4f882bb03b200fc1d381d9069604643d08563104e1c440ef81c30cbd00fe0a680bf0aea04cc0b28045051e08da013c97f0436009c4c08925023202fc0498210804f053405f857503be0a3c14881dd046d00964c18025130200fc0128981004e04b40ef81c312f203cc32f4027930207fc00680250b160f041df89f103760154013403f92fe04b40ef81c312f203cc32f40278576204c46080450266059408c820300e220f4406402593061594310802719f634444c0897f07b625e42c584a117420ac45d482ff03fe00340128d3b1af60f6400583cf031632ac1af81f1183a207c1f9831709ea0b146d583f71bae2e341258bf302de0b3465981cd1a3e34cc362868b0bba35fc35a8d2f1a36341422c86a90c6e02fc2ba8093051e1004582803f09d2124c16f84090fda00cc1b1860b047100fe23189810b16060c41784830a5210a409a8661090a063c0c684310f521d9416a402792f200340798055004e0a7c14c80210cbe0b2450884d109ce138425183ef0ed20aca013c97903fe003415d83a703b20f041df89f101e60d2c46083d90c6e01541d6804500fe159414f82990042197c2ba81c30592284426884e709c2104c20b8133090e00fc15382ef067e11740c38446804b0a84006c981001a0094013897f043604b40ef403d896a1db2013c983004a080c12f82bb001a07fc4c086371026249446086a9101a009c22c890905a2035441d85c710c1009e1d6850d108a08c2012ca1d130200944bf800d12f204b40ef81c301e6197a012c9830b162e8400584a105622ea417f83cf031632ac1af81f1037626040ff800d12f205bc2b28b8d0496202c01383f3004a015440988c10d5202fc2ba8133059a11e41f68cb307f6094c0fb8cbf198e04cc2ba862112f234ec6d58981037618dc01e8459121204b414781e3040609444068881107616ea01eccab196634444c08cfd039a347c27e8cfd04be0aec1d3834b00520e4c39082f90b42153c68281e110d1009e5f98bfb076e065a012c00d03fe26042c5849b12a6009432586450c9a125c01384d50daa) (q (ReplayFast.packedGroup 6 0x32fc4c183f71bae0f6c5f98cfb006234ec10880270b121c1c5d08cd5175213bc17f831706be2f9427a881f17f60b1400781ff1b5501964c186a9118211440918210804f260c35486b111821c7c23184510422055409181bf01fa03ec14780b90529005631b80150b32125400280d8802b005403480150b1e0aec0188d3b1956260c002863704be009c1ec83c3083636ac60e814901f20bf42ba80bf0aca077c5d080a907a62c7419f8b8d106a08840fb816f0402092c1e68cbf101623041b1822f101a207c1f9873300c901a64c28983129e163c05f802d130101964c188c10d4a01ac0bb89810f4214d4034809b113a20ec41b80650186031421c87f10ffa15e40604069930614d44c089250d4a23045d08b1d171a092c41a816f101632fc0008cab1b1601546bd8093012e0fa421c835706ca02ec1378cb3198e1684215806908b2129c39f876f0eee0c742e7847a8183117c180406999fa00a403440bb81e60b240c940938a6a05dc417842307520ed426781ef031201940a084a704620eb2032c5b10125009e12f80150b1e0aec0188983000a019405484990b5e07cc19f898104060d9435489250b6a1e84460806b019214d40aa81bf029e09440134065802a00140a140279306260449286a911820e9c34a806b0f42048c0aa81bf093e119c0b6827a802b009c24c80bb004e260c24c833f03fe01941ec857503320d8c2478031015232ac03283d903fe15b44c188c1101a18dc2ba866f07a634444c0800112f225cc1008559130607dc46081ff026636ac0da8055002a03cc06480ac817726044c18985129e166c01640ad83260226043807280cb00c42478983015207dc46086db12f2097c12886370932001c10089810d5207cc1b285b50872097c4bc8973036a0dbc01f83a508fa021c216858902aa048c0cd807f105e184421385250396165c0848474804f260c01389850b36253c05f802d1301017e2ce80d8804f260c4bc8065017e15d40ef833f06c6009c06180c104be18dc1d381d901e6056c24340278c6e00142b283d90b0a08846558c1d171a19dc41a83cd0cda207c1f9813302de260c46083c3101a03642cd8dd7174236ac2d589810d5234444bc80311a760154079801512e62c6c50082c7049616341668cb307f6094c0138847107a160444e805f0521009e4c18327183a0f0c6d5898104be2fcc4bc8cab1b1635ec0fb829f0cbe008465f87ed198e14dc0e8848b015a009c38b406592f201942cd8403011100564bc80f3044230745c68677106a0f34336881f07e605bc0008ba113061aa412f8bf31a76362c0da820107e20fb40c981f700ea021c290842d197e2f6c582872100fe1ccc246835710060b346598cc70a6e074468f84fd015a122468d84570d8a35ec14081ab108a1ad408f8014815b34146838cfd0d021cfc3aa869b020d02264c080650b2e0d8c2cd859d12f207dc4c186a91182097c0028637074e14c420c86950422114417482eb0246020c1f8815b0cbe021c216807f08c6260c4c086a91182097c032859d074e1a5429884510b2e0d8c4bc81f70062166c20c82eb05d20014108812301060fc40f983650e3e055432f8087085a01fc0da819b02b616240e5854306520ed41d4880d02ee20f431b8611011215fc452857d052a11041ba81750eea135a044c4cf03de06241ba408392e604ec1ac4065800a18dc06c405f88a2013648a879309fe0ce2025c3b70ea900c624d80050c6e00c42cc80d8806300c426a89808063260c05f8575067e159436a834b12a6126c0ff81f70aba26043fa85ff06ee16d43e4813d02fe1f5c42381da804f01e4041842c800b187c002401b92fe1bdc15d81d908d2110200ac3f51a5d00164c08005004e0f6405f802d1305001601383c3000900364bf82bb008900160138981001a0f6460e83c1077e27c43618dab045234442c58ba109420ac45d482ff079e06ec31b80551306362c26086a90aea15944608d7b02de2e34110824b101608bc40f8621017e04cc1348d3b000a375c00d856305d20bac2b7880d1146005417582e91302003401381bb00aa103c025897301120fc406f8298802b33f4018864b0c8a19343d089730a8e046413285d907e20594137816b08420c5c27a82c5047632fc00a82fa8063162c5d084a105622ea417f83cf02de2e34125880b045e207c5f9803117f60454210403192f205bc2c58ba109422e3412582b117520bfc4058bf317f604540dd805507da158c69d83cf045e207c6bd898311821aa46c586c31b5608a44bf8cfd062e07dc65f83030486115c68285a1198e32cc26382bb075a011419d86f70b6a01fc0b284c90fe2046409a811c803701542c5800d004e260c460813309820f041df89f10376006c0b8804d001a260c26080271182006c0b8863713e21734018404d83ee25fc0ec82bb008a057c0328164806325fc15d8138803701542c5800d004e26041ec89830aea02fc0028dd70c4209a469d8c1d174212841588ba905fe0f3c0b78565171a092c405822f103e08842608d7b1b1636ac1148d11037625e45f980f317f60454210804d08b21f741ed835b081e0a3c068816103860c9c02f89731bae04cc0b78d7b1b1636ac2f28cbf06060d5c27a82c50a22079c6d18d930d161b146998d1f085616846638cb503b2006c5ed83bd0061017e67d8127062e) (ReplayFast.packedGroup 6 0x15446086d512f215d4409859d13021fd43548925104610e42ad8181029e19343228049124a1aa43fa8813011615742ff889d05c9002601d84eb03b20022018c97913061af44b889790586260c48485751182204c4b980a113021aa4492812d01c61e2c1958865018603142088031032a15140ff87f10e1a1ff403a4069869e034a026c971130601344bc80f3004101364c089830d522304409804d025a15d449281ff00d2030c062841100620a3c0ca846d0a8a0c743f8870d0ffa1eac03a4069809a260c4c0812d03be163c4c086a901c21d0c236862100d101d6335880c809b26044c1804d129e246c27687570eb2077a026c97112fe097c100804c80cf00ec16581d913c61d9a024c979124a204c09888c10656012419a404d92fe10641d3815305ee12ca024c9790b1e119c2f9819c806318c432285ef08bd00be4a98687017900564c180311302005401784950492077a018c015005e260c00286370aea036405f859901a22602017c981130600bc02483d9130a166c1b687590eae077a017c049002a260c1e184c10062189c018859b1bae163c2cc8005130601241ec89810786017c00a86c3118218dc2ba80bf0b0a15940ef833f04d212e44068133114601341e1897901e6260c460869d0d860004110859d13021aa4114897f074e097c02a83f1036a024c1f684d303ee1d1c39586ed0dd201d421e84c903260afc017807f04e6019c14c81d7037a0a4c040404d92e628042c681f7049e1e640268064810302140754031800a260c02483d913020f0c00a86c311821aa41148d7b0c6e15d460e8dab1a2233f46c5843b0aca00c4054848f093212541e9866f0b0a05bc0998b8d106a088469d8b1d067e2e8433b824b079a12e4406880b114608bc40f809312f2020c13789250842053c18b82af03ee32fc38f83030506090c0408975091e32fc0b7883517422c745c6824b101609bc5f8822907ba026c2d08cc7196a1d545ed880281372604124878d19fa3444694820881031e3468f86b51a5213f469982c50d8a06aa03cc97312fe020403c831104ed024e60e8b8d0cee20d41e6816f17422c74125880b045e207c00089731a760f0c4c188c1130235ec6d58d1119fa362c02a80f3036a0fb40fb8cbf09de0c5c0498973036a131c10080ac81271ccc12184571a0a168466382cd1965012602484950b32001431b80d8810725e449281028093012400a8983098207fa029c14f0fd5013e4a782668093013c313804f0b3626142c789790b3a25fc12f836f075e0ec42cb8015060e1b3c4c089830a62106417582e90ac6024c00286370d5223041088065101a04642c481cb0a9210a40fb808307e206d402480530e8e1e6409d86ed06c1014e17582e904be015402985eb025e07040b282bd01fd006e37c801a809f07fc0498981002a260c002809f0172026c4c18093000a18dc06c8499067e15d44bf89811306097c027853104a1013e31b8005002a260406c866f13062304361880d114e228c05480f30d52110c0328451009e0f9c1b2820a809f005431b800501b2123c2c48983000e126405480f3105e108c213851b076a149402781cb0ba202ec1ca81850d9102ee4c088c10b4e0d9410540b983ee260c4bc89250206053c15786c30b6a0d944bf825f017202a40f940b98c6e036204fc985129e20941a181de813726044c1809b01e6001431b82070252123c06c409b930a253c412834303bd024e04980150b2e126c4c08953011609a203ac08700ea134c39b842c8127126c002863701b100c624d89530aea02fc13440278b36261200ac01512fe260c013898507ee2602013c637004e1664002849501b1009e00a8cfb004e0f64049841b000a15941108cab183a0bf407c8b1d17422ea417f83cd02de2e34125880b045e207c1f98317130615d4199882712e6052424c897f013e375c1e18dab006234ec6c580551302344449283db051e1a9c28184f50f4211342538065023235ec0ee8821058a08dc0a685831966015c68f8d330d8a06ac35a8d2f1a3634142d08cc703ee32fa049c9790c6e009c2ba801512fe116467d80311a7601544c08d11012602a4247866f0002080405d8298812715d44c183f71bae0f6c4bc8c1d078636ac1ec8cab1b16015405f85850aca077c1478ba1171a20d4110812d094e05bc099867706be35ec0ee881f080208dc1f98b0508c606dc18b848d02d613d404683a100ae0902046cbf307f9009e4c18031002a009c460897f013e375c67d8d3b1956260468886bd124a0f6c3548b1d05620f2c0468507104e1b4c096873f174201946bd840d1752208417f83cd0316024c05481f7197e03f41b281f303fe36ac60e81ed09de0c5c27a82c5034a2fc40d9881f001e2fec5ed8be4812700140a1408d9306009c4c086a9124a2304002875b011a0cca034c981124a0d04178829d0a6a17b2013c979034a260c01389810d52230424c833f091e25cc00380a912f200544bf803103e60d9416c80690136000439f80930402156204dc0270aea19ba049c98313021aa4460836f0a620562034c4390405017e3fe831a804f26040138979130603cc010402792f2069400a897f004e04b40ef4027930618dc002805f0a6203642cb8363183a07dc013882703bd009e6bd8cab160a0e2c1e58bdb0146062c0f68637002a25fc22c8d110b2e)))) (q (q (ReplayFast.packedGroup 6 0x230435480090ea2246c412806504b50026001800912fe024c150400983fe260c00189530daa23042ba8dab13021aa43fa8973130a00340508cfd0aca2e3433b8099160e06441e68279163a007c1178063012e0814045831712f224940098d8b087205bc6bd8c1d0ada09bc5d08049006234142bb85ff00120e840e484f704560f54288805d039e014c1cc8da30dae09c46888d1a80fb260c4c08223000625e42c7846f124a16442e2400d8aca036c0dc800c804b25fc03e8025019d027e0b785868137014c0e740919b16145203dcd7f00f5022e65f84ef068a0fca040c68b0a2501ee3458d9480ef348469a406f9a3e13e2034cd1f1a69018e1e5818a80bb375c1d9405b9bae12ea029cdd70a6500b650e802c8097027c4bd4029805225fa023c2e707d500de04d897a806b01bc024401f83220f1a001c981000626144a7859b130620941b683430eb2077a001c00313060082007c979124a163c05b864b05be088c3ff88c10d520d8c19f828f081210e434d80a6800725e400189830d7a00d2001c00301e60572004c97301de011c0cf4003806a26044c183f71bae25e44928003183a05bc2c783dd17e207dc65f812119562c7415883db1a76004c6bd8bdb014606cc40f83f30e66003c1e283c31b5600dc31b84590aca2e3404d805d016609bc3aa8cb30046094c00f84f7058a005402589f111820d2c01d82c3074e07641018045043a178403d813304ae096413e800902d20a1c2d4404b99f6341469081450d020134025810d00a500de00783c31b560f140018cab12e607dc65f8c1d163a0ac45ed80a30366207c399812107e600d44c0898307ee375c46083db1a76004c6bd8b07006e01a417f8be504de32cc129801f09ee0b146c5806313e20f0c1e2834b00760b0c1d381d9002e080c022821d023607f403d838704fa1afc02d830d02ce043c2b185730d42052a007c00312e6307458e82b117b6028c0d9881f006a26044c183f71bae25e40fb812119560f6c69d801300ee02b40ff8dab001e2f942b2809a80ef25cc0018d11195607dc65f8c1d163a0ac405181b3103e1ccc09083f3006a26044c183f71bae25e41ed8d3b002635ec583803705fe2f941378cb304a613d41628069003e347c69986c50d1601dc354834b00760b0c0ec8091002e080c10e85b5093e10ba03bccfb1a0a346c69786b51afe0a246d581fe80d32c74158803705fe2f941378cb3198e26044bc89250b1e2fc42d08505009a012c03b85b10115003e6c58d7b1a220fcc67d831709ea0b145f88bfb197e09bc007806900320202001c00313060082031ccfb1a0a348469986c503561ad46978d111a350176057880a800725e41ee8bf1163a0ac44b98981006a0f6c69d80131af604840fb8cbf045213bc2b28b8d02de035c5ed8c1d079a113c5f2881f04de0c0c1ab80b30eaa32d4011801f09ee0b144c183f71bae02e41e183c11a2207dc3618dab006a26041fb8dd71182092410080130696036c16180a107b634ec6bd8d1f1a661b1434580631afe1ad46978d1b1a0a33ec6c58d930a2e079c6d18d9b1b3a0e3c02e887506460c941b380030222079405a85ea8007163c4c082e3073e000c2f0801508c902e61ed8d3b1a22347c69986c50d1602e412f8cfb1a0a346c69786b51afe0a246d581fe81731aa412480a103e60d942a281de816b070c0ef40b3900602be125841b174101160ec83a70696011203ac1d700e900d60098034815b260404880150555011608d865e806b25fc1d3825f069612740ec811b0cbd004e4c18981008a00844c08575015a004c16f83631302260c16f816303bd004e10181f7015a07fc4c18981015e194c4c081ff130625cc40988c1101a011444e803b05860d2c35480b5014225e42c780130e2a1ff43f88579006a01fc1b48849090102be40988c1101a227405a816312f224942c781df01c211b431080af00be053c2488283070902b61018981130602b40ff897f12f2163c237864b06f202cc033898303fe130205ac813113222e440640b3858e204c46087ff101a227406640ad840625fc05680b300cd02b64bf897303fe260c4098981008a230440688a1015a0efc1e0800c816707fc2608982815b26044c186a91182011400980910e29014618b84f6801b25fc12f834b00a200340fe865f025e169204dcb8d106a035c0c8864901362c7204fc24b0216123204dc391160d02461b287f50121004e00a8012813326044c1801507c9025e4bc8bf107ba0ad2049c98504be0c7a045c3c91741002e005818b17b60682040c04d074101de11f8448806703dc019407585ea0bcc222401f885606c40e84017803e007400b8971014214aa034c42100920c5c1fc40638bba0f14144405781ee0cf2024ccbf06060122027c2cb001100c65838191091a202c137897112f20f745f88973163a09e4018833d00c5008e65a8cc7004500860798020809b025c04c8820809702cc05a88208033005c00c87208093090c1a28056808b26142cd804e8063012c65a401383ee260c026801302f225c4010401392e200c44bf8049057e097c4c18979009a167400984131402192c4c086a9124a11bc041807504f5004e4b8897f00d22304409859d12e607fc04882030026203416e88a1007625fc15f825f075a1274022884500fe04bc03b4075868e10ca024c983009a) (q (ReplayFast.packedGroup 6 0xaaa009c9750ada25ea008c56d12f500264bd85770011002e00880ab041500260fb897b1302002c018816f008200cc6bd897112fe086c4c1833f022e2c744b983db19f6307469d8b05071615b42ba8565143a2e842dc828f06c600945c680370442012c655801f079a019c40f800909622ccc11a804900a20b1458e8ba102de2c145c6823512f626044c18d7b12fe0fdc5ed80611a22004a004c97b130200244c186a9118224944b8897f08b218dc00a80650e2a1c6c1f087f1087e055c0fd802f04a901060fb897112fe014c4c189810d5225ec005803102860014326864504360cfc2c786370aea188c1b183e10081014e4b8897f08b225ec31b82a907de260c4c086a91182002c0188143000a1934322821b067e163c2ba8623051e0d8c19b83e102ea11ac09f403392e225fc10d89830aea0d8c03e40318ada25d2005c00b03ed00765ed801c801725ec2bb897b130225fc00587430e7e077a005c97f00da0204041803300ae35ec4bd83d9010a2e8460e8d3b02de002c2ba897a801725ec4c18971092a0cfc0058b050716003c1af881f007a26044bf83f707b633ec0cc8b8d091a023400a8049006201441158d11058a014a02bc97b12e212541128980806725ec04183d9010a2e840058b050716003c1af8c1d103e00f4040806d1306230465f8bf3130225fc1fb83db19f634ec4b880330b2e1664393833f06c603440b18199195635ec5c6816f091a0234024860500a2005416282c1163a34440344033810625ec1ec80851742002c582838b001e0d7c60e881f007a02040368983118226044bf83f707b625c467d8d3b0c6e036429d8575000a2e34160816f091a2c74046804900a2022c67d898112fe0f6c0428ba100162c141c5800f06be307440f803d12e225ec1ec853b171a1234040816f011a0124028806d197e2fcc4c183f71a76032c6558605006608ac36282811b16015c35b8d111a35022e6bd82c5006208ac362800d0d6e344468d4069806601a2018cb05001e1234046897f130623041608b1d197e2fcc67d80330c0a32ac361803081070204036898112f615d44c188c112f2022c0e180ab06c6020a045c0f30cbd02162b6897a8107260c354897912e203cc1058365002a1c52040c97b0ada25d2036c97b130225c44b9848f130623040368081002a1052040c97312fe0b7c2ba836280db01b4116407d8aea058c0ca407b85aa04941ff82950af6086203bc4590eee074a01cc34b130625c4384880508a617cc01c816b028e06bc22e401f997e2c141c58191079a022c277881f01ee007a038c8491132184a037c07100de016c1628cfd0a220f6c03e405780ee35ec0064017960a123465f800f0fde1c643028b05002e015c3fd4033960a005c01987fa80d3170c029cd1b0d8a1adc006401399f6005c68d80690d8a003402980b10025003603d809100ba00340e74017997e005a029ccfb12fe1adc1968013997e004a006c053001a362c300405b80e21fec03a802700b501d6688807480b70b14362805a80f3170c03c4077905a145402e81cf00a61acc03b407d8b86017403cc6c500f2073a02dc6d70102016c03b809a80f31b5c03b8052801f0e2c04f800e801b3694006405b9b46016a03bcda3001901766d5805c80df0d5c037407583aa01ba00fc01f045d019e405822e804b0cfc01240558aca25ea027c57512f500f6102808a806b2c140c8848d10162fec121803501ee00f2023c6f10dd61102022c577089901064bb84590fc211ca004c949001100ee4b887dd02a100263fe800880631aa44bf825d12e21f7422c8637118215d412485e1054a0a3c06887270cde0d442d686e70f1a10da017c50908d500b62ba866e805714fc27840278c9e01da012c19506c61a6a011c577005900861d18974803b028c031401780463412009c6b708e20a2c400853c801f0e2c122400d9b560e62004c64d044d000e00189810012260c010800c801300244c0801303ee003c4c14013802625cc00b80ed0006254c05084b705b20b3c0dd80e512f20dc401580cf0585004e4b980031302028400b80ed00260214074805507ca260a009c97300061b544c080090e7a028400b80ed003a25e42c7898307ca1aa42ba8823124a01540cf80130376020c1d540178012260400b800312a61cf41eb8982802f005c079815c802f260c0fb898112f2249400180090e7a1fd436a86a90aea208c078842f002726040018009002600ec1a5897901ce0b0c10e81dd094e077a009c249005d002600189810012004c02382e7004d004e4bf8003002626044c1800d0062019c12f801700120bac17482bf014a00943ea848f1302254c2ba808f008100c600b80091302000c4c1800d05d60ba44bf8099057e097c0528024802f000c4c0801312fe260c00680090aca005c12f813300ea25fc1d3820d096617aa00bc4a512a6158c11182030aea15740fa88230ae60d34374804e8027260c4c08003001a00240098973002e25cc17482eb013a25fc15f825f107e0b6403c401792fe026400b40138012004c4c08003130600344bf83a70aca097c099807509660112004c00903ed00364c2859b086900264c189810d52000c3fa895311821b5438f8009094a0bb400687510b36246c4128309030223cc0b9855703f10036004807d000625fc04982a08013000c4c189810daa) (ReplayFast.packedGroup 5 0x1fc02381f71182217a009ca1d12f500360fb8cab069600241d381d9160a0e2c008897b12e2050c3248ba1001e0f340318c1d03da25d40b78055171a012c033881f07e6001408b8b1d12e60f7412f82bb1a76260465f8733001a260c4c0897b002225c42bb81430c9225d42ec80f30f420cfc0e1865e801b2fc43f787190c0a00344c189810d5223044b8897b0b1e18dc4098045075a01fc17080d4801b35ec08d800b003600344c188c112f615dc2ba82010b1e26044b8863708b200fc147821b004a077c19b833f06c6194406e880d0eee01ea006ccfd006a005c03a8bdb004e0b1412386c500560032005c9830cbe0aac1b2800a802326044bd898312e225e40098011091e126424a80a912e60cfc0fb81b5118200640ef86c300022034079820103261bbc0444019960a0e2c00e8c1d195607b44b8897b002212544c1802f07b200242478973015207dc1a589810d52230465f801312f206d424c833f163a001c1d381d904be0aec69d863701e608042b685750aca18842b981df17420d8c5c6883500be0004246880d003e0d7c2ac8193059a207c2908087047a0f7c3028d8b002a066c039807f0e2a098c3f88d11100a0064147812d046e35ec021872100dd006667e80191af622744228070802307dc00483a70026097c4c0897112f618dc4c188c10aee005400880310d8620342f0833f0dd61bc42a0401192f6004c4b8800912f20d2c01d8037005e006c00a8d8b1af632fc60e8b05071600445d0800f06be207c0b78565171a123404683030aee007401e81b51306230407981d9077e0f041ec825f057634ec4c08cab00661814101829f04a20a6432f85e1038614840438263067e20140cd80e51a22016403786af03461c8201fc5770aea0d2c1d381d912e218dc4c18459051e14a43b987750522077c39381c30bd61e0200dc98311820d2c1d381d904be0aec4c0897112f618dc1fb859b104a0e0c014827b01b2080c1868005101a178400d8262807700244bc8013005e00dc4bd81b513062304079825f130225c431b8813002a080c14f82510cbe0aac4068087047a1ff43f8889d108a066c03f8070806f004c4c0897b12e600ce3ff898312e2005428e4019997e1ccc0248d3b197e181403a82c51b16016c2888019009a01740e48078806325c431b803b003500be0fb801312f2002412f898112f6260c46086a9005e080c128803112f2002401782010406260c4c086a91182004c12f897112f600cc4a7891b009e142c16b84ec8067005438a8365001600fa018c3a70d2a20341a683a703b2080c4b8811b0cbe002c00a8424805f2604009897b12e61ffc4c18971002a))) (q (ReplayFast.packedGroup 3 0x2408b897312f6001405481f7004205bc582841b1742003c1c583cd092a126419f8981124a2304354834b0576097c0ec800d03be02540cc8b8d0096019c40f8b1d0442007c3698573101a08041d3811b0002064c6bd8cbf000e163c69d8637066e002c26386ef0e66098c6c5806b00ca05541dc82350c0a005c1c0852100721f941858111021e1c8402d801319f9005e1a5898312e2079415c81110052004e03b84a6801b260c460897b12e2126424a833f0b1e260431b8575005a0d8c096880d0a1a0eb4422807f07fd00164b88011028625ec3248975000a002412f82bb130218dc4c18013001a15d42bb85b9075a) (q (ReplayFast.packedGroup 1 0x25d2000c97712f62604000856d12ea07dc4c18971002a0f92000c98112f6260c00089850b36008a000c97b143a25c44bd8021002a30744b880111306) (ReplayFast.packedGroup 0 0x25dc001800103fd000e4bd80030ada))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000000008000000000000000060084028000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000000008000000000000000060084028000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000000008000000000000000060084028000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 75, 77, 86, 91, 101, 102, 171, 207, 235] 0x80000008000000008000000000000000060084028000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
