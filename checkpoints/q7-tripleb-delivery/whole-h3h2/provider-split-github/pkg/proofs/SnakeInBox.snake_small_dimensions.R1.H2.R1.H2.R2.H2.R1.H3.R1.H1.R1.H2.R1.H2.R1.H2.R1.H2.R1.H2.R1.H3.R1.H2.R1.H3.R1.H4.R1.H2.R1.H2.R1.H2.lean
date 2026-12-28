import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe0dba372)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c22844f821) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x73066)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278)) (leaf 0x1d239c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023e4748d9)) (.fork (leaf 0x16224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d5254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb5d64234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11f637270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132834)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13a66d4d8)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c678cb)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x117e2826c)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62744d81b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x102dfe260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023fc78881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf5de4258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x126645274)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xde1ac33863)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x142854)) (leaf 0x1ea3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15226444809) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xe3dc037e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114e22442)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc9d8c240)) (leaf 0x1e62dc59833)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13e84c)) (leaf 0x1de39c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1a625449883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf1ddc256)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12363f272)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10a60d418)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1418d2)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2744680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea5cd252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11b62f26e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd1d9c244)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x137e6827e)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x87)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc2d7e23c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x129e4c276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3345688d)) (.fork (leaf 0x14227c4e899) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219431825) (leaf 0x110619268)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x102a03) (leaf 0x14267d4f8)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10ea1b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844e891) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2043e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc7d8830e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x12fe5827a)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16228448889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12b8a6)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb7d68236)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbe15c27847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10960b414)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x124818)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x129822)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xee15c1b817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x103e00260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x122814)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x136e6627e)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023c460881)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b8c6)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615428)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdd5b324a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x14167b4f4)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13623445883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da394668c5)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d81b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1308b0)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf3de0258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xbcd722e2)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be2fc5089f) (leaf 0x154878))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10c611266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12589a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13e675282)) (leaf 0x1ee3d4798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x11a804)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1388c0)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744d895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x106e06262)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x140850)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xfbdf025c)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12be50278)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e821) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11161b268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x144681286)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12789e)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11361f26a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc758723e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13d8ca)) (leaf 0x1de3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16224446889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb6d66234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x108e0a264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13ae6e4da)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2744688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11862926c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023f478881)) (.fork (leaf 0x16a2744a815) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x126e4648a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14426)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1922a444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x128820)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63cc5d8b3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x115623444)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1005f93f0)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcad8e240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f27c)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c828)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xbbd702de)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a8c4)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c2884f)) (.fork (leaf 0x1be2844f897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ae0e41a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13de74282)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19e2444788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11c63126e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xda19416825)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04406)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd259d338)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13866927e)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfb5ef25c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13c848)) (leaf 0x1e639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822844f89d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x110e1a268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x142e7e4fa)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe35bf24e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x17a2ec568ab)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114621440)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x120810)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x130e5a27a)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x12e25449883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf0dda256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8d6a236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12263d272)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x109e0c416)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd7da8248)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13be704de)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe95cb252)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb0d5a2b2)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a62d26e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xba16c0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x131832)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13766727e)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11e80c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x128e4a276)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x141e7c4f6)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3545a875)) (.fork (leaf 0x15623c45883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1a233c668cb)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd260)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x121892)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023fc778df)) (.fork (leaf 0x16a2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf4de2258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x125e44274)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xd219c32863)) (.fork (leaf 0x1be27c4d897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12422)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xdbdb024a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13f677282)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 7 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12223c46889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb4d62234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11e635270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2844e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x107607262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x5d03a)) (.fork (leaf 0x16e27c4b817) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11f80e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c48821) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x144e82502)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12781e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1358ba)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7506a)) (.fork (leaf 0x1422644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f82e)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc6d8623e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a)) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee5d53a8)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb6565234)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11fe38270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1328b4)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd5da4246)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13ae6e280)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19a2444688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xe75c738c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x117e2844e)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xce595242)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023fc60881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12d82a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbf57723a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x126e46274)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1428d4)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19226444809) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc5b8b3)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x11562326a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xffdf83ee)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xca58d240)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x132e5e27c)) (leaf 0x1ce38c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf25dd256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba56d236)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a844)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2844f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e264)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13d673282)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 3 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xeadce252)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb255d2b8)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11be3026e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04262)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd1d9c336)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x137e684ce)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x4e01c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfadee25c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12a64d276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x14227c4e891) (leaf 0x15787e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x110619430)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b724c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x104a07) (leaf 0x142e7e284)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13224444809) (leaf 0x144858))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe2dbe37a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11462126a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc8589310)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13065927a)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1a228448889) (leaf 0x148860))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf05d9256)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb8569236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x121e3c272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xde19c27847)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x109e0c264)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x124898)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13be70280)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1298a2)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x122894)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x136e664ca)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x5)) (.fork (leaf 0x10e195) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf8dea25a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xc157b2f4)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x128649276)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x134838)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x141e7c284)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13623c45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de39c678c7)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1322240c809)) (.fork (leaf 0x1b62744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x101dfc260)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf45e1258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbd5732e4)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643484)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12266)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xdb5af24a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13ee76282)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e27c4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb4561234)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11de34270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xde19c17827)) (.fork (leaf 0x17a2744d88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106e0640a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1408d0)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x5a034)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xfbdf03de)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc4d82302)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4c821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11161b434)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144e82286)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe25bd24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1422744c821) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x113e2026a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc758730c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12f65727a)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1a224446889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12b826)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11b806)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10960b264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd65a5348)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13b66f280)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe7dc838e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x118e2a26c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1035ff3fc)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcf597242)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13666527e)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf7de825a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc05792f0)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13b846)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615266)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xdcdb2362)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11e23445883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1288a0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba354668c5)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x130830)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcb58f240)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f4bc)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16a2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12c8a8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbc5712e0)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124e42274)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2844f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12581a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x13de744e6)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12a824)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb355f2bc)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x138840)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x106605262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1386694d0)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xfb5ef3dc)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xc3d802fe)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13c8c8)) (leaf 0x1d239471865)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c22844f89d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110e1a432)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x1438d6)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe3dc024e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1722dc5a8b3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xda19422825) (leaf 0x114e2226a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x120890)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13165b27a)) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16625449883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf15db256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb956b236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x122e3e272)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10a60d264)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xd85a9248)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x141852)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb155b2b4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11ae2e26e)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1318b2)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd159b244)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1376674cc)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12e82c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11e88c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12964b276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219431845) (leaf 0x10fe18268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x14267d284)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19623c45883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe6dc6250)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c668cb)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1025fd3f8)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf55e3258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11d80a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x125e44486)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4d88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb035e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x13f6774ec)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 33 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb5563234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11ee36270)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2844e895) (leaf 0x151872))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10760740c)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x13a66d280)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x6a054)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11f88e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822844f821) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x111e1c436)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x145683286)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21e226bc49709ab1d5c39444d382fa072414f44d18d621acc44744cb898623f426044c7904220a4447431b8636231c18e44bd8d46247435044bb90e618042474195832a21f20c8c19110f912e619788cd066112de36f87510e5d124e2c5882f0b611246373825a8333066443e448f90e61cf424f84c2891b0b3c1aa4467853e112c32286a880fb01f4233887e81170c5c18f808b06760972245c87901e20dfc1b6443f840210fa244c8310b61121e40987fe890b036c2404483833223040ca448185260a3c12e43c385220f0c142447f824621e223cc847101a1f1c42d446b801221343e6882710bd11a6405881f089d11962eb856d0c49117e2ea844a88b3180c304888e88a31a9448d86a8889f20144938800889b1dc43b9825a88971ad4357829e889310b435a868c888f0b441d74445898e21ca221c7030e0a0a7a220c4cb10e510fe0fe8258887b21fc37a81f70df110d643982bb00f202c2212ccfb1a150e261c48b50883f0e245a7441d87122d3220dc389169510661c48b4885df0bbc530441785de297a20ac2ef14b9104e1778a5a88230bbc52c42f385e6294a207c2f314a110361798a4e88170bcc526440985e6292a193c3271469101e1938a32880b0c9c5184403864e28ba200c32714590ffe0058a2487fb0da44e943f986d227421fbc369139d0fc61b489cc87d30d044d84347868e26821f0c347133d000e001899286df000c4c842f593060dbc17a897487b70dbc4b8405590de01521ecc72712421caa1eac81308c616921e7c6df0ea21c921e2c4ab10a617d21d9c6390f5219921cbc2ad08b61b542294389968a00045a34383946e14b451c43778b7e17042e185c5053e1b1c364888e86db048443c4349855a1b4c375887f00f201ca1a2c9a913560d0e232887a864f28a41598a2a85e7291c52480f390f203ca178ca37116e28e2177ca550582295a176ca17142a27b445989ee8017002c5018a1280170ddc178836913aa0d7c4e38349136e0d1c4d3834505de0bcc193834305da002c6848d07126d002e005894485db0bb44a9434386862572193c32712d50bce179897a85df0bbc4c54345868a2662178c36906be0d041a3800313d227ac4ec89d3138627144dd89b31342264c1b682f505e225cc4ba896f12c604144b0436d93060db44bf437786d20d7c1a089ff140227b44f7837313ca274c4e289b11352229c4d5437393de27b44eb88af13b10dbe1b7895f054625821b7c2f112c50db626d887486d3272415c89ca86bf0d041a489b486830d7c1b4834105ea0bc44c2898712fe25cc4ba896f12c6040c4b04369800626521afc34713450d261a48003068a265a1a4c3471349000e4c68003131d0d1e4cd82ad13390d16177834113110bbe17982ef12f10bce19382f312d10c9e1a1832712b50d0e1a183451a0e341449a43458016250a1a1c2ed12a10d0617782f512ed0bbe17982ef12cd0bce19382f312b10c9e19383411a0a340c499434180162502193c2ed129d0bd617782f112c90bbe17982ef12ad0bce17982f51a06340449842f5801624fa179c2ed12990bc6177895505e20bcc67f8cfd12590bce005893a85e30bb44a442ef85de0bc46808cff125d0bc6005893c85df252c176c86f128d002e435893880130024475800a85d70024474800a85d30024473800a85970024472800a858f002446d800a800f0024462800a800b001444f80068583001444e80068573001444d80068007001444c80068003000444b80028567000444a8002855b00044498002854700044488002853f21c4436888a84bb21bc435888884b721b4438888684b321ac43788848493002c4348008848f002c4338008848b002c43280088473002c4308008846b210c00542319082002a10ac7630015084e32f800683ef196c00341f38cb2001a0f8c653000d07be316800283db18ac00141eb8c52000a0edc6270005073e2a480068397151c00341c98a86001a0e3c541000d071629e8006838314ec00341bf8a72001a0dec519000506e628a80028367144c00141a38a22000a0cdc48d000d0616245800682fb12240034173890a001a0b8c483000d05be240800682cf112c003415f8892001a0aec447000d056622280068283110c003411f8882001a08ec43f000d043621e80068217107400141098836000a082c4190005040e20b80028203001c20a800481ff001c209800481fb001c208800481f7001c206800481f3000c203800081ef000c202800081eb000c201800081c3000c200800081bf000c1ff8000819f000c1fe8000819b0b2c00440cb83e60012056c1ed000902ae0e58000814f07240004091838e0002047c1c50001023608280048117040c002408982020012043c0ff0009021607e800480e3033c000406f819a0002036c0cb000101ae048800480d3023c0024067811a0012032c08b0009018e044800480c301c4000405f80de000202ec06d0001016e0358000809f01a4002404180ce001201ec065000900de0318004806b0184002402d80be0012015c05d000900a602d8004804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x167e2cf887a8b3b167443d46fb8b4621ea312c0070c49099e133887e8df3000431742cb85961f52174c2e910890fd617583f4816b02d443944c3898621ca260c4c110e51bde26288728bdf17bc43e45eb8bd621f237ac6f710fd11ae3aa846a839b00040e646eb8df221fa372c2b301a10996132887e84d309a443f426b84d621fa368c26f10fd0b3616382cc84db09b443f45f3855a01ca057c0af10e502e605c8872816302c443940b3816621ca05bc0b710e500be151802e824b049443c41f5800a07d208cc11910ed044e0898876822b045443b4117822e21da1abc35711050d461a8888286ab0d54441435386a6220a28dc2b30a35070e00381c28ac7158c43b455d8aba21da2b2c56510ed157e2af88768be3002442f459b8be221f2276c59b10f5065e0cb887c8907120c43e44eb89d621d2229c2ad08a51396272887489d313b443a44338be621f2202c4e910e90fee2f4887c87ef00241fd4047808e10cc43b4347880a0fdc50f8a2105da21d45018a0913e60d1c366c9d7095e27621fbca0307ed044608888768d93081410482588d8f0f4407883688d7f15bc22146a390f203ac1b6469f8e4a247c395466391060d5c1aa885911a6198a34ec87901ce04ac094469b85b6096234cc00907c60fea34bc88306ae234c1aa46618cc226021fbc3f7141914162828cce8d2714146664345868a26b2286c50d137908ee5dc823b17751a1e57585c715d91a1633a82070e4d1a0e59583f9165119f657c8aeb11862bb233bcbb90d6e2eea332c47d010616c2331c6750e49188e0788330887710ec43a461f86fe0d3a307c44b0c3e0a7a093c12710f1133e406880b111d12d6409881710fe075c18b434f86ae233c1a7448988f61222210c38706b10ffe214868887f3188c43a43e990fa06840c9437382a6054412c4369871a183a1afc2a3084101c603880ab04b10d0629985c10b690c9e36a86d104b50bce148828d11190bc65dc824117750bbe39489230e49002e178866305de0bcc17a8a45064e0fe41f4800b06820d7c1b48a25144e0dcc1ff89d913ae285c50a89a91356028c25a887287ff26c44e283ff13b2285c4dd84cf10e90ffe4e989c113a2279c4fd8a03141d0fa61f489e107fe0bb44fb43f987fe0bb41fc89fb1422002c513466394c629b2178ca8114fe198c53782f114e1198e17a8a41081e105c203ca6314d50bd6203866307ee284417a83f913f9198e51183f7140628321fbc2f513f227dc1b983478006277217ac00307d2278a001c3f70cc619941a380030cc20bd2332c345135d198e28689be8cc321d44be843b12fd197e59b8007167119765ba800516ed196e5c186751709196643a8c3f0ec2310232bcca106ce328a32acceb05d633b21feccf3001233d21fcc3e913ce0ff4286835f13850fa61fc8655068a0fa232ac50d13810d164d4887b13560d1403e88728ca72da40f48b668ca3124412d86710e49190e43d88110a56166a316c0e90256049a286c9b908fa26ea283ca15142e1434283829e8c572ecc5e38bc917722eec5d688d517490126439843110d60122091c66f0e7a109c344412190f2048404281228c531cf4217866d0d11189e0f182050399187e31b869083e31a2c348842d03e20a7a309c5c30b82112a308c87b0a5621ec408860b0b4117762d0887a89cf14ac2d0417d90ea11bc273817d0b6d175e2ec85d709a117662ec85dd0895183e0f383288ac3158443b460589e60a7a264c4c910e517f61b282d9062d17b619d833d04b9178e049809704b105be43a84e902de13922f0c6f510fd177e1db82d7075d176e64287ad190d175639689050e5d0d9e1b388828ba3036c18d420b84160d522e5c88306ae23441a845af83c20cec2d5c33311760cb22ccc8530dd212c4392459785ba14f22b6c56d0ae2223a248c6e90921150e43e854f0b2617aa270c66d04b500ce373803283b7076c019c66d0e4d00c644188750a8600cc43b803110e6137c43e860109c114166648ccb0a0a165640a887e8b2317342e4888e8b1333441e98cd28b0f21f430c858b0bdd160e45c812489c3125442b86190b1613842f745698f5e1ed4447456788961a2a2aaca9d1565154e3ab87308a9b11bc2db454b90f6118c43f454991060b8c1be853c8a8f1bec43f454591060b8c0f7c37f0a79076e0ed81ef0d11136e41184da8a2b1cf428a4193832621f22a1c02510f214fc1bf88828a8321e409488bb08fd072643b81bf039216e229fc883069e237c1a9453d869e220a29dccb5059632da28cc73d0a3114e645f819289b321f40db84d88a6f19a4396453198160a546064525990a321c3dd87bd053d148e411882b09a111f623e88748a3f2f745f9451d98960b1c626451399aa144a28cc4970cd21cb449384d68a2f21f424f88530bdd145624f88530cd21ca2277c4ef19bd144e2778cdc8a13142443f4511892e1312287c827103e223a285c84f104e187442f41c790ee15840e3855e8393072c0e4855c837f06fc43b450984d6231c136439590f20e1c23f437585960dd219fcc85067e321a1bac35b066e0dd41ca450599920ef466545038e1e223a277ccd905d2336a0e0c66d0dce18c431741bf837e07042ae44e19106137e1f683ef0e7a19a426b44dd889a1ff226dc82b111d132e2658872896f19a425b44d990fa052c0c841298252)) (q (ReplayFast.packedGroup 6 0x217e43e819f036a120a40ec3870a790ef640e83bd10fd1d8e43f84610ec50e3e0b3815d0ded05ce27681730bb9056e228838e8133056c0b0836c812b025404c825890bb17e442b85f490b70e041a9414f87020e1c350414d829e05343ec48298a6616e22e6c3b71051046643b8113116a04622e4c87f03aa0a3c36840c9889617342e440c78192031c44643fb87f624342f74427884e0d7a42bc5510a9e096a427c42906bd212e16a82d304b1211607686e4871f03c41e886c70d521a940f4838f0651210e43f845b10361d8e43f863d0ec51dae14f844b0c8e1aaa3b4c7690ed6096a420c6350df120fe1b18350907b11bc2e1883b8b76242c2db413b877a0edc4014135826a04ec24047ab828e03423d4c7a90f560a7a1cdc39b105120e61a18872906b0fe40db85ee8b0721e42c1847e90530ef43ff469b85b21a6a413c87f102e203403d85089043036c08b481f829e053412c481983a207322fbc6150bee17ba40bc12b025e120240ac0eb0dc92036095812f04b91f9e25184528e8b0afc3a2887e8fb3083410782588f0f1db43b7825a8eef15e443d45c989a2172422547758eda192437c47659832306c2988bff17c22faa3b1c87f0e6e178223cc33907820cca175c73b05d6182423c476190e602e445280b2881b0d8c0fc835487e3195c3cf8af70e3a0e2458583f10cb61e94571840d17361c843d88af90cbe2f1439a851f161e2f645f6840308262e745d88bc717b62fbc3dc8c050f7a30643e18c2b0fa210743bc8c5f09de31ac2078c7d07fa323428986590f011d666328c7a8837316c61b841a8eab3044611474797ce30023a0cbe717f51cd65df8bd48e432e545d4465f972a2eba206c65f0819196e32f865a8e3b2bc4583471b95e22c3238ac40915b5195e5638ada8cab2b1c570440188022aca1c9c393151d194e53a8a8e8a770e4c544446594ea2a2220cc4190eee309220cc4190eea304a20cc4190eca2ff220cc4190ec62fa220cc40b0ec22f5a205c3e10eb22f021f0c3e10eaa2eaa1f0c46507c2102c20c8b5a88cb194c5cb43e188ca0f843a38b1e88cb11943a08b0888cb104439a8af2882310243908adc8813102438e8ac88813100438d8ab488030fcc38a8a9e87e70e4c2088a8a872710242008a7680e70ab40498079029201ca003c603000e119202cc39300b1015e1f980568007000c3c3436f800628241b786571439102600184090caa282a282c53b0a091e0e29d87828ef31de43c147d79906324a3eacc8119251f4e6418c908fa3320464847c798c231c23e1cc6118dd1ef6617841e8f77302460f47b9981230723dbcc0718391ed65ee8bf48f672f7c5fa47b1976a2f2a3d7cbb717951eb65da8bcc8f4f2edc5e647a5882a2e823a5c74b17450e2658983888f472c541c447a195d22bf23cfcae715f91e765748afe8f372af45694799957e2b52005c00b15551e360058aa88f0f282420440038f0e000c4ef478793b627d21fecce307f9105e67083fc881f338c673440799c2339a17ac2f515250f6e17a8a9080170bd40058a94868f0f6c53c42f58f0e101c20b840f068e0bd4521478787b629f23c2c3db14f50ff667283fc89df335c2774505998e14123c1ccc50a091a4e66186928f033304349453b993e14ea3bccc9d0a75198664d86608cb33264330450d992e143220fcc3d083d107661d841c8a3b30e428e86591889147628e8c508eef303c3bacbf90ecb2f943b1cbd30ec32ef43accba70eab194c5c9441596c610523a5cb650829104e5b08412881b2d7c206465d96ba103232dcb590815194e20c865b0cba2d5c3298b6a8cbb19745bc465b8cb62e1a1c4cb270711100e592840287e32c8c1f8468396420fc232fcb1d07c110663a384190cbe2c6c3418b2c8cbf197c59d4747960a1d06577873595b21c86562871d95621c6e54d8715950e10462008a728813286c1b744018cae1c54208840914762864200471594c6299232bca070cab276c4f8434592de0d12212c96d06890ff621283fd0caa33c21fec3fd19f1109621286570caa33ba32bc3fd19ed14ee29d8cb30cae32a229dc53b197919863308cb10cae329a330c53b197514362868caf0cae3292286c53b1971107e20f86591891107e28e8c54883b107432c8c46883b1474629441b88361964621441b8a3a313a20ac4150836194c5b9441b8cba2e0220ac65b171d104e20984150ca62dc220ac65d16fd104e32d8b8c881b1034209865316dd104e32e8b7c881b196c5c5440b881610343298b6c881b19745bd440b8cb62e221c4c38908161a0c59a440b8cbe2d0a201c41f08061a0c59944038cbe2d021f8c41d07e21a0c59843f18cbe2cfa1f0c41b07c21a0c59743e18cbe2cf21edc3db082a0d1c51f840c87b7298c534436f86de104c205840314790dbe5318a66868b0fc4286834507c20dbc1ed86608e2732ac1c08cac890b1d8443a426f814e21fc04780ab04de121418b40d1856603ac068462f800219c4325862e8c4f0004313471185660b5406b80d0896b204425a4707855a020c03945d1867a1742381c2ad00f20944039450b856603b406841c180020702004c0090a15080e0ff8203079d0ece00283b28dff20443b687fe869f0d3c44146fd850e23341444397896215fc1cb44c590e6131447b84408b471c9c481872e8b4321ec2d188f90b41) (q (ReplayFast.packedGroup 6 0x21f42fc897e930f21f43fd84910aa217aa4c2c73f0e6e099a4c1c0e310f126061fc85b892ef25dc43d497f92fe161c43a497f90fa12ac43a497d895621d225dc873085e12ea069c0d30901202641688088c8317bc1fc8128838319040e045ff90e617e42ff8877007e02ca4bdc87701ba04524bcc5f90bfe044a4bbc5810c851bbe377807d04d525d62578874842719dc5e1415d8d220574109829e90c712944314973905e1ff2033c0b100ce02ca4b8c87d07da026c48f492f8496026c162892e8c0b13c4302408982220224089440590ea101447d84e88197032c12e496f81061c0a4b6c3ef07ce1ffa26ec82f09b90afe15882bf0cd217524b5ca030005251625385510872213a132c87f04ca235c13349058eae12ac39248e9983222263e18c2b0fa210743bc863f09de31ac4a08c7d0a26323432c87808867166c48284328f7b07644a286f8868f0e0c542887910ee29c40998347151a2a823a2c38311d1109621288888e271d143de441b8e261d1420d450d884a143228ec7450a391e161c187848cb7221c32d465d910e1972209c88708251e9644387a487b70e0c1ed496987060d1a1c9c34507060e4a17ac38305e90f861c18887068a0f8238ac383068a1c52208c383068a1042205c3450706221c2058bd48a770d141c1853a88030e0c1a2840087e70e0c1a283f280070e0c1a2800287e31c4c44384250e8a0fc2204c383068a1024570479b80161e6a3ccc00b0f311de621287788a0b10942824783884a1e0a330c4250cc1196621286588f8f1c4c3e347c38e261f0a20ec7450839107e3a28c31083d245e3898c5c8c7f1c4c62f41d98c7e076443f46db894a1ba4392403d822200f408b45e190fe096c36d86330bc11f3e3e7853c917f02dc45080b48deb192c45f46eb8dea245c37546db8db21b6c12d496786fe03b41b6496590fe092c240850892c7220c1c3853c80fb01f443d49618b1620c43fe495f90fe0ac4284495d942e13e450a48f190fe2f8c29888f08bd321f42c5887d0b0e186448685e892b721f40db819692b3181c2af4957868a0e0c542840092ab21f40d0819892a719cc4a8c7510e61253e33787370e4d2536441836b06a9252e43c81b701e2049a4a4c1b7033108ee11d8bad17222e624a3c42518fe241c3eb87830cb2243e27787810a2625022d9c5b3121e16c24a2c6670cd6096a2bdc57b10f524fe2e1846f0b69239e25784970ec11e362fc887a80170e0c3c688e7150622e449f800a91cf0f6c00548b9826629ba389c88318ae0b7462c4383946e28e4389838310f51c4e06e8876884b1c4c4414345868a239c43984310849221e44388b910fd1d1661a8c330e8a250e3a48872928333a41fe493f868e0bd249ec4a508ea114a032c06500c602d249dc1e706fa0ca249cc2b7057a2232410c12b104124de39f82b10b4524d646d85c904b924ce2428753051524c63ab8874925f0ac4155492d894a12a412d46378c6e21fa47ac039005d21a639f82b10e59040e082810309c90476275811d09c910ae41883d305150d0e43984f308560d0c47a86f6899311bc264434390d221ca026c34308c61422018c031009a00ba492c37f06b1248e43d85c10a5217720f9c68b03e61a22490c87900a621e41c680f106d90e3e43d8607071d0efe2f684b880eb01fc03a43b1877e0ec22e3c5c706dd0ec61d883ae923f21f40d08194923b0d941a84639889618e414f491986520cc40f0808d04b9229e22588a6922b20bc41448a391461a423e4c6b50f91242e11e825c92130d6c446427590fa06dc0c8427384ea09cc2d54907991a0cfa481cc79191104fe54b813f153123e6074833d0971173e57585cf15d923de54284648c0721ec2e1846106dd16fe43d86030b7e1682478cbeb0a9b2ffc60a436f90f61674483859e85db112c309854c8007000c176836e91db0c2419848eb808e10bc05848e9950a0f6c43c8aa5154e04cc5468a6f068d239e2128047068923965cc8bac8ad72a5c2b58a9887ab149c30383d491c302d401b80b091b721fc03d82930a1104ce54b81331531232e43b825d101a00fc08c432d865a232c19848d9880e105a468cac31595174e57585d315d907162db81c50b61231e43d85270c061772462c1e5065122fe31986f89177051c0a482588f9310b43e4886e913721ec2e0889a91732d4c0ec8b548e8b30cc3a28c34910f2d4c31f8b5486730ce444348b78c7a1dfa459c091065122c60d3819f111922be418847b091207142db48958b7e225231bc6370d22084c2a348a7853e183c31b88a391e21a3a414c5c11051227e0d088770352139c43d489d80fa118c058489b90f606a40d085dd0a4e21da05fca17142a02fc062825c9133146c12d489783ca16aa1c5c1bb07160fda221c29f088619163228700912b171444748939806306203ac0750be5224644182071039222e225829f0c8a1aaa31cc6390d1905662af81590ac922263bc865909de1e042038513082d221e19b888c910b170c14f488183762232438cacb15bd21be34589170d1921b6441837f0a7913262e185b6871f149c276416790e610ac345838f02ce23d4264486b90ee149c2e085a082bb1a240ae869090d310ac27984c890cf220c1b285ca88430d94210481d903a220a432c42f0f8a1a22431c47708a521864398743085e21cc23186070985) (ReplayFast.packedGroup 6 0x1e0432c8c8d18fa31ac31f841d185630646018bef0c562f6a032cac1155e1e145468aa1156e2b2c56f887b0d0e01f402e84ed0b3a10fc36485c10b862e445d2844b0cee0fc42aa846514e2156c2ac868a809f043c0de82b310fa220c226887906fe0b743c3836506ae0fbc1f3869706aa19d42c4804f030205e4032888310f20dfc43e82dd06ca1a5c1aa867506ae0fbc4cb887480cb1654032875710e90196397873f00ca01ac18e887a80d721cc43c825d101a00fc035854080cb1cfc39b806480d700ac059406590fe21cc033807b007222fc03580650a1116563168878863b0cec4c5899880cb029c0308258809f11343c3888305ba21e443e8589021e06f4159837f06ca0d5c1f7869706aa19d418e888310fa21e41bf836506ae0fbc34b83550cea013c0d08873132e21d2027c87b110621f443c837f06ca0d5c1f183ef07ba0f9c34b83550cea308464a819910ea280c1fc81b7036a168c4cb873f10e601944f7887313ae2b0443d80db155e21e40998365002e00fc097804f01650196032899a863b1ecc226888305ba21f42c4837f06ca0d5c1f783e70d2e0d5433a81a10b2a21d418e85a3132e1cfc47c806504b91ece439899710e91626441837f06ca0d5c1f7869706aa19d44ba872503531d5c43a406580ca019c01c873710fe236c38180a704b1043e441887d089a21e41bf82dd0f0e0d941ab83e307de0f741f3869706aa19d46108133192a096c248800111fe261c4eb88750b461cfc4cb887313de043c3c3888305ba21e41bf83650d2e0d5433a835707de265c43985a30e7e261c1f183dd030205e405885950eae2652087c1a1155a25541fc81b7036a280c0d4810f020e036c43d8ac100ce02cc2bc804e8353220c43c837f06ca1a5c1aa867506ae0fbc4cb88730342168c4c383e307ba16544c885ed06361cdc43f404f90fa013c58c81a9162d013e5818745150a25ac3c28a8d15422aec55b8ad115ae2b8c3438af9161e100c2098acb15be2bd458586830cba2e7c3cc879d07121d2c2c48bd1197e21e41bf833f18c631d44cd801b009e00ac06180bf17720dd4092888d0a761ebc07984790aaa12240f3865717ee2e9438e8bb10cb62f1c5cd8bdb175a1ecc5e18bd917e2300c3dd87650e2622222cac03f025e046a18ec883089a0b743c3801f0676262c18e831b0b2a200a4cac873034219d4397873f132217b4058831b0e6e21fa058c0d7021e041c058854100ba009c12c498791060dfc1b2835707de1a5c1aa8675132a21cc4cb887491ff220c43e887906fe0d941ab83e307de0f7434b83550cea23fc3ab887491ff0d9443c872f0e4a23fc4398975034220844c888cb1316261c39b887e933717b447c825d131615e44ccc80310260ef443f81d5063d265e39e85a2932b178c0c480d71089264643981a10e7e019c39b803910fe21cc03d88bf017a02ec03583390a120c6c06b825104b1262e1e985ae930f232c0ea833b063e21ec2bc813a930721ec2e0836e8dbb1b74370825a926712ac3b6490986c2242233ecafb0cfa2b5c56f48c98e6e1b4c4a788098066096a3f1c24f0796177a0cbc197115606423b6c6df0ea61a7a0f1c1e3049a20622e9c8730c0e14b22e7c5cf0ba60a7a296c8730e7a10bc37b43a98e721c9a1d2cb03031e2c021cfc8770342044a18ac44d1011037606e852d10ed021e409884080db18fc635403d932200f41f283e710fa21641cc83a5073e0ea41d38995132e1f8c18a806d10fa265415980871306232412d4315874a0ea4372876c80db0c54036826882870e1c1b64087856621f4369887f131a021c0a1898691931a7c24283d90ea22624143807d11911f8e4cb83a7073e0e641f283e710fa216401e8991132a1b9c33680330d3e1cdc4c4826900fa076449987e301b2262a499c6f910ea07a4499499787ce21f42558874932b160443d499187ce21f442c887d10e6127c4c8858710e9264e1c3840c932317ec43d498f86fe0ca2198c37f0661263643f81d504d10c763c385ed0639262e1d283a9108a21e24c4c73f0e6e09aa328c87d0966194206cc87b01ae036443b85f909d9260e06b887b0ca221da464c47d08a5229614388c9050909a643f86d1114a09a24bfc1d504b9021e43b836501ae0c6c372808704ba00fc08a880d10f1210643f81d710fe0aec368465181c2033c328887c907318642d8476d81da21e20d6c73f0e4d00f60d683e5007a21fc36983e710fa216439b83d880db21f403680d710f6116c328887680fb01f441c43cf90ee0dac1e746518bf2215c2f543cf808a04420d6c3e710fa12ac43a406d81b2035c43b887b0bf2160440984ec807b0f9c01e887d095621d201ec06d12fe0f941f3887d10b20f5c1ef83a5075221ec1e7887906f20bcc01e85e910e900f643b803d035a161c43a43cf85661b9432883cf0d3e1d5c43a465181ae21da28bc37905e50f3e43e85f9130d05161e787510ce61942036c97f07ca0f9c43e885907ae0f7c1d283a900da21f4255887480db0d540368877056621f40a189870cea21f44828874828717e443d40d38eda0212036c87b00da21f42c085fb0a2e186443a406d81a621cc43e803f00da25e40a1887481a7034c24089830dc9050e43e84ab0b0d0216336884080db050c0a282f2807b01b401e8117010a12024bfc3e710fa216443d836510ee)))) (q (q (ReplayFast.packedGroup 6 0x2a1454646f597a22f3c12986d710fd13f63c3889882bf057c14f44fb89f613f414f41ad856206b208ec47b0239129e39b873f131202b413344a38946129c12d412d826204b4446436990f6204c2bc836e86570da41c681e711ba0caa0fec37303fa1b9229cc87d0a7206521d4c32707511bae31983270df11b8e25784910e491b2e1fc81b70b6d1b1e24a85f48a071c2c28146bf84a61b4c43f413d8c6a219209bc137027a1202341c6df0ea61c92332c88307da224232ec7a10f3a2bac5768ae311862b5a329c25304961a7a31fc7370da61cc20b9c87b102205ca0b8c6f702e2130a316c94910f9145e1c28516883f21ac43d4419883e106228ec41f0f85106e341865c87b70f6c55242f585ea2a9a20cc63f0f8d105631f8c6c870714746088c28868b106c443834507061062209c413110e10545d1460d88262e7a305c4131739147628e8916883b30b420e40a1813e028224cc49910e912be25788748363182c43d860d036221ca305c8770c1621ea256c4ad10e9078e36482590d36078a315c6cb08b6218a313c9931105188e0328840886710cc43e45ff8bf617fa043c065010d17de41088768bcb199c37a45958bee21f22c4c6e30ee9156e2bf845b0fcd1036206888285a70b4c0f288188ab3220c0ff883e87930f2431140d38dce034a2a0c2d9049a07443134197832e21f2173c2e710891386375887e89430e140dd869887f70fec43e43f18afa14842a7851a87d715fc23684550fcd0ef62bd85e503210d263c28652864b0fe430c8482864325b4441431d90060c6e1f7888285e320b440342e19026200a16fc831100508f617282e704b1087e2c087fe813b1cb42ea8195094202744394219910610fc1b18350842330ac20e40b780a600ba050c0a104b102be05b88ab015d07f616f82e104b1073e31e8864837b1c4c3e141a5982a068e48b8c270a39062639b868482f32a5c2b68a9882af18642fa4155952e2a642b586be820f073c14f401f803e007405f887312ba21d2066c10707b21cdc0664143977223545dd410f8eaa106a083c6d7049e21fa066c24f10fd02f633784e08163050c43c407f87d6216443e406b8eae1ce43984065877a21ea031c339017a030c2f640598fe21fdc2d1404f95ae1a1c56f8af4809b21dc2178958806b0dfc19788cd06610046441887910fa2c0c226837f0e8a2a143c3833f05ba318c63a8c9506ca04cc34b835506ae30841f383ef197e043c15981bd034606e45578ab90f32013c3f086df0da61fac5fb887f17c6334c47c82530a622f3c008805900c62e9443a8a030d9a000c3c28a8d15422adc568803515822b2c572867d0f3a2c3c3d1840308261d2c03281fd0bc6137c439403590fa0164369887f0dbe094c5e7853119a62f8c5fb8745155e2ae43cc83e7197e0fbc6108b0310f20cfc631806b0cea10fc43e86d310fe094c1f183ef07ba21e401a887d07f219941a484df10e500d60cc804d033a205c01a807e809b21ec43e819912aa069443984ed09ae1cfc026406b89be21cc4aa81b700d501fe1ba82f280c721f402c853119a61d145578ab90f32220c43c837f06ca0d5c1f38cbf07de1a5c610835502662c0c542833f18ea325420682230d8e2e445dc8ad710f62b043438acf0f3e2b8c1c48af90f4a2c3c2018413173a1ebc28f87b70e261f0c3e8877909de250428987810cb2323463e8c6b0c7e10746158c1918062fbc5ed862b173219743418b0b15ea2b7c5658ab715422a343c288750d9a25aa02ccb19034a2c5a014cbb917760bc410f823d04ba120403f86fc8023220c43c837f06ca1a5c1ab8355192a21e443e83ef07ce1b4c43f8179030206241f183dd0cea004409788750a8200a401587610e7a135a008c8791606308465f8745155e2ae43cc86df0da621fc1298b1700b22f3c298837f11f22f8c5fb867510fa0cfc6318c7504ba12040088027087608b45d280b1174a0ae45e7853117ee01f402e80630b3a10fc43d86fd0b8201ac242844b02b502c628480b1117603c41e888b28163086403540118dbe1b4c43f8481162e094c5e7853117c62fdc3a28aaf15721e6465f8c2116060cfc631848b016221e41bf847f025a0db424586df0da621fc24082530cea30841b28c630e7e004419283210672033414540118636004426b88748163142402e843f0d922e94035cb9115ae21ec5608687159e1e84571838915f21e9458780650806104a01ac879102e120401a854080b32f3c43f853117c62fdc19f8c6318ea0cec2d781e1051e07541e881f510f62b0456b8acf0d0e2b8c3d08af907122c3c20184130e9601645d28065042210fc02e850880cb2e445ce867717621ec45e3851f17b61edc5f78713180623a202cc6c9043e017c37e4011962e2c0c43d86870e8a2abc55c8ac1159e2b5c5718af9161e100c3cc87a10712104c3a589d710fe094c5e7853117c62fdc65f867510f204cc542833f10e625ac3c28a8d15422adc5658adf15ea2c2c341865d173e019456b8ac1155e21e40998a8513ae25ac3c28a8d15422adc5658adf10f61a1c3a28ab9159e2c5c43f8253179e14c45f18799197e2c0c19f873f0a12017421f86c902aa2e445d281570cee01641f8855508ca29c408380b10a82004421d805480cb019428482bb17222e645d987a70a3e1edc38987c30fa21de427789410a26) (q (ReplayFast.packedGroup 6 0x1d5c30c883d0ed1154e25585528ed3112c3b5843708a1107660a841c8b4b220c43c837e876b18345d841af835e0ed2042c769010a096a0d4c4af03521cb220bc5730dca1692203c407082d26e64bd84ec936f013c20d44fb942e13ec50a49b5800611924d9cbb112932f1c4b544c398d231e464786590a0a101c4a48416818f285c0638a14884b109460a84c319192526289850d067e32224a3c24f05e60a1a3ebcc0518311e8e32f8677132d07f620a8c7d067e32343eb8946802b005400981fc8dd719b407c86ea88271e8c20943898712104a3d2c7a30f4913be1c487a4881f13bc207440789de101a3dac9490f6926c64a48bf092d725245f743db87b625aa17ac2f512d5100e588840292b32a8c4ac40b990e600fc06280b890830d8c42047f18fe2220a4b3c2dd07de0d5a3dec0f701f21ef2492c2cf06ca24921cdc2dd0735125624a887c88b71b5422d48dd91ba21ca4a2c66b12890b4e4b38878849b093416940558876015241cc5351071268e50b8a15134602fa41cc47b107126be2b985f48e372bd438d45758a6a15d42da49ad8216096a2aac5550ca91d7632c850d0eb915362a6841c92db045c4508114868f0d1c4ac45ef978a25b224ac4950c3217ba4d5c68715e9265643b81a1116b16bc465431f942e28544ca80be86330c7c45a83188ab711d42ad49a9907a20a414f49a791f60d024d2c6e50b71268e00284fa89c721f40cb8483012e0dca1cbc4e3072d26864bc84ec933f105463e44c398fa107403641418282130a4c9ca7110ee21e454281331325267643e85e307d1084e109896c93372eb44cb46418362190214cc12d02310a5e6058c0d052e0a64446411190ee011408840c18182018a4cccb0f080517be2b985fb0bdd15de550895888b7116c2bb4997978625b24cac2c109f5264e232855493231cdc2d1498b808e011434445778aee24f211bc23703e9261e2aa8acc8d27155432b45138d26144a4c0cb9b175925fe5e1896d17d5141e002850688372c2c20d497593da21cc43a8a0312ba1c524a3c659121d17663ac8c888947128c12d843906bd117e2ec845e8b43149c2d047358e421cd2270c70509c118ee31d877e89d721d43ad847b09d5235e1fc819682830504222475d8a0a1a4c46b45f18eba17c215cc2b9053d17863a185e0910b221414f48d98d4e23cc355419d90fa06740da81948d77170c2e088950d760a7a46bc4ef0a2623623c0c7810a251bd624b86cd8ea61cb21a2c6f50d9a235c1a2467d8cfa251a4abc8d70d9a255a212c67d08491cd637a87348f6b1bd43da451f8dea147a1c9c6cd07251c5636688d70e29104636688d7082114ee366853a88031b3446b840087e71b341f940038d9a000a2aac8d70aa9102646b86cd08111e6e46b879a8017235c0058abd15a913be33e84ee8a2719f4289496d8dea2f624b5c8d71571256646b8ab692931bd45ed48858c8e1dac47986a68baf1d6c269c4390d41117e2eb845f09a110f621e84d28dcb1704442440b81ae1b92072c0e50dc90f8646b86f50d9a0f8439a88e90815243e33e8783121d1e7612787548dc70f443ce44ad8126025c42588750136063c25688831292214c04d8093012e0acc37149498bc6214c00086e3129221dc1b2835706fe21e24a4c87b0b2603d4429861910b925061e685ae8e371c6c20d49338eae1752371c883109621d40c7875712660d943348877128a1b8a499c88306ae0dfc43c49318cd2241210fc811043d04461b8811084db094c369826c922f200c4948754850b079414243f785920fda47fc30d0622099a2a3c63d0a8d0b8636982e091d3050c5d2467d99a20f4c669413795ca19f209ac135026e0bca2e6c3b700ca1734495880291bb1114477844089a713b4269859e902b035c40a48d7955a15ec55748d580820972468c06d18f91c76338867304b5196e38e865a80e7020c128807285170a24454828a919b220c16b83e50ab1230e12d86dd0df122fe3668875140625741f948b392d61b3636688748aff182c5d8457d8afa15fc12d454790fe1cdc2a348ab88f61c02045c25d03aa022a44cc97f090209742f681f49123106c57a8b0a900f093412c42838346319a140c28111ae0a0a37ec8070ff90c5e06b831680d3099c03486d088371bf420d43458dfa0d1232dc6fd0cb5100e37e84028f471bf43d143898dfa0e221f0c6fd07c1102e37e840a911320c42bc87fc900f2444403406b892e01aa443c4970e7a1cc2435c07d08a6161443d46a58876014c49886a4876b0ed41fa46d790fa0f9c2b7425384a61b5c43f486591060b3c0b5c36506a905a60b5816906d9218e0788334908b0f1c1e9880490830d9c1b281f3085e21da41fc4910566078a412c729124e1cb228cc7570a31208640986cf10011fc610387eb870e14fa3f3c52112f5121e36984868fc32be433e868711a11b060ca8539130110b6225860f085a21ba16ec2dd110515be43e895b115609d22b2ca970ade2a620accbb90d822eea083c159020e15922eac7370cd217523e3c7530f751f0e496876c8f7724b412d866f0e59037606e887a828b214c06f80cf096605123d9c005053d1e861be83348f3b03c44c7479990a624ca3bac5350a351a0e25486828eab1afc3fe474b80ca0edc402474590f206dc2454713904a17142da46fd963206c458b42f585ea) (ReplayFast.packedGroup 6 0x9a403480ca80c7018c06080bb0bd917ae0ec88a28b8f21fc158807904cd0716477868c82fb21d43ad83f9036e05f40e284668b5b160c093805113c1169e093802d06d9163e16b88828a932044400451b91060d8c16b83508a2b01f44bb44c5922616b42ee44a790b221f2220c8950ae620ea15ac4c508821bdc03e82b504cd10ce36485488813038406780df0f8d0f7e2c7893c87b315ec0a5844e87af15e4417844e874f153c28d407f8916049c0168918807b21d401e83e710fa0f9403f86691209077e0ef825c8733102420d434d80fa01ec25d426f84ba17b447b41e580fa171c43d41cd8e3a241208bc07d0f1a13b2071c8e1090100f61f3887d007a21dc37386e910ae1f943fd87f700fe21ec32885f9092210cc29083f10b4e1772044c6d310fe0754485403d90f60d941f3887d007a12ac43a403d90ea0f9c43e83a707320f94471807f0eae21e41bf80e30da621fc28c866910e61ca40e681b10bf2022401c803f007a0a4c4f2403d87ca146443986d310fe21e408b83a7073200f412c8079094e17dc12e408990fa17e40d8873f0da625e4044812f126907361f3807f0b0d038e3ab8662815b113412d84910c5d00c643c81cd00620f9c43e83a707320f94471807f03ca09bc369887f10ea12ac1a686750e521cfc07180ad0526278a071c26b00f201ec071434d870e0d941aa426f83ca238c0b583e710fa0f9403f86750e4a12ac43a41e58eae21d20b7c12b02dd07361f3807f10e6125443a416f81ce049a054c365062d00c61f3887d07ca01fc01886d30e6e0f64255887480630f9c03f8031092a21d2018c07f07ca0f9c1cc83a710f200c41a6887f10fa160408b887304d2205c149803d02de1f94054826700fa01e412c82a3004a12444bc87e709d905be33a890510e902a633a887d0e7e21d425584d4806300c443a807f07ca0f9c43e839909561d5c054887f12161a7a054c49510e500c61f2803110e6146443a403190fe21e41f3887d022e0e9c1cc83e507ae0f7c471807f04d204d41498669007a21d42558757120a1ca439f826700f209641518039092200c405481190a9e17aa018c03910ea1d5c255866911ea00c405b843b04ba0734160887508a2112c30c816e839b0dfc47c411780fe0f941f383df07ae0e641d3893310f627c443e81cd069a045c3ab8874822f21e433a858110fe14544398269051e0a4c09a81e50fca045c2558874822f1ca439f826700fa09bc32188a1007e097408b84ed0bf217da137c5fd04de037401f89a083cb241443a41cd91c60e9c4f881cd03c9045e06e852b022d190e2c0897909da190c4bd416b870e05aa4f8c93303a221fa30dc61b08d527ae30c85b2904321e41c3882093d303cc2da493387ca1b4c1f3887d126621d2362c6690c7d1b0e334842c86ef1b14361837693cf21cc15d8066890721f42f1848293cb01ec4c446bd8f0a21e45428a8d0d791f865658ae50fc1120e43e81a10905111643984630e72111209cc13910f1278e24a887310fa18642bc84ab0b0e0fec0d88877119626ae1b285f6881322cc3c28a8d0aee2b3420489ab10f50b960f282e50dc5210e646865910850d4e1bc835293a71d6c238870092db25b443b49c385ba0b5c40049af83aa20324a1c883059e0dfc1ab490f97221aea421c783121e1e0442c84068dab21fc36a8842856b0ad44a1498f85c6263a09fca97153221e409f89d292e7162c4b948d58232022446a490b8d7e0a3c13448c9890209a2410c12f00a2160a3aac2550ea9203e1b288828b3b21ec408859c8eeb208444141fd98ea07f2193c327040e214c33a87370da61c9c25588748d8b225436283768e8712ac4d7455b8f8a270a193c32710f6156c16e89da8ab721d443d87750bf2214c36989af0ab61d0c2fc89e28e87153c46441df8bda077c19944c190e61d0c21784c08eeb12ac43a459b901e1e1c3ff4327864e15cc43d42418482242a0e3c1c7053d0c9e1938874872f11343ba432790a627944f383e710f617e4328859b0a9e0c9c1cb451b8ee6146a4f3c3870a7d27961f287f0872f1cdc25585a307f61a7c1cb80bc939f0fe44e749af8c3226ba363c6190b161b1a4f1c6650b0d20ce28f87b68be320cc2f849e181ce09724efc56b0aca0a7a440c1b51101277650b84ff1429057e0f9815e839f1d0c0e749db8b02214c24349d98b02275e40985ce8d8f180436342df8b160b7a198c0f1066127561f6835893a704e412e43ff8cde0ffa071c03d0d91005606a80e300290bbe3ab871d05dd27463a984ab0d3d240e63a833f1205273e079836c8d7b1af445c85769203325432c48f781d20cc23d6c737017a1cb235ec34911ee2562196c0e9067a0cb22f5c5810bf2166a2f2c7710bc9173e401892b0ffd166e2f589010b3505665d287b10f5a2ee45dd815917621af430585cf08072bd42014839906e20e24d9c60b136512f621d84bc81f703ec29484168b6f11ec2db476b8cd215cc3b549cd90a60b821c0c3811105272e00c80170036232a4e4cbc70f6925d64ba89c78cb61a1c43d49c590f61c54343865a938718f434449c185ae219a4dfc77b0d11208616b82188d772e9433b87348d731ae435d404f9596013a2ddc5791041103e23785ba87fb103c1fe49bd8876053a4ddc8530aa5109628e8bff0fa21092270c4030825118623084e08ed7))) (q (ReplayFast.packedGroup 6 0x24b405e8728888f0f1c223450381da12e2260c87310c2181c23188fd098113a6214855a843f1d9c10f446d819e02f423644e593d6235c2d940a591061b2440e40a3814a028c133447388e61c1438044b3907a20a4176888489471dac30c88288927025c01d80b6857315ac15c813e82af162c0ab44718dbe02c21fac14b009f21ec560804e834f069c1fa440584b6192446143bf8eae19a444343bd86ce0e041ab43998f0e087a012c0250ec10d7e12787fe8237083c106811b0fb10b7e03283b705bd046e076811a85e312ac43a42ab82760784215423583fe27520cdc365128505f61bc8385111904ae35a845081c7038c135411b84b21a6c20540db8256036c08d41038da6166a064c2cf077d02c641682f112221ff2055c0f30161029e23985030e0100de4b781e2806300dc018887d0ce6193c3a8882d0dbe0a8c07080cf01be21d4341892d0a321eec21c884d108e21543d688730e7e1ccc441810301920e043e588790336029c43a822d040a053c23d870109ca0fe430b89cf032e223c2bd82350b69029e35486b708960b04155856f036e053c04880a70156023c1ab887f08f6058438088db0b4e0a5412e893505f207d2064c88310ea10e4327882d0546175c35686b30896032429f887910ea0814299814f02f90b160d1853118290aae43a853302f9066e1c0853e82fb164423d84e50b6a0fe42bd8196829f21f445d856e828b0b744334103820621d201bc0310ce61d44441803710ea10e432786a1040e21f41f680c90a7d040e4e98471030a13a2064c6a1070e21e201bc03110fa220c1f68381006e0aa429f403790ea00c436f8883029e1c8c081887d10f2211c42683ed105a05f4085887d07da193c3a882a3041a051401b840508f61c04272818507f2112c06483bd0a6616d20bec3810a7d040e3398751020610e443a410387320d7c427887310ee25c41fc887508f6040a0a7c6df0ea2053c33980e101be1cc44968874829f220c39b887f0e7a21cc0188493006219cc151814f040e083443c817d087221d20bec87d0e7a21cc04d83ed006e1ddc35a873b0e2e193c3a8882d0dbe1a843e682ab08e605f4380819703360dcc2da878f0ff90aae35786b5105a0a7c06485330b6a11ec43a414f90f21ad4018887d07da1cf4439809b0e6e21fc38c87170e7e19cc3278751105a1b7c3bb88750872053c2cb87fd0eaa1364155887b08f6101416287010682061423344938ea2193c43e814507da19cc49786a9087221d20a2c673040e1aa421c8874806321d4018888305ba19cc42984b30dbe254c24981450c9e1d4407080cf01be2514251843910ee19fc22886ad101e081c1c08354806319cc42984b30dbe254c24981450c9e1d4441680e1019e037c43d85810ffa21d44a284a3087221dc33f84510d5a220c2c7820700620e0429e449390a61b7c25986730c9e1d4441680e1019e215c085887910ee220c0a7851505ba0b5c24987fc8a2b0d9433144938b0221ea236c551109d118622686690b31115607980f10b6110f643b88570abd109e441820912c51006441837f05c60d5a1f5c32710ed0a26145828908fa186424940098f9a00221efc7570d8900263af8008838b071434843db80a623d21d3c87701b604ac4b6439b88aa11b422943998cd6109a07ec0ff01fa13ec43a4397807a177a1a5c1b10bf6064a194c3db152e0bd44b48a7114de22f454c42a78b5a21e2143c0df072d09be369890a820310041cc40fb820203ea0d7c78d0a2906a62c983a682d705ac441416f82de21e208bc37f10c900560078014822b0af40d740d188c221fa038c09b035101762a3887e80af1ba41ef40558db21792025c0e10dd5005e00d8017027d0126010801d027d00ae0158882808302440558328805721e415382a9041a083c01b80d102c200aa01bc87d117609d2015c0d110f615ec4298879053a0aa402488750956012c41a85ff008200dc01589790696160a025c8790092169c1bf404990ea03440b28675054a0a74068820f041a21ec45d81170092214c25587570c7e21dc1b2804b00ca24d424a887280970344429867509561d5c31f829d12ca01743ec82b3041e01c443f84810af6053443c82a1054a012c040825d04de173c36f8491051610e40f4814f0d2d012e42982870dbe20c44014049840e07fc10780d1022e15ec429887910ee04ac1b280db135625b408a81b10092190c025869d00ae015208bc20f041a034443d88bb029a15ec429820710f20a74152867505d619442fc88750eae12ac2ca863f07f6150c30e8491087a154c439873307360b0408b85cf1016133c26887cb0d561da432583ea822f0b3c08b43eb87d6096a1cdc87f11b624d412e85cd073609be1e885ae822f008400e83d104dd034643c829d054a19d42f982b301d618bc16d80d1102a037406a8877022e10f443a411790f2214c43d85810bf221cc08b86f706fd10f64298757128a10f23e3c43b09a2114208bc965126a019408b46f790f2169c321c97d106918be42986d30e6e154c43a45f390f20a9c15282a90cea1f6404185f300fa21d44298757095618fc43f896f097621dc1b289428bfb133c401443d8922221a0a0c14108790c161b1835483df220c3ff82dd03dd0c062fc887a836724a43fe40cb836626b2060c5811022201205dc05108fd01a618280db0602) (q (ReplayFast.packedGroup 6 0x21dc0c4836512cd05be06a887f10f6276c43c83270a8e21da06ac0d5095621d206ac8750142035412880730e0e01f403b887307d6214c39e84bb10ee208443c8387036e13840b786750d0a097437a81dd090a094a06ac0d50d9221e41c3853e81ab0cac1f5887b0b020df431f88530566003c16d80d50fe221e41c381b70f5603ac35185a7087612043348435107e115c2e681ad0a7e089411085cb05fa0c3c0fa8265069a09723f8c00f0b2621da22bc873093e214c25d873d08ae20221f5c7e710f1064e0d885f9032509d61f5827486570f4419588788deb125c39e88248d071cf437a437d82961a0a182c2cf06fa07e4182402d929600b43a240e590ee1f1407247eb91061f642a247e791060fb43f842498492256454284648fc721ec34388908c770a7c3d4863a83b7076c43c47bd8aee22e400141db85260a3c0ed47318e9a1ccc398450f899e143c402471d8d2622e42cb44d38f8a22da067c0cf0e3a134a387c8770f8a1ef2174c2e90e1e1c3414f47bd88520e9235cc6b90dc91ed6200834f06ce184c3a8c63d0e6e1a42370c7510dc21c023d6c42f0e7a1a2a3d3c87d0956161a2f0c5e110fd000e0018959150a26d234ec349130e1a7453747858c9a195432e878d0f4d0e4e3c783928ebf2f244b546eb979226c2306cbc90f6917ce30685f28d8f18345d9460b8c1617ca35ec60b17650ca61948ace8caf0ca4568400b8652002a17ac2f5159d195617a8ad08c9b0bd400545ff92ae19522cbc9570cad0d264ab8acc849322cc1a4424591661e12001c003069100ce1588032817b02f44394239848a08e412484d10cd2228a2c9c64d110504be067812e838f07e40e344058e3a1012219c433110516463638882840f081c2ff42538dbe094a2c7c58f1105151e4e0888289c31fac441439b894a0e6a249c593110511b6409859086b3093c1ac41fb83f6124a21ac0df08d902be057887283a707740e94117822e220a1c4c66912a1013e21a804f10a622cc43a84ab0711013e441804f07da156416744358f5a1af45018002809f013c44182ce874b21dc2fc859687132a1419486bd0ebe2c042a387a684371d9c1eb404f809e21e4441837e809f013c35e8a030005013e0278b01150a0ca43af8ad10712266456087e0809f220c1b18a8506520d541a7840d11661af43af804f150a0ca445986bd15a22b043f0404f882613844cc8b03074a013c0bf818707de086c33a887910ea12ac26f86eb0eae135443f8681086a056c256843e8f5f171c12c47ad96062a14194875f15a20e244cc8ac10fc11e9e4cc83888f1f000c3c2432b81e20caa3c6cad70d0e1722143c57301ea153c29082868ed70bd43afc00b15a2197206dc37101b5150e2a188768eab269c259471181da1c420bec883076205f2208c411138d1cae5d28bad0425140650b850114291c86268888f0f961aaa210c3810d8d0fae21083ea862f12ac43a40d790ee035c18b89af12d91c6643f828f131905f60be890906ad1c1601e885913b11bde39d88470e510f7e255885307bd1bae25583de8dbb21fc12788c88db32fdc478444784ae111a363c3650d2d1ab61b383630d2105c6439842f02e11a862b9861910791a7609988788d0700f43f1467f87a60f1c400458f86fe163a336c03d05c60eba2f7c9970bde23a43904563906e22aa2a1c5430ac514de3ab85368cd721e409489bd024d193634d88668c7f276c49589cc8c3b01941db844d07ad0936106824c847b08f449d45ff87da24ba21ec87701c2033c3e28429087917c620383ef07f9139e43d860709cd162e3e6861d10a217c205bc06d0b1500e612c86c9007202da2dbc8310b6d094e12986d30bfe0a2a317c7570db50e6e374839a8bff0a3c43f4043808621da2fbc64d118517ce3d387af11d22ec2232c8b308c91256441836b06a9106e41c86dc8043125443d401b8042006c464887e87eb21f458183f50835179e54685768bcb21fc179826887430f4c35f83a1122d177e2d38919024d074e010801b03a5144643986050a21175e28c89ee816719a44dd40678166019c46a45c995c62be22becba50cee266a276c2c3051a0a2a15cc8570d8d00ce39f872b00661ba428a42378aca0ae20e9c48103a608da097c60110f615f4295845709d9044e21b812a8087010c097811281cb039443b45b190ee10bc2ae45ad90f616042ee459b88760e041b6456181e60fc20afc87706e2158443b40a182be220c16c82db0142178c43a851910e515862fb88170902010c08c455f8ee2192c3de452d88ba2372283c38106ad013643b88570f8a14ac02644ad88761a8a0afc875095a21cc28c82a902bd0f2e21d82d286b30edc22341f3803e15ac283813e83b704d4153418f876e093c0c741c786c60e1c1ac418f87960eba0b3c87f049617220afc18f10f221b2058c44d016102f639e8877085e17e429684bb02e2115c05e866d03b607cc0b385e7038d02f639e8877085e17e421e88570a4e14842b080bd02bd135633484d481cb10bc2af40d581aa03920fec211034610640fe459990fe0e7e1db8934807f0974406803f073d165e295843c8b2700f4200459190fe01940eb826483ff19d40ff89048b1f0b3c34b458b98fa1f4c421448d86c612322a3ca8506521af45688137159a17a44c94543921a157203fc87901e20dfc040807e8a2b) (ReplayFast.packedGroup 6 0x71a07dc52b10221f1407d863901fe105a0a6c8d3029a063a110cac1159507d630c887481cb039443b41dd91060b8c30f40e58a5603920e3c88305ae24720e2c7c50f5903063b380c08383030440186e90f0d06b639f82b10e5d02ce39e84910165020e333808283231b7c0c840b7929208ec3af401398061ee460c81bd042202da007c013001e164a0b7c87706ca0e9a095c37f0191046e16885ae81f3007c09f40f78cea12141508724818b13e4062887281c319d439f829d0e4d035e3c68ac30fc102a65cc86bc813f0b5c0e34085849e0e5a02dc87710fe0d941d3839e8003000400d82e3078e21e402d81e90b560be4249405b80020edc466805b10f2006c1bf82e30b2221dc439887f0c661b4c43d839d00ca199c01e86f90fda1fe4042809b0c06250c01082f9079200d40798875028216e42e08737085902161db887f00ca21f4042837f05c6164443b860308961cdc451400190f202a443c809f007a111c000820f06e621ec43e85f910fa214c3d3887481a7214c3d340a9807a21dc1b28400813f00f42a240958fb22492042c2e306fe164443b887b0a4e17e42e085ac80b7038407b80f900ca0edc2a585e080430d9c4a1401b80b6015443f837d007a006c16b866710ea192c04288d9077a23340108095007a006c02a887f04aa0b5c1db800100b6199c43a864b010a23640b783af07a61dc404d87770eae050443d86a9105220f421b81c1053d02563d6887280b7006c33388750c96021446c802100aa21fc1db8255007a000443e8317012a003c04f81d90c62016c32588750cce015443f80210036021446c809f0c62076443e87cd0f960edc12a82b10602099c43d807d0b02034c3ef88490b3e1b9444a84370e9e04aa02dc873085e180415a84f300b60d6204fc7710df21fcc069409590fa015443f83b704aa0b5c01e80e101ee03e404a809f0b8e0764056409f919a199c16b803d10e6027c1de81c4813f21cc300842f062e1f343e5805510fe0edc12a866705ae00f40ec8631056a13dc27a8605013e12fc43d8581099e0e3a04fc3bd0d1502563ec87ce810b008400d887510f6021402a887f06fa1acc35886af0d6a015443f83b704aa038407b80f9105e15e430989a90c4223ec30b8341099e112c1b7807d08ba21cc158826703b202b2042c87d01c203dc07c8491015a19e4059405b86e6207c43d887d0d42088414f40218036015443f82550cce21d404282d710f2192c01e800110ee108446c81dd004221dc1b2805510fe0edc12a82d70002016c456809511b6035a02dc87700b6077416b8365007a0d4443b8001013e21cc24c87f3014206b42c3409f90fa027c1b9811a8043008443b805510fe0edc12a82d700021b9c2af80a90f5d008643981f50fe608941b98020844b1fec3f782d70842236435a803d031e0504259887a83eb21cc35786b500aa21fc1db86670ee2192c00086f90abe19e433d831910f607d4265845d053e08841d78322844315ec1b9881f10fa186448a41f58bf60d2c1b9887c80b707741b2805510fe0edc12a82d7007a00042af80a904b2016c133829b06a1077616b8365007a083c1a841cd82e2159a0d6c5fb10f5064639e838883132e6c32f412b8cce04aa0b7c03d07560dcc10787ce82830fe430c819081a721f418b85e8810b192c069401b90f2006c042887d036e00f40a5819710e61364257816f007a21e4042887d01f20384248801b09b206dc0a5819710e621ec4ad81b1095e1f7c3fa837d10fe1ce4231814082df19c407080f907520df443f414182821112042c0f701f2214c0708491039a21d200dc01b00aa0edc43f401b81c203dc07c80ad09221dc4325801b10f20dfc171803d069d006e5c880550382021400d8853039a21d200dcbe30cee2e94542800b15ae21ec343879f15820ca42e487a50f62147c19f8c6310fe0764610803d160626642bf8949049e14c41ac87b9037a21d428c875710e627bc134801b048a0a4c14a813f063e2a342b1857717ee0fd46018b9918322eb4108899700da1b643e981a318ce31fc4838a030a761a4c32d86bb0e82043c3ac8c890cc214142038513192a143206cc251100d035616e834f06fe220a05ec37f10c5020e31a858880ef26d4349403792921d7c4748bac801b0cac06a83ef07ce003443f86d313b221ea006c875001a0e1c43c400d81aa06341f580a107de00340c38083006e12ac3ab869e806f1afc05e82db0d3600dc03b8706817b1afc06c84ab0566124405e84ad086903660f180370e0e01de03e8077097621dc43c880d054d02f643b881510f1020e43c83eb01aa0fbc0b783eb014203541f183dd031a003443d81dd0f3205fc35f84ed017a0b6c34d803701061c1c43983c300fa17ec25d848f10ee10c414c40bd87d6077406a83e704a6121435f80a107de0634006887b017a0cac2c0863f051e0754255820b0dea1ca4439873f006e1c6413687ab00ca03620b7c4ab0eae1a7a06cc07d01b102f61f580d5001a12ac0c683ef01420d8c1b288df06ce02f401b88790f560c2c0448930801b21ec1f584ab01aa0fbc00687570d3d003619580d50a82061c0b782a30dd21134248800f001a028443c838700a600e41b6856110ed05be26f887281ab03540a481470d9221e41c3853e81ab21e406a887f02de0b7436980a1070e21d419382750956))))) (q (q (q (ReplayFast.packedGroup 6 0x21d415a815f10ee0d94040820b02d6220c01b885301561afc48240ab830e05bc43f88770342272c240822b044e08b40558288831719a43ab862f01ba112c329893508a210e430e415f90e6045442986690e7a135c43a411590ee05ea069ccbf06e60d62040c6d310a619a439b855310e901a61b1823480b70d8c1b3807a806f00dc0348874806f214c02d80371106160416a88750eae12ac1bf82cf11f20f4407883df10fe0374329818b11b606c432185de80b721d402d85f901a5016e441887705d2045443f888310ee00dc1bf858105aa21d40af84ab00b616544328675034602040e984690eae18bc0d541d3817a057c255887f10ee0dfc040800901ba1d5c41386f70f8e160a0d5c7730f221e4c067844c834719d435f8904810321dc0b780bd059e03c41e881e70f4202042f688cb101a0144320415f82f621da05ec2cf07a2078419d80bc822b220c43b819b1106160401e863e81ff191c35783b280b721fc43b83650956214c01e82d7049e0edc08a86690e32037402d8827036222840d580ff06ae241428b87e50dde26e206ec73f0562135201bc0370bf2034c43a40698bf2034a022cb91174a19dc4d9404395822b2a01bc877006e220c0cd4037806e29c44b4888310ee04cc1bf868715ae2c0442c803d197e21d41a386550f0a1e344cc804500d2308406e887f192a010c4418877008a0dfc0fc88648087010c56f8a850525037636981ff059e1252034c883055e01165808a7112d2216443a83470f0a19543c689991722182c441803d197e00dc3438ad717ee0f7c43f8be30a62147c3db8c95008a05ec43b40459842010c4db8b99031e300c60c81fd11e21e8c32d8877026629c4542846515821a4a021cac1159500de01b888310ee01a41b58942806f01a44418859007a010c4418877008a21fc2988bf717c62c04538896900d2037456082f50f1a26640278a05000608844db85f30a3e1edc1678c63007a32fc42c813306fe1a1c56b830102f61a4c610865b037a2e6c01b8c03183208440368c95081a19f439581ee81bb216401e812080d3220c43b819b10b20d1c441803d0242318c65f887706ca01a45c8813314e232542c7887f0a622fdc5f18b010d0e2b5c4b4864d0f3e13bc32a878d1332182c28f87b7184206f45428465130e26dc5cc818f18063064108806d0cfa319c0d188f10f46196c560869280d3220c43b819b008b1b4c382404391060d8c30c882f0b020b5417080dd0f4e21fc43b81b100861afc3ce81ff05ba0ad44a64043905e0b8443f815f10ee01141e7836300860aec311827500d220142e7800503a61dcc24889a90ce61d5c08942b587020e1c25140dd850e17e4417858105c2194443f84910576075c4b985cf0276137413282dd096a12c403e886b01ba0ad41fd407b8e6e1b0a024c7c10595005e43f824f076e1c6400b804900f60af42cc407b8cd221fc1278a97002e012411b813f026a1b74357807b131217aa185cb990af90c065028a85136904f621d848a80b7272c02d40fb885e17ec31a813d02ee112403e80fa855f0d8c2c7410f821e176209ec749055e199c09e42f78d021142174c85903350b564298873093e17ec2c38874856b16a437d40338ad6159401942ab8e9a1ccc39440138be60a6c28f8012854f2fdc5f5876508490a6e5d283b501c10a4e5388be308ca14c45d28bf7112217cc1da80e10a3e300c3db8c1903fa23c4109865b15821a4a040c08105262292121c2f711d904b642588c482330b5428140db932a0f4c47c88770342272c2f688cb0972001407989a481171afc1af406790e621dc0d089cb057601144f3837101b60464033808b132a07841dc83bb079a2264121812c851f2b7c1a4810d130d084e5cd8bad04250a0e0d0804501b509d643b8827023107be478828282cf21fc125828f0556059a0c1c943059e0bfc198410991b60322070c67712910006000887310ea04240c180e082ef23fc4a140e190ee220c1bf84390a5617e44088581087612ac42981c10e861e9c411882b0a9e026c24881ef059e0e6433a80e10d2e0ab402b855306ce1f6403e87330e7603b41e5812502ee15b44758542830705ec084c8750c320004408858110a6060c43b85f90e8604242a7849103de19d4482418b859e236c45a41838336220a0bdc88306fe0b3c2c84121905e0302019c7b3027d000613a800110ea21dc29585f911060dfc01985450cea220c1bf82e30af6206c3da85dc806717e44798619087621fc12784ab0af621cc1ce8853035e0f141fd854f030605ec0c580330242038a13ac88306ca100212bc5c3081d04461898110821b01244d1410b8b1612ac20d861908f620dc1c484a30e761ccc3e584408003042c00087370c7a19a408686d30baa1a540ee869082170d6443f4109821604242fa410d86ce1002000c29b10ee14ac2fc843d0f8a04344418275064e0d6440d82e306fe15cc1e382570cda1b543c380010606248c301825b0c760fc407984b88537220c1bf82e30b2109d61ac887e80ef21dc537856b00ed09b641784b284a717bc5f5423b951a1ef2094c43b01e604a2065c01b105e032c2dc4231932e1baa112c23105d107ce24f88530321071e19681de816f0ed405b418f973200da0a6c98703e60d2208fc9870aa9043608f810d0ab900de363803681ff220c1f282d7029a) (ReplayFast.packedGroup 6 0x16ac13982790bc609ec1c5885f128d003635c800d112907060dd85e4835f280c3c74183830609220d5c533068215ec27241a9895e24b419285350b65069e30b8621111d03e634980f90e390636378898302b905fe43e814b0dad02be02380ae82af17042d0410b8cb603364f78596801300241ef88748013002416788828013000443a87530956002443b86df11060dfc1b28662801300241678882801321d400086df10a62744441800910ea17e442986650f4d00260008157105a21d43a984ab0b021b7c429887f057e193c018810b001216541be80b108ee1b84329817e801300040ab887509561b7c42983890e660bac33480310c9e1d4c43f82bf001220b42c08721048e202c0c68315019a11dc0bf86e0831b1b7c1758731098e17f20abc00110ea1d4c43f86df057e12ac2c088530bf21e9c41882df0c3211ec0ab818d110611542a7855106fe198c49883ed0a7a0a940d382fb0069069e36f887f04d2099c435825b0c92068e14a8700831b0b741688960819b095418b80cc83171e4425e848a830f0bec13441839172179a021c0031172010a0bfc86b052a14220bbc0fb080d05be282806d067d04be633812e82d72e9433b87b082cf1f44468815f822a3234203865901f5056660a8382829b10543e9413f882a31fa036c06d0fa504be0368c7e825319343cf41258f361e7a090c64d0cb9045665f8778822332fc3c140fb997e1e0207bc07d08a500be42d86a5005d038e071887e81cb17dc12d40238b06008a03fc8a900fd019e1bd806681b7000c0a640cf81be033a069c247047100e61ee803881970c1444140c1814217fa05bc585073502ce05b829a814309241a44069859e0dfc03440818c06229a026c38d038d010e1c98576807f147c3dc403d97220c2a01bc4510b361aaa011c12508fe03cc1fc85b2801b1ccc451400191060004167400b86ce0d5a000c00110fe0f7c43a40018016220c01f802310a60f440c1800b006e220c01f837d043e030437486e7007a215c01b8883007e0034005852b004619a43b388110b021f1400088830046066a000c70f009a0e9427e80010f2a1e5c3c486a70cf61dfa01ec883004621dc0cd4023801600dc441803f007a01cc0db80a102fe06341f183dd07a2008c4418037007e0df41f7800b105e0302011c2e506620dfc031808100861d8412c8023091500fe429803f007a002c0598877035e21d4255875701ba0f7c32981768167220c01f819a81570d6c1bc8356807f00dc44182f100160f9c1f7812106fe23e440883ed02fe15cc01e866910ea18643178905007e1b9c42e89951196036c1e9884503aa09bc35a81c10ef61df408884230d19010e01b888307da010a040c1190612142a01ec03d10e6010e28c8874807b220c01b83ed10da220c01b837f00d20fb4439800b0cea00f444180370cea0dfc034800b10220fb443985fb0496010c01b888307da066a021c87701ca073c3e280fb025e215a01ec87f039e066c43b4013828e2052005c00b095621d2005c85310ea004c01f803d11060dfc00580f107a200dc0db85de807f1d5c362887f01ba194c46d403d90ea00dc441800b001a0024334875710a606dc2c086c510fe0df401f82eb128a010c005803d005621b2021c9050c5e0aac23086e70102124201fc01310a600dc441800b10ea1d5c362887f01ba194c46d887702de0d9401f80bc807b00f4441837f001603c41e8803707da004c43a875710a606dc362869f09aa1afc39f88db0bbd00f60218875006e220c005800d00120fb401e875710a606dc2c082eb0cd21a7c4a282ab0c5e1b9c248844d0103217429081a908d2185439084d10a1e246c3c5815b0f820b2c2b881288087004c01b800b110600f42c0863f10fe21d40bf875710a605bc06e865311b6232c05e40139106002c43a885310e6010c334837f0026220c0cd401390ee004c482862f0dce0ae2035c6d300d5010e43980371106137c43a403986c20eec15e81a6802700ac29f400b801612ac43a400b90a6220c1bf80130bf221d43a1854f0aa2124406580ab0026214c2fc88750e86153c2a8849115ae1a1c2c08a850072220c1bf88f918ea0204631803706c60d945378969151a280c3de86550f1a24c4005879f17221e944b48a8d0f7a124464a8853067e0dfc43f853117c62fdc1f6824b0562081c12680430a7a236c56f80f7041e02cc201815902ce27bc022851f027e02fc60187b70e2a1c6c5cc857d01a60a9a065c7570cc502ae00988530bf221d43a1854f0aa212441df887280730c5c01c801310a60a1c2fc88750e861544248893080cf0f3434c4039806e220c01c808110fe081c30d866910a6004c143882f0bf2160417588750c32251435087430eae128c48a849108961f2c3988451112a110423a80cb09b900e6429801310e600e41df88748073127c2c086e90dce07d442e4013910621dc0cd80ab067e220c63a803d197e00dc0c6815f02de020443f88770342272c08a8c2115ae1a1c53889690c9a1e7c099853117c616040508c6317ee21d430c80390a32019c1248b910caa2b043c68acb0f4a2b7c64a840300261c6c3498a8508c900e6388837f0a8200e4128870300ea11f40ef80c907a61152055c883006e057c43b81a1139605bc08a885305e2020443f858110ea186435089150316220c2c0882f022a)) (q (ReplayFast.packedGroup 6 0x840df40c388ba030a0c9c65b121e05ba0c8c8730d5e112c302852c830715e441789a7122905fe56f8acb008621e20becbf70a6215320bac167042105c64398607068621040b8829e82df1d1c16241678a621f5a0afc19b1105055e24b8190827f049c007810e825b220c1678626824b125c3cc876d10fa0494093c31b094d049644187e7070e14fc49386750d05043e441838701f103fe17a812081eb03d42c684dc81f31b2429f40d98e46127406c40dd84262faa06cc49b09b90036634813f001a176c0a6815e801b31d400640cf8efa26fa061c4f111b902de6318c67027e241c32c80fb02de17c200bc01704b902b637386fe814b1b7c44440a38dbe20c418e408f9062023a04fc25901b20a12048c12d04b1023e3678802811b22041ca405998ea318c19f816680af01e4236404b9272016200dc0fb0be1005e0f08898802b0ddc1b44005800a0b5c4414005801221f400283e711050016002888310ee0d941ab85a4801b1f542614005801221d443e804b11060f9c0bf809f001a0e1c002873705ae14fc21385cb0cd208141b38373032e0fe42bc8915107a10b2002c66911060b5c441800910fa0f9c00685cb06ce006c0cb809f036a06ec002844903b2015a002c00d001221f444183e7103a088c115804b10ea006c0cb83f902fe15e441781b5037621fc12789a9000a02ac1db80390762005c49c82f3059a236c13580c304ba01e400a80a480af21fc127888307ce02ac1db80390bc9006e0048883001a21f41f3838702a60544364853e801b19a4004887d11060f9c00d819707f2012c04f800d02fe21d42bc8915107a1d5c39b8113114d006e441804b013e003416b800910fa0f9c0bf88750af605440a98757105e204c30180571026180c3ab83e70cea1f640898737114e006c48a40578f9e19a408987550ed1006e0ab86090362149c2df85330e6e0fe431088fb013a06ac38987db09a2260c37688a2801b0024441817f10fa0f9c0258875001a19a43ab81130036065c1fc857904da0e0429f401b90fe093c004887d11060034334804b10ea1d5c08983e702fe15ec417801b07561f3c3aa8769016e0a8c067837303d22062006c009110605fc43e83e7009621d433a800d032e0fe44178579122a20f417687570ed211443e58439001221f444183e7032e0fe4025846b05d605fc2bc882f036a06ec43f824f10ea0b5c1db8039076202ac0be82f312721794163850903b2225403e85b900ae14d4056401791060b5c0be400d8cea21fc1278009110621f41f388750af605440a987570fb20edc01c800d001221f40a8888302a61f64610887f0a62027c5f18b0302fe06bc56082f50f1a266402288750a3227bc025801b150a060c1fa803d17d61f5c10882eb0cee2b5c3438129172213bc5d287b10a3e1ee407f8c63037a093c1db871905ae19d43ab81130af60f9c64a81bb070a0d5c501836514de119407c865b121e1d1c0d28c67027e241c00b83a3105e21fc127857b0cea24fc05b80f3054612a409385a706e603742cc8091011a0cd200bc525024a01b45fb810e801b00340cf81b510be138c25781d101ba09a40518265026a070c0f287df0fca1c92006cbe3013e00240d7887d02a2220c0a987d910ea012c0bf887f00362a140c183f5007a2fac175882f01fe0b5c1f380ab00720edc6318c210cea1d5c0898ac10af6093c00b85e503b2023c1b985e3054602dc0c983f902ea09b423587cb001a1b04365853508ea02b20c9c09f0cee00240d7888302fe2b5c343812916062e442778ba50f622f8c28f887f0a620bd43c68999008a1ee40de804b10ea044c29287d7042201b454282eb10fa0f9c64a8483024a29bc5fb846517fe1a4c0d2865b18ce243c09f8907021f1d04087875c824b044c36f864f0326119c4458563053e166c3e5870d0e1203cc0d38488816f20bc23780b70b8615d412d40ff8cea012c43a800910fa220c0a88757022621fc2bd817f0a561f1400d839d10221d9c07f81d903a21dfc2f181250f5103fe417852b10fe093c134829501fe1b944d486110b3a23ec0d4807d04ca0376434892701b9027e004888310fa0f9c04f800910fa220c1f3851b001221f4441804b10ea0f9c0e3819707f205fc2bc883d122a1d5c33a88cf05ae141c3b441cf91060d741a941c7801221f444183e702a605443ba411d8ea604720c9c47b106e06aa08dc3910235052e22e84f1099904962e1883d113e0c92042c0c11121012e04288130da6012c004887d11060f9c1bf82e3069e100443683670cea15e439b807107d2064c20f807b8c0601ea05dc1350176120208dc1bb07ed021643f804b078e0214441405985e60b0c11f82cc80970f1c43a800910fa15ec460815102a6220c0ee84010fd619a41b3875702361cdc369881300b201c4396872f0c061fa403d85c111361b04079852f131e24b40f4804a8237002443e88c103ba054c0a888830fd621d4219851913de2c0c0a58ac1035e0bd43c6899917222e942bf868715ae0494209860b0cee272461082e306fe32541e38c7510fe2f8c29880450f72046c004887d11820e741d68151038d046e631819b067e046c47c81bd14de1f4405f824907ea00f45f587d704222344646875d1206319c0d28747121e196c5018596838f21fc43e888308020b8c1e380ab06c20c4417f8269112e) (q (ReplayFast.packedGroup 6 0x2458184ef14de000c32a80d71332182c610853117ee00140d58c63105e15e443a8183124e07bc5378c21172221d428c89ef150a11940a181df128507be5d287570cee14642bf8a8502a227bc4da81bd03ca22444728231039208440a981a517fe25fc5f1805590261cdc02a845b089e1dcc3dd41e59406000c147887483bf2b5c501878f0d0e04a40048b0309de29bc001865501ae266430588770a622fdc00281ab18c615e443a818311062b044388891015205440de810d0cb6062411881c90422054c0d28bff12fe2f8c409860300b5043650188750d26043406d412f8576220c34d80571385005639b82eb08520ffc43786f300290446441812f067e04420c9c67717222e944b485e710e22244472897f1842119410886930326054a0eec6d313ad07562bc881300f5074e56081d0818720c40614115906604520c8c167007e06420e8cb910d0e308456b853117ee220c4b4812909de0bd43c689990c1607344198126839b063c0e68890822b06f4449811481ab15e441886df0366035406141cd849221c20e5c92d05dd01ee44d807a838f227c22f8750838b19a42d1887482eb04dc0de897f02ea006a0cdcba501ba26040b38137032306f408a41778cb605da036c2dd06a9006e468806d003505de4c080fb8a622fdc11881c9042210644bf80fa824f06f409341158fa204520a9c12f02ed049e3e881c9022b045410881910be103ee5ff81a50336049c07d414d8cee25fa088c14d0037054c088801a82ef05dc19f41a98f5610fa07dc99f0faa045407d83fc805f087435b802e82ef05340bb419b933e1f5408a840701f703ec0a9833e8323064407d4177822a054c0bb419191a2054a0c5c16b0cad047e08f87e282f31b3c239844282e7062412940dd974a037209bc531026d03d6384817881bf037c07a416b90f21e3c11d4111991a04420a9cc8d1201045664a811482a327243db41418c1a1eda09bc60d0f7102860508136824317bc375411d932e2fb205dc0bb10f104063c9818a81f303e444140d98e3e0362074c11d10e902ae055888281b71c7443c400d803a2a1429d869d001a21e2021c41302d500362aa88b90181000606d812700860004006887911060dfc167836311060034439849f04060d5206dc88310e6010c000800d10a6127c1678203110621e41bf853c819f15e42e083d48087003443c8043024e02da061c5790a91023e0bc870b13bd01664098579011d010e00088730086016204ac1490c59010e43e800d10f201a4441401d808621e200cc01d003203a4095400190f20254000887a816f220c1bf82cf069d025643c887d012a21cc28c8874812b220c034800d90e602540f9800c812b21ec006800110f100364418875028200341d5887d02a2054c46088730a321f64436887880b31cf425b400d910621f4439800d09be21d2006c87b001a016443c88830335016643b84c110e90036439800d0a3221d201ec8110f0e113a006c88310fa0504006814702921f64167886d10f100364398875001a21ec41881410af600f443b842f0c0e06a423d88310eb621ec439873d0dbe19a424b8511032219140fb868e807b21e40bd400d80b221dc43c887d028200340a4814711060252006c87f0a622fdc0e38be3160627b4122805914e2092432a887310ea257450188bf0d3a04dc4cc8045112619dc5d28b91024213bc3d8851f0f6e21dc43c8133150a040401e8beb02fa10645ff887d15ae25d4487874102b202dc5fb8be3038e27b4439887512ba01645388a0310ee21e40998b03150a040401e8beb17fe21fc2988ad712ea243c3a0815910f61a1c12282490caa22fc34e8137133201144498677174a2e4409084ef0f62147c3db817d083232540068ac1068902de4418c95016d0166439887512ba280c43f853117ee2f8c0e38677174a2c0c5c889ed048a21f40a080cf158203fc27787b10a3e1edc17a8149028e21ec43c8a8500861f844cc80451126036c53780c10fc600f45f5817d17fe10640b98883192a1f6405b80590a7e05641c087410cd2125c48780c3082105ce0a0887310f6036c303857b0a561f1440885b102e6139c0e5844b0cd2071206dc87902f5033e64a81d114de27b4542846510f221fc2988bf7038e2f8c58182450492195406b8999008a224c33b8ba517222b5c43d8687025213bc3d8851f0f6e21cc303842f10ea280c06d89b7007a2fac0be8419039a21d443d881110e610bc0a0857b0e7a0bac33481c5092e033c2e9844f09ea148a0e6c05903061cf43348497039a00820e8c87902f505c61f78170811b21e41468291026a02320e3c1c710e6146443a406f841201bc36441c997ee14c444941c790e6071c0f9887d0fce21e20e3c87b038e000443c41c790fa1f9c43c406f80de08f20dfc1bf0ff906ce36f8831024e06cc05141c38a6210720a0c87910e6050443d81f3000105060a0887a837f24a44014171859e219a0a0c875028221f443985190056220c26f82cf10da21e20a0c87910fa06fc441887506fe0b3c43b82eb10e610bc30386690af21cf424b851909be174c1ab853d004213d40b882a90f5a148c0a081c8837f220c43c837f059e21cc43a85910a3106be0508ade818721cc30380c30ad615940c8888481df0f4410486c901de08f20d5c8110435030e06188728353170423d85b510f2) (ReplayFast.packedGroup 6 0x21d4441802307da0fbc01684df13de15e40ee8be31842001c0d58c630d0e003c501800916060034160853117ee19dc5d28b910f1e03fc27787b1106606f417a8883150a05ac3f08999008a07241088111034a2ffc05e897f017e014c472400d9106008c1f68c21000a06ac63180070a6215e41f781dd17c62fdc0168677174a2e440048b0314061e3c07f84ef0f6220cc0de82f510ea137c4f786690eae1a1c00781b7006e007400687e10806224402288e5039225fc0244053801a2242024c21117fe0694088403781fa268c3b4844b01ce166c2284031905e1bf406f869f0ee224b2016c88300460f8c0038039001e06dc1c380310d7e00dc075836d03b600b201bc6bf11060e1c007800700e600e40db81e300a60db40ed816902da2292018c883000a008c1f783ed105e21d437e80df0ee224b43ab869e805b08cc117828a8047003c4418023005614fc1bf4023800a00b43698be3124e21d40d5800f000e01cc004856f028e043c3ab8ac102c2318c41785790d0e06dc5018b03184214644f78023058200c405f8089006e1d2a018c53117221e3c07f84ef174a19dc3d88bf7106606f417a801d0fc2266402281c90422054c0d28bff02be25fc537808511c900b60078883005a00ac29f837e805b21d4002800f000e01cc004856f028e043c50181b702c22b04610851913de01545f18023058205940b1888306fe1d1401682cf10da009c0184037836e220c08040318902027a011c0050356318c2988b9100122c0c3c780ff09de2e9433b87b117ee20cc0de86690eae0bd43438a8502d61f844cc8045039208440a981a517fe25fc4728891001a03f427d844b0c8e00da003c8750ea6001436f800f036e220c0038005110600241c387e701660fbc01140078c9e00c43348563052a01241f7866910ea1d4c3278883001215bc0b080370c261acc358866b000a1b7c2b1847b105e15e4423806d109a211c43a87530dbe002405381850c2e13ac00384af123e21da036c44b0a6616f40d38469020101263a9847b0dbe15e4238805901be02cc05881ad0ee224b412580f70a1100ce2b781470431008e2b7853f028e0524364400f800a15e443a80330dbe11ec00782bb0062008c007888307de02da011c5cf016211b4252886a801f21d4019875308f6001436f882f0af2060c007864f006219a42b18113052a05e40118ac110ea001441780330ea6003c33486df0c9e158c089888307de00245818a03150a062c3c689990f1e05ac3c28b910c1611ec298818302f22f8c022803f174a19dc0d58c630d0e2b5c438889111ca25fc0b3851d02be0014426884717c61b7c41782950cd200c40d58c630af21a1c56b8009160621dc537806d03260ac412587230e2e257c07b844d07ae019436881d9114603943098574804704ec05980b1035a092c252886b04d5003e560800510ea00cc3f380b311060fbc047800908f61b7c01c882f0af20124433814509c2003c0d0813f05b2270c2f1899d055a01840328195033a0fe40dd84890a6a220c1c38031045a101401181d902621792024c00503561f9c6108b9100122c0c501887500662a140c5878d13321a1c56b816b10e222440548183024a27bc53789b5021a196c0c48121011e2f8c0b981670422318c3c787850c1604dc0de887705d6220c1c387530dbe0fbc426853f02a605bc5378877172221d4542847b105e1a1c0c18ad71406193c1168563004601b41f080fd09f6268c4ee8501089615a43868139111e1f2c02440b38dbe11c406f87710f85023e36f882f0af216ec39b862b08121132036c56500da1714405822480db03d40474033910600cc1f68c21000a06ac63185310af20fbc0ee8be317ee2b5c501878f0d0e04a40048b0301b22b0417a878d1332015c0218833037a2e9443a81830a322a144f7816b10e2224405981c9042204440d28bff01ba196c08684650a7629bc14189a280af0014441836305760e1c0fc840d03f601b434d805707ad036600281ab110603641b2887503060b3c2e889a31582220c01983ed184200140d58c630a6215e41f781dd17c62fdc5c88ad714061e3c343812900122c0c27788750a3227bc00e865501ae26643058833037a060c4388891015203840e48211022206945ff81730cb60434542853a81b32b5c43a80050306220c01983ed0a3227bc5018a6f150a26d40048b030d0e07944488b910af20fbc0ee8be317ee14c461081ab18c61e3c09484ef0006195406b89990c1620cc0de80a901c207241088111034a2ffc0b9865b15820432019c0b702be2b5c501878f0d0e04a40048b03172213bc00281ab02861f9c5d286770f622fdc2988875150a062c3c689990afe0544631816b0cd21d5c0898ac110e2224447282310392147412582b110ee29bc0ef89b517c6236c2988bf7000a06ac63185790d0e21d40c18ad700122c0c438889111ca25fc0be8bff02a605643a087350cb6043434989ef00661cf421780d90c0e052a0efc66910ea15e40c188130c061cdc45341438286057a02ac757105e15e402a4143984200140d58c630a622e4456b8a030f1e1a1c0948009160613bc53780030caa035c4cc860b17ee15e40a181dd17c620cc0de8875030614644f78a8508ca079444880a901c207241088111034a2ffc0b9865b158204320a1cb9115ae280c3c786870252)))) (q (q (ReplayFast.packedGroup 6 0x5aa019c871112200dc13f88830072001c1bf8119059e03b449d83cd00c60cdc0f3847910ea1b7c49b810900a200cc169403797ee220c419818f024d00a60118883059e032c1bf82ad00f209440148355022e0d9c43b803718c61e1c3be830d0622012201bc00701962e443438a030f1e2b5c0948009160613bc014811714de000c32a80d71332182c441837f0a7e0fbc19f8005184231d443a803b0cd200da01dc03b0cd2003201dcbf7110614c45818be3106606f400d82110392063c4488ac110e100a61288079055a008c003888306fe079c167847911f2032c01c88750cea00a43c3877b0efa00ec3be877b12ce05c4025403b801a00ec1f1804d0246094403c8093007210a41ff868d0e7e142446d8481051a04d412088e106ea22c2026c8770342272c24085090e7e0adc4c5829880770d5c433804a805319d4128807901261a1c501878f15ae04a40048b03000e032c5c884ef11060b3c1bf88f9067e14c46108c7510ea0014631803717ee00a40268bf70f1e2b5c0948b0301962e44277888306fe079c167847911f20cfc01c8531184231d41f78171015629bc0168ac100060bd406b88711332224430580a902a206f400d8211039208c401d8188809b00345f18ac105ea07443c68a6f133206843058833037a006c10881c9031e22444388519044627bc00e8a17003e02e400b404b861a0c4443b8049930a0ffa01dc65b0a32033201bc25100f2024c1568023000e220c167837f11f200e40f38579184221d436f8831024a27bc018800d126e04ec28480e304ee09f4146819f09420ce41994031800e032c5c8868714061e3c56b812900122c0c2778ac105ea1e344cc860b10ea11ec3a9800510621b7c441837f03ce0b3c23c88f9067e00e4298857918ea0fbc426896702e21f74055836710ee29bc0018871112202a401685970cb606240908137037a006c10887d702e62f8c39b8603002a00c40dc825b03da07ac0c68700806321dc43a847b0b6a170402d402d817e250406340239106001c16781e7000a15e41bf802d0062008c6318811089e0f4c037833305fe0d52011c007005a00c401b8883059e00142bc837f106216ec052844f07de0194436835701f201bc08c827d004500de501800916060014610803711060b3c19f80cb0af231d41f7892702e221b4537806f0cfe2b044098be303a100de2bc848717c62fdc343878f15ae04a40658b9109de220c19f853118ea2b0417a878d1332182c41981bd003608440e4818f112221c4542816a80631a1c501878f15ae04a40048b03000e032c5c884ef067e220c16781e70a6200142bc8c2106fe31d456082f50f1a26643058037005a017c030800711060b3c1bf803903ce00142bc803118c6204422783d310620ccc4528281066e08a4164808c806319d400380cb17221a1c501878f15ae04a40048b0309de2b0417a878d1332182c441833f0a6200142bc8c2118ea00c45fb803b006200b4560805f00c201e4049800711060dfc0f382cf08f223e419f80cb000a15e463a887500122c0c1f7892702e202ac53781d117c6204c33f811b114a1d5c1318481051a1bd445888e08077121c5f18833037a006c10881c9031e22444388a8502d500de29f8355022e0fbc53780a5090e000c5fb8be310e220cc448818f0392084420c801b18c6204417f8845066500c600380cb17221a1c501878f15ae04a40048b0309de00b456082f50f1a2664305806111060b3c1bf88f9067e14c40028579184231d443a8831024a16ec052844f13de2f8c0b8806514de1c6400180bf10e2165c448802f8cb6063c0b98190805b220c2a08007059e00e40f380050af20dfc004802f07de0f8c243802d18c62044422808b12760ccc0768337060e0c0c2f185e5033e06d40cc402d800a15e4441802f07de121c5f1802d17ee1a1c501878f15ae04a40048b03000e032c5c884ef067e14c46108c750076012444180050af200bc1f7848717c60f8c016800706fe079c1678479067e032c01c8c7500122c0c049825100ea00c44228333009a018c19b803312aa00da024c6c9022e29bc001865501ae26643058833037a006c10881c9031e2244560887080772f8c0038883059e0cfc065800518ea002458180ed08162b0453781d0806f29bc0e94033836a012c440403197c62fdc3438a030f1e2b5c09480091606001c0658b9109de220c167837f11f20cfc2988c2118ea21d400280650e3202fc56082f50f1a26643058833037a006c10881c9031e224443885d7003900be003888306fe079c167847900720014004819706ae02ac0da81bb110224e417982c3005e15e403c825108561424409844e805f03e408c82fd05cd00b64418007059e00e40f380050af20dfc43a8009106211ec2dd80a5089e0fbc032819706ae02ac27281b5037603cc179893b065e008e13f818680270fbc493809c801f0b6c009400d8da62642003c875000e015c3ab8883000a19a4006802307da18bc01886e7001e0acc248851508720bda007c883059e220c0078073000e10fc1b1835506fd008e003800f00e6220c0028039105e15e4004856f0066051c16e82d9087e0f5c3ce85e30a7e073c0438539070a067c179400d800e19a4441836303ae0aec0078073105e15e400483ef124e15bc019814705b204bc21f85e3007600ba003cac1000a) (q (ReplayFast.packedGroup 6 0x1e3c53780030ed600245818b9109de195443b8007067e220c1678c63000a15e4343801101e206dc610837f18ea21d43a984b9067a0cec05f8013000e0cac0084013974a19a428c867713de1ec405089990afe2b04060889111ca08c40ba8be310261cdc00680a30026008403d401997ee14c405e832b00321b8c5d280bf03d21d5c3348519027a19dc35489ef0f621abc1f980a1046e26642bf8151037a006c10881c904622394560811e803b024c04a40178db61a0428a86e70b45005622d86d310220fbc19080ad0ede072a008c011005e04cc43a8005002a14644f786770cd22e9429885790d0e2b5c6108883000e0dfc63a8a030f1e002458182cf11f2045c0af83ef036600345fb8be300622e4402782170f62005c5608833003a0bd443880d711222a144cc853b076a1a4c0bb4031800a21d400a86691106001c017815f07de00345f18579002206cc5fb8677174a14c43438a030f1e2b5c0948c2118ea002458184ef0f6220cc542868715ae00245818005031605ac3c689990afe03ec4728891158221c2008c02f10ea001400a851913de19a4298868714061e3c56b81291842220c003837f18ea00245818c63059e0cfc47c811702be0fbc0068be300222fdc018878f15820bd2018c78d1332010c41981bd003608440e480450536085c4488ac1002e05fa008c7570cd21b6c052876d09520042017c88306fe00bc5c8803311060b3c0178b91042e29bc00a88750a3227bc33b86691842220c1bf834f07de00340184033891a220a018cbe30d0e280c3c78ad70252002458180030caa035c4cc8043174a14c4441800706fe31d443a8005067e23e4560887111220ed414d803f002e165c32d819b1302318c06a80fa802f285c50a801f018a005a017c883059e00bc0048b0314061e3c53780030caa035c4cc8015174a15fc3438ad70252010c43a80050cee19a429885791842220c0038c7500620fbc0d9800d17ee2f8c0a880fb11ca224456088708063220c01c8877005e14ac3e28005102200245818a030f1e29bc001865501ae266400a8ba50afe1a1c56b812900860bac43a851913de19dc33485310af23084003837f18ea0d3c4a180ab05fe00d4079803106220c343e286690eae00142bc88830dbe20c423d80c3010624fc2da876f0efa1704496844908ce016c434843904ca21ac01e403197ee00b40a881af1122239407d8be30da61cdc22d800d0c7a13a42ad87510a6e034c426803d0f0e011c30986af0d62071c41184db09a6239c0d3845909fe095c08385570c4900b647c802c805f00245818a030f1e29bc001865501ae266400a8ba50afe1a1c56b8129008621d4002851913de19dc33487570a623084441800706fe31d46318039067e23e40178be30da600341f780ab0062220c003837f069e2e9433b89ef14de1a1c501878f15ae04a40048b030006195406b89990086318c47c802f17c60cfc2bf88770a62001463a8875106211ec5428033110602ac003837f069e2e944f78a6f0d0e280c3c78ad70252002458180030caa035c4cc804318c60cfc01c857f0a6231d400283cd0782031c0d7889111ca08c409b81bd003608443eb811d121e196c5608596806716bc05f81af112223941188137037a006c10887d7023a243c4e281550c8a08da018cbf702a206f400d8211039208c44728891035e00b605f802d03c211e2017c007067e00245818a030f1e000c32a80d7133215fc29880050af21a1c56b8c7510ea220c4a4803f02ea06f4472801b112208440d781c9142e285400f89a3106211ec062812b0b8227a2014c5790dbe030c0d982dd10d9008e5018a6f136a01dc0864015800e079c002857911060dfc43a82cf0a82008c01480150ede00bc44182cf06fe23e401c86750d92046407682ff060e0c0c184893b1286259c28583cd074200340c080bb04d100be29f835507de0bfc08c833304b20f4c1518491037d00560028009160621d4501800718ea14c44418c6306fe005429f811714de00e416788f903ce11e41aa835b005a00bc3c780030caa035c4cc83ef0d0e2b5c61080310cd20032018c0cb17221e3c09484ef0c16045c5378003067e14c45f1803711222b04438402f81962e44343878f15ae04a427780030caa035c4cc860b11060fbc19f8c21024a01644f78be3035e0fcc560889101b600ba00acc6300521a1c501878f15ae04a40048b03000e032c5c884ef11060b3c19f8531184231d443a80050cea1b240768ac112760bd43c689990c1600cc00380cb17221a1c501878f15ae04a40048b0309de220c01486c915820bd43c689990c1600e41bf8119059e03b449d83cd00c60acc33a8023067e14c46108c7510ea0014426896702e20d9c43b8a6f000621c4448803104fe00dc5f1873708b6098400a825f04b607ac31480af0d1100c600380cb172200245818a030f1e220c01486c915820bd43c689990d0e2b5c002817114de000c4388891015221dc1bf81190046259c1b3884d025213bc3058039059e23e40f38479066e00b41598675067e14c46108c7510ea00ec441800706fe00a436481190046259c17d82f9059e03b449d86750af2308443a812504fa27bc134862b006100ee5fb803b08b6005412d81eb0c5227bc2cb865b031204840a081268077001c63a8009160600145f181d0806700345f18033150a) (ReplayFast.packedGroup 5 0x1c1bf853f041a083c0a780d7133215fc3438ad70ed613bc33b87b1067e318c0028c7510ea055c02c8a8513de2f8c5608023008a21c438d865b11ca0534487813702ce1d1c28e81c30035005e5fb8531005a054456088711122239411881c90a3a006c0be897f023a2f8c487806b0215004e441800d07da0dfc29f82a505420b3c05580210b1e00e417c82fb0026004439b81b50381003e00687e7174a2e440048b0314061e3c53780030caa220c1f6800706fe14fc106820f029e035c4cc857f0d0e2b5c3b584ef0cee1ec416786690156163c19f803918c621dc002877718ea1c5c00b800f10ed005e5fb8531005a054456088711122239411881c90a3a006c0be897f023a2f8c48788130f92020432d80cf0199004e441800d07da0dfc29f82a505420b3c33480ab0042163c01c877705620be417d8011036a06ec17985e50026204c3e4807d13060202009c2f905f609c2008c88307da002404d819500ce067c0ea85e4801f220c00683ed06fe14fc1068009041e053c43a847b10621c5c4938757054a19a40108777001e03cc076893f0b6a1f642e0861300f210b40f881a312bd003e441800d07da001c1bf853f041a0024107814f106221d404d87770e2e1c8c15282cf0cd202ac010858f00720ac401a82f905f6003c1fc81b5037622bc07484c90c1e1792007c88300420dfc00481950b4e0754084400d8012001c0088025001e00340d0801d07a20062006c0091106004401281a1003a003c343800701e230841bf8c7514061e3c43a800516062e4400b8a71000619543b584ef00262fdc29882e5004e2e9433485190cee27bc3d8802907de00345f1883315821f844cc857f01f6239444880c1142e285400f80c5019100a60db891f012e053a013c3d101e203bc11e809707b5009600b8876803303c4441837f059e090c0d48032802f003c00881b71106001c1bf8875002e001c07881b7110601cc1e889210479005e3ab813d002601cc172801707c60f744a5813511061d141e880f1036e0dfc1678243006a01fc3d582ff013e009c1aa40178cd214ac4088579001215bc0a780970a7206c430884c50c260f6416e815a802700142bc800701e2220c1bf8009036600a42b78147029205940208259004e0262007c011000e21d444180090026068408b815f003a146400783e303420b3c01c80f106fe0b941e880350122178c03180248027001c44182cf002203c40db837f10ea004c09680b700660fbc33a82010eae04f403983d10122056c15980168027280c3c78a6f00061dac32a8877000e0cfc44182cf18c600440db8c2118ea21d4002800916062e4427780191406))) (q (ReplayFast.packedGroup 4 0x136a003c883000e00341f682cf0ab10036441800310fe00441f7800c802302dc003c007001f220c167817b10ee000c43f88130af2180c17586690e6e1b4c04d888307da00244a1886d00420d843e4805b00560a7431b81d50dca033c4638983113a065403e804703be06ec05a868b00c6148c01a80f30d81001e001887f1106001c1f7800d8e6e1b4c0e24007800621fc39b86d30cd201c40af8a6f11060b3c334894310ee0d84055833f000e2fdc6318b9100122c0c560896901fe13bc17a888306ce3084343800317c221fc00281d50f92092429c81950fc2077c56b81b50376266463a81cd052e182c08a400782be000c43f86d30e6e19a400788770042000c43f8009001a21dc0108669000d003e25786cd10e900360ea8538800f000c43f88130da6034439b85790012075421681950b8221d41fc85b6800700340bd8883001a01a443b8003001a220c12587c507da0ac4003837f00720b3c2c780ab0a7e0934009830d06220a841078119002209640da81bb00f20bcc138400394061e3c53780030ed600245818b9109de1954006888307da001c1bf8c7510ea001463180390fce0b3c19f80ab0a7e2e94334820d041e19dc0a787b115ae035c34389990afe003c00b800f001a1f9c5d28b9100122c0c501878f14de000c32a888307da) (q (ReplayFast.packedGroup 2 0xc034800f0007001444180070016000c43f80b710ea15e400a400b800e0014001887f0da6204c36a876300ba1cdc31e86d30af2204c441800b07de0c84081877b0cde253c08286888017220c40982cf0e6e18f41bf8579128619a40af800b02ba1ab443b83ff0b8214a4463821505d61e1c01e84d30f7e) (ReplayFast.packedGroup 0 0x10f60004001887d001221e2001c8791106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a0000080400000000000000000a0008000000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a0000080400000000000000000a0008000000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a0000080400000000000000000a0008000000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 87, 101, 103, 174, 183, 205, 207, 219, 234, 243] 0x804000800a0000080400000000000000000a0008000000010040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
