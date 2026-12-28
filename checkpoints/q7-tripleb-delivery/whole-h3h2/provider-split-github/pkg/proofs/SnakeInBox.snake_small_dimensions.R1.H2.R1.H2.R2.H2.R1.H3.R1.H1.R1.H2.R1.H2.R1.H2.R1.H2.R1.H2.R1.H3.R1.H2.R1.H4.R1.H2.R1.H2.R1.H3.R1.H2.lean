import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a626c49883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x105603262)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xea5cd252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb355f2bc)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x138840)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c4f89b)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110e1a268)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12e82c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc3d802fe)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12581a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5582b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x85)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xbc5712e0)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x13224444809) (leaf 0x124e42274)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x115623444)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xffdf825e)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x133e604be)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd65a5348)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11b806)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x1398c2)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11361f26a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1322240c809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfcdf225c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc758730c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x13065927a)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10de14426)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x6a054)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc05792f0)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x15623445883) (leaf 0x128649276)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe75c7250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x118e2a26c)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x136e664ca)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10c145) (leaf 0xd4da2246)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106e06262)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4b81f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12a8a4)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x102a03) (leaf 0x11ee36270)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe0dba24c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c268)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfb5ef3dc)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11f88e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x13d84a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x19226444809) (leaf 0x126645274)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe65c5250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c668cb)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11762726c)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xcd593242)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x16224447889) (leaf 0x134e624c2)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744a815) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd85a9248)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23542c855)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb956b236)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x122e3e272)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe35bf37c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf625e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x132e5e27c)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc5582f) (leaf 0x63e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1348b8)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x79072)) (.fork (leaf 0x14227c48821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf7de825a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11e88c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x12a64d276)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x129822)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xb155b2b4)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x620bc1682b)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x103e00260)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xd159b244)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x137e684ce)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x123896)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105e04406)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4561234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x11de34270)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b924c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11161b268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfadee25c)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc4d82302)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x12d653278)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdb5af24a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10c611266)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x87)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x19224444809) (leaf 0x125643484)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de39c6786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1288a0)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x1368bc)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d452825) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1005f93f0)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x121812)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1346614c0)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x124898)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeedd63aa)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8569236)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x121e3c272)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12f82e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13165b27a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x73066)) (.fork (leaf 0x1822844f891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12d8aa)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc157b2f4)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12964b276)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe7dc8250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c728e3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x122894)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1376674cc)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd5da4246)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba15426845)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2844f81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6565234)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11fe38270)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12781e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de39c578a7)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13583a)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x18620c21803)) (.fork (leaf 0x1662ac51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfbdf03de)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x12f65727a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10d613424)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x5a034)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbf57723a)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13b846)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe6dc6250)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c678cb)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x117e2826c)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xce595242)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13666527e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd95ab248)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x101163) (leaf 0x10a60d418)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e478881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13a844)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe3dc037e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba354668c5)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x10416f) (leaf 0x114e22442)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xff5f725e)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee35c5b897)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf8dea25a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc357f23c)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe95cb252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11be3026e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x131832)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd1d9c336)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x1386694d0)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x123816)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x105e04262)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xeadce252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1388c0)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c5d89b)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a432)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12e8ac)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc4581300)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12ce52278)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12589a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b45288d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133836)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x15224444809) (leaf 0x125643274)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe615429843) (leaf 0x128820)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13683c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b452825) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf83ee)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13466127c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744c895) (leaf 0x141852))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x124818)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb7d68236)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12163b272)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x113e2026a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf23e2)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x130e5a27a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x2bb))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10e615266)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x72064)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d82a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc0d7a2f2)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x128e4a276)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744d895) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c738c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13783e)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x122814)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x16228448889) (leaf 0x13766727e)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619431843) (leaf 0x107607262)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4781f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xecdd2254)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5d64234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x104a07) (leaf 0x11f637270)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c436)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x14620c11803)) (.fork (leaf 0x15629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfbdf025c)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc658523e)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13d8ca)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x10d613266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d88a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x126e46274)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe65c5388)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c668cb)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11762744c)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x101dfc260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcdd94242)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13f84e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20238440861)) (.fork (leaf 0x1762b45582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf05d9256)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb9d6c236)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12363f272)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfedf63ea)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13365f27c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdedb624c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c4f897)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf85e925a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1298a2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xb1d5c2b6)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x103e003fe)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x13866927e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109145) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722c454889) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106605262)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12a824)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11e635270)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe05b9370)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394568a5)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11161b434)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11f80e)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x12de54278)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb024a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x4e01c)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbdd742e6)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x15226444809) (leaf 0x125e44274)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x116e2626c)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x130830)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x121892)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x14224447889) (leaf 0x134e6227c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x109147) (leaf 0xd7da8248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb215c2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12b826)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8d6a236)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x12263d272)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfe5f525e)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13e84c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12681c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x134838)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x7506a)) (.fork (leaf 0x1c22844f891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf75e725a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11e80c)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x129e4c276)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc838e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xb0d5a2b2)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x15a29416825)) (.fork (leaf 0x16e2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xd0d9a244)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x139842)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12789e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x12222408809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfc5f13e0)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x12fe5827a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdcdb224a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10de14266)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x5d03a)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13b8c6)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe6dc638a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c6a8d3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1025fd3f8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xced96242)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x16224446889) (leaf 0x136e6627e)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd9dac248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xbbd702de)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13a8c4)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x11562326a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xff5f73ec)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcad8e240)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x133e6027c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14227c4e89b)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x110619430)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf95eb25a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc357f2fc)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x12be50278)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe9dcc252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb2d5e2ba)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11c63126e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1318b2)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd259d338)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x140850)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155638989650e2d154e391871d073515061e487230ddd11fe23f88a684eb1de42a0427384e609d41ca454f86561d542a0c77d0735120e24188a68a67142c18788b48a2b08ac1ca406f80de167a285c565129a157a18cc30f116a0c1c18c88b310f21426341883d1019141e39d873d072d09b6137826d07290cae458875106561d521b8c3710b3d141645382e10a0701b406c4501914e0b8403980d884c70994131839489ff34a469c43ff87fe2e6a27ec3ff173113ee1ff8b9689f30ffc5ca44f787fe2e4a1d9c3b31561139e1d98aae89a70ecc55644d187662aaa266c3b315510f961f28aa289970f9455044c987ca2a7a263c3e5153913161f28a9a87cf0f9c54244bf87ce2a0a25bc3e7150112d61f38a7e89230f9c53e4475801629d2235c3f1143911761f88a1a888b0fc450c444387e2285a220c3d313f50fa61f489ea887f0fa44f443eb87d627721f9c3eb13b50ede4e683f3076e26fa21ec3f3137508564518214840b227c1024127913e049a02dc8a300b510ee3dc896d0f7910e62b289330ac510de2758562886b15a426d852a886712d425b88c4883322cc340883d101d1026340883d0d61100e1cf840f0e821012200cbad0d362eba1ffcb8f00022e421feca8709c62a221fdc5db0bba177c2f0839b0e661cd446243f980da01a21fbc9f313ea0fb620c88ac87cf29e41d08a7a87cb2a5c27b8a9887732a1c47b8a88876b2acc55a81438286145445543b3954a0e9455343af94ca298c51b88f11471039652680e48017002c52f8a4d0762002c1f783f114be0ebc5068a1d145e002c1f883d314be0ebc5308a45148e28dc51c8a2b14360fdc50543b1944223bc51143af949a280c4718a0480170fe41d983f1143e0fbc50883ed14020fa44f883e707620ed41dc83e5075e002c69b8d351301002e005898e875f0ebc4ce43e587ca269a1dcc3b913690ed61da89c487630ec44ea43e787ce278a1d9c3f107de0f4c1f483eb146628d45118a1d141a283c50289fd13d627741fd83b7076626f44df89b9135a047c4d543fb939a272424843f987e20fbc1e98a49149628dc51c83f5145e287450783f793f627cc46f89f487eb28e451b8a2111d6288a1f9c3f313520e744d543f3876626b21f8ca13074628521f7c3d307da27fa1e9c3ef07e20f4c1db83b3139e27444e489bd137e26e44d6811d13550fc61f589de87df0fa44f643ed87da0fac1f389e087db0fa44f743eb93ae000c4ec43e993ca0e7c4f343e787620f4c4e943b1876a0ec44e143b587720ed44d943b987ca0ee44d243e587ca0f9c69a8d3312fd0f9e005898c87cb0ebc4cd43d387620edc4e043b1876a0ec44d843b587720ed44d143b987720f4c6998d3112f90f4e005898a87730ebc4cc43b787620ecc4d743b1876a0ec44d043b5876a0edc6988d2f12f50ede0058988876b0ebc4cb43b38762267c1d983b51a5a34ac4bb43b5801626121d9c3af13250ec61d883b31a5e34b44bc43b38016261a1d8c995075f228c4c8400b913e260a004c0091252002a1d6c009124e002a1d5c009124a002a1d4c0091246002a1d3c0091236002a003c0091216002a002c00511aa001a1d2c00511a6001a1d1c00511a2001a001c005119e001a000c001119a000a1d0c0011196000a1cfc0011192000a1cec001118e000a1cdc8a5114223021ccc8a3113e22fa1cbc8a1114a22f21cac89f114622ea1c8c89300150e3e448800a87172224005438790da002a1c2c86b00150d7e3f9800a86bb1fc4005435b8d5e001a1a3c6ad000d0cf6355800686671aa4003432b8d4e001a193c6a5000d0c96351800686471a84003430d8d3e001a185c69d000d0c06335800285fb142c00342fb8a12001a162c507000d0ae628280068567140c00342878a02001a13fc4ff000d09de27e8006848713ec003424189f2001a11fc4cd000508be265800284531114003421f8886001a10ec441000d086e21f8006843310f4003420d8876001a104c439000d080621b800683ff10d400341fb8866001a0fcc401000507de1ff800283eb0ff400141f387f6000a0f4c3f9000506c61fb800683430fd4003419f87e6001a0c4c3f1000d05a61f7800682b70fb4003415987d6001a0abc3e9000d052e1f3800682670f94003412f8772000a095c3b70005048e1da800282430ec4001411f875e000a08ec3ad0005045e00383ab0009045600383a90009044600383a70009043e00383a50009042600383a30009041e00383a100090416001839f0001040e001839d00010406001839b000103fe0018399000103de0018397000103ae00183950001038e1c8800881c30e3c00440d7870e0022066c3850011032e18080088193087c00240c7843a0012062c21b0009030e10c8004818307ec00040af83f20002046c1f70011022e0fa8008811304cc002408782420002042c08d0009020e044800480cf021c0024065810a0012031c06700010186032800080bf018c002405180c20012019c05f000900c60198000805f00c4000402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x189445743cf916621543ff84c0809301241e788aa812f12dc04b8a6d14de299453183af07d6025c5368a6314ca12b21f5c8a7022629345298a3d07d60ec6510846d1445025e46f8445149a0ec42228a4d11e2237c04b83eb147e28942218897076a10fc1f988bb087a26dc46c89b891e3111452688df114e28e451e809707d50ec651b8a3d07620faa04bca21012e288a477c1df0385189e457862712aa18aa0afc15f115523ae3e5845b087508ce11982390729029e05580a70729239e4538637082e11fa3dec7b712d61ef22b6cae70ada2ba21c9c00907250eee1ce86b707be0eea21bc569086d1e3628585f50ad60e6a3c2c7850f1a231245dc8bb139511162228a568a37146c67e48e38a3633ea46fc44514b10ed61da89f6912f225c503475191621a143eb875091b722b420a88d7915a177c2d1425797fe095c60048d5966e178c59c48d38de61bc442a83cd1156012445348d18d8208d43dc48cf8af6062c1cd8005073123365ba866316e5232e5a28b3712122ce2464cbff0e4a3002463c6550c492196234862486a721941a988b490db154c436839a91831dec3bb88c4917f0f0c37548bd915e071c39941bb915e071c0dd8487833606641ca4475885e125a0c6c8ab067206340b0447389ea156a220c15b03421ba21fbc30711650fd61ce83ba87e322dc19a802b07c90fbe45685a71292168a1f3c4d90b3d0f9604380c107290f4e27685dd0ba10ee63a0873f072d0ece15682a9118503963dd89710f6d002e1dc88bd07660f941f48a9507ce11041fb800b07a60fbc1f88a7514c629dc51083f501ca288c5108a6514c627cc4fa80b508e6229a072c9fb141e03945118a65140a121a072ca1d1416286c5188a4501ca296a1fbc3f7145611d41d78a40888311d41d78441148a29740058a76917b051c55f43b995a62b4445e8ac107722b0a45ec3e91522132c27384bf828e2af21f4c4bf117a111452e83e90882291a45eca73088a295c5268a7114ca23cc531444587d2290c52083f507d70edc51343e9876e0fdc51643b7888a22f445f83e907d622ec1db48bf876a27e245ec897141122ee4e383e3139122a65c08007170522965dd80051779228e5e486c11795228663887ef18e5227e44f88b319a2215c667489f999e0cfc668451b917233e41b78cf688d734641d68d1a88bb34840048d2288830fdc518846b112e0fbc50643f788ba0fdc1da844087ef225c50543b593e622b44fa83f700e6229a0a3cab3028e2acc1da88af0a362ad20a3c8ab156a051c45b4401975e100445a821317592276270859e913313d432885d4912f280c2188a0491272fe46058c0d17fe30045f9891517d5224635d87cf07821baa444c3cb0f9e1a7a43dc7cf07961ae4375487389d61582436c67f0de521ae2ef85dd0aa5213e2d288ac908b13842d2484391660d1c193880c9083157c2fa81b1073520c6459880f12c22042414c209043e12622f7c5f10bde18123a7c74f116116762ce88ac8beb156c121855e8be317c42fa8552904f1974277855a86df0dbc3ff88b286cf0d9c45c481d88d2202e32a8496818b0a6c06282a0900f22ac0a0834502c10a1e0a1851b115d090612082870ab91ffe43d88ac8ffb126c3ed87f5894e0e6a240c481114d1fce04c809d07291fc618b831507291cde19c834311851cc6398873707351f6e24d81ff092d130e3a888b08983202c45944bd8982130c46244bb907e20ec41c883d073612ec25e88c48f6b32d44208cb68f671e2c3c8839a8f4b1efc4a187c08f3b1e2c3c38791073615d4462433f867e22da3c1c8af03c604d40de47818fb61f9446245838b06160446247798b2a164c384c6b9072d187e27a88b484e309c4134844f0df916e645384a50e12120201ec5530dd900ee5768b0280731f9c3e14037807222ac01d8037114e00f41ce88b90c32187c2e385b909b622b22dcc8ab11721864453861f0f9e1ad437685530b72104445645b9917216e445b4775915e14443174765861e22da3acc75911611d3634c88630b891cee18788b68e6706ec457472b905e2594419472989ae133a38bc8b7123a0cd2386c1fb041a1272385cce307523392384c1fb041a128a383c90503751c0645781dd0cc1099e13082670dfb1ad43df46fb98860ac462246f7996a32dc421884507351bd61cd867f0eb11b9e12d83668c33186445b46c7983a30ba2dcc8ab0b8e229c23d84550b720c1c45946c398fa0e9c63f46af9a061aba34ec69d1a191abe34e8d0a8d5b20ec41c88c48d5720c445a46a7893a24bc24f419d833a1aa4456420384061a9a354c5dd0bad1a9e34488b28d4b1fbc1f086688893112420246a38b1e133a335c8850cd51a8638c89330e2d1a7e37589690dd11a7668383ab1a1119be3e786588cdb1b1c36a87128cd713d42e64669892e24fc24c447988f2229a332c45508f51986457819303711966227863f8fce1eea30fc6431159186642a83071165183e10e82b3073518362ad89510ab9181638f8721118911e623d893f08f117b634d88b48b8f22ac29389510a49171638889690e1d170e453863d083517060de88ae8a9f153c45845b989ae0e5c359867b0dd506e60dc88ae8b0b1954314441b914e1f3c22d847a8443089c110839480e701cc20d88b08a2b08c428a457d89e2156a2b2c2af05560e622abc5ed0aa5) (ReplayFast.packedGroup 6 0x229c31b84a508221f3c23f4989814e26224d6c201043a12724d5c8b310f21a1440647298a2e1ca24d4c8b10d0a242a4d3c8a70826129423f46a989da1aa24d2c39b0aa61a3c38c49a39166204c40886811343137c1cd433390220ccc260499f8f8a1f34356499d90d6154c4cdc4df0b4126663fb87f9072d265e33d8834932b108c2ef89938bae253c2e941ed8fee07b24c8c83d107e0e6a000c67b00010fb61f688a683db19f400041db83b607b4461498f807e027c09b889491f3065c0ca83948307193c319862a82ff05fc0c1856482bb057447c815e931b05fc0c18398931702b44c4c2f3058d261e0ee81c7026a070a1b9c7ff06e622ca0a8c04102a222523ebc46108090b9617287d71161248e11d823d0729246e30285e50aa5243e6268c4f0df630dc6108c26921722c43e484c2919f22bc28886350c5922ee45380dd11ba036a454cc03182d228e5ed8bee913f2f6c5fa48979152228a3fdcb3d16a51c2e59e8b588d472c4c59344ff96262cb2262c4c51605051e0a38ade89ef2b1c56f44c7828e2b6221fcac715b11006200843f098e13dc5d2440188022f7221fc4ff087e246c5b544ff89fe243c5aa44ff89e2242c59f44f1899a22ec59444cd899a227c58a44cd898a225c58244c587f2133457743f9828e131456d4221873e004c13183f8828f12440a38ac8806b003c006839d00aa088401a4069873e0264036819100d10e262b98187119d0bfe28e87f9074213c426c86a2842f0bfc10b420785fe081a02ec2ff00b904a61c48128876f0edc49143f3876e294c1f987fb14d512461db849109fe295228dc70b0a35238e38588e29143228447149859962330a4c1ccb3198126066588cc092ff3244651497d992232824bdcc6109f125e66208c5292ef30fc6294973988231424b7cc3f18a125ae60e8c3092d3307c617496597f6303a4b0cbfd181d25465fe8c109297134c5f343ff96be0ffa49fcb6107fd24ce59a8b48925f2ccc5a44929966a2d2a493cb0b163d002e0058afa924b002c57c492394a612421dbc923076e28a2491ca25147d1176688845c89cf343c22e44cb9a22345225fcd0f1a29025e04b8ae2887b025c570400b812e002c57243e9887a2b2a04bc923097e139c265809707d22a4a491c43d159d247621e8acc88bb344c22e469d9a0a1a7228dccf50a35238e679851a919b33c447148a599de238a385cccd0e152286665870a89fb332427e44fb998e13ea27ccc6f09f1139663684e48d8731ac36188a118ed1b0e3618c8289a72eac26944d197521342264cba70991228e5d184c6880313dc45188a5174210045d848a5914a2efa451c8a317990ffe5b883fe896b2dbc25a444396da110a454cb69087d13de48d84f711522d9c4668b76915322a45c2491b96a2243e59d890b964a22ee588889f9602225e57584cd95ae13160a38ac4892329a41f941478ff6051c26684c51516299c2484147828e2ada3fdca5109ff289451d43b593720ed2235c9b70769117627f845d08d6347a22ec45d1a4d13fe27f87fb08d634723fdc45d1a491c2e3858ce1113e335a385c70b19d513f627e8cdf113e335227ec70b19d113ee27d8cdd113e334a27dc70b19cd13e627c88a118f513e63618c8689cb13944508c7889cb1b0c64244d389a613942008bb889cb22945e344d391462f52268c4d109a610045db44d3914a2f12268c8a317a5132626484d108022ed2268c8a5178513264518bd0898f131c2648401176513264528bc0898f228c5e743ff87fe131c4668b7e898f22a45c644b589fa12d44668b7c896b22a45c5444389f6110c4668b7a888722a45c4443f89f210fc4668b78887f22a45c3443d887a134c04b8a8f099110f60a38aba87e70fcc26884c7096a2a321f9c14715710ed62218897076a10fc1f9843d11750c4e27288ac86130c4c45a83090ff622ca3ceccd906a6336a338c78f0f39000600086bd0d2a19c2482c8af028222f2439c56910e523f6457865510c901ee1cf808f00f601a247bc30711711ca61d08728897b0e7c03f8068897720e441d84bd097523ce1cf806d04ba01a2224c39f089106760c9819c886b10d445541ef8cc607ba204c005081123c618788b891c315cc0c38a6514c612cc25688cf0232229a46fc46f0b22100a46cc065010a0a7a445c2a511c20a7a2d3c7b912821f020dfc8af0e6623f40df45a5915a169c49b85a48b47168c45645a18b4222b2437c5a71159199e00386668a5b14b4455428b851622c241ac0010ce10ea61d4886e901b2034459482d905a22d2419c835116920be41788b487570eac44546b1800a1ac2415c82b11690eb641988b4871b0eb41c6447b88f6229a23ec47d114d18ae31588ae888f0e8c22347578eae22c23a9c75311611d563aa88b085130a24458428d851a22c2147c28f11610a4e14988b085230a44458450d874a143244dc39f00d1037606e88a681b3036445340db81b6229a44ac39d0069059e0b388aa82c30584455415d82ba22aa0b1c163115505960b288aa866b0cd445b44cf8742133a407c80f1165204640888b28a5314a445545258a4a22aa295c52b1155149e29388aa9027204c4594809875a2252004c009113518b631688ae8c5f167c4564629901222ca312c1bf115d07060e088ae837b06f44574405873e101225bc62f115d111631488ae87d7))) (q (q (ReplayFast.packedGroup 6 0x2476172897a89f711ac27d46c385ca1b0a44bc3fd123910065128896876b0ff451283b508022fd2264ca250991134651284d0929728944a5443d87fa10f21f4c3fd07d1051e1da83fd028d025e1fe809689e30ff41da84f095670ed41fe84c695630ff41da84c487f30ff41da83f889230ff41da8490875f0ff41da83ae899b0ff41da84cd1659249e0058926914311ac450451b88d6146a471c46b11c513f623584fc92ff1e744bf497d8f3a25f2272c2e509c913e61728c6309f12abe3ce8c8c8d0f1e74647445388a6115c1cb42038d0e080c4584149829205341ca48c7918e22ba181c30311692ab614388ab028222da555cb0d162d17de08783d50ff917ce2fb85f307352aa64568587154f177c1f7495d916a0e6c4c8868f0d5517b645581c70282057a109c2130bd91d563a9895d0ea929be3e58a6e954b0f84431870e80e701cc4564aa394ca12b45314aa1915e053c54fc1dd0381212665a8849196d2a761da83fd07f215b401d4a9b868a050454cc92106692a5e3ef87c2952b095c5f98bd717bd2a262e789570b992a1e35986b7072d16362c688ac924b0bbc12c829a80170ff44928a8715aa289c54a800a950f10f40054a27948a2b023cec8b7061232221feca870f3a2a1c5448a2707fa22b2513c12511551e764598313151111ae3ce88b6876b0ed452588a7079a11aa512ca25144e22c2172cc6718ca0b943ecc7d9114d2a561f480969527118c2148404952322bc04981e314552a3e049813f14f52a362b68ac29517073450e862e950b04fc53c484b916210543c8874e83f307e40fa8496809f013c01b88949093212c424839a85bb0b7417188c285cf0b9c1634a8388c610a425049ff915e024c4ff4a818fde1f8c15246738ce61a2c41a411394ca044c5314325864a0eb253fc2d3058d29f62318467072d29ee02a8a79807e225224cc157033e126208fc11f023a125a53bc49d0296125a4d1c8b30736268c34083470de529d645384a7078e27ac49ac93508f929ce25484ab118927ae4f588a694e3129421184a094df105c2614a6d867a0c9c3a94a6b90ae24d44cd4a6987360f5c3fe4a67894a108c24e404d806e013444a4449885211224cdc8ad0bba266a42bc8ad0bba137c427433f90ae0cfa530c8ab10aa13842e3433f867e22ca52fc6410c8e181252ec3cd0796225452dc13f115519a645786490c86170409a88aa856718bc15985a28963010c44a4277885e19a203ac2770ab901ae03a806a864b0c9441544af896212bc4624a07940e325252cc8af038e05042e04a0b8aa6282c1cd4a578ad213a421c490f983230b461d890e94ab154c1cd86810de510d6455856909b610d4496852c942322bc0ee8a1094a7080410e849894a315a41cd46758cea20d2527c20d03f612622f4cb370bd22ce24a2cc3718910fce45685a1128a168a1dbc5530e310ebe1db83af07e528760e38a1d1159292e2358049076929265ef8bf2948f32d44258cb6948b2b9c0c28ae89487310c15e8c44948332646554a3f897e139a4bcc47309ea25e251ecae70af62ba251dcb0f162d1a6e34d82a4946b13a42ea82c50ac528ce100839a9463078c2e045eb966e17ac59c47b398861ecc622421b8eb2086c261418f831e06441ca4a2f83b217024b1c71312c61c52516c3d70e2528ae45781c7026a1702514cae70ae62ba2513cb9d04062e7a172cc6505ca319a512cb9d0d0e2e7a503c685102925e60ab8562921f25e4487897b18ba25f42728a06944310c414d4a178bb6285a50fc4df107e18a24e8c5dd13a1287627088aa9437071c45581cd108a22b208dc40f072d04665328a630232046c1cc4a19899e0e5a15cc2b9109d285e2f088c4942b30ec626406b80d6226a509c8af03c628460a781b8941f015c4c74a0d82b604cc24c466183be1982346c55307361a3438c4a0b8d021bba504c52702d214aa503c981191e2804502cc9d140732b465e4a01914213f434e88a5097e1abc27349ff915e071c3c1419d832627bc49e819c93fb177c1cd450f8a1e144c1cb49fb962e2caa4fcc6ed12ba1bba4fbc3e10e9927d620a875a93e7229c1e386ed13c2068449a848093e3102c20248fb89820ae44094625915e06e447d8624877b0ef41fa49ef89d217742ea427f85fa09fc2ea49ed894224ec24d46f58d0a062637581890de5153e458854f04ea105437a49eb878e129c2404425894a109424e49e991621a1443c84c293cf0f2c42a86ea93cb10ac20249e3914e1f541e588a7082e190c23d419d89d2067243ec4f5085e22142e6437390fa0dcc45849a9916210544d446d38da61b6440949e18342062423e49df8c5e086442749dd914e1294208847e93b722cc4c889a2937f26fc14d4751916221e43a849d98c6a1dd24ebc09b013e0e523e9c35306691f1e3e387d30d59275645988111322056c0cf852493a70e5c4e083f493a313b42ea49cf886201f424b49cd8c6a272e288863092370d4c19a48f59156058447a81668bcf154c2f3891a939321e445649c78846129425149c590c611ca4e1c3c107e9270628f851d072d04f609e8394937f10c40408496937b0bcc04a82c69377193c32d86ac93731f6c24d81a113211cae39588b490831c3c389830d1081145e28c8517072d26de1e183f4936b10c424b49b3874a15924d8c8b1081e21e44d449af88d2) (ReplayFast.packedGroup 6 0x25a65ef8bf91126254460d8969185625bc61d891d189a26045af8a0512f52e4e22686370c6128ee5a288cb11aa28ea5c8c8ad10d616925c7c309116d28461ed8b848ac30f642b0456389d615bc2b148e9915e2a844748a10971b0f8432a85f497171afc1ef870e92eb22d44158975105927663e486b50f4918ee2c388af0ca218ec4a189d897131f8c2964b878cba13d42ec492d861e22da296ca7d072e1aec3df452b8a5a24b42954125824a22b25b2c7c90e612d8e1ec856b0abd1cc63ef86fc8ad32ffc3988c0089b7136c2ee85690a192bd60e388ab10f22d1a343cb6503a62d8a04bc687012e240c56e4097812e2bd2481cae715d2240c56a425f982a304c12f874311612e1622b89c2970722cc2708685097318a44ba84c0896712cc25c839a83ef07dc11f839697030d4c1a783ac96ff0b1c16c82cd1185140e453839513ae140a5bec6bb07792dee0a28a7a96f32b8c110480d916620344af881096ef10c4109877105f20a6a230c46108ca0e5a5bac40d08092dce6158cbd187632b46268b5f15c12dc656184f711562bc45798a4515aa10fa5b5c8af0142071c383c8af0e0e17023dcc3b90f712bde32f87e5144b220c00446618cc222ba4dfc8db13770acc1cd49b38cf20ee441a493384b60ecc151492987c224a216ac2d5118524a632e847284ef1fac13b48ed915e1ccc47681c09213194c1f547ff90e20eaa344c93312522cdc59c8b2f12122c8a106c47d041a11ea2f3ca4d07620eba20cc9950aaa154c2f384ed0baa208c41085c48527276c45989910ffe252443c880f08321a241cd89b3052526764dd89b892ff22cc35688c510e220324bec37f137d13e64ce88ac89a713e426944c989f225f2221c443099110f621e8af48d0f025c57b44d38d0e25fa268c4d1144a134c5f44b5389a22f92324c4d117c5139662f84e48c8b02c45a941d38c8a22b432481d3114d191645586451159117e491845e96a304245a846778d1619da0cec58d03392c563ea8b6a953709a458a433b868a0cea235c8af0caa11aa2fbc1090bed29ee0488a7a860722dc4318302943b2a6c45b41cd838e073450e852694d729ac45646698c6e19a252dc637115e19243218a5b0b812cfe226864f0952126a57dc9d9115d060e0c188ae8faf164420787d680031fdc000415184620542284c5091165088600682208e8f014c59f40d98e8e0362289c3c30a252a1657d88ae8eab1d54458441f813a2a12135c58b080e107c2024191832202c413584bc96df164420e84070fad07b639f81ec86df0dbc1b341438b1a050c30a81b889ef225c27b4b6d8cc6194c0de4b038b162c0a5b5c41716cd2da61e386f096cf1a1443c875a96c30c3c45a445f8d821f243df40a38f7e1e942e0845f0146229a5afcc5d09c92d465a888b2829b05345acc05711292d56277858916952d4e059839496a3264426f880c9697136426745618ad615825a4c30d0735255e45689570c5d2d1e456864509c2255c5454b03881e2c0a17bc2f7058d2d0e05280a90729247648e897c967f024409b8a78967b0fe4558803b148a2b52102c20304092abe62486c3955e316436148d18f922342528c56b14a12cee2ca8593072d2cd600f801d0232229c5514b338406203a392cbff0e4a300233bc9990cee20d248acbff122a3002596c74304b622c2594c25b11612afe55f87098d761c22593c7e7164b0f843894a238fce125a1b9c3731159044e089845f14460ebc5268aa3012628dc2484113914e28e42368a2302252c7e22a840b0b162c0a09dc13b027e0e524abc9570b392c5612d88b10e8623aa589cb2311aa2cac5a04b11914e28e40894a058d0e2812537ca6f1161255627588630aba25542b04b058e8a1d1c1cb4b038e8e10b42024b0182aa0034118804115d9232e5a388cb16462caa57dc1c111d206e257cc99107592bbe054889495db0e543f988948bd70efc1fa45e98bd217ac1cd45138a260eea3dcc7cb0f712bae0528ae4898f131c45745f3966e17cc59c44e39156071c0b04125824a138c4554ae580fa226a571c08f01220e52570c68719392b7e040891095b718e4428880895b310c4488490d921a0a3a56bc47108de0e5a569c213111524461508911053d161635e858491bb22c414988dd05191a6e34b869a928f251c459482f916a20cc4a6882e95a302041504acf8c6e0fb620b847a80e701cc1f64ac991560d145644acd80060e624a3c80d128e204a565c003056e0e62564c04702bd2b1e34b8834958b1f7c3a64abf88b61f3c3dc43138626277a55ec6b9132d233e3e887c9051518ee31d88ae8b87229c1e585c28c7719444674163915604940b143138c6a18ec0b04125824a0c4c4594abb9192301a4f2c6f303120cf41cd40d988c62792041c0d90106036a55cc8af014229620c5c25901420bbc53f418795ce2ba40c3818b07312ade17c808105351fd625287f49273057c0448160893f126c49c849e956b1ad43e787ba90b30f8424d433b91560cec45984e110b2149a525c07f11e5280618388b888a3229c228847e921f010c3dbc13f02bd044e1d78491022629323cec8b30cf60f3a144c8b10512245c14545858fce11a43db44c788d21612262c3a5073511ae22684b687fb0ff456a88a7149628e4263803b151a1312172c46b05ca1e746068c1b180e243a4bdc46b1401)) (q (ReplayFast.packedGroup 6 0x320a15ac2b50576230a53dc5e7092229ec51b4c9b874a0e6264bc03b076223845734c9588621a92648cb5b17490af62c386370c550ade15e82b695e32bc45834c8f84de320a646c38915d12ece1378bb29527103c5494c07980e303a645c04709c532261d284b2990f20ec41c865507c2126c3ed8c8588662642221c43f0075097e324844304bd0c6e02480470dd50306060831a9527162c54944038b16100a641c07d0535320610f875a98ff13b441f84df0bba143263ec03b16310856062829b0426085263dc03b0d451e465f08bf2856f1e4415b4c798d46100263bcc07181e309a63ac3d50ab931ce4c886aa98e32b9c574818707463072637cc33165e28ec5ad8ba50c922cac5a0896117ee2d5c6058443180a2f7c4b58bf305c9243e48788aa946728cc45a4c6d96ae110a501c03b16322caa454c98115c2280c4544c6b84260a6a634c3c70dd9295e3288a5698cf073c0b04c6589e62d2a631c053012205422f8c3dd07e9155e2f8855698c3010401a4c5f84d20b5c05082c698bb0f445be4c5b88561f5a463c655118e2564222468791461a1a61cc679158d22762c4858b072d046e339811b06551d563be8754902b1a0c40a4657915a21e444e45e3966e178c59c408b8372022c39940098cae002233ac68b0ce913be13482d7137911262248c38899f13bc267478d886e0e6c1ea878c98b30c9c3a74c57915e02b45094c53915e2ec45d34c518d0a1d3a625c6631509311e4568879188713844ab4c4191e222d2565c94f159526fe456841705fa11ec0ad89be919b2b544664c3f8fce1efa61ccacb14d130d60ad847e9863105c1f3c87907cd300e3e5847a946b30742ae48cd956630c205ec417180502ee05e80ba8d5f146c46686ae946728d444c832514661732618c03b151a0ec23f6c7ed001130be212839a9597043c08a864694d3299c53440bb8176057a521cc43188a290c56587b2889304240888646881b10342244bd191661a0c5e84c258ae6255260fc67d098530762b9857b0735306e3fa85f707aa24ee49d84a08c8f22d44c888330e561a3c276839a8abf264427586aa858b052c0cf855e80eb0b1403a46418c8e190446245ef8bde0e6a590cb21115d012e60d88ae806f00dc0254c1b838a07540e04c1994ba11ea138c7e704e1305e22c83c108f528162a98a04982b10a43544c1386461aaa498c71512621c62608c88310fe297a5f1c87914d52cf61e3839a964307140eb81c093870f744e14b0b8b161122537c57b02c128fe33e8a6e945f22bc0e28a2e8e4f177c2ee8a170e4e0e6a2d7c5b30b5e20aa357c69d0d5e28fa57ec133153b05a42ae48a5914a1aba4b4c44f0fc61efa12fc25f17c625a21d8cafd07622cf21ffc25f17c60ffa172c25f17c60b921fec3b115fa0ff24bdcafd07622a72454cbe312f51a1e12f88a8876b2bf41d88687076925ae12f896a8d8f097c36341478762051a278c3b115fa13c2559c3b115652ac61d88afd15610ebe1d883ae80772bf401d44cd95fa0ec4266492795fa249a005cafd00162c2c590469d97c61a72357cbe30d5d303e12f8c1896132bf45844b0795fa2c1a602c25f1835300e3ea89e88bdf1a3c4d289310e29155e2f785570c09012e0258894890b11343fa848498030cac3074bff916a13ac41f87b697fb16340c9862693fb17744fe4bfb808600d2055c043015600d25facbb115f521061f087db10812fc6351870b8e16110a5f7c7e713b12fb63f3885897d310a435e4b9b8fb62e6a5f3c68517552f9648a8bea97c72f8c45a8cff110e34025f1ccff07063402465cb3111952f76456871d0e46154c2088aff8c1e0bf2495c9c10caa18c217ec47f1256120a15cc2fd0571183e317860f0b452bf657e858d15fd247e48f88b897b7083c1ca4bd995c232b235ec6bd0d7e0e5a5eac30711712f4e5978ba5168a2d6a5e8c8b3107a204a09ec14502791fee3e5875a88031fec200406980fe09740344bcf8f921bc25e6c3950fe609b425e4bcb88b21f3c35d87ba9793218c34786bf07be1c525e3c8b3107a251a472c68f0e290d1e15188e505490c361868347105d2f160ef8141038e024c0e14bc386460d6c4174bc1867e0cd2588c397160a20d21fcc3b1149a2a8c1fc4491876212445884bbf87c21fac38d46e786fe1b9a5dec7c90772169a5ddc7e70e352ee63248bf6976f22c43ea84170e9d2ed632b886100112ece03f829a923f247c1b3427b84f60a925d8c58f0b220e5a3a9c8b10e9e25c43a94baf92ce22da248c49115452eb618388b6975722c43e48758972b19141778b9492cf050443ec345066917ee0e985fb11d91ede355896707590b5632e887c85970b2c16a44c5915600fc3db42b7856e1e2c2624ba98092011c3784ba7915e18dc3134b7384261c524ddc0810539245e2218b4116ad17962f2850c853b0a6c48b829c896b1f2c25a48d791ae26ea25ac4170eb5110e343844287ff1a1c3448b3107fe2d144a58b5b12ca12d4363864912de2fdc48e8c0b1302306c5b9897a88031a1c2004ba58d0e12d249fc687127d2e8e34383fe85e3096414d829f05e20eca5d0c3890ab92e7e24388b8973b113c3e787c2898b13141cc4b9b8fce21021c6c36b07192e6632e84f508462a225cbc8af0a3a23f23bcc6bb0ef1019e152806705352e561678259058d28162aa83d91349) (ReplayFast.packedGroup 6 0x235c2d1832306b6248445a84f50d5620b44cc85b311bd28ce4cc8abd072d1ff645a8b8f060e2bdc3fe4007800e2312142c6bb050a22d233bc677073524663fb8c388ffb304c1cd47798d8e2c2466e444188620a8a193c8a7078e11042404285885a266445a86b9085a1de432884f5110a27045194191916e349c490832f116a229c45680bd04c2105c48c8b1510f222dc35a88ab115e05043e4868506a6064445a88a7115a02f41308417123221e445b86b5115622bc0a087c90d0a0d4c05684f5050a229c2274285971e0c5418b80011a1a2b2c326858d06c6121c4c582f3137e2b4c1508a5b059e25d40788c1111a62bba0c8c44f14ea2e3c18a8317060e2bdc655865d064e22bc3228a75114e105c17782c705060a1469083470e0e064412481d318310c9e3f383e1064e1ff2693c8a70f921ad422787e70f7d306660c83949a4322d469084f507060a941b382130b1a1aac4ca899095a30dfc5684d2388da348a692c397133213642604c3f889e30fa691c7e70f7d348645a8b9917860e6a68bc8ab02ea270468b81609a3f1f9c2aa4d1d890e071c0e14d1b8b0e27f42d24d1989fe335268ac9c11a2a0e5a68bc1d3038e341268ac3df0ca211ca689c93907311dbe45a8c0f110a13d43b789749a2311c42378ad7133219f456345a98b0e27f42d44a3392f228ca326c8b5115e05045a188ed142618940e98663159611ec4ab8bdd09b20e5c090864c9a1f13d419244e7816202cc3f844bf897e139a686c8b509ea30aa317c1630c5d2b2e45a8acb18cd342e1f18a789a1322bc1988317062a22ac1a280470fe606ec2718171127d341e5358a68945722bc2488113145628da682c8af0b0e194425b4d038d2225d2680c3a512b92fa65f48a22980b30746024cff86fe2eca67ec8b517fe1f8c394810f084a2642670c7e319c10b16162839a99f7175c49e89ee99f32c4c63644b394ca12cc5314cf78ade15c44624cf5914e1f541e08ace986322b42c78637186133ce2488a3919e318dc2354ccd838e04d46664cef875e10fa675cbf719d3302c5844a9f915e04d454f4cd9915a163c1f34cd78b0e2e4a13bc3e10cba09da63cc8ad161a235463c4cc796ce32a621882b11221323615882a0926f2f5c49b4bab84b60ecc150475185fe2eaa06ec0dd01b622ec0398750985b1f7c4ec4c2b916a221434c8974980b0f8c2ae488785420a8c443821312e92eae0f68ad6974b30f46264937913e232460347578f922eac49b875696f3323457341bd827606f2580c03b13872b9c60e8ae88a1b137c2864015802600545bc49b38d7204144d9444b8d6e112c4e1467781fe040c33b493f8022003c58044d1927e13425d1cba309a1252e49f894a8d3b2e8c4a544cb8d3a132a25fc69d097d25ae602896a96bb30146164b09980a30aa21ec43d1611025e04b8b08960f2d745d24af395e62c1a1c1c383110e22d25eecca9114d2bfe57f88a6979b2f744534b9584462e520c7c18f1799242648488ae84e31f3c1384c658fe222e260dcc1b115d318666b88ae857b0af4457467f8cfe22c2432c865115d03065c780c0918f231c4574c17982e229a5e2c19317892fee18388b88dcf1b9c45c496792ce22da508c51f14212d4618788b695ef04445a8486990d22bda5dfccd9115d2a4e3a08a9296b71fe46324b0b88162c2a3dbc09118c102f605e88b08bf716342fd42fd85fa229a394c7b7116918ee31d88ae8b27164c3fc84f30e51016e1f1805a824f049409341f7825607da09fc13f17f52d5e1698750952f1fac1f08bbf171a19ae3ed85528c9b0f7c23945958f922a5a216c595085a1944335425f96b62d5c5d2825e8ac719342b143d187aa126a1dec3d1077904665328a63198e04621f3c3e71159339e5a68c6c981f22143288c0e99cb161c31840099102002260dc6510b0e0faa385cb410e15043e0878c1a959f2b3c4534ce389e616242e84ce1885e22d44428a67093a29dc4c887b7106613b434887f488b3115422c839699bf2a2424b84f302460e5a49dc7f512761ff266ec96f187624746268b5f1973329445a88b319261ed44544cab97fe326613a8b148d8700ec27f41df915e077c0c986248d5f0f6c2ad44fb98922d7c3618ae1193232b46558cbd197213f427d86ae99b72214217865d181f13d45444945928a13925b8cb71160d30266048c0e99b3113432982bc99af11344634cd591aa2d02669c2090eb5325648c82a5192a0a7a668c553164d246605e8919162923d601d88f515d132265328a6319120462667c2f9191d19fe33f878b17552fee0548bfa999b078c0e149098b0e118448447d788521f5a665cc6b0d5533264ca89d10735330e4648c6e923f22e4134891e992f10c4150414b833e052c2ae48f59586325c455431b91560c6c47a8cc310f222ca663c0050965330e47a8167024a1302498c8af150a06f404e8486864f1a3c498833d064e1d6a566ca37114e2b0c4558a4d15460ec24d0c9a1106106ae0d58acc98cf045c087811512b921963298864830306046334cc185de088c62f4cbb838a070a65bc87f14e532d60c986e698cb16246324cb38d2a2a92658c3d7093d32be090847a995322b42c584551947235c61acc3508f50a76109829c8bcf179c24889ff146d328645787f311792aee55d8c0e993f22bc05088bc993b2fcc6034c8385e6)))) (q (q (ReplayFast.packedGroup 6 0x33b445688d516462b0c1f48097161a2c6c5978b45001624bc5a78c9109a222bc45a886715aa2b744558bd7071e2eb448982f91166324c46c843f0922044c53d8a37062a06ea1c7c8ad116a13d435a8b270fce26541f087230e3a1c7c390886b0aa6157466485d7048215bc43f888309261694462838f01c9236645a87b5115a23545918b2f168a32443248b0d10ce13d46528af3162e2c4c6368bdf11262fe44a8896b11ea0e0c61988ad122a092c172829b00ce227c21887830bae236401d48f5915a23545918b2f168a32443248b0d162e2c4c6368bdf11262fe44a8896b116a1ed461984f5194a17342ea89d112ea08042b482e5113e1a3c580878291b3177c5bc4827840209fa296c65108d20f844138be90a59230611684ee81471a1445680a3176d221e49088b6814729ac34288ad082e1f54425878b01460e6a41bcb171625207e347883684eb09d42bc88c08d1b22dc34688b884ff0eb4192827f07351f5e4d283d90aa91e0e5918c788eb30f8451147558846175a265ca4d11e91176265845c8be3000418388b2833b121c0ce423b847617c2380c8af0c6e116c68246af99e622ba346c001060e22ca334c417114d023604688ac8c5315ec2ae40e78aa6039a304c6550d6a11a43f38b2707c219aa02dc6510b0e016a2fcc4df0c5117c64578487193d15ce214849689f31fac4fb410f90f2043a272c6990fd62a921dbcb0709a10c6e1f087da862318dc1f742b387be2e1208fc2130ece0a9208dc14b1321043e20a875481c7086c4f28758814713e45b440518212043a000c685116e0d4c45587c900a20d641a888b50d6a000408d8b8f060e028c07184e5115a21e457b811f06a60d6419784e50d0a0d4445a8879171e0c1c57b83b704d20dfc3e4857301020bcc18d867f0541047e23487e7050a1f0c20a82b316ce2ec430986090412047a051c307065e0c5c18a8b8f06b21ad41a888b50d0a0d4c45580a313ae22b443c8af70622161c19840a3915604e405189d90fcd047e08f85f0876f1ad43e487df0d321df41db44e58f921ad407189d90fcd0cc63f38653132a0a1218dc269062a0c5c4eb86b505e61d1c4de84ef14fe1fc45ab89a900fa01cc1cd855311361bc41b1813316e6320a188c139157206ec0bb8a78807311a401c42b390f21ad43e489a9082a15cc5b3821f041208a423487e7093a168c2fc87c2850b154c4d283d70aa9028e35a87c9115622bc0e387e702f2028a0f8cc4909c906760498ccc8237229c4568b1510f2046c45b805106a222d43e4868506a62e3c18a8317060e2bdc565819d08b6239c567821f1679067656588a7082e21e445581390f9222bc322844f033a16344df81d30cd21e0c33187e714d1073e45786450e010676453873303a61fd417e4191909a20e4409411b914e1f2435a8c3e80a31f2445b835311560644028819d116a22b443c831106360acc45b81910622244c08d826105de29fc04f809b0fe1046e45b891306aa0d2c456819d116a22ac0c8805106220c6c17f88790f921a141a98757136226a4384811b0f9222d418d82ff13621c2443c8353123234444e0839718ba153c5c78bfe82370dfc13482ef171e0c5418b830706620ca457b89d7058e0b642348655050a0e7401f8a7902360e5c51983e30d3607c40e782b485671ad43a882b30ae6195459387e707c21c8c3ed89a50f8614b426f80750bfe184c42742b380020bfc4d889a913820e5c62e82b3171915ce13082d3065e26f2296c6550fce2e6a04ac09505ed0d3e32a86ae863722bc0a08b6a862322dc02881910f9222ac35a80e30f4a1f9a159c55317920e6a142c317171e0dfc3f8826d00fe2ecc48882130cfe2af4519839b138231720f8c15f02c2049460e89ab03df207c2ae41d196a62fda0cec921116d01ee0cb807a81cf0f6438a40e3915e05040e3870716d6348a046c4170c6e0aca028c8b706a622b4028808d124222da046c8b505fe1f5c49e81ed072d01760e8838c80b713a42ee8cfa80a30a14456887903221f2434288b706a622ac4578ab90282071c3318c9f0b1a016c4578141193e066c0cc89231572038c33180a1038e21e43428353069e0674134837d062206ec01f889507c6014417980e714fe02f2028c7e70b8a084c64a805080b722d427a89f519b6016c13488b509ea066c0cc8923014222ac0e3814106a6062c05e832906c61fc401f889501ba05841f1824911b22e8202dc6b507c21f9c593855d154a28144f785730ade21fc441882306362144302405181ba023402881ef00b601740f84285916e0d4c3e488ad0d1a14b414288b505fe13d443c868515ca096c00089d91a2a1fbc4434ae5915a1a3445a852d05fe22dc1a989b100023452443c40f11be1d6c21882b1110d1dbe18a83170fe22b8c03e8220850b0a143b787a4944b09b4572452d8d1a22d427a88b7115a06443e4868506a622ac4578141038e1ad4000865d12520f843f38a930a5a08fc2ae87bf0ff226542368acb120a30740cd831b067e138c01f87f093eb10542ef8cd30bad039e01f889501ce0372346c921116d067635a87c90fbe0674346877d8efa27d2346c5530d1a0f644b14a1986ba125a49ec6510a3e0f6c239482d938228622d9c88f0fd228921adc93d0bad064645387c90322116c4568acf078e2c5467a8637082e21e445b83530b0e) (q (ReplayFast.packedGroup 6 0x5f2418cb7b07291e0e45c830f116a22b418388b310f21e0a32bc40f0cad137645984dd107e20c2433c7390fc60fb22b3ca510acd20ce36087c90f49209e43c87828faf105c32b4783916621545c146f789361f6c249469f8faa0f2c34f468d8d7622fa12fc94b04bd1a1e39c877c8cd3275c16b82c688df11bc581464d8fc611a43de45d1998a13f22e7c5cf12b617422fdc47108de28ca2f3c70913cd16961b984c08a930de44614493907220ec6424457827221f2225c8791a490fb63e483bb8e121efa1dac65308e90e4606180c704a90e3e17782c686a72c3458b8d1911590d465a08b068663270460d43259066253c35540a3814622da185c64919d50b9608484df0b5109f6453845719e903363298a6881470ca40a180cd014622e42f8827d060e22e2065c8a70faa032a13ec8b3115a25c418587410e7e22b44598351116a0bfc3a889c105ca09f41dc430b914e18dc20b8c3101950bde35a858706610b961a888b511fe1d4468b427d80920eea11fc6371471050e1a988b6819b028c0668351116d033645a88ad028608fc4598b5b117222dc2f883b90146329467687390e7e25c43a086bd019a229c22540cd915a22cc5ad88790f6a324c45b8359198a22ac5228ac30bce13dc5788b0d162e235459183e9012e2c745978a3b00161a245a78c9109a22a4453e87e707ba127c38983f502b609f406686850dae315450f8a551572198c3ed427d9a1222da11fc8b7060e22e211dc23d0475085e605896a8383100446a88ac82f328dc248414385ca028c0bc88b7115622bc09a821704fa163411f814303822a140e988a7115a105c236827e84fb22dc0518351116a05e410b88ab06b215242a3854b117222b446a8b2315860fa404b8b0d16362cbc5a2800b125e2d3c64884d1185632946628a45145613dc578827d060e22da13ecc9304fa028c0bc817511722e3c45b88ab068a028c1a8821712e222bc09a88ad10f22b2c18a8d09114e113c4df81d303820584021848684fb1ad45868b1719da22b446a87b5169e033462a879f0f5a2ae43eb871310d2229c43f886b14be09f2172c8b711660c1c45c42cb991622aa13fc971195e0ee213ec41707dd085e2f888b8819b2fac5918bd71985028e05180cd0b0e22b2097c33f068a048e34286ea819b197434680cd0146221c45a886708e60f6c1dc85891159033632e80a3110e1a3445b88b904fe22ac45b89710e7e07dc45c823f0772048410b8123025e1ce43a188af0282163445a886704fa2e3c18a831719420334453427d916e22ac45a8971042e13d42ae8b2703622e3c13e427f860e22ca10bc8af0282085c456427d9446108c2dd8646842f22bc2c688ed0bf6071c1f688a6842b26444d540a3916e1a3444388b510ce028c45c88ad116a1d0439f8d1505fe0c1c459412b83a6071c3348c16822722d427a897901e3173441385d48147028c44388b510ce24a2051c0a3116d033645a8867049e1f9c22483831225028e051865c8197305c1dc40ab97d6232434340a3915a22bc45c868d0e862ab444388b510ce13d439c873f12e2044c3d4879f0f5e028c2738b8f060e0c5418b88b310f202ac4ca80cb19822e5445384170bee29ac4c8839b0d560c2c07840cb916a033445640a3915a22d4433812b115e2ab445a886709ea22ac17980ad145e23d41aa834b175a08d417b88b301960e0c45688790496323c445827d0146229c5bd87f0825703345d682ef02560e0c489412b916622b445a84f512ea13d45f6868f02963322089c68d198a1ce46198ced115a23545918ac307d2025c5868b1b165e2d14005892f169e324426888b90e86221c45a886715aa2b744558c55042a1a343a0873f0e7225c445788b90e862ab444388ab0226085c5d6813f11660c5418b87f1090e2bac65088ed00e6074c1f38397025632ba10bc8ad1172221c45a88670d6a085c18388b310f21a144ca87e7071d085e45686b5116a13d42ea886b164d08565268995075e10fc10a8217175a095c5c788b319261ed413f8383115a2eb44598879110e22d434687390e8613d43428af70b4909fe45688d516460fa404b8b0d16362cbc5a2800b125e32442688ad515ba29341d7843f15e62c5c5898c6d16a6258445a899509ea3294192827f1386052c01d8a650f062f844498bf912d60b941da8a39089e2fb210bc493116908565a78af3198a22d44338ca517ae08545d688b31926093c46c421597ae2c3458b88ad132a235427a8b2317d61f9c1f086b5119217142aa855d050a1c8c4f7824105f615bc37b887f1106208c5c8860518de21dc1c88a0681e30c8c3a740ab862e0c5411688af11560bcc277898b145e03c41aa834b01560b2c243839506ea0d9c03e891481e322b44538417060e22cc43c8317062a2e3c4558345115e2b2c32689bf06c62e7c0e98043121e296c2588939024e03c409682170429245606b82a09227092c1f089b5053503364ca87d7154a0a141f0881b1046090418389aa819722bc5d688b30b9a25d4218821316ee0a8c06680cb118607241b188ec91eb22b445a8307116621e434287d7132a0e3a3ebc4f50b9a17544e8820110d61f5a2d2c8b510ce093c12587e707c2257414d855d08621262249c4f507c215743f389950d6a171414289ef04820bec411830713550e3e552828510462bda089cc55198a) (ReplayFast.packedGroup 6 0x253445b8317062a1fcc31b846d1686277418788b5171e33ac4598051116a1a5c34883970caa2ffc49d405199f601444c84cfb861e2e3c19240518caa014249dc3db127533d605980b111721fc445b4cf3867e276a4b4c8b712d20c3c45c4969916a22dc6758cf3116a1b0445987cf12d20bfc5088b0499e71b0411a84e48ef3302c3bc4cf1916215941464ceb916e0c1c45c4ce588220bf206cc40b01b118fe35a863e99af22ac31a8a608caf22b431a8656858b2e341624cd588620204669c65508d21d62668c397150e0aca5cdc8b100e22e6a022c399131a01142714ccd92be1bb2665cd0f116932b63ed849b03420e6a267c50f099d145e270851692b732b44c1895a92a7254c2924cc38e121eea2c2c3010b0920a64148a4f0e9d312e18788b48963051411884b09883175410085cc9673218c62088b6966f11a43f387da936f2bdc3fa425f91560f2c53041ab962e249c34483ff14b6097c59b8b390be606ac589473581d61c244db457987aa15ac28542f583c20d5417a43a98e6a15e41d448fd91fa312c5444cb98b1a064c16a4447882a111a05bc3e300aa2b1205ac0b7016a0a2a657c09d00820522423c42f0fc6194c234849c864b0c9445a483783261e264568b0d106d1a4e1cb869316210eae43c85e10f12211c1d5429f85560a7a5b4c813128e0cfc5b488aa8b83198c32885c08c3f0e0c1be861f151132ae1018b10992b2c145804bf1964623545f845078a0e3262402c805109d322e002898c990b257c378434d869a0d5c4614c83915a10445544c818e46155263cc4f50acd31be6628c2d197128b63918a2c98d7084c2e24c5b8f92048a24bc663085e125a4e2c66303c62712624c25914fd310e11a8094936f14644db40bf947202fc51b4c3f98620ee261cc38306fa25d23f2c45b111e1f9455a45179156145c2934c2d861e22da615c8b708ae23fc455409584c202525e3c8b1114e116c3e58637082e2f1c473457d87c2218c2be41eb83d601640be454987c61f9c387437586ea152260dc195032e08ca466c491119925ee4bd83b11155306608a81110965305e22787e30d4d304e2a9855492030e5c1ed89d28ffb074c31b8732887b10f4573809707d22b0c560890115d109ce18787fc8447088c13942d784460b5a558cd25116505260088148899b2ac4266412b8f9204aa073c10901cd0b9608b82e49823346c45649218fee2482580c7f7160122fe45f88b697cf0c5c45b4833846a20ca2cac7390b292e0e18788b68567147c159465b99e222ba22bc457116d0b8e1a288b680bb0b8c02e45b38cb616ca0c8c1911165287e50f88b2821f043c458400990c200225bdc65319ad283e5f388b087d70fac457426584ca2e0a1adc35b0ba908de11b8a0e94a708e45bd473d8e7a316a4d9c0ff1365006600d8019030d0076010801d030d180e3ed8a530c06185c2d147578eae22c2161c8b7047a08d415f82c30d8222e4478837f0fe222d403f87e709f230066358aa4979318143c08554978f30d4600415d82ba22aa1d4c85d075118f6453863d186923364668442976f29dc1cd4bb38e52332a5cfc6d70aa61b54106480b84060a2a232c3db08ca202a5cec1391155256653a839a888b1f9c07243eb888a25641f5447f8c6e11f423f83c7082226425cdc2af051d2e460368aea859722ac1a282ca971322bc2438b4314252e1618388b6970701b403d485f8ca6217c2d9433d86460cf43884b738d8230fa5b5ca170b0e264a32bc65711592da609c8334802f005c008826d06fe0a6a5abc8af089a2e9a5a0caf10ada2dc259ec1410a4222ba598c6b519a1110e56a88ab158215b42214593860e0c3c2c988b2960703fc07580f717112c0633d8ac695cb229c3e78a749573084c34c829e899b13346364a818fde1f7c150420b8556082c5404a91906a2702418c2331061299606480c31501034e06980d502c1297e37a839a802b01f400a4165824a13840b2490d915e18cc325862a91e723cc45748fd8ca62a22479c9c111f90ae64ef82b9073511ee1bf8ab687f723cc39683fa837b074c0e3847a810b22bc3f98625033606f2032c08500ca0a820a4c14916b10a36458890d0519296e58b8b31147506f645781c7037901de00e801900ee15941504a2b916a218c6864a07915a190c621427b914e105c3e5847e84f309e413d49f78cba113c1f08a228a4704940e980490a46057a266c491112e2b745788b19099a33544564181830222aa4adccbd09fa256a21ac8ab0a2210d24fac3cb10aa14ba04ac2d3012910162c8840493cf10c4040881c8bf322cc45682b90bf11e1e18788b6856b264424983d70935001e3c382b50f1e001a4dfc8b702720d344dac339066926c61a68334932f1c8c5b449898d821bc2209c8a70826320423f41ff83fe264a4b8c353160d02ae5eb80aa92b7238c45284be929f0c3c45b47d991621d044d842db85b61f62490c695132d061e0c3856d1155246612c8988922b159446e491385421fbc387490f860e22da47fc8ad11720c1c18788f5916a209e41388b291e7285c39783fa91b311a444345958d6a165245fc14f06690e4e3848b9c86f71ce461642f585ea0dec1c945938b2622d2449c0911129221e3298ce490fb22cc3418bc690ef273c47946698d8e25ba16bc2ef04d219a2139c2d704e60252434c139131a))) (q (q (ReplayFast.packedGroup 6 0x248c55a87e5111a1f3c3d281f3915a2a9417f88630d2a0e5c592817b83e6321a05dcb7117e22b0c1f48097163a02bc07e836306ca33b404388ad161a296c58b8ce501c205ec5b88b0d010e02bc4568b1719ca03f405d88b7061e0c1c45a88b305fe22c41ca839d0fb207b41cb417b916e02bc5c7830f060e22d445688b305fe331445b88a715860fa404b800b16e22c743448b0d14b613441ca839d0fde05ec49182390462315422d87cf049a1efc4588c23160a1bec160417b916a22b445982ff115622dc09e8cc515862b3407788a707d2025c0058b71163a1a245868a5b09a20e541ce87ef04061f3c128817b114e18dc1ce8b05016e2b1c44a8397079a0afa0bdcc330df60bcc17c8c550f4a0a7c45b88ab068a12c40bd8334853f0ee414f432188c215cc1cb42e3949a20fc41e8991096617dc1714311865a057a171ca3912f50b06619864e857f102c20d429f9846193a128c8a7115a22c41dc80bc81770b0418882511156021c05788ad16e22c3458b8ce5072a2fc407e836306c20d945c78321116e0cfc187813d053e017411980ba853f22ac05780fd16e22fc414f82e300ba22b41908087161a2c5c672839506c60d841b28b8f061e04f428a80ba853f2dc45f880af01fa22b417f832104a22b0c1f4809700162c743448b0d14b603842688087162e33941ca839d0fde0d8c1b0836519da2e3c4558bd7116e0cfc324830f027a331402e80bb057e315437d824d18461de46198b050d320a7c3d2431191660c1c45b42c1916a0c3c45b429f8daa1a82126c3b913b103866488b07106e2d3205dc8b705fe22ac01f839d0fde2b0c19a80e102f6107c53c8893169a0b045268c6d1626069c05d8143000a0a7c2728bff160a0d6425987a50f9e0ff205dc0bb087e2b540c089bf06b20ecc55c8aa4817722ac01d84cb18e2061c51c80bf01762e6c09289c90a1105ee0a187ef158622ac1f1824d02f61c3c56a82130d1e1a6421f803b003200746388565053e222c1c242519156021c05788ad16e22c3458b8ce5072a2fc407e87ef04060d8c1b28b8f0b1a22dc18788f7116a22cc09e81b7101220f441f88ad0fde2b0c4a1888f111a094441f8839107622b417f839d0472218c1f0888d111e22b42aa85c51792155c2a986950c660e5c20383ee84a309445718a4d0caa12cc4bd83d1135a28e4386831090132ed445988750c721f344044bb597fa220c5da4bfd915604f447b88b3061e22d404383950fde2b0c675883119ea0afc2348863107e1eec4cf863317fa0bda67ac8ab007e224c07d4ceb907a20fc2c68a4d0caa11a4259897b07a2265411f8bfc853f030c14f4c878aae0fba128c8ab14f20f8c3f78ac304a2218c3878699190e1d1c01b8ad315aa159421f801d007506de0db88b299cb066c0cb8b1319cd2fc64568b0d06a631b45f88193169903f604388ab115e2d3c636883716e20ebc2488a4d146e03f40424cc391620ecc46e4c9d971e0c3c4174c95858626f24e5c65113953206036889a8b4f1d0c13485a6987f064c54f420184020874353424384860bec3954c039806229a5e9c1d503c2230a25cc4b911652ede0a189668107020c1c44775915e19543ba4305860a22e25b2c64916462f4a5a2cb2f1689136e27484da92d322d445c830f116d20965f588c9193911d632e84748a5f11b439c8b6484e322dc45c8317062a1fcc5db896911720c3c45a8c3f104a0c5418b87f3114e2d0c5c78ceb116606d4236868f04e214ba61fcb8f11720c3c45a84f5062a0c5c3f988a7168611b432a85f719d622cc4c8872a979722cc3ec8ab085db0bb415483468c63192c31840cd8d1e03325a5c8b118461bec3bc464f97ae19243bc449d8c9e1272297c653019a11241c1852f06cd25a64b488b511720c3c45b4969916e25a404e80990fe222e24b4c969116e33ac459846d1696229a534ca69116d2ede453846d094a1dac4564b4b8caa17dc5c78b4b061e22e25a5c3e10fb6264443184f50d552c0e1c18cc893eb27d445b4abd8fea1daa3bccc9317d623245fb89650ef129a61128bae93eb0d64112845692d322dc05480a50fe222e24a6c991064924ee18788b8925722c445688a7187e2f1a1e8c99109260f420aec12502b910363a0840c908f20f441f8a6887af0f5c64047a78c6e1f3c28884e10796170c4fa820d0816294434085e6861b22d43488bc3061a10223b5c63719c91a5e21786530d2d1ca631b8c828bb30e6c4fe84270bb11a5e42387e3043a2eda297c373115a161c535434f89d60d3a1dfc3970e1232521c9c68107350e16218881c80a30144456433b8ed620ba028c051116d06de4098949101d014602888b90b22163c30d846d062e0c5432287f3114e1f8c0db42b589c214ba0dbc7cf1985014602888a7013a026445b87f111710146236863719ea03640288621036e1d1449541b78c421932028c8b711720c5c18a8b4301b21fcc1878cf512d22e3c67588b3036e11b415a87cf00a10ad65a58393077e1f8c3088425111e223445a863711661e5458287a7067622d40a182b50e510cee19a833b067e27cc1e0899119e611f4376872910e20e1453943bf916a22cc1df87cf16050efe1cb869715790e4e4598b4b01b21f8c1c98bcb16090cee45b833512ce0cec1df88aa80a322dc06c830f116a014445b830f116a33ac17f88b280a3) (ReplayFast.packedGroup 6 0x22b2061cb8f13220c92060c8a7079a1f3c43183e10fce1ad42dc80c10e461be42af85528183333446940af914e1f3c234886307c21f9c35a85c5115a1a5417f86371202102c23c406387c603ec07987e700aa02dc14d886318d500d60a28043096200d407d80f30fce02dc35a8c00805700c40068087005608cc45b402b915a1b04018865d09f2218c59387e7154a084c03188b7060e22cc3da823117ae3314006808712463154649830f194a1a541b2836315a61c7461988c917d600ac008839d19da2b0c1f480970b1a0bfc5868397049a2c6c3ec8c230df60aac15780af03262d340d58b71092228e414f8a36815f305417b4063806200441b183651156163407e81df053622b4218886b132501864cb8723078e3332018c0c3018e124451b8a39115a02bc00f836306c20d945c78ac307d222ac2c6844d0c6e22dc1878307062a1fc445a88b3090e23e4018839f00c2018c6418d0505aa14844e080bb01822bc456e8ad50d2a0c944c880e713ea24444d987cf0cf60f1c458828b0dd605fc19f80d2818f22bc0cd87f1116d030e5b88031062a22da060c8b5147a270c4c8868b064902ee2a6853715aa2ba415f40af915a22dc1878307062a1fc445a88b3090e0e7c45782ff0e11007e35a801e80cf2c4c5868b1680af12ec23f40378642040c3844023915e2d3c41b8c6c803f007c18788b6803f02ec057820306c60d940438b8f158622ac2c688b5004629341d78b7117e22b34018800d007e007c0c9813b106e32e40e387f3115a197463680c9132a2d3c060841f116e0c1c45982ff024e2b5421f80370075007e0578023149a0ebc5b8803117e22b0c05d820306c60d9445588af169a31b400f88b506c60d9403380c3018e0324272877900ae09541ac88b680cf29341d78b7100ce069c45688ab026e22bc566803f116a0d8c1b28b8f0b1a06940d1817d09ca10bc442877916b22e1c23685dd0fc60ed434b8559199505f64558137149a22bc1ce8b8f15860a6c150821302fa22bc1018b8f166a0abc4bd88b11472196c28e83b90f2905f64c68655116a11a40be88b509ea050c41585cb0eb105f60be80570fce2a92033c5af1159007e56a843f0076132c5738ae91472019c2268655003e03241c48a650849019e6388187115e0e7445a836306ca2e3c2c688b7060e22cc41e80670b1a1a4445682ff01b22c42033c067042622b419285370cb5049e1f1839d16b21f9c55280db8d2a0c8201bc8b3116a28f40c3899100ce06dc109833f064a050c1f84031890e15cc6734023916a02ec057836306ca021c455858d070a00c40c9819b090e04ec41b8c6d169e06b401180c905a9008e0578b43116a080c06082d50ca222b445a8b8f115622dc18388b300460d1419f81b7132a11a44c8818915ca1f443e7803f14f203a406d4023915a22d417f88b7006e19441ce88ab024e010c01f8023114e29743e7825108b618dc378820d00ee0cd44f089910732050c19283a5169100c61c28bf101762d346368030825b22d45c78ac315c6229c51b88b709220c1c21f88b315aa196c41e85470a9a1aaa094c77909c9049e01b88b509ea22540b0893907c6014c1cc891b07462b2c51a40c1815e22ac012802b0a12057c49c831f024e04b40948207063a081425880c08193030c06482a4806302bc2b9839d001a2d3445788b504060d8c1b28087171e22ac2c6803100aa1de41c881a50346069c45688b7060e20c409e88b3114e29ec17f87010bd20ee44588b05158622ac0628077030e00ec21f8ad506b221a22f4cb0b0f2a27041098ac708f50e4645a82d5115e02bc2348055001a194445a8b8f158622ac43183e10fce22dc1838831027a22cc4538a7b1596271c4e1803b087e2b541ac83910bd2084c5bb829b00ce128c07687f5006e326a2f4c71b064a1c8c4c84031815e15cc0068651116a13d41b18365171e22ac2c684e510c60f843f288b509ca30cc1f08863015e15cc1ce800d0ca22b0c1f4809700162c74344836519da021c5c785e9015e15cc017802b006222ac40184e506c60d9456881a50346069c064810b00ca26340be832f116d200e2d788ac8bd324a428e88b7198a0c1c4918231116631545eb8acb08d21f9c34e8aa5049a28b41098b4b0bd225f45b247e588d21f9c45b8b27154a0c1c09e821315a622cc4be829b00ce032421880ed0946264c01b81a1043a34041cc479596162a423bcc239116d16be5898b0d162d15ce47c87888a130cb445b43858fce02bc0438b71092228dc45a80bb06c60d944558385116e2dc42488a39015e021c51b8ae3116a02ec1b18365115614245298aa509ca084c14d80f3053d142618388b316e2124451c844d015e021c32e88b504060d8c1b28b8f15860fa4455858d072a121c47c88ad073e018c5ab86af132a0b5431b82ff018a147c4e08c8f04262a9441a87950772223c44688b100ee061c5788add15aa152c2a689f5064a124c4c884a3031216bc4018804870b22bc0428487197203d414d8213154a294c45b42c1842628ca05dc0af010e16343f780fd01760ebc2488a4d147211344568637058202ec2488a39015e03f41d78a4d01de03ec51b87ef053e22da160c395090e0e7c32984b7116e0c3c45a89c105f232ca15fcadd15e10a7e455839d001a22b431b844d010e16341878307027a20c445a88b314f2)) (q (ReplayFast.packedGroup 6 0x13566488ba2824f049c5d144cb875e225a25bcb1d1632232a25ac63b16e1043659188d5168901c6086807101bd12ce21884ad182d12560058b1d0d11123e58e8b2f1475122e591800b125e1a2446a8b0f16350aae15588aa890323fc5ce447f8a3a19542be41c189e2070223ec52b115504ee1a2813a88c7218c2b0445f8c0a231442d871888a30f5428544378d8a1b743d2442590c62d8c21b839a87ff154c642802087e31bbc3768203119d0eee431865118f10ec64318d1487470b4c64a439990f231421c8c7e30f490e16458825b122907f645581fd068a344a1b2c4690ee90d2e02480470a4d0d2618788b8862718b44a184b682c722b40b183128677161c3198630867322b420a8c46841b229c1e5820c864b161c3298994863f2be445a431d91f6038a188cb2d11710c0645c826906cd0b8e1cb84d5099d0b5600780130fe222e2160cc0718122f9445142bd8a3a2e4a0a2c46308521d62012c8ab028a009418842ad8faa265a155c9530a510aa634086b10f160ac445842a59166135c4a382a38cf60e5a14fc5530aaa218c1ec89a484ab1f9c37e425181a60e3a11fc4f516c1083e453845b159d07be40c81ee840f24d42404205916613644d542018eda0cea0edc2650fe107664568643108906d6570895a834f19544478881034d06ae1a589b4834f21843f641a58be222c20d1c7f302930e54119803f029105f635d8a10825b1974096417982821c1a09dc13d066904de151888b08620e0c2e6412d87c21f9c4e3412995aa15b415f412794b6324207ec94d116903ee16184ee81e7277c4c840ef83b232ea02fc22d16e500ce019805f02c103b646686a281a71f9c13840c9844a0cd2063c01711f1031634c88631715030e0e483490719030612d8395090e2e4205fc95112c22f945fb40b5942e02d446240bb961a296a05cc8b5110a340c2ec40af8aca0be405740b590fe2262057c4f515a202bc21882a1014e0a8a057c9930c3e177c03b8388814f084c61c409187c2218c28e80631381021e5cb83e110c6018c479406784b62cb405e40638fce1a5435e870e806f218c494401785f202041078016806b124421f40318c6e105c43c82e4803f1774435801e805f116c15e402d95860fa45b880bb0d5d009e55583fe8043154c00fcc6914a9000e00188b5061e22da00dc8b1077202f2001c031003e0d841b28b8f158622ac2c68003149a0ebc5b88bf100462b3432a8469007e22b400d8cb90fc622dc1878307028a22cc0318021149a0ebc561814309f20d6456a843f099600ec51c8ae919fa14c432d4021866a0cfc01584f90042024421f8ad516b202d453183b1147202fc053401b915a000c52683af16e2008c32a8ac307d2025c0058b1d0d122fc4018801f06c20d9467680870b1a006c0c981b5161a265452d80e109a2009c00888ab001a04ec56688b7065a107c1f188ab159a00fc52683af073a2e3c5618307067e22cc01582ff138600ec21f803515a9009e01388b7061e0c1c4598cc505fe00ba013cacd002222ac006813b007e138c52683af073a2b0c20f817315aa10fc01d89c3000a22dc18388b305fe00b200dc8ad115600c40018a4d075e2dc45f88acd007e008c234865515860fa404b800b163a1a241ce800d003e0d8c1b0836519da021c5c7858d169a22dc636830f060e051445982ff00ce2c3452d80e1034e134401388b305fe11a45668005018a1fbc00d83b9004217c422f8334804f3314017802d06520d0c1a28339067e00ac6388c8900760ec421f8a3915aa18dc5ab865b0f9e152c0138879077200843428417096a287c2d187a1006d009e0a2803f00460e7445888dd055e0ab415481db034a21a4013803480cf29341d78b7100cd029e05c828a8123132c01d8a39084a270a031c6c1025100de11489e4806b1f9c01b8126805b0cd456188ab000222c446e805d055e0ab41548187007610fc0168ad4805f30cc1ce800d0ef2248c1188c5517ae1f9c1268649169500b60c0834c80030ee40004021916621e432a8a4d158622ac19f8685036e2bdc17184b304021c341d8823f0b45006e010801b122a22c2015c8b30d0220f40db4003806200ac05488af012222dc18388b3114e03b4077846d0022021c053839d06c60d942c687cf115a0bfc5ab8003092a1f8c3cd829b13e20b02001c003160a03641dd4003806200ac04888a700c60f1c05488af146e12445b88bf1116e0c1c459802d01de03b41878003115a26bc4c8858d0c6e0bfc3e7802f00220d8c1b2808705360a840628213006a102c3ec845100ee15940c383a5007604b43fa4035860e22cc1878031073a2e3c1cb867b064a00d40db4063806200ac0548091115e229c3e780c9115a00c401580a9115e19542368091114e1f3c06385b9171e22dc18388b30022021c053802d005e0e7417f8a750c6e264423c840b0e120e5c3df867b060206dc01a80c2800728dc24888a7115e0d8c1b28b8f158616340018019007610fc56a88ad135e196c4c8854d0a8e2eca01ac33f123500ae018836306ca22ac015806301a611a4018802b11562e3c45b814506ca0d8c0318a79114e22541e68655061e0c1c4598035018202ba069c8af0046107c0bc8b708193229c234848f08fa18dc45640c7914e122c23e86371159030e45b83071166229c3e7830f08d219542dc80c314ea) (ReplayFast.packedGroup 6 0x16ac45a85ad13fa1a3c4ba43f388160fba0aec8ad10f20fbc1f9815d0b411a5e32a88588d2713fc2d1cad5149a229c51b8aa31566168a33ac307061e31cc45944f799d22a5427b41b5987625cc626891d16be06d232dc7ef05e62762326c8af08d2231a324c10d161e296a24bcbdf092d18c639488ac8c5b144452b420d957a229a01ec20d0079188e5f0889e8c3f0b3c48c461791fe08dc4554603915e024c51845f1860e22da2f4c48518f62cd45bc4287850e2cf4455417387c205cc42c45a398fa2ba45738a4d11c2168a1c0c2170bba139a094c44302522b0a108c21107020be44dd44ff95aa13fa2f2cce909ee17765f28bf28ba7089c1ca45cf8e1219d41cb45cd83a618d439945b98cc619540dc45af86fe09a4150404f82aa013a2d1cc7d151a11822a8c5d30aa2173a1fbc4e107ed110625089ed0881110e2218af115e6240c01a458f915e02b40f181b88aff22b446a891682bb074c0ae457d86e60d9a2b9c39b132220522b3ca4d15462aca2b0caf1144e0eba2afc7dd0f8a1f0a044c2cb01122b2213ac77b19ee09d2272c8ab10aa13922acc8af0a3e231a12fc64304bd152601a8c7a8a8f0ee44754229843208a43a944e587861392295c6850f921bca22ac45516e9149e32885cc8a2722b420b8879140d098e41f857f0bc9036e1e587cf0dd902be59583508077036c45c803b116e144c56a85270a562b0c1f48add0a8e13fc5788af3149a2b9c5748019003a28a451e803514a628e40be8655116e24b445a858709ea1c04016851d06060c5c45980b90036098c057454781b6144c56a8b4d092a2c34093453185fe006a295c0db0c75149e31d88aa8a2700ec06d89f50c7622aa1d7c3af15e22bcc4818cee8a1f026c3f844ff89962b745798129158633ba093c927024d135624784910d12043426a401f8bbe007a0a3c4cb028d13de6068b0889e330345ae44e7981a25aa263cc0b16b902fe5a980be896f2d4c5fc44b58c9202fa24bc64917f110f621e8b1a892b10f458e400b887a002a04bc0971635124604b8b1c891f025c005448b92f613fa242c97b0d4511864bd8b188887124427b443f8922225a1d7c3af09ed0eee3d388a6868f14441dd4137868e04da022c135008910965278602827704ec45b42bd8b1e0af2171c89d05c50a96152880c80c7041403143fd978e22b21dbc6bd0d250e8e230890087331f5c4564365873222c2096c44f0259062e11a818a869708d445b41ab835622da181c307116d00be01788ae85bf30fc45742b384b20e8a145c76b114d09c643a8ada84cf078c24b4227844e32ba07bc0f70e6909761bf861e840f09745c840e7820e039a0f9c4e7116d03e61f1866301f2126a07ac663086203d42504175840e229a061c2df018503ee359892081e71adc159403b8076036c5a68b0d162e03cc133809681e7125458e8ba31196324201dc03b01e6250c447888d0d6a22dc07d80db0c7503ee5b8849102ea28e43cd817d0c6e03ec61688b881f722d46598bb111ee07cc45940f381b600ec45c827101f60a2c2c8858f0c2e2a1c3d180f2851703ec5b8863506c909c645c8271075e293446088b684e3036c13840fb91720ebc07d8a4c84e3225c04b8b4d1646122c5d18c91096a123a133c3e90c762b0a079cb710caa144c5fa8c2d196622d206dc0db0fce09c206dc0db15820fa404b88ab01e604a424a803b0c0e188430888b904ce28e42488443096e25c426842678fce0f8435a843511561f3c1e5825f04ce22cc5a88553060622d438d868f0849099e08a848481e722e45c280db007622ac30386210c4622e445984e110aa14ac293834b0d9a1b6c13383b7115622cc42a88b7029e186c3038621044a1d943c1835916b22e3c3f888b511620cd41458373115a138450480f310210a2e170806d05150ede0b78b268517091414542678fce099c2634175892228e43e7825482e71f6c162416f916e218c5b040db8076036c45c88b70c4200dc18788b481b303641df40db838e011c45c80db116e201c45b8135038e05bc0ba817303862ebc49f819b07c9036e45c8b85117200ec4fa86b5026a30b445a88b7068a011c31086110c4622cc1db8199033614543f88b5b062a1f4c576839d18c60f8c3f380db0a910ede09a81c70386078c35a87e70cc6051427a875910c60f84659850f0846159c08b8115140900ee01d83fd087e22e429884f10a8e28e42488897012e2dc458e8495021a1e241db454788d218d42c389ca8a63064c1a98986887f161c21f452b8dca1b8c29344c78e7623d4458443f9156195423489cc80731ad43e483b900710ff62788a3909220ff45b886350a22131a1fecb4d09e228e42488897012e125458e8ba319222c3452d403b89e228e42488897012e2b5456e8b41092a2c7401d8b4d174632445868a5a86a71f9c138403b89e228e42488897012e2b5456e8b41163a12545868a5b076e1e241a98443007622e45e288b6807729341fe8b3518322de4295843f007514ae31a851111b110fe561843e89e313c43e7845b0c7d145e582864c8a130ecc48844f191722efc45b86550a122efc30a84f08a132e4c46088b9061e22d432a822d1982317c3528429012113c62268637110d0ad62888a5105691216208848489df1ae43a28b0089cb22ac31a851689af2c344fd41278d12049a0bcc1c702f1))))) (q (q (q (ReplayFast.packedGroup 6 0x263c01f8bb102e2058a0acc107116e0c5435a837f0f9222cc34288790fe223e403f8a4b02b2212c17e4123916607b43e487e708d21ad43e1874101ca0b0c34288791782048c25c8ab109b2048448442158a72050c1424133917204bc1bf87c9051222cc3428879116a22dc455813906b204cc36086b90d762f042258bcb081e1d0446f825b198d04ce45b8359025e1f2414488b30d0a21e445a88ab0272161c10a888f111a2e3c0c882a1051222cc34288b510f222dc09788b906fe22ac10a8b8f15ee064418b8a930ca6161c3e48139019a08e460d832d046609b41b3807f12220a04425813306fe01fc48887c91096223444787dd0f3619fc3ab839b0f1e10cc46285750c9504ce419873f06622e3c446888f0b0e22dc1ac8469116621e409c8b5b040a08bc2ff89910926023c099849e86630e5c23488b3138231741d583a2854314e45b485df084620ec25784470f0a18cc46d42158b0e22e41bf87c908d222cc34280cd116e09c448688650ff2169c10a80e50f761fa43c4876b177a0e740908c5b0de21fc442683fb00fe23143ff82a0842b22dc1ac88b30d0a21e409c8617046a143c29c87f105a6212c03f85ae825f0a24459868510f222d4192852315260a24459868510f222d445b88ab02720d6409786c10d721aec5e08ab0825f22dc1ac8a930ca622d419287c9051222ac09c85390662223c446812f171e22dc09c80cd042a1a544d9421591660bfc549832508d2270468283e1072e274c62e821486632a4c23488d10e7e0cc2291c7e70d6a2e3c57b85530aaa0f821d5c313042b148c10a412f8b0e1f24459868510f20cfc097852b143e1bd44d1839b13321cbc3968121062618cc462887f075514e6459868510f22f043d38a1f14bd0a2645b8307117109ce459887917a226444d042638d061d3a066c0cd116a30b445c40cd9172098c45982ff019a218c453845b0c6e161c38086270a3e152c29c8c7f04e622cc29c8c7f0a96218c453845b0c6e1f3c35a8c3519061f32139c8a70822102c1cb86bd0d2a1c3c38a879b0f26278433b4263860e22da108c4ed04c5033631d88a7115622e414488b702720c0c459870d08b60f8451b8ac308860d645a687010ca2153429c8c7f019a153427a88b9114e18dc181880904b609cc108847b042616b2139c8b7027222e418188b30a7231fc2a6865109ea229c31b89f510120bfc51b843f091e12443448bd70d3a1f3c1ac845b021a07fc64884b504e6308c36385e7116e08d462a88b913ea2f5c1818ced161a2c5c67c85e50d5d179e3d3892d17820e6c5c789f30dfe1aaa066ca7115ca0e6c3d386c10fce154c0668bba84e7229c3e7841710f2032c3428c3504e62c52144c8a708b6161c5d342478b0e22cc27088a708b618dc2e18245048e2b94039839305110a8e453845b0b861f3c07b840b0546179a404c8b3114e22c405e84170ed6032a402c871100721d446247bb8fba1f143dd4115914e113408881148fff21fc3c787fe8ff31fbc17780e48bbb0e0c56c44f1986625dc4b78c3b0df630842f244c7898e177427842ad8faa0ab461a41b5817e0abc36381b48f9b154c472839a895b013467842af97d607443e6407980f20abc48842fd9572244a14ec5550e2a1fbc14e410b85fa12b408547ed96d6286425047e5864a15a208ccb2b08c2046463e47d797c22fcc55d47cd919233a23dfcc9318661bec66e46af992630cc37d8c3b0d5d1e9e5e08717171e00aa3d0ca9303da0e5a178c21305e1193e66288b719da23dc327479597ae24dc44f84f08ef722dc0cd87f08edf2ac445a45fd8bfe17f43e142718f9a09c2210c4310edd101621084070809038624880bb01c11dbe12d856512211d562ef87548dd32d7c67688a88dc722dc11286e2811f1fc418b808f00de289208cc01d023112f6034893f18c9009e37d8cc519da009a114cc630edd04ce34287c9026505663ec81ed0d0a21e41f182690ef60f7416a8bb1072e0c543f889d709b21dac25e899100e608a42d0413382b204cc3ca89f50dd11e2e18b83150f151e564fa898917811e2e00a88308aa3161c21385df0aa10e4e1b984b910ae277c1c9450f846a143c1c74789933e09c43564729960a1ca2333c3250b0e194c38c464b8c66192c2ed86668f0721e434288fb0f921ce437a877d13450ae6406833305711dee11e898e8ef31ce464c42ad855a19e422945cf8772173a3b6c7f11246263a3b5c8b30ff208120eec1dd038e034c0c981c28ea70c0c45c4745916a2b2c015833f0fa51cd65858a328e670b4c4eb8235071d07fe2c381fe8e5309ac1cb41ff8bbe07fc14546c38d8615fa283c39b1992141c57b471993b600ac581857c85830b04613456195ba1582106c02b15fe10444ed4115822a0832028c19300a2261a386c88d111e1f3c22d80568e0f099441846e38dc622da0edcc6303b51bf646a83508a0f0e0c2be408d9862023428346f9984633a2379cc0709e1112e4598685089513de0e884f68bcb2f7c2f246ef98fa1b0a375cb17015d1b961b4836682af055c09985248dc70d64615462f915618bc02382fc8bcb12dc2f246dd843e2792366c8b51332320c07e46c5845a0b3c4c546b7861e22da359c307116d1ac618887bf04d222e206dc85501b51abe4b98c4d123a2d7c63746a5861e22e2351c4df101916b65c786aa8b57) (q (ReplayFast.packedGroup 6 0x544360851504da15540358cad000a0112033c039116e11a445c88b5060e22cc1f0806710e221d409c803913ea22aa09cc85f027105c6029819c82731f9c45387cf0d6a155436d87210271019e45b88b9007222d41838b8f07c222ac234806682b722ac1a2814f035a066c24385150962010c19a8171100d019e45989af15ca26444ed89f50da61b2c68f40398ca622ac45b8017117222d41f08067036a22dc45c8307116600b401c8871116a22ac32980670216217c1f086b50fce155430285530ade31fa085c8b7060e22cc43c88b104b625241b98017062a0c5c3f9802d08d2053c1f08b8f03ba0524192800d0336088468e819d0afa21dc21880f5052e1fa43f6849311ba2134599403980ce194c45588b7002e22e445a830707c22e3c0ed80171156019c0e388b711720c5418b87f3060e22cc32984690b0e053c45a83e1171e07740a48325001a09bc0cd806b033a042c0ad86010c0e2d6c5be87e7007205fa0adc8b504de0e7c32985871166059426c87090fce1c8c43b849b1162056c3428bce83b71f9c35a83d70aaa06040dac325178a2cda0c0c8b313221a8c2a9417f90ee22c20b2c8b3005a20340378839113610c44e787e90fd9042e459899113b62034679895f02ca322c2834067916e22e418388b3021621c44a488a700ce11a445a86370f9e00b4329858707c21f9c42f86b5167e126c3028a73109a007c376847710dd042e45c8b8f116e0c1c45989af116a11a45728991101a137c1cd88631595019e45b8307116626bc45a801708d22b944c888a70f9e18dc016858707c22e3c0bf894910e2060445b8315002e0c5c5a18307116626bc2348ae51322229c03386370b0e2e3c0a7835909ea042c5e087a7101e27f433d886f081605f441641818fce217c35a85550e4229cc0ba86d10dae203a0bfc315062e2d0c18388b3114e019c57288b5171e053c42b820d02fe2f04360810b0fce2f342aa410b83c6229c17c80590466066c575807d00e6042a0bfc7cf060e22cc5c7832f0e8a1ad4030839a82df1c444b6871482b31f9c19040cd819a2ca209cca7302e9014e02984b082670e741ee8877072904c628c85ea82471a3c38e840881cb2f5c5f588c906150336134874317dd005e31d8016810f22cc42a84e10b0e194c19287e710be1ad401683e10aaa106439187210aa6276c1088871179100ee5ef8824802f22dc45c830f002d009e36786d5036d005e45c8027116e039400b88b1019a0a2445983e10076048c0b78b8f0fce11a445a85870ca6217c51184290b96172404383ad111a1bda091c1db117100ee45589f5002d009e45c88b50512039400b8027169a2b0c1f488b7115604e41a288b1019a2c3404b810d1922011c0c0803b0df6308c45987b5192632946768c330246315466281b519f2000c58b83af04522932091c4690ca6161c45a8325116e0d14066805d02720f84460822d14462e3c3e984311596056408489d101fa0e0c4df82f0804f27d4455401785120f8407280cd002e04cc4588c2317ae329445a87e70d6a155401388b111660acc098402798aa1c8c38e85f30d6a1f9c56183e9161a025c4648beb11661ed4649848f169a30cc2c3886b004e110c6598a39024618dc1f94133802e194c2c388b5064a0a2445983e10fce1ad442f85550e461c7c38e8553199231fc43f802d19ed04c645a84690d6a1f9c2aa871f005a267438e8653195a288c27685cb171e1caa016c88d04e1005e07288b7116222e401680cd1156005c23488b5051222cc1f086530fce217c51185cb0b9204c444686f7171e1caa098c4690ca6288c2e485cb116a217c3f382710dee2e3c395405d8686017200bc37f04b62b7c00b817f026100b645c80e51162033445b8bd711560a246118ac307d2123c6768b4d16462354497869d198a04cc62a8be7042a22e418a86b50b0e2f5c4598ac311562d340f5878b106200b42218363073e28e466786370f9e03cc03082130d99085652683af0922043464884b50d8e1efc2f28cf9161a2c5a0f5cac307d2123c46a8b23125e1a746768491021a324425a86c70f7e179467c8b0d162d04ce12d823705a6143a098c35902721c1c09881ea81cb0a2445a88b711560334072834502660f8410a88b303da1f9c23488ab008e21e434287c90d6a276431f85550e82223c44686d90e461b6c38e844b0aae287c1cd83f5082a184c0ae4215851222ac45b80cd11661a1445a80e5045a2e3c0998139068a1f4c45c88c107c21f9c23488b310f22bdc0c882f70d6a1c4c14286d30e3e058c138899c82b31f9c2348653195a1ad42aa413381ca27d4455412f971e2bda072c28911661a1443c88b5116e22ac09c80cd08d21f2409781330fce1ad4072888d042a0394446888f0f9204cc35a87e7051222cc45a81ed025e1a1443c88b7115603345c7832d15ee0f842aa85530aae10540ac839d007e2ec40ae4215971e064457b8215082a058c1f085550e3e05641ce8747049a26741024163882a223444787c908d21a1443c87ad04362d9c1598785043e082424e4159917222dc18a80cd0fe223e43f384690ca6108c59b84a3002a087c1b241239586110c17f8cd1147103963e481330d6a11a43f386b1051222cc45a81ed025e1a1443c88b7115604e445c80cd01ca0b541618b8f062a2bdc4eb82150246050c1948159073a) (ReplayFast.packedGroup 6 0xf5c170816d0cc606bc4ca8b8f104e22c412d819b033214540a78619051a0134149416d971e011413888af116e053c0cd8199121e209c458825b0fce1ad41eb85150c3222cc270858d0d6e089c0b889fd02da0f5c2c683a5073619744ca416d851a004404e804d1262074c0b683ef00e633c2146c19b0fe10a2604e8239029908de2178885046d04e609c8366819f265402487e7008a29f41cb84290d52282c2a98a7707e2033c30141338fce29f40998396850b177c4ca8a1b16d909d607b891684e322d418788b684cf0dac1b3424791620ecc16e829084870fa42658ac113fe2932107c20f088508de27683d30b1a23f20d1c8b70332066c18a81a281ab035453e8cde845322bc0cd8199116e053c28a8baf008e0c5457681770109089e457819311d1088e24c8a0d0a4908563f5846707ba099a103cbd90f6a081a0e6c2af1429035642a81cd16b60f0c1df40d181aa03444058888840f26041034045917201144598307116d08461018384841f289c15f4067875e289c033420d92de285448e86e8840f061465e84bf09fa05fa100cbeb119225920f5cae11305077661e8c4e83b730ec4bb41b59876313a0d0c48f125d002e005892e833b123c344418599da22820c0cced11c505fe67688a482e31d14459416d86da0e4a0b5c2ad114d05964b1829c82c7244417e415b862e1db20accb8f0ce9054631a82b4801b003451241498eee09d20a3c0eb09c9040e32a82bc80c7040c0314101820204142674131862622ba027c239009d043e3a0845482172a6445b40f7811e122a05cc00d044d02be143891a812b13dc157408f88861182022c045116d019e0a38af080a31e745d8403b97ae00ea022c00500ce023c5c78051008a1a1443c823506b212045e084c109b21cf404a88ff13ea22aa04ac7090f05023e18388b8808b22e45c7830f116a019c43c80510d0a2bdc00283e10fd601142348191015e058c2ca40878e460602033c8b9062a014418b88b104c21ccc033800509f1019e45a830f11710116022800507c2021a022c08f00a2019c022848106b208d400288b9012a1cec45c4095916a22142a880950f921ad429c40958c2e0c5c11140679172023c0338005012a0f84342873b10f21ce43e4877d110a11bc2ca80af08e231fc4cc8242812b1e1c45a408f80a20014458808f012a0f840434095846a025445c408f800a023c3ef83e10e9a0012047c8b9061e22d2033c051000a1e8c45c87990f5a1ec404783e10172019c11a8359012a22c408784810dc61d4c29c40b9800a0f84562408f91720c3c45a4051916e023c00280b905fe13bc45c8ad701ee014408585590a2d042e00280b909de0bfc56b88b9005a223c1f08303061e1f8c32a810b103a1bdc215870913a62e3c1008391086e1b840db410b800a02e41f08ac501ee13bc17f8ad71172023c5298315062e1fc4383839f10ce22c207bc005017213bc17f8ad71172016c2168c0f110a27041cb842718ba0e6c4c88691193902e645a830f117102be3ef86b51825023e455863509c2298421a8511079211f429d85430a7a22e400285870d6e02e2043c7e300cd01ae26c85a080cf11a41da4045860e22e2020cb2311aa02ba01cc8a70f96083a002c8b7000a0c3c45c40178e220cf462c4005916e22e40028593060e22cc27086350b0e005c45a83e1062a0c5c5c7804508d2194c03387f30072005c45b8315062e1fcc18388b309c218d41f08b8f11fe21544fa85d3116201a4137819b040e32040368325086212844ea8373027215f201cc7e710be01ac5f48b37093615541af81a100721f9c2348653093622d45f48555034222cc4dc835f144610a442f84e10c6a161c25481310f420564458806301ee042a01cc0391166138431a887910fa304201cc8b104b6052443a8727008200e2033c65308d222dc45c8005060e22cc27086350b0e005c45a83e1171e229c03388b10fce03dc45b88b511720c1c002808f010d01060d6848707de010428041499166138431a8587108627f4427406b860e22cc18a831700d504e614b828c8217216c40288b309c220444218853196e332207bc8b904b622d40c9837f0afa215c42785b50b6216dc251872b107a1fd2047c005008a22dc45c88b5002e053c18388b310aa2e3c033822506b2091c19a406b98c6030424388b110f2023a033c8a708b622cc270863510f221f43e584170c7a16a2022c8b711720c1c459800509c218d445a8b8f002e215441388b100ce22d445c8587000a22dc18388b3002e0f842c982a30ca6011445b8307104e22c412d8017062a0c5c3f988b309c218d40358469002e22dc18a83170fe6053c18383e1171e07740a4810b001a066c0ce816480d7021c0c98986808b209c4588b8f10aa00ac2708635008a22dc1838827116222cc00b8315062e18d40a780c100b208e4449804914c10116022846901ee194c459885509c20f24155819f093e1fa43ee88b3005a2154270863514120f2431082ab033e16042c18a830f1221c41524045808a064c192834680cf021c35a87e703260f5c022c8b904b6161c459866707261b9a01cc8b3116a154c0c08c7f0afa0e0c1214005802e22dc4558469029e22e445a830711660f8418a83170ca600e41a280670fe6071c1658089030a31fc00289f5115500163f3817102b6070c0b6816b175e))) (q (q (ReplayFast.packedGroup 6 0x2804459825f0522040c45782f50282012c0d5828505920ba416380b101661fc2142c8c30e6e0a32081c8b1116e09840458291114e22b450088b304be08d408182f50282034c0d5837f04a2099c1494103915a229c0818115116e22c422d8637140222cc045826111e222d411a8c6116ae15642c88bb1133219ec14288b3077e22d2142c7cf05de0dfc1428a750afa0cfc4c88af7101a02bc1cd85970d1611e40ac86c90dae151441a82a90f3e279c2d7429385920a3a148c36906ee0d9a147cbd31976230a146c2d103920e32144c8a714ea30ba142c8a70f9e0dfc53a857d13b509e61e389f313c23212045c8b7115a229c50088b304be22b445388b71162098411a8a01127622d45df87cf089e2b940a081ab0116229c5df865d04c224ec45a8cdb047e0bbc50088b3046a161c5bd811504a226445c7825907060d9c2be827919e6084c138408b971e0c5c18a86450ffa0e3c04589dd05920b441ba83670afa091a017c8af0ca200ba12fc25f115509c6057815884b333245c087a6848f0da44ed88c306aa2f02122c8a708161992082c1050e7e2afa121c6fb174908de37d8972842321842d941f1942a07c41084229916e050407781ab06e9089e42683a8844707b41d84215914e2a8c5268a37162e019c3494211899206fa103c8af16861982087c431021d08162538cb083cb0bac0f24203812e06720f2c2c9058d075e2bd8c7482e32b540b841a3946e068c45341cb946e159c45341bf916a329410341bb8a5a051404841a3949a2a8c076417788fe0ec20b8c8ab158215b42a4416d8fae309a0adc3df1389055e34288550d3d053645a84f510c6194445c8367070630e434a8b3b171e03c209cc2590d8904d663d8a8d090904ce27a886307c219743064129825a2cc206ac3d90c51034621f8128809f10f4086404d8d6a2e3c0268045115e013c4558135116e089c1878307062a0c5c05c88b511661fcc1ce803f051221e406887e70f420f5c4c8820481a322bc142858d117902e618a8317017222ba04ac7e7089e341a026c6b5171e0254458825b008a22bc02788ab038e04d445b8227061e0c1c18a8317194a22cc64989310fe632845b687b5037616340cd81a3132a1f9c06883d718aa0b4c11d815b009a05dc5e0829281a333146118045169e090c0278ac3115627fc52683af092222bc0e382df021a324426a82010d8e025445886fb000608a4157803b12e6309c068891d174a260427d40d1986e336c61940cf8cba1d6205cc7f30375025645a893b116d013e45b8271009e0c1c413404f808a22bc45b814f009e2a140f18a4d0cc602e4458818b18aa096c37d8c230486089c59188d503422d3c04a8bd70d3a33141388a01127622cc6498ca50f6a138442a8be7062a32843f98ac1161a06fc2e683af012e296c58b8c9119f212d42f286c7041a30cc3f1842f110a13bc11188fd027213cc2c580d4809f1ad41388045116e089c05c88b10b1a22bc0a7809506b2066c0cc82330f4e0d8c3bd809d009e0d840a6865d01a21c5c45984e1073a2e3c30c825b0a8219ec08080ce81a32654664839b110a0e9421086a8817322dc13880b9060e209a05cc045115e22dc0a780b9150a198c458825b0d6a09c43f383d70c32089c5008132817309c40ab88b30f6a324c04a88c9008a090c45b8227164623540d08b4f17ae1a745f5896518461b1c45886fb115e2c3404b810d192203944b9819b0332163405c86b50fce0f5c0a7873b194a18646628b8f062a0d843f881710fe601344fe80d10cc626544c8839b036e0e9410840d1915e06643f9858d1162096c30c86fb184624c404281d301a22b041f78a3900e6110c011803b184e2e942648981030a12fc0bf84fd197a2f645af81f118aa30dc53f82d318660a54147415791ee22da05cc045115e22dc0a780b9150a198c36088b104b6089c1388a01116621543f383d7026704e42c58589062a0c5c3f98cb3026504e64ca8b8f0e3102e645b80b911ee22ca05cc09510aa01145a788b7044e090c4578b0d012e043464881990336248c62a86c104e21f9c1eb88b10df6308c59188d503422f5c34e814f171e0c1c1f2830f0056193c1ce89fd186610bc442823709de338c1cd8a7d0e51025602288b7115e053c138816d150a198c0f181e503ae025405c830706b208944fa87f111662f0419a81af171e026413784e1068206fc2e6813910f2137457a83390ae601cc4ea8157113603d42188941044504e645882e1076601b4148828f0406169204ac271012a2e144134095916e28044598855008a22bc45b814f012a06bc0b68315062e1fcc0df81cb1162096c50088b307ee2a140eb81e504e204e41b98369168e12e40398203048d04e602288af116e053c04a816d150a0c5418b87f3037e072c45b8315062e1fcc458825b03ae07940a78139116e05dc19a8337048a330a09cc93f0fe201b409c8220835f22dc19b89b0812b09c4458816d008a22bc45b825b140222cc3da8c9305c21bec6118beb029e2a140f18a4d0d6e32941138cc504862d3c3608231045a08ac62a8b8f062e1fc43f98ca1073e01b458682211582025c21883af021a135458b8c910e4a259467c86c7012a08346198699110a085414c88fd052213cc655416d808a22bc0b680b90ef505b602288af116e1f9c487858d044e09c441386b51162) (ReplayFast.packedGroup 6 0x14fc63f8288811708dc045408f992622cc4538aa3149a22dc5a788ad17ae28dc21f8c3301563154662830f116a32943da808f04b61bec065837f0dce2c3404b8203042a1a744658c91096a03b45a78bd7146e10fc04788b701962c34101869d012e08544658c91096a096c1bf836f114e22b4459830f116a2e3c37d87b5194a33140558c551866324c2278ae50f9e291455081d313ba26444ed880d10aa137c561839b07f21b0c5ef84b7070208342f28c2302461d2c12a40ed95aa072c0ab8bdf096e0e0410684c7007601e45eb8a37087e080c34e8097042a232c64884b50df622cc3da8c331926229c2278aa3149a2f7c25b8381041a17943ca8c23104e0a045618911038210c45bc8187094a082c35340cb811e1bec45988a7115a22dc18788b50f6a329466280ab18aa30cc6498aa3149a2d3c5eb8a37087e2c8c46a81a10d3a03b45a78bd7115a235451b843f1646068434e808f0df622cc45388b7061e22d43da8ca5198a02ac62a8c3319262a8c5268067092205ac64884b5019633e45ef84b7070208344568b4f116e229c1878a4d146e2a8c033843f092205ac64888d5164622d45eb8bdf0bca12dc6118795104e10045618b0d090903b656a80d10b46072c248816b19f232445ef84b5096e0e04106879508022c3409a40cb961a2c5a047c8b3114e22b445b830f116a1ed46528cc5015631546198c93089e2b945518a4d0f9e2d3c5eb8a37087e22c461080bd082e209c34288790e860d945618443011e1244465819d1296324425a86c7019633e41bf8b8f15ee1ecc10680e501da229c227829481db2b542668019056e244421880ce819722cc45888790d0a30843da8c3319262f5c2f2820d025e1eca055c8b3115a229c2278ae50f9e22bc45b814100421eb43d187b104d202f449d88b501560b0c148837f05aa2e3c18a836f04ce191431287fd03c227744c889db101a2f0426f814304a22812055ccc5169e2f5c51b843f116e22b445388b300421eb405e8b0d04061a7404b80cb1196324425a86fb127630cc5518a4d115e2c8c67c88d517be12dc1c0896f015603b40108b4f186622dc49d88ad114e22cc3d680bd0df62c346628b23019633e446a8a37087e025c4658c9117ae2f7c25b82030d3a12d41c0896f015622d43d1844f15ca22bc0a08b21045e197453340ed81da09e42008c23126e1e54121425183560a4c1c74243984e090a055cbd717be22cc4538aa3149a00ec26380ab048730dc043422f84d2050411a835917ce0bbc0d588bf17822e3c18a8645058e0d0c4ed82c906ea0dba059c0b3115d055e361856d0bc62b0c13a40ab946e229c6138c29184602ac0ab8401158612120f8c88509ea19442ec40e790c61a6407382ff01e60a7c1cd81f102461fdc4cc87610eba2ec422989f083e3218c34c80e7053e26441cd882f0ebe048a043cc9303e222ca010c021060e22da010c6b5004222c44538087153622b445988b7127603cc3e78061029a0dcc025416b961a296a025c8b510c6161c27a8a6b0c622e3c4ae40218d6a021c02588b7114e22b431b8417116624ec45a82ff02d61f54431822f0041053649d86e7029900864538637089a04542f78b9f004108be01888b2810f021c18388b6810f021c35a88a70f9e19620dfc1d3116202f420b812b0e7e0ee444e83e681672d0c0f18624810f22cc45688a704be22bc02588ad016622dc0a08087116e02cc4588b0d019628dc21f8097198a308c64988b3169e012c4648beb115a2f5c59188d503421a744b286c7037e24ec45b41bf821a3244072823719f200ec6138243099206fc5158104810f22c44578349116a0984453837f05aa2e3c2be83150c8a1ff43e7844f0d6a1f9c4ee8b39010e2c92082cc330df62512065ca37162e085462b80d08167012c45b88a7116622bc0a08685115a21e43ea893b05aa2e3c18a88b50c8a2bdc3fe8b39089e269c59840b1914e22bc45b8141115a032c3fe80b101661fc2065c8b3115e24ec45a88a7028222b443c87d5082e11e41e0865d0196163c01b8957045e1e82065c86307c222cc453844f0d6a1f9c3d08b2713721daa025c04b115a032c13e88a704a20414141828d06fe247a141c92d116a012c4598685115a21e412880cb04fa229c31b87d5082e106c22d8b8f05fe0f1c5d38af70b220a0c453827d0e7e314a141c4130b9e0e6a082c45b174e314c2c8810484a32eb402588ad01960a0c02588b3115a032c13e88a704a20a32141c8a704fa22dc20b87d50c6e116c61a841b11661a1443c893b116a0bfc3dc83b9171e1b2420989da84a30dfc1348301116e23c41a588b504a20a0c29840cb915a032c453825f11660c1c45b40cb80960a3445387d5089e032c31f4295952621e445788a7082e2a7c0e9812b04f6255c3fa84d90b9d032e4578bad116622dc1bf82c3060209a416a83150c8a032c141838e851b0a345d688b2851b012c1468295114e1f5431f4295914e113a146c8b7009622b4453802f175a09e645688a7089e278c49d88b50d0a1f5420b828d064e09e2146c8ab028208d40518bc084f32a4c34288791122266422589db036e26cc40d8b98819705044568879114e105c05e8317062a19143fe895709b2032a081c279114d012e453804b0f9e113c31f408b923a309c0df824316bd012e04588b7046a22c413088ad114e)) (q (ReplayFast.packedGroup 6 0x84456858d114e22cc04586b500c1022e35a8c230156006c5a788ad004222bc45c8193146e10fc5868097021a32440728cc5116e007c45388b3192623245f58bd704061a744b28bb9042e02342a9819903361f3c06d83ff00060c3c18a87f1007622d40458b43016e29744918c5480c31f5403080ca815704b4453408d803e09dc453403d88222a9a00fc021117222b42c688a7003e00f45f185f1116500f600d88a7117200f44318128807b22dc18788b4803f22dc47b801f1866006c4648beb169e2f5c51b843f115e008445c8b0d04061a744b288ad0326025c0868c911772085c45886fb12de308c0728cc5116e22cc35288b5010e20fc61b8c270076136c001401f917222dc1838c33003623245f58b4f17ae28dc21f88af004222e458682030d3a25944568193012e04346488bb9042e22c437d896f184603944598cc50b1a229c0468087186e309c01d87cf0d6a000c1e586430c32222427080ab003e00f4400810108b1023618788b680af28a4094401f90aa16343e786b5003e076200dc8b90606006a020c2870e01006e00d8041115a033c13e88a70c6e105c3ea80210b1a22cc22d8c3510f2023200dc8b9116e0c1c06788ad114e18dc010858d08b622e402084170faa30d413e88b310f2006c483892d15fe24ac66c88b504b60ee458a82b1064624440878a32803701044598685115a21e401088a7082e033c09788b90c6e163422d8627116e223c44687d5186a239c13e8701047e00c428e827f00362c54209825b00ae0e6c19188b70f6224b411a86dd116a0cfc1384057925a2e3c02b412f825e2eb445c412f915a229c02084170faa033c31b845b186a239c2e18021036616344598879116e22e40cd81990eca183c11988b50f4e064c05140cf804222bc0678193117104564488ab0819f033c45388ad0082105c3ea8114819f2e3c02088ad114e105c45788b9175a22cc43c80210b1a266c06788b5033622cc45b865d081a26543f8899107360e743b585ce822b229c22789ea81e322d427a88830cbe03c2067c7651171032e20b887913361de2020c8b70082032c455863b1159032e0658041117222bc45388ad0e022c7c28f851d13820c0c582870911662c0418788b4819722e418388b9115a01044578005114e008422d892d194a22d445886fb1866308c5a68bd7146e10fc0688491033a1a7412d816b192212d436380cf198a22cc64987b505fe0eec00185e5041a315445688af114e18dc010858d08b6189c3d687b1125a22d445982ff0e02147c065847b04261cd2065c92d116a147c32888a7115a116c45982ff0f9e00842c68b0b138228cc4cc867301960d8c5bb86a8819f008445c80410b1a22b445788a70c6e11343ba800318462d34458846b06061f3c5ab86fb198a24b4453844d115a29d408a88b310922f5c51b843f000a0344248819d0d3a168c4658c91096a1b1c64985e5186622d4652820d18aa1eb4456851d0a3e229c58589c10d2a28ca020c8b9175a22cc02088b9061e28aa020c8b9060e229c45688b304be22e401088a70f9e064c0cc819b046608fc09a8041171e0c543f88b4300aa297445988ad00421634453844f15ca1974097817510fe220c24485d713fa00ac428884d14e501060a088b9004206640cd82330eca329466288b3116204d43da8193047e324c37d8c3317ae28dc21f8b0d040622b404b810d129623545918c230b1a229c10a844f15ca19740208b2b132a12d44c886c7171e0d8c3f88259073a21fc441813702860d640ac81a304261c2c2f2820d18aa249421880ce826f22cc32e89951322113c5e087a713b606dc4fe839b10ea19ec4c98c7f085233dc1cb87dd09562d6c29a849e826b24b445a412f914e113c0ba8489091a2a22095cc330df62852081c651028a05da079ca37114e29345518484811722c4611808a81db229c1e38979029618740ba40ab90aa19ec43d4021804222e2047c25b06e60dbc37383830b0e19444f7402180420c1c45b404b914e1f3c1e380ab02050086456808f1166229c01088b7061e22d407687cf0c6e250c35a810304b603cc0a683730095015e45a865103fe22cc07688a70f9e015c17f8637082e09f443c8685159e239c1dc8c350322204c36487a50ff60e6c1ae82b1178617745b540ed914e22c413e8530819704544ac405780ae229a058c8b513220c7c355838316ed029e053813681570914384408f916e0c1c04788ad114e097c459408f811e0c1c45b408f916e023c45780ab03be02a405287f0815722cc0558a2b061e22da056c87119ed02ae45988a7115a22dc18788b50f6a32944578141011e23b40df86fb18662d3c5eb8a37087e2c34101869d012e043464884b51926074c3e7844f15ca27744c880ab01a22c5c67c8bdf096e0e0466280cb115a22dc45388b3061e22bc0a0808f11da06fc2278ae503a61f3c4ee80ab198a1bec6198b4f17ae28dc21f8b0d04061a7404b810d192212d40688b1719f22f7c25b838112de0724056803b0162131c61182428197315410685e5184621e4095827b0d0a2a4c3b589990b9e26da056c0ad04b608d40f28235028206ac130893b116a2804077822906ce15f45c78246815722bc45b808f142602a405287f0811f023c18388b6811f22cc456808f116e0c3c5c788b50fc6229c22787cf0cba11d44428ce1061a) (ReplayFast.packedGroup 6 0x259c0d287430077092c1278a2113ed005e08088a7116e22b4052803b08b6161c00b83831132048418388b2802f22dc09681010076060445688a7002e096c51b843f161a025c0688a5b040623540528b2313f60d44268820110c62fac45b8ad5158600d400d87b50c62042c453863102020604328886309ea22dc455801b028203c40d6819b0332145450e8b8f0fe22b2c0218aef180a201a078c8a70c62040445682ff0b0e194431b845b10c613d445b801b11560d142be8a6b12762e3c4ae83d901aa052c2ae862f0362102c078816e82172d3448b88f703a2324c0a28b8f062a0c5c1878acb194a270c63d8401025204ac2648981016e12fc085817e825b23dc45941218ca2229c31b810110c613d417f8c390d2a1a3c1d889fd08160f640a5814c8217032c5ec8b5f18aa08b430f40f18d2a0ec201dc017146e10fc586809701a2296c10188ad11aa029459189fb06a213441008beb116e2d3c48b81d1028a00ec1b180f1060e22ca078c10109ea218c61c868f0f6a006c45b88af115603c409c8c5506fa32940a086fb115a30cc47681d3062a0c5c1838b431926043c0dc8a15055e308c43c810a81e322dc0808863114e113c32e87e701e20df41c188a7171e1122078c307116500ee00d8a37087e2c3404b80d114b6080c45688d5014a2c8c4fd835109a208045a78917002e2fac0e88145115622dc45786fb04b60404619803b1166324c3da80f102723154090819b0332145450e8967194a043c50a82af0146308a090c8b7115a005c45788ab028200ec649801b146e10fc586809701a2296c10188d5014a2c8c4fd835109a208045a7891717d607440a2825b116603c409c8c5502021ed443188ed0afa074c5c78315062e0c3c5a18ca5159606e40858c23055e04ac087410b915a040445387cb082e07b45ee895709b211641cb810b180503c6080886309ea0484453844f0cba1f9c2fb8bed025a040443184f5116e22b400d884702b616340cd81990a2a28745c78acb0e562574078809510fe15c443a8a7282b7229c227865d0fce27dc0808863116e15f45c7830f08922b2c2dd8094824319741f0855c80770c1c45b4017916e005c0c283071165005e05288af024222dc00b815b115622dc4578141114e22b447681d31162105c3e5810110c600ec43c895709b211640de8c35171e0c5418b830f16862b2c0dc88d7021622720adc3071165005e45b815b07c21f9c32e88a7089e27dc45b810110c6005c2dd893b171e11220adc3071165048645588b71162006c0cd81990a2a028c4b3410b8242056a052c10110c62fac45388b7115a006c4558345146e10fc586809701a2296c619837f014a096c37d818708b618dc328858719aa0604085810119aa22b42c38651114e18dc22d825b06fe218c27a88b7003622ac1a2814103262f5445982ff0afa18c45c78a6b06920592085cb4d0e0232440298bfb0a4214744598c930f6a18c40ce81950006065c0e88515028a042c1848315194a2b2c0bb8c55123a260405b84bf02fe032c5ec8b5f142a0abc61187cb082e21e4651419d914e22dc4568bfb1166040443184f5003622ac1a2836f0692215c5c78164814b22dc0528185060e22ca052c8b7115622bc0ce81df014a02a43f8419d916e040443188a713ee19741f085bd002e0c1c459416592ba0f640a580d50aba18bc0d8840b150e05920c3c25b06fe229c45b88af03262f5422788b30afa2e3c0c381df014a02a463241878202218c27a88a713ee19743f385cb0b7a0254423881e830b22b42c388b10202229c618887900760ff43a083b08303194443181ba802f1f9c45388ad1162105c3e5810110f2005c04a4177916e006c16a861e82db03bc5d540ff81fe1252073c0e7092905360a6855c82d71bbc2bf414598661bec0a240098fc200220abc8b110f2098a0a6c1690905051e457819b014a06e2062c7df01890516464808c82532fac3c8812880d70404453841703da21e43d0889d00d504de31182c0826b2fac0b640178d1e005a097c58b182904a646486f2810f1bec043410f96be134c4c080b7097e2f64065817e820322d445c830f116d03fe21f820f01a1039e27f84cb0ac1038665f85d081b732f40c040cf997a146a065ccbd0ba102ee5f084b6816f33140c240ab8d8e076a046c21712dd022e273896e810f139c4b940678b0e07c201ec03d1159004e13388b8801b004c006406181fe051a029c1270401012e4588879183d00ee45888790e7e28fa018c06701a100863aa81d70735007e0548052803722dc018801f0d3222e400d81110212218c2758158803f22dc45c830f1169006e45b86b5115a007c01d88a7003600c401088f7116618dc2c6804b01ce10441f7821d08b60a2a025c30f117100ee45b88b9061e22d2018c8ad114e2f5c010801b003e22e451b843f000a034402580e1119212440ce80bb129612d45f58bb9042e18b4001803b09e22f7c263803111660c1c45b4031986600c46118c27186e22dc47b803111621bec6198061198a021a030c30f116d012e02588b30be222e2025c08b115a007c03082ff116e13d4453802110c618dc2c68469007a012c184895c811722e418788b680c322e445a830f116d007e45c8061003e13a445b81110212022c34c886302b1022e45c88b7061e22d2030c8b900c20c1c45b4061803e)))) (q (q (ReplayFast.packedGroup 6 0x1ed46498315062e00f2020cb2301e6100409a810517b2032c067817f097d00f60e7803198aa043a00fc8ad002e001400f801b002e27d400b88ad000a00e40208c23186600ec37d8b4f146e10fc5868097149a229c5518031024e296c6488043004602fc334801b1166040445b88af0336066428a8b8f061e3294321858d007a113c1a2825b0f6a324c0a782af0fce1f4c09582051596043c4fe839b18aa0fbc1d283150fe20d8432280730959010e00b88ad000a00e40208c23169e28dc21f8b0d012e29344538aa30062296c648803b0df6040445987b5192622dc619801b11aa010c116822518aa014c33486b7194a017c00b88ad000a061c01d405f964627ec48b82af0256043a021c017003627d400b88ad000a00e40208c23186600ec37d8b4f146e10fc5868097149a229c5518031024e296c64888d504b6010c59189fb122e02fc33488b7003622bc1878ca5116604040a78b2101861ed464982af025606bc22b810f062a0c5c1ab8c55059e191417383750dca0a12021c01b116622dc5c7830f114e113c456837f0afa281c208845702861f9c565820513fa191c2df81d88083229c28988b2807700e44568101104e22c201cc8b7060e22b400b80051156007c00b801b115627d400d88ad002e00145a78a37087e2c3404b8ac30886049c52d8c9100760dfc46a8b2313f6245c05f803901e6100405d8145020222cc3da8c9306fa329445b8129025601041168c55021d010601c88ad00760dfc46a8017000a2d3c5918ac3161a03cc2008a37087e025c2218a5b192227ec48b80bb025204ac3f3801b024e02fc0a288a7089e040445987b519260df46528383115622dc1a288af029e2e3c3e984490cc60d8c312810f03e6315201cc8ab002e22b4002801f115a005c0028b4f146e10fc58680971586110c0938a5b192200ec1bf88d5164627ec48b80bf06fa22ac00d80f3080227d445688b31162308408087b51926329445b8005115e053c619801b055e04d40558c3703ba00e41168c55021d00e6453844f115a22cc43c88b700360d145c787d30071007e45b8317062a22bc00d801f171100ee00d88ab002e27d445b8307115a005c00288ab116e006c45781010076096c02082310456121c2be8b8f062e0c3c0598863003622b400b8005169e28dc21f8b0d012e2b0c2218a5b1922049c10088a71546293407b857f17d607440a28ca5116e113c1168c550df6040445987b5192630cc01c810f18460732020c03b020222cc3da8c93115a005c0028b4f146e10fc58680971586110c52d8c91024e08045f588d5115622dc00d8345115e053c453830f171e1f4c6528acb0082064c001819b164607440a287f1073a007c079844f0fce1004102812913fa04ac03584c91846260409a810517b2036c25f80cb02fd010645b88ab00360d144568017000a22bc1878ca5029e04043e988b3171e00ec061825b0f6a324c5a78a37087e2c3404b8ac30886296c648812704022fac453844f164215f418a83170166293455180f70afe07440a2803918460abc095845706ce043c1b48c55069a0b3c32282e6807322cc56588ad114e1f9c10289fd0202105c01c403b820222cc3da8c93115a005c0028b4f146e10fc58680971586110c52d8c91024e080445588b7115e30cc00d88a71162308443c8041045a08c41158c55090e113c01d893b194a2e3c18b80b3149a2a8c3f380f70afe081415780ab021e285462287b30e922bda020c8ad116622c443c88a7082e22dc00d88ab068a005c00288af029e0c3c5c787d3159601042c6819b0fe2007c021809502ba113c3f382050b55010645b88af029e006c455834502021f4c4598b8f061e2b2c45688b110f2229c20b844f062a0c5c05987e7040a27f401c403b9162229c3e588b70036017a01cc06b0d7e0f7424f8713095612943fa82730c8e137c1c3888310fe19042ce402f942a043a00bc017020204ca00bc8ad116e040400d88a711560d1427a8017044a00ec1c1837f06fa029422d86510b0e226462085db005e040427a803b06fe0e0c45680a50b0e149c218837d06f2006c45b8017044a22ac0698141176e2eb41b181ab11662e3c61c8039075a332c10980c300820be40778932805f00bc380888d111e0c0c0578b8f11660eb418f84bb0f8e2bf40ba40a580760df41bc837f0706006c45b8017044a040427a88ad115622bc0a08bb7175a259c1b181ab11662e3c61c83ad1996084c02082f9027e23b43f881c5039201f449980a311610106080883f114e113c32e8b990fea0e6c2fb83d50fd207bc0b485750f8e05d201dc8b700760c1c459403b803622dc00b8225020213d445388ad11560d1405286510b0e18c4496803904b6010445588b70036005c11280a50072096c069814112ce030c0d58355062a00ec17c813f0fe2121c03e816c807700ec4534041805e01043808335015e2e3c0788acb04961f3c076839b156e02c435440f18076229a01cc8ad0b0e1944080801b114e22c443c80391256047428f8701176e11ca052c01b116e005c11288ab115e050405280c312ce06ac18a831706aa03c417c813f16861fc4517807d175503c605288a7116e22bc00d8017115608944b3825b0075029645588b7115e050400d8017044a22c44b38315062e029410380a2814b22c445388b7115e006c00b82251156) (q (ReplayFast.packedGroup 6 0x22e445b830f1455005e45c8017009a023c458868510f2043a071c8b10d0a1f2443c86b501c5043e45b8303171e0c3c57b88b4802f22e405988b7007a013404788b110f2005c00f8c330fb231540808109061e22d2084c2ff0445040645b88c917d630844558141007a2b5446a8b230016071c5eb8b4f11da013c34e80030402039452480ab18ee30dc0ee810119260c3c082c8b5194a1ed40874101860e22da05dc6b511621a143e481890a562954435841506ca08244c9830f116901be2c6861b1209007e35a88b10d0a1f2432e87e707c220a414f830f1169005e05988b706060134047801701ee181c446861b0c42223c00f88ab028200f40e380930b82294c11f88b10d0a1f2443c87d905fe1c24080833f062a1fc4243800d00e601bc1f7812507f62ea42f6401f861e22d200bc8b7007a013404788b1003e0c3c00b88b4803f2f5c01e8ad511aa2c8c0058a4d01ce13fc324894b016622ac45b81410606324c619808f184222c40e3804d18aa2d3c64880bb067e0c3c18a8317017222d46528ca1007e1ed400189391486007a05dc303009a023c458868510f21f6405d86b90d761d943b740bb916e0c0c619893b011e22c402686850f9206243d9887901c61cfc01e8ad5149a039c27f864919222f5c46a8b230016252c0598ac319de324c3ec8c2118aa22d465287b5022a007c51c80ba82031f6438488b10d0a1f2443c80e30a56316c1dc83fb023a17542ad8817104206da07bc8ab116e294c0a080b8817700c448b408f9172315402680b301ee040445b830f0df630cc1818c9317ae00f456a88d51646002c56183e914520afc24a86491296137c5238117021222d465280bb0216181c30d8c1110ae308c082808f1171042e41f86fb186622ac45b81410606324c5eb803d15aa2354591800b15860fa451482bf092a19244a584df148e2e3c18a83171356328461181058006007a07bc8b7061e03da080ccdb12d103de5c7804d007a22d465284f5020a03dc31088b502010416515886318ce041430386110c3618844bc839b13fa2aa40fd8992820b00f456a80b315860fa44318057092a19245f588d516462f5c5a78c91177204145248917161a27ea082c8c917d62f5c01e8ad511aa2c8c00580b315860fa44318057092a19244a589650df630cc02687b5116e315401783071925040601e803681ef22d466d8bd7007a2b5446a8b2300162d3c34e80b3115622dc0a08303192622d402687b5194a315461986fb062a0c5c05c8ca10fe608e401f8003009e017c44a801f18461f2435a82530a71008e27f8b4f004503ce5828405077d010645c819310aa138465a834917aa2e3c18a831706e622d44ed83330fe60f242b58151008103c63e4840f0eb503b635a8553053e1e4c376404190aa13844828a610a520a1c2e64023922e008c482804081b721e43e486850d0d033e18388b881772c8c1a88b0d13f502ce45c88b7016600f409940b3861e22d2058c99905c5013e5a78c91161a013a054c4b50cd22354087801f142a245c67487e5169d029642a887909c21a145c784c0812f00f4099409591921bca045c7c90d7219e4071406b8aa621b44fc83d91539017e0a081c7120a17042c6899480af2b5406882bf1472015a00fc4b5003d01664598307117100be04586f3005d013645b88b3060e22e2021c15502a60302020c4ff15aa22ac560856d19de280a01ec04d117100ee23684448073218c5984031949a0ebc08c4005917222dc18388b7000a0c3c51588b2803f19a42f2802e803720fc26d4005800a22e200bc1ed0205001645b8307115a229c01c8643116e005c00288af029e006c45984e1003e00f40cd81990a2a00c401d805910aa1dec57783cd0b8d00ee00d803b116e22b400b8005115e00c409c8c55114e00e44598643007a16341cc8c2318661bec5a78a37087e2c3404b801f1582110c0938a5b1922008c05f866902021ed464982af02561adc652810e8063229c01c88b3115a190c01e858d0732308c619803b0df6005c0028b4f146e10fc5868097003e2b04221812714b6324401180bf0cd222bc0c988d5116e006c0cc8b2302021ed464980f3080202ec020825719d204ac35b8ca5062a2e540184041915a005c00288af007a064c46a8b4f1646007c5608b0d01e6100445380391166190c2c68399184630cc01d86fb146e10fc04b8443024e296c6488023017e19a408087b519260abc09a812b020a13240f586b7194a2f6406580cf02fe12fa01ec8ad116e005c00288af029e00f40f18147142602a43f8403d914e22dc00b88ad000a22bc5a78a37087e2c3404b801f1582110c52d8c91024e00ec37d8039116604043da8c931866006c5268aa301ee23542898917184602fc334803d04ae1adc5f38ca5062a2e5462a8041115a2e3c459803910aa007c01d825b09c2229c321810106fe15f45038811082226441e285c680832c8c0798401017633a4095810e807b22b400b8005169e28dc21f8b0d012e007c5608443024e296c6488a4d114e2a8c07b88d5122e02fc619803b0df622cc01c8513184619a408087b519260abc09584c90d6e32944c08041116e22b400b8005115e0404459803b114e053c01c801f0d6e32942898c23169e28dc21f8b0d012e2b042218a5b1922293455180f711aa245c157812b024e02fc61986fb0cd2) (ReplayFast.packedGroup 6 0x24fc1b08033173607f41c240178f6e0302008c8b9061e00f445a8132801722e400880171172002c413894f1169005e4558179013202743f84011801622cc34288791172000c01e8011001622e4413894f116900464558047068a05042f684e3024a0044112830f116a2edc27a8b8f062a0c5c18c8af7010a3284331858d004100464558141000622cc34288790cba0f843f38b8f062a0c5c18780b9194222d4118858d176e2bdc1eb89950f99002e18388b8800722dc001801111661f6401e800b1162042445a830f1171004618388b8801722e445b80031162005c005819300221ad401d89051156209c18788b4802f0c1c45b400b917222dc00188b10f920044005846d0c7d002e01e8ad5000622c400d8307104e2b0c62a8bd7002e3084459801f01ee293400c801d19262d3c46a8b2300161a7402684b51866017c01185690bca1d940558105036a30dc04a8c76803f006c00188b1060e00744598879104e005c6198c550202007a00ec003116222cc3428879021d006e18788b48033000c45887c91156006402c87d90d0a215400d868d0e7e02c200dc8b10f921f6443c868510aa006c045868d0161006618788b4802f004400180171161000e00180cf116d000e00188b3116e006451540178fbe1ad43e487390f81000e00188b317aa22da001c0031171003e4318608800700f400188b7005e2f1402e8141038e096c00e837f032601a46328017001e02740e181e103aa22dc0c081a9046624440d583b2805f096c00e8003116e2e3c0c9837f0afa2f5445584e110aa12e433d885509c215f445b806918ca01041ce809d02aa041c2e6889d0571007645a88b700330c3c45c4003916e02cc01e8011005e161c328803508d2273456183e911aa2c8c56a84f50062025c0018039007a161c3288469139a2b0c1f488b904b623545918ad505f22c3421e810d06a227ec06882bf14722b9c5748019003a2e4c31883890a6e159405380768073218c02b8b0d092a19243754003812e004401785870ca222dc01a8469139a22e45eb80391772125c5f5800314a600546324039916e24ec65280310f6a00bc01e82ff005a00442c3865108d222e456a88d51646002c37d8c3317ae31541088039009e308c35a866f14720c0c06880ff19261924046894b015102ce49d88b4814b218c35a802d09ea161c32883831872226462089ef0d1e17842ed839b053e1e0441c8226812f00c4017803d05fe00b400885870ca211a41088325009e021a046cb0d13f5021e35a886302061f9c1f085530b0a1c6a027cc7f025e2744384887f0f7633da01cc2110b0e2a4c38487bb177a147c49e833b10ba02d2018c8b711ee22ca017c8b7011a22dc01786a5194900be01a88b7028222e40268bd7009e071c01888ed0006125c01e8087192600e43da8ad511aa2c8c0058b4f0d3a12d437d8c3318aa23240178a4917d6294c05c408d927622d2018c8b7127600f456a804f1586293467788b9009a00e45a788d5164600445eb8c55194a023424b89170d6a19bc0858a390061023665280871926013c56180390f6a2f5c01e8ad511aa2c8c0058b4f0d3a00d445b88b9009a12d437d8c3318aa2324017808d020a04ac37c809580221ad43378a39007a00dc56a8a4d19de19745a788d516462f5c3e4863f03da00ec0fb80230c46265458685e90801021e45b83071171013e01e8132809b00f456a804e807322e445b8307116500d64558011006a18d428888d8806b2f5c01e8ad511aa2c8c0058ac107d222ac2b682bf092a19244a5803904be28e401a8a030dfa12d437d8c33002231545a78917092e01344558096809b22d4653830519262c340b884010c460254043812b123a2d7c5ec8985016e11740bf80e114822abc61b8137014a308a01cc8b711ee22ca00bc179013a3192008c017016622ac0088039116222dc1bd852f02f100e6059804d002222ac45b8039002d03661df83a105fe0c54650408f8e7a219a03fc2ff02fa036201cc8b9178a1f8c1a488b509f2064c0a0806918ca0c5418b839d0472328420f82ff07c60efc215881c802302cc4558017002201fc08b8111116e050401e88b903262f143f38863007205e42dc89430c420b1434b407f916a24ec45b403981320274632402b83260dfc5ea825b0afa2e3c406401180fe013405988ab002e22dc0088039005501fe45a88b7061e22e201cc8b10f9221e44d484150f361eac1b288b90412087c5e286a6805700e445588b711720dfc45886850f9221e43ec803d060600ac44686110c42223c17f806f171e0c5418b87f10322063c136807f00e624444f48365077219c41ed850a80df1c2445887c9115605040e3839d007e08e45c785cf0772107c18e839b07c60cfc5378532805722dc0bc8099013a3192008c0b3116e005c008804c804b1f9c18d401180d222ac0a081c7007a22e40c98bc506fe32d45ea805d04b624ec632857d06d222d41ce800f0022027401f8b8f0b72328403781c30c0e250c4468621111e07840ea802505fe250c340895f0cf60e5c0478107083a2dbc203879b0c1e1a9a012c02b13be04942f68167004a0cfc39b841f10260e9c1f186ad0aee142a015c8ab007e05040e3803d00560cfc2628161024a203441e8991183a1142015c02b011f0e6c1ea850b02d2067c0c680ed01ea142200bc04d002e))) (q (q (ReplayFast.packedGroup 6 0xa041b34011915e0244326400d818a26641db400b8caa2102001c003116e00440c588b1001622e45d688b310f21a14087400b916e00540a080030142004411a81ab031622c417788b904d22eb41c788b305b20b6c16688790d0a002c54783150fe2121c68e807d001a03bc0f3807306ea2dfc261874f0e720aec488400b800622dc00888b91982062c00a8bad11661f64458868510f2028411a8269071e0b6c16c8141007a071c2e081ab05de004c27a801905fe00b410884690e122e3c0c8801b002a000c00888b7031622e45d680a1046a09a41c782cd05b233040a081ab038e0bbc009803d06fe064c17a828f0386002c18081a901ae16ba00dc3250a72050c1aa893d077228cc2e78a0f04260e6c00383d50296110200cc0150006004445b818b116222e45d688b3014208d4134838f05b633040a0803d038e170400984f502f2241452c8cdb00be2e3c05c8363073a00fc53c83e30032006c3d4879f0f5e0ee429c80f90ed6050c08d401b8022000c45b818b1162005445c8bad0026330441388b304d2050401e80a1038e170417784f5046a02f407180dd067e01940578ba109c5006600188b7002222e4660818b002a2eb445987d911621a1443c8013104e050401e80a1038e17045aa806e802b22ac0088003116e062c458801311720c1c4134013916a2d4445c4011917217c40018013007a006445b8011028202840e385c110c60f8427a855d05f6090400a88b3117222dc00c803d0022050400180a1038e1704009886307c200dc00f84f50aba15c42b782fb04821f9c01586b50b8a15544f788230e3e21fc4418803101900564588b8f1355004e00986b31171004e01e801910c613d445b80110282000c05081c70b8222cc00d8a2b117209a400982f3003a2f1435a80151162209c43c86850f92008c11d85870042154c03588d3067e17b4271812501aa0c641cd4023807a22cc009801d003222dc008800305e60054458882711722f140a080a1038e17043ec8109120a163405d80a3178100862ef8c411096264c1c18c96802b22e400180a1002a312411e8c64803f163430a8c9e802700f41f08019006e218c45b80110282000c05081c70b821f9c35a85c5145a32cc14f80130d1e27f4211846903ee05e44c9401d916e000c46088b8803722dc18788b8803322d445b830f1171004e1f087e70cd62c92008c8ab007a04cc45c88b7061e22d2005c8b10e7a22cc43c82ff09de11a439c87c901b6036438489c10a720ef40a1834f0a9d000e45b8003061e22e2001c8b9116e006c0058003116a007c069802305fe00440c98019002222d4005803d0006006c45b80230caa11a428885790042004c3f1801c803322ac0618bc50282006465a84bd06d200ba00cc0d3116e0b840e3804700321f8c1ce893f07c600a440e40198fe201b411080190a0900a621583be803b22e425e83e3103a1f6c3b9877113223272009c00b1172000c00d88b707ee00440c9801f0046034c12d801d06fe32d40348b8f097a004c6328369005200bc66b86df079d00be12d8193116e08940e38a690356070c12482ed17a5008645c8003003622dc008801f04ca00843f84011807a000c005801b116a22dc00f82251172195419284f5002200f409988b4802322ac0e38047176e201c18a831703ae00440ac86950205008e00e88b2803f22d445b803d0016195423488b900060f843f38863003a22cc011802f116a008c01e886307c2018c005847f0fce22e432a84690036144431a83f7006222d400f80228063210451186bf0d7a07a465a8bb106e100be45581c7008e2f1440387db184a2cc2011c03d10c6002c1a983e10caa000c00d82e1064a060401b813309ea2ab4455855d0596071c02380710711008602a893e803f22e400d801504b600f445a88630126002c0018193178a0dfc5c7857d097a22ac27a8c6507c61444231802910e61834477895d0c162a2c10c8a1a803b22e418388b6803722e445b830f116a218c45a803d001622dc00d88b9003a22ac5e28003068a011c0a081c702be0494458801f06321954234887903da2fb46698025058a185430089c103d2167a00ec8b711720c3c00e88b1104e22d200fc8b3003b22e418388b68037008400d88ab1162007c00e4021916e312c45c401f807a002c2c386570211007645c88b7060e22ca00dc8b7003622e44588021003622e400e830f1455007645c830f1162006c43c88b9007a002c3288587000622d427a801d0c0e188400f8225027e0be45db8b8f062e1fc44bc811304da01f41c188db0536084c0ac402180420c3c45a4021952621e445c803d001619442c38003030213d417f8995044a2eb45db8b8f127a0e5c33e8af70042144443e878c80430d1402381c7007a17b440381250632008200fc943116221e43288863021225e446f874104d607a4172839b0d1e29b419587930f2e1a8200ec03d116a024c0018047038e002c00e8003068a011c005803d0a2218042f6812510f2042446f81e912ad007617f84f50ca2161c0f6810908722b5c075874104d6273421d8547100e1f44041401b91720c1c459400b801622da00cc4b301bd00560cd8014802f0f8432e88b509ea1a544ca855d01fa06c45dd40118086005a005c6b50022000c4558141038e02241a28047001622c417088b904b60c5418b80b91942) (ReplayFast.packedGroup 6 0x19442c386b510c60034234832504221f9c1f0804f0aa61c6c3478b770736052c251400d90c60bfc27a865104ba30e438287030d2a11cc4e08ad703ea1ef2005c0030002002443188af0ca2004409782f680130c3c45a4007916e000c4578001000e002418388b2801319442c384f506b610b4607800900b600b417f84ef003e0fec38489c115ae0ef403386910ed21022003c8b7061e22d2000c8b7000622bc2c38307000622bc022800d0016003c0098b6100020dfc00e8003115e22cc006800b001e2d8417f80010fb21c241bf88790d0a00b43e4865508d22bec455823505de0b541348b8f062a064416b89d7071e0b6400c888f0f461eb43ab890b04360f4400d81310a42147c4e081ab0a7228cc1aa8006803b2e3c06688b30d0a21e457b8191115e11a417f87d90e120074447802d0f921954010879b0e7e0ee44e083bd08ca0f6c0988431084a1bdc28589110736006c3388156804322cc342887915ee0644457846905fe1f64384801d111e00b43e486550eae242c10d83ed0fde008428f83bd0262264400d40218b9e0e5c519839b04261a6c1ea829b0f1e10c421984a0803b15645de4007800e1a6a00cc8b310f21a140c888af05fe1f64384802d0f9211a432a8559030618ac47983b90096157c3e185990fd225fa000c01304b6000c45788b3001a002c0078b6105fe0dfc43c86850f9219542348afb11560c3c5c78315062e1ccc00e888f004200640008633116621e4342819105fe00b43e4846900320fb43f787dd0d5a231400d875b0562047c1c5882e80030fb438481310fde148428f89c11466084c34d8cff056208cc5b38001082a04ec29c402184b60dfc3cd83b9073a119447c84310dce0a04488401d915e11a42ac8bbd07721c2400cc8df195203c2009c00f11661a1400188af005a0114006865508d2002c39e8739125a22d40d3807f05fe13bc00f808f11e627041ed81310a1618cc0a480130ead003e1838003115e0114006865508d22bec458800b169a22cc649837f04b6003c00e830f194a0c5418b873318aa2b5452680e709fe22c45868a5b1922049c3da807918661bec6118ac319de22ac23486550d6a1f9c1f0802519aa0064431816316f20ac40b58123017e05cc3348521123a260405b84bf02fe032c5ec8b5f025617945eb83450191007618788b4801f000c4578045001a003c459401b8b3616644064013862e0c543f18003115e19542348afb11561ec411a89d700260e7c21587f1027a342c40e401385a6000c457865513820e5c1d18131073a01240e98502801f22bc32a84690d6a334c215830f116a218c00f86990a3e2a5a005c307001a1f9c35a8003115e11a4022800f0b220c3c59c88b50122002a007c8b3001a000c457804507c2334c3f386b508d219545c7830f116a003c65988630aaa26e45c680751382009c0fc81e90bfa0fba006c003115e161c181801d001a000c457801b0a2222ac529851d0a3e22cc01083b900261f644e08b610d2a28ca010c8b10036000c45785111156007452982650fe1004e063825b002500761838003115e006c28e851f001a22cc00e83b90d0a21e432d802103da27043ec80f104b60ac45684021861e22d200ec003115e22cc01686b50036011445882b3003a250c44785ff0042218c011809102f62c9a011c863116600b435a80fb13821f9c12a83e1145a2c9c5b787c50cda1f3436785f9015a2552010c30f1169007600188af008a0034458801b161a0acc62a82651846324c459851111562d3400e87b50692329418a83170fe22b8c01f80230c4e11a200ec30f1169006e183801d0052000c457804511660bfc010800d003600bc4a1802a805f000c00d801d005222bc459875107d500ae45987d90e1221e434287c901020dfc43181ed072e0e741de83df0bea00ac4d4884b0622058a015c7cd1322154c1cd82f90d1e0aa4568826f0fe100a618788b480430074040837f000622bc132825b056600845fd88b30d0a21e417f81ed0fe20e741dc824d072e2a0415880f080430c3c45a401d9162096c1bf801b00060074010802911ee007445987b5000622bc649801b001a0dfc458825b00420acc62a8265184601145a6802b12862c3418a831717061fc45718ca5007e008c682402b80061932014c26514a61fc2011cad5087a1bec61981d30c6e28e445d80d114b632440298669123a260405b84bf02fe032c5ec8b5f0256039425880e8804322bc4558635026216342c88bd506ce22cc03084e11332014200ec30f11690036006830711650036010800d11621ce434287570ec61d9c040837f0efe1f244f480730fb2000c45782ff003e00742fd8709073a0be435882d500f62f6c1534021861e22d200ec0c5003d00360148003115e011401082b304ca00740068a530fe1003617f84ef15ae00b400480c50d6a1f7c34c8b050d421e94367855711ee0034011402991ee22ca010c30f1169003656283d90a6a151434c87df0d6a147428f8b05001a17ec2028021053d008e35a87df0d321a8438f8863018a002445982ff01e62c1414f87310ac6137c36a86cf08be21c425c40219322143200fc2ff077d007600188af1156144400d86350b0e04c200dc0030ca222ba004c88f001100565af898117b202dc00a401999aa093c125829a802b032c0bf84be802722e4040837f1222)) (q (ReplayFast.packedGroup 3 0x2402280010c762b0c1f488d516462d344318057000e135c48b4007800e000c457804500120bfc005825b05a61eb44de80fb047a0ec41cf87f0800f31540038c330df623245f58003115e0114000863b15860fa45a6800910c6015c26a896504b6002c4a180a5001a308c334891d15aa12540868c910f6a0abc187812b194a0052006c7c902121a1443c8403081e1d043ad84310cb63232005c00f000622bc00080090b0e01140068b9708d2189c31c865104220c94008800b04b60bbc11a8a7f0136027c3f84011809e021a007c3071165003600683071165003600188af0012011417f802d0016310c00084f504b6) (ReplayFast.packedGroup 2 0x117222b400288b700020c1c45940018002000c457804511621f640848b608003003400188af008a000400480070015003618388b28017161c35a886302061fdc1878016800f0c1c6498003115e011400488630d6a001c000863b1156294c17f8587171e0c3c3f8839f0762005a003c003115e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080008000000004000008008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080008000000004000008008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080008000000004000008008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 99, 122, 159, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080008000000004000008008000000010000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
