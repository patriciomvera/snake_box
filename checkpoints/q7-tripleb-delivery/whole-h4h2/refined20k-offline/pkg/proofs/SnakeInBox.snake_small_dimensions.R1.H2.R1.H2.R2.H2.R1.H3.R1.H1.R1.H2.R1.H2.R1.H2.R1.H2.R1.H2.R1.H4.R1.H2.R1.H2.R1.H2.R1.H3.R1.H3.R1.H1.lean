import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47b8b9)) (.fork (leaf 0xe21bc3384f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf0dda256)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122e3e272)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1021f43a86d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x109e0c416)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd7da8248)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1418d2)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14620c11803)) (.fork (leaf 0x1ea1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfedf63ea)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x120810)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13165b27a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14227c4e89b)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114621440)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe3dc024e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1458da)) (leaf 0x2023c4768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5602c)) (.fork (leaf 0x1021c434851) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x10210418821) (leaf 0xf8dea25a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12964b276)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c2c857)) (.fork (leaf 0x15226444809) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134838)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12681c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x144e82286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021e43a869) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x103e003fe)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd0d9a244)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1376674cc)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb0d5a2b2)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe95cb252)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x15369f28e)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023f4768bd)) (.fork (leaf 0xde19c2782f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf4de2258)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbdd742e6)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x126645274)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xa213c2684b)) (.fork (leaf 0x14622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ce12266)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdbdb024a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x14167b284)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13a2340e80d)) (.fork (leaf 0xfe1dc39867) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x101dfc260)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x121892)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1346614c0)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1722dc5a8b3)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11762726c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe65c5388)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1468dc)) (leaf 0x1f63cc698b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 26 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61cc29833) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf03de)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12d653278)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2bc4f88f)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11161b434)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1448d8)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15a29416825)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x107607262)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd45a1246)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13a66d4d8)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb4d62234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11ee36270)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xed5d3254)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x157ea8290)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 24 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 10 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 31 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63cc758bb)) (.fork (leaf 0xde1ac3382f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12c828)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbbd702de)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124e42274)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xda19426845)) (.fork (leaf 0x1021fc3785f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ae0e41a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd9dac248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13f677282)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15222414809)) (.fork (leaf 0xf21dc39857) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xffdf83ee)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcad8e240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13365f4bc)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2dc578a7)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x115623444)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x128820)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14ce92522)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 28 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x6a054)) (.fork (leaf 0x1e61d439863) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfadee25c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc357f2fc)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e440879)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xc214426849) (leaf 0x110619430)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdfdb824c)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x145e84506)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xf616c1d81b)) (.fork (leaf 0x1021e42c839) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105e04262)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd259d338)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1386694d0)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x138840)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xeb5cf252)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1488e0)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 27 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 42 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5)) (.fork (leaf 0x1021c43786d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12d8aa)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbfd782ee)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13b846)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb215c2a853)) (.fork (leaf 0x18628c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10de14266)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdcdb224a)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14267d4f8)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13a2540e815)) (.fork (leaf 0xfe1dc33837) (leaf 0x151872))) (.fork (.fork (leaf 0xd216424809) (leaf 0x102dfe3fa)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xced96242)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13666527e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc6a8d3)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x118e2a26c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe7dc8250)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x150e9a28c)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 4 4 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 6 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1d439865) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12f82e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758723e)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12f65727a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3544e895)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11361f26a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe2dbe24e)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14968b288)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x7a0ec1682b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x108e0a264)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd5da4346)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1398c2)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeedd63aa)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x15aeae292)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3ec798eb)) (.fork (leaf 0xfe1bc35867) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf1ddc256)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a844)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722dc1c837)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10a60d418)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd8daa248)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13e675282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12222408809)) (.fork (leaf 0x10c175) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xff5f73ec)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x132e5e27c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17a2d4568a5)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x114e22442)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xe45c124e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14c69128a)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x5a034)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12e82c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc2d7e23c)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12a64d276)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd219c32863)) (.fork (leaf 0x1922a444809) (leaf 0x63e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10fe18268)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdf5b724c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x145683504)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1021e43a839) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1318b2)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd1d9c244)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x137e684ce)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb1d5c2b6)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11be3026e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea5cd252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1546a128e)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 27 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 38 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf5de4258)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11d88a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x126e46274)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x14624c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10d613266)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdc5b124a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x141e7c4f6)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xee1cc33837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1025fd3f8)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xcdd94242)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x134e624c2)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3946a8c5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x117e2826c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe75c7250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14fe9828c)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2402803004003004)) (.fork (leaf 0xf21d439865) (leaf 0x168eca592))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfcdf225c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13d84a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de33c5788f)) (leaf 0x13a2344580d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x111e1c436)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12781e)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x148e8a288)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xee19c1b827)) (.fork (leaf 0xf61cc3585b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x132834)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd55a3246)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13ae6e4da)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5d64234)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11fe38270)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee5d5254)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x159eac292)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 70 [69, 78, 6] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 10 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x10ea1b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14b866))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf3de0258)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbcd722e2)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x125643484)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xde19c27847)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1338b6)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12589a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x142854)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21dc33857) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x130830)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcbd9031e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x133e604be)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3ac578ab)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1368bc)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe5dc4250)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14d693524)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 7 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x72064)) (.fork (leaf 0x1e61dc39833) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12c651278)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc4087f)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a432)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe05b924c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x146685508)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14227c1081f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x106605262)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x123816)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1408d0)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x11a804)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11de34270)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x156ea6290)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 27 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x7)) (.fork (leaf 0x1021c437851) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf7de825a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128649276)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbe16c2b853)) (.fork (leaf 0x15224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10e615266)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdd5b324a)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee1dc33857) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1035ff3fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x122814)) (leaf 0x1be2fc4f89b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x136e664ca)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc738e3)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1378be)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x129822)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1478de)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 23 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [77, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11620c05803)) (.fork (leaf 0xf21d432855) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfe5f525e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xc7d8830e)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13065927a)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2dc4f897)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x113e2043e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe35bf24e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x149e8c288)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1622b41882d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10960b414)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x124818)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13be704de)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb7d68236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121e3c272)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12b8a6)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14a864)) (leaf 0x3ec3f87c0f71cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 25 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xe21bc3382f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf15db256)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12363f272)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xf61cc1d833)) (.fork (leaf 0x1021f43a83d) (leaf 0x185703604))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10a60d264)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd85a9248)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13de74282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18620c21803)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xff5f725e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x120890)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13e8cc)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2ec4f89b)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xb615429813) (leaf 0x114e2226a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe3dc037e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14be9028a)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 28 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x5702e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf95eb25a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x20238440861)) (.fork (leaf 0x19226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1348b8)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdedb624c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x145683286)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1021e43a859) (leaf 0x152874))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x131832)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd159b244)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x137e6827e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11b62f26e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe9dcc252)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x153ea028e)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf55e3258)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11d80a)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x126645488)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba16c2684b)) (.fork (leaf 0x18622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ce12422)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdbdb035e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x141e7c284)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xda1341680d)) (.fork (leaf 0xee1cc33857) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1025fd260)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xcd593242)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x134e6227c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11762744c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe6dc6250)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14f69728c)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 19 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 33 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 26 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 29 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfc5f13e0)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12de54278)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c4f88f)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x111e1c268)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe0dba372)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x148689288)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xde19c17827)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10760740c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd4da2246)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13ae6e280)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb5563234)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11f637270)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeddd4254)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x149862)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 7 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 24 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de1bc35867) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12c8a8)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbc5712e0)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x125643274)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xea1942a845)) (.fork (leaf 0x1021fc3783f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x133836)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12581a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13f6774ec)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19222424809)) (.fork (leaf 0xf21dc39837) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1005f93f0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcb58f240)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x133e6027c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1622bc568ab)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13683c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1288a0)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14d69328a)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x6d05a)) (.fork (leaf 0x1e61d439833) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef25c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12be50278)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023f44087d)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110e1a268)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdfdb836e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x146685286)) (leaf 0x1181ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1422741081d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153876))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x105e04406)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd2d9e33a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x140850)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xb355f2bc)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1388c0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12a824)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1566a5290)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 53 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x85)) (.fork (leaf 0x1021c437869) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf75e725a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc05792f0)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13b8c6)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xba16c2a853)) (.fork (leaf 0x13224444809) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10de14426)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdcdb2362)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x142e7e284)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xbe15c0f817)) (.fork (leaf 0xee19c2b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1035ff260)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xcf597242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x136e6627e)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac728e3)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13783e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe7dc838e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14785e)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 5 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 26 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xea1cc32855) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f8ae)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc758730c)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12fe5827a)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3545a895)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x113e2026a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14968b514)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15587a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x10960b264)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd65a5348)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13be70280)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12163b272)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12b826)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15b6af292)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 25 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3ec798eb)) (.fork (leaf 0xde1ac3384f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf25dd256)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xba56d236)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a8c4)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x20230440841)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ae0e264)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd95ab248)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13ee76282)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1322240c809)) (.fork (leaf 0xf21dc39867) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xffdf825e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13365f27c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ea3945a8a5)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11562326a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe45c1380)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14ce9228a)) (leaf 0x1ea3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 28 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x5b036)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12e8ac)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f23c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x13c848)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023c440871)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110619268)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdf5b736c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x145e84286)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1021e434859) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105603262)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd1d9c336)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13866927e)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb255d2b8)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11c63126e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeadce252)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x148860)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10a16f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12d82a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbf57723a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x126e4648a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x18624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10d613424)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdc5b1360)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14267d284)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0xba1540e815)) (.fork (leaf 0xee1cc2b837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x102dfe260)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xce595242)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13f84e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c678c7)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11862926c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe75c738c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x15069928c)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 33 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 29 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x640a813024043084)) (.fork (leaf 0xf21d439855) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfcdf23e2)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc6d8623e)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13d8ca)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d44e895)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1358ba)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe25bd24e)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x148e8a512)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x620bc1682b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1328b4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd5da4246)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b66f280)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb6565234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x139842)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee5d53a8)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x110a1f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf45e1258)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbd5732e4)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x125e44274)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee19c2b847)) (.fork (leaf 0x12622c41803) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x10c611266)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdb5af24a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1428d4)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xba1340e80d)) (.fork (leaf 0xf21dc33837) (leaf 0x150870))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1308b0)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x121812)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13466127c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63ac5d8ab)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x116e2626c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe65c5250)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14685c)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 26 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x73066)) (.fork (leaf 0x1e61ec39853) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfbdf025c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12ce52278)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2b44e88d)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11161b268)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe05b9370)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x144858)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xda19416825)) (.fork (leaf 0xfa1ec3585b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x106e06262)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x123896)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a66d280)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4561234)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11e635270)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xecdd2254)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1576a7290)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 17 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x87)) (.fork (leaf 0x1021c437831) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xf85e925a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc157b2f4)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x128e4a276)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf61cc2d853)) (.fork (leaf 0x19224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615428)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdd5b3364)) (leaf 0x1171a5)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1438d6)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x103e00260)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x122894)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13766727e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63cc758e3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11a62d26e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1298a2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x152e9e28e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x12620c09803)) (.fork (leaf 0xfa1d432855) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfedf625e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xc8589310)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x130e5a27a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c4f897)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11462126a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe35bf37c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x149e8c516)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1021f43d875) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x109e0c264)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x124898)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x141852)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb8569236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12263d272)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf05d9256)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x14a8e4)) (leaf 0x1101f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 25 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 49 1 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x31ac22e8c6c87c720bc37183e30f021e0c41d440194a629a21ffc72d105105a6411816f10e605a21f8cc4f040631421dac20507690c465d7831117610fae5c48b9a83ff2f9c0ff8be887d331bc1f44207840e31e21f4c20718ed0b8e171882887c720bc46e877c87b7147426f4331866220aa171c2e311160b921ecc8df0f390f2e60e83cb183d0f4e631844118c9081e639820718e90f46329865103290f3e2b488c10ad50f36327864d03290ef644e8330876b066c0f0416f82de208a0adc15b02c606b21d9c543118215021d8c6e9105d0cce199882a875f0e6c445839c83732a840dc8aa287570ef444783be8753081c2354093905a0e5c1cf8093078e06aa137c823020210240b2426784de099a1d3c101076d0e96187830b035505a60b4882287471abc35a883a87431f843f282de871f0db421943738e820dca1c4c82b068a0cc41c3c2d105a6064a1b9c7450359099e1338192859b0b3c1668192831f20a4392818f0e510afe16182bf03250da6415826904ed0a9614f82a503550d9e64a8ca484c30984581436584c22c021b1c26115fd0d561308afc86a3098457d4215842a28521a3c21514250ca610a8a10864f08545074325842a2832082c105140d0c7e0828a04862f04145014307820a280217ec10513fd088611089e885d308844f342db8442279216cc22113c50b5e11089e085ab002c4ec42af849e261a14dc24f13090a661278982852f093c4c0429582522592124c24912a90a4e12489528497092c4a342518496251210dc93704a2086c494429184a22492146c81f0b6909fe40d859884fb0d1c4154237846e1b7c41642798fc213c43344277867e0cc2139c2c9032509c658c86e91635098657b800115f109664f5859513d905960b2882284af1dc43b9819480ab0a0c02a828a84ab208430288af0c0509364ae895f044713cc412408d8a0e0234413422193ba071c4ef410593f627f4081c8230206041441385b1105d08764f5887113d9086650b8a19042f04cc41142159412074c505413b9396272443589a08197032c4da400b801627144da82130016087c12789c5027625dc4c389990016093c09489c50276271c4d689af134226544c2825512e9084e4c58867131904ee4da896d10ba25ba005c2570276093c4c4821f12f609344b5824912b6085c10a8219043a0884109800b19463284475400b801623e2109c213120d08861108910843b087448f4219843224ba10ac215127d085e111894c8277093c10f81290492092c4ce899f131a261c4bb897912de259c4aa894704b2086c10b89271252248c48b813b1229096649b855b1265095e127821f025226c44d989a104a626644c3897904ab25944ae885912bd094e4d0898b10c62632128c251122606dc48a4251842e245a127c97d039a25fa10fc129049a25a2094c24f04a2087c10d8217127224ec49989271252248c48b8129122909461258948849f09244ab424d849a092c111894a849b09244ac424b9282000c4a14249929e06fc4a84223842a087c49e4215843208544964219843a086448e421d8442087448742218442088c6508c9f11d1088e00588f68443084c482421f842a086c49542158432085448d4219843a0864486421d843a087c64f8c9d11cd087e00588f4843b084c481421b842a085c48c42158432085448542198432086c64e8c9b11c9086e00588f28433084c4804217842a242410b82191932325c4704219801623ba10bc21311f9085610a8217193632644714217801623c210ac8ff0427207447d400b903223b2004c009115a002a104c0091156002a103c0091152002a101c009114e002a0ffc0091146002a003c009110e002a002c0051096001a0e9c0051092001a0e6c005108e001a001c005108a001a000c0011086000a0e3c0011082000a0dfc001107e000a0dbc001107a000a0d6c81f103620da0d5c81d103220d20cac81b103e20ca0c9c819103a20c20c8c6f5000d063e3798006831b1bc4003418b8dde001a0c4c6eb000d05c62e3800682c7171400341618b7e001a0afc5bb000d05762c2800282b71454003415989aa001a0abc4d1000d05062678006827f12b4001413d8956000a09dc4a9000504a62538002822f001c2528004822b001c24e80048227000c24980008223000c2478000821f120c004410d88fe0022085c465001104262318008820f108400440e5883e0022070c41d0011037e20c800881bb0da400440db86ca002206cc2590009035e12b8004819f094c00240c384a2001205cc24f000902de1258004816b092400240a38442002204fc21f0011027610e80088137086c0044099842e002204bc11500090256089800481270444002409182160012047c0df0001020606e800080f703640004079813e0012036c09b000901ae04c800480d3025c0024067812a0012032c0930009018e048800480c3023c002405f80da000202ec06b0001016e034800080b3019c000405780ca001202ac0610009013e02f8004808f0174002404380b60012015c059000900a60158000804f00a40004025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12465288325947a0bf610c8a2885af273c12842198906086419282fd13de273416b42198432286a241c9b70903263c4d1424d924609321b3c92104990abe1b382af0902322a157c2af19250d9e1b3848309023222241c2af19210fc61f88c4d0906310a1f8c3f118ad11ee23d8c4b0906310223dc3f118a90d961b28c49090630fa1b2c3f118a50d8e1b1848717c90d8e0ff8bf086ab0d542438be286ab07fc5f7432986520d541388b2486ab122c599432989122d02193c327065209c4591432989162cc2193c489167d0c5e18b832704e22c82193c48b165d0c5e2448b3c860f0c1c18b8271163d0c5e2458b2c860f122459d426184c20c1c2528ae6860f123c57a42d986ca0b642528ae485b3123c579429786c60a5c2528ae2852f123c578429386aa0a4c2528ae08527123c577429185220ca405489f3062d0a4610c8a1e84a30944193830705b227c2128c2191439093614b847b049a0a4c12882910921138e2cb882489bf2f4413e8bce88cb0a6c2148195098a119224cc1bf09c6137a1cfc7df105a1f943f08499073d0f0641784530781038e0e3837101d2038a191c7df0645118e0df851d08c5144e0db84648a2306fc044806e883320b41e48418844b0004114836f0449143e0df8075057a01ba286c1c7025603f4071450b837e0f6a284c301111e0c0a283c30510b60bfa27cc5451172152a279c1e310f6079a26ec8250cce22ec332411983a60f2407b817301de04621d7c3af105902860e680a0876f0edc41744db8d16209a26cc6631049135e330882489ab1a2441344858d0a209a16fc2df10510826104848486730ce44154337866e20aa19ac3351055134e0e6851a89a31c9c414428d82060a32267c0010449133639488288993071c07142dd85ba20a2170c2e110510b9e173882885cb0b9441444bb837e01ba016c1b7005905ae0b5882284b7001412d448d873e20b21cac39510590e6e1cd882c87330e644164423877220ba1dfc3bf105d0b6e0e981188407080c211416782ce208a0a5c14b104105160a28820828f051c4104149829220820d4c1a9104d06be0d78826853317fc410424b8412204a109c65f1049057e0df84de80130024246415d904220b4078815f02ba09fa054c2db0152274c4e4857f139502a625d8299136a084c14c89b5097602a412589a7131e0a5c23d824d05260944248829112422144491421393422694109824a8153262c054898c898f209427887e10b2a197a0a1c1431041130e417845b105e040410e44c18d5613c42a34491892224d214cc29913790f4e1e98c68897b0f4c63344bb853226fa126c24d12c111ee23d8970896b209c0458211034d12c641286950cc512be62287b3188d0a9e5b582a716d912b65508699154512ae41288270d26199c0af868a89532ebc3a38bb081870a0c0618284894f00140d544a595ba082c56d44a3955e2ac45508aa3152a221454644a18d06209a1e0c2450781127e08083be893b0a2c427828689370e1c2194499846620a224bc82708b602140d34495904e06bc0d383bf00ca109a249c829074a0eee41482b7067e0b9a0b6c16d10450e5e07e8822865f0adc19a4323905a1f843f2882904660e5a186c33511260cba16ac45b034d0a6e2ea85d90329082e10586cb104d0a560f981e284a706940d18192849f0c8c3a388288443178c2f28194843f0eec417421d8822110a10ac1b7095d04a64128667118e198a082c58b0cbd032e18683091071002e10e8493042a041412489f904420a6c14a800b0252087c12789d91392276c4c58253019626344e5852f12bd032e4b28979019626344e5854d12dd032e4c38975130a266c4d680cb13810a5614a899505aa04ec4d4429b85aa04ec14d89ad1386002c4ed44938432288a10eca37146a124c512821d144d124e12489f5063e0d1c174c2191441092617484930532270c124829b135d124e4eb8299137a26d44ea89cb10da272214cc249135626a4129824b84362642124c21b052a265a10dc29909261254124824b0922086a24ac24d12c5124e23d8972892324c42658932891f2ba40038aea89172c9c0028b2889132cd459b826d1055121e5ed876317b9120e2438483105a30ec3d38c3c890f208461d83fd1879120e61d83f918790f4e1e98c65086e318a1e9c3d3105912066428209190d0abe6468009191d0a6e14a899b055e11ec10f8976852b0a6c240824d0529120623d897484e32c6c138882f048e2c620d3c1a7104d11fe41287df0b26197a23dc96d011a25ba237cb6516ee2de45b58b6d16be225c5ab446d835a07340d5446b80020994114822488d320942c988250fbe1adc33244678cca2092232c51f096612ba231c71b09ce137a230c5510a8d117e081808d0cfa069a22cc51d0a3e0652227c6fb0661112e41287e10cc11126412816102be1982223c65d1049111615a82ab035506ee41381af034e02140d581bb036a20e2139c2c504e506c60d88826888709141db44378fd62092217c579035910ae07f81a688531bdc37c8194884f0f1c1e481aa884302ac0578192883f1c94414441d8f421e9441682330505106e3a787530359106607783ae873b20b41e480ef0739105e417823d078e10561e088730775102e41380f9037a06a20e1caa103862a8a203cc6b08be31b21e9cc6318ca0f4c3f18828880b) (ReplayFast.packedGroup 6 0x9642fa8a6f15062a645578ac305b2122c5a78a3b0522002c29e854904c2156c5b1855d0b9608041d4c7f7105e117420287f9173e20945e78bf3170213c430186990ce6182420d83a90dfa0f3a1d4cb6d16ee2e1c2b285670af6184c30a83ef07e60ea441c4615846620bc412860d02b21acc263847f0735184e5c68b97174e2ee45e3835517f216042e48c050ed22ffa1d4c0cb02b210f41d44251904200f42ef811d040209420c5c8250d2a13bc30141898fee20bc22e88250ec613c430186950d3219cc30481ad03120fbc1f981591072135420a870905d606440c683a9087a13420c4c6130e1213540c581890c1a1342309c191031a1c34268823305011846410803d0296054c128460f82b2080406a81e50192178609585e08c1b10fc104460b882a0efc17580810bc20b8a304c4bf079d181e1238159082918165d18bb48c07209426b88c509b10946410882f029605441df815907ea050c1c68208843713fc250413b843604ec1284601905e2934527815102a6061c21383be8bff1da441645f98fbe20922faca3b0522208c52d8a5d02f6290c51282488a770d9c01f824c889717fc2b988270bb6074c41187f7105e117441286930a76105c22585f5104d112e2fc85f31042047422545ff8b9a177229dc825105a1644233853b09ad17f65a58b5e8bf729343198a4e890320bc2028b99174e12022fcc821023a17c2225c82107ee2094410803d09e2050c078844a8beb2094349858d0d66119a13cc58d0d6609e22f9c82900ee0c3c171417b949a05ec5274321975e0c845d845f1904206ac2cc8037029517be3b4882c8bdb300c60945eb85d20d1a2e8c45d08a617722ceca7714fd15ce1a2882a89ab1fdc4178159048e117420a441b975e106c5d844818ae616142bd85d082c313540b084a082bb057414684810b3917a620988228ba315f45e385c90ba230122f3c1970332064a191c3230fc210dc03d82df0bc3016c0c945df83e604740f245db904a1a4c2ed45c9905e303c1e58583182a30942e44159878a05622eec8df0fad17562ea882e8bb720940fc81f308ce163441045d5848610522e9cba7177101c603884ba8ba30d545fc45cf960a08d4583403180a200c22e6c82b01660d14198826b04ca094a127c24f0355172e6228413188d1726299847b040e14c417483e9068d05661e18838828305040ac856a8b8f1a540d645c18b8220ba2e2c82b066a225419845c38b1a084a2e0c3c308060efa2dfc001032916f60f0887903cd136e34984da8b7713c43598542896b209c22d8101096910de3f68437105102c6388870f107502b605680b1032508d611b8235105116e60cd8440829720840a2886f029516d641080c30b320512230c4e708c2142a2d9c37106de064a2d8c0fd09910a161428889051116be2c884d68b5b1aa42d5c5d70d4d13de21b843b0fad11060598440830705f40c183a4893313dc24c41b1904e06bc42f81b08b5320bc3fb88268b4f089c2674031806202c408f802c8b4b090c26745a381de05222d0c0350b1d08ae11584ce8b3f05cc0bb83a48b3708a40c980e906ee067c1c0c0fb09910dfe1c0837f032516660b981770355165e05e835b0675163e11983f70505162e1bb843b0865110610281f3023a07b220ac415105d10de21b84411059161e294815e8b0b2ee45dd8311174614de5c68b928a5f2e445d0452796de2e0a28ecb4716b5123e5a38b608913123c244451b954e2aea28ccaa71581145e53d8a908a2b29ec54b42fd85fa29a210cc219148912465158a4486a3086451f4307945628fa149c2710a5e2dc2138c2710a4e2d72138c27105260c1c1a88b0c84e309c45a4429389220a4c28e8ad28923120c28d8abc890711b428c8aa888db0c9428b8a92864b0c9428a8a7c864b0bf42488a6a85fb0ad41928a54856b086417e8a4084330b5c10c8a2c80df06fc0558075033201ba155c2b50e1a1c4c155846c87b71c8427281bf0c8e14041ed4481901e16e21f8c80d0b35086e10d853684a3086c4dc82510906274216bc21b05ae12044dd43d387e20f4a243c48707a514ce24385328b073064614458197f6302a2becbfb181115ee5e583628ae72eb45df456f97562efa2b4cbad1779159e5d58bbc8acb2e245ce456396ce2dea2b0cb6916f515765b48b7c8ab70ca45a944a5894a2d4a2a9c4a516a9098656382608aa32b24130454d953e2aca2a4ca9d1565151654f8ab48a8329c4543453d94e62a22005c00b14c114e60058a5e8a6f26e416b421b8a6e086c4c94537931e269a157cc7d055d0d1e63d82ae863f31f464042e998f63202054c0a914910a460548a46801702a40058a4a84930a4451740a98a6e0ba41a3831f015209244fb4537852228ca29ac29114610abe63f82ae840f31c410343d398c20f4a299cc5f07a512f662e84bc8a63316c25e43f198720fc2243cc3707e111ee619847a86cb30bc1b2436397b20d8a1aacbd706a907fe5ea81ff090e2f820ffc1ff17d914be5ac852784e22d12194cb150651129658b8328864f2c4c193448b96220c9a18bcb0f062d1226585830684e30d44244848b161209c458e448b89162caa244c4891671098656c826085b32b5c16c429795aa0a5a247cad105250d4628e8351091e2b3c2528ade891f123c576451d9572146e5528519951e145e53c851594ce))) (q (q (ReplayFast.packedGroup 6 0x15cc19a808f0bfe1ebc417841306a60d640f881f702b2016c19885d10baa0efc20a80fd05ea09ac0c980c70975028e3f084d8811f20ac0598573066a0d64003882503e207dc2ff808f086e1f84414823307420b9c06280cb07de0e7c0838280811f001c0fc8acd156e209441384ad151629d453281f3104209645128249015214ec41580b3131615cc19a835b136a04ec2488a5d14de2a0c54c8aaf15860b6400585410a92098419885c50bfe016c2e7848b0aa609a4616826504d60d641a98b5717822d0c5a78b630aba1dbc41385db0b9e311c0f98821104a096451282490a76262c4da813b092212b45458a7503f22b340f881f716ae1d8c5e78bf314ca2e0455b882f02b217440408141082a028c38486ff05ea12fc2628a3b035a0c1c0c8818d14b229b453f8a9515562afc14b831701aa143c0c9850d0b16039c62c808f0bb9035641484d109d2095a040c2ed05d6105202dc82b016615cc19881891046001c0fc8acd156e29d453281f31042209412c8a25049202a429d882b0166262c2b9833506b626d409d849114ba29bc5418a8b1532209c2568aaf15860b6400585410a9a09841ac81f103ee17fc19880d514760c1c52c8a6d14fe2a545558abf052e0c9c2a98187105602cc2e287af105e104c01f833506b20d4c0f881f702b2172c413835b03e620845ab876306622f3c5f98bc11702176c02d85cf0b9a09ac1328269062e31642ee8c2d16a211745b183bf0c161574040818b032606fc0478707098a095a06ac82b016615cc19a8359000e20940f881f70bfe0cc40c380d4831309ac13285e68283181c417408f8ff22e7c1558b4316d62d2c5bb8b5f170e2dcc2b28b85011e12040d68bff028219cc23441878fc220a421b826b04ca08cc19182e707de032a06acc47000e07e45668ab714ea29940f98821104a09645128249015214ec41580b3131615cc19a835b136a04ec2488a5d14de2a0c5458a99104e12b45578ac305b2002c2a0854d04c20d641a981f103ee17fc2e28b570ec60cc45e78bf317822e042ed8b430b9e173413484a5091631642ee8c2d169e13543fc87f716c61c2437f8b9f105e157425f815908ba28ec20a830705d629645368a7f152a2aac55f8297062e2d2c5af846f170e1594051808f0359028e0c584b104460b8a047c70d16d62dcc5c284810ed22ffa02dc82f02b2135412385dd085a1052003c82b0166001c2798822800f20ac05985730662001c44081e5005209942f340079046001c41580b30ae60cd41ac85ff066209ac1328825086e1f84414823301460c8c16f82e707de016c06581930402023c0f240b19826308a04fca4d030e293a01fc82f01ee0f241d5400790462a2c413882b016615cc19a835b136a0d641a98acb0bfe17145ab876306622f3c29d898b17e629945e08b81156e173c2e6826b04ca09a462c85dd185a209453a87f90fea1fdc3f884ad173e20bc2e5845d007e0fe43c4844b168609443d082590f462ffc09d85350152002c2a0854904c2156c00385cf04f600f45b58a250ac6124452e8a6f15062a645578ac305b2122c5a78b6316ee2e1c2b28481170a2dcc5af8b4b062e0a5c55f8aab152a29fc1d48a6c800f001c3fb882f08ba094420b81890402027c2f081e4800f20a42f9823301460a042028007040202c40f287090256091c0c9841500b6109c06a80c8880b08cc3fb882f06b20d4c3b1815909aa123421e835706a61c2415988388753296416dca3b060d09464108251007a177c08e80d382a6052a01fc5cd0bba209c3fb882f08ba20ac0598573066209a46168c5904ca09ac19a835906a60d6c2ff85c516ae1d8c5e0844b01a6104c16d8b430b9e2b2c55b8827104a12b45458a7514ca1fdc417845d0826094412c85f514de2a0c54c8aaf15860b642458b4f14760a44005853d0a9209842ad8b630aba14ec4da898b027614d452184170b961fe45cf8bcf17e62e0430481e50bbe04ac0998a2503260c1c02d8a5914da29fc54a8aab157e0a5c18b8b4b16be11bc5c385650752027c13d803f16d62dcc5c2848117fe164c359829887532d0c2e78acb156e209c41284ad151629d453287f7105e1174209825104b217d45378a8315322abc56182d909162d3c51d8291001614f42a482610ab62d8c2ae85cb07510b6e41485f30c16109c01c80a30c1d034e5a188270fee20bc22e85cb080a1fe45cf8825095a29d461685cf151626d45658b57179e14ec4c58bf314ca2e0455b83d9026607941008a3b0c22096409d85f5052214d4537800b148614f4541854915320984557855b15860b642458b4f16c615740698b430b9e2b2c55b8827104a12b45458a7514ca1fdc417845d07b204cc0f282010c2209642fa8a6f15062a645578ac305b2122c5a78a3b0522002c29e854904c2156c5ab8b630aba14ec4da898b027614d452185cb0ff22e7c6168bcf17e62e040c4827b007a2dac5128b77060e2e1c52c856514da29fc54a8aab157e0a5c18b8b4b16be2dcc5c284810ed22ffa069c829171e17cc18883eb0c02159c52b857b14da29fc54a8aab157e0a5c18b8b4b08de2e1c5cb8ba717722f1c1aa8bf90b021724602876917fd028e1f9860c813f209406486b3098e0354069809f014606ac21380f705b518265a185cf15962adc4138825095a2a2c53a8a650fee20bc22e841304a2) (ReplayFast.packedGroup 6 0x186e4118205026209ba30ccacd0b722b2a054c0a91476290a30bcb810a262dfa2f4c5e90f5e20ba30ac8250fbe084a309c8250c861f8427880f10d56084a308c769105914ae4178455074d14a6294852b0329183e0bc81751071182e273815e8c1320943f0863b0c05181e417821d0822091445284228b130cfc1198054899b20943f086b30c8a16221dfc82b056e0d5c1df427d84fa13321dfc82b04be0efa2e7c163035916ae40486c30a4216aa2a6c80904421b0c2a2c5210d4d144e165882a85371b74128411382260a6a24ac34310710efe19f8338830b02cc1df417f82fe06141d2429b8536144a245c54d0a8a2a845518a99151a221454543ff8a5214ac12b4363892a20ba18bc36307fd0a5e14b831685230a4452d40a981522972194c48b0b9e0ca45aa460189162d422e6c48b169d0d565e48354896702fc25945b98d76209202dc05b105d15ee21b857a87430e84410458790560d5c12f8336808b0114412418d8d56063224fc8830b990ee623b85b886df1904274858684570dbc121822a859320bc22a849e83a71c34222871303a50b160cc80bf0592144210dc21b104d035e1b782c5048611aa05bc82f016e035c1dc449189121242216c42d104d17fe05e83348bf30fcc1f788388beb0dec1be81928b131624109447f904a13c4359847e8bc32f1c1aa45db80a200b21fdc3fb0411172e38a87e10c760c9a259c0c10325032605980c88533208425982988a17139c285424b8fce092a1bbc19b00510dd61ba83770325169e41285a7042517261af833a897702fc25d44df89be0ffa2e2cb43169514e65da81ff8a722f140ff42f385e62e7a2e1c6c30d4d0ace5b582b316d916be5b5889716d910de21b8824824b048c09281928b4f234422345a3904e2a2c2568a95155516560238168838705dc0a641b9838606e441c4591904a1a4c301458b80660a0a251cab109462a2c54a41e983d221840f0442183261084016442b904e116c215458195420ec4551457f904207cc0a240f181e21654410457b8fc215ea287c50f180915f64178409076d03b641280e901da2084354821285c320a4173885705c115ee414857b046617e4416457b90520d2c173457380060c6c0d5456d81fa0eda2adc0ed01d2208441286a90c86154e3f0821282d7208c0b5885502d9026604c80ca81d7209407580e904261f7c41644e39042051c078c0f109c620b2209cb5716ea2d0c28e419d88260674413442f8aee10ba2a4c233105914d62b688bd0ae103d607a84c889a30ae412185a6879f03640d542999042164c3d0829886cf303c2c18533040e0d9c60a8c2508f614c41f4880b079d0b7641482dd11320b7a12cc82301ee05cc0b541d383a606b211bc8290fc208da128c82904a21342124c2591476208c4108a2702f609245218a5686cf0d9c2e4448786ce121a26fc4df0af50d961b3836483ff137c0ff448984b214d2241c5cf09110c5e2e78316849b096412684831581122e2e7848a8a83173c2ad429184b20a4229ec259049108661268259043102a612c80a884e309642e7824d04e111b612c824d08d90a4e12682590b9e0a4c5c14351849a09641a8453b849a09642418aba85fb096412682fc856b096412682b485af096412682d682770964126813a864b09641268325152d14ce1b3853287a70d9c1e9447b86ce11ea1ffc3ff0af90d5626f835486c7137c5e683628a730ffc5fb450f87fe2fe2283c0ff099113d6095812f0325136e4148233067e0adc16f41eb820206ba09cc1e910d207aa09bc1370272064a26ac4a314ea29fa1d8c69d0d3606b2123c247076112be38c871b03290c7641482b7074a0b8a155cb6b05562db218ac315063a20e2252c26504d6064a197c82b06820cba177c82906820b8a176c2ed05de069a186c30d105512164e5857f139112064c58523131911be413845b020206a2234c20503d10a8e126825905fa28ea150c2a1054620e2225c823040a04040b644498c76190c413819d040a07aa216c48511a2128210dc6c30c92086a209c63d10490efe4158269068a0ef61de83328017096429c8413147210141df800a88270a44005440582f628921ffc77517e509664f583ff13d627b4202825910491016078882087ff20b427189ec86cf12bc41785cb104509361ff824d09720d9a1ffc82106ce010412643cf99060aba1dfc24901510296052820d0bbd087610e882e8753104c204879c874305cc2d1439f847a0c2c283434d848a0d5c18243278ff21772191c22309e20b9211bc829046e13c420f425191720ffa0fcc22309e20b8a022c1f9116e0942017c02f008a00b2175c40907c909ee27f850a84a3209434985ae83f32094349859108cd06461fc882c831b1aec35981e5023a20820b1c21302c613620c3c8250d66170a0a0c34d0eb220a2062c4bf0189041e01a802c81ab2094413844909b5031628283ce80e301fc03840a38d32180a047c4350865016e1db83bf047a025c0d5402988aa10ca003c82b016615cc19a83310bfe001c0fc81f703e2016c047882306b20d4c059820503c204ac014876f104a20bc22d810102b2087c2ea82f50326143c25d81a7036620a427a88850145023e4118007104a07c40fb85ff105602cc2b9833506a60d6404787af105e056404080c5086e1f84173823310510316003882b0166)) (q (ReplayFast.packedGroup 6 0x18965bb863c87570cfc1d54469823a11a230cc6370c51149633c86690c4a14742c084b88a072ea45dc437f8a4a140a0abc8290cae055a009c013001e0dfa2d5c1a300261862266c6ad0b550616415847903090ca6266832884c309841944541899a150218fc2610a81081e103831e85d3081c17445658cc6159232ec663173118f63318b9685230a4433340a98152199a16ccac505b118ae52c866487c3180c1f0457d833a18aa13bc2771055125624a8820897b15f441741138222044a125c6b90495120e25e882a87ab13941ea43ab8c7a20aa15cc3ab105d08ae15c822a84ff03c413f41a18d22120a08fc26b023d04160828824833f067c0d084a48a7714ec241411f823e1972125c757049507ee16981fa8c4718dc3534297834e01940d741fb870e0dd40fd418f831e0a1a086c10d0c4509de1608276849b093414b44fb89f6134a200c4010a291a4653a853a8d1f07440ec81a68c0b18141aa4149829221340a3424984921992334cb750cd112f616384770979048e41081f30246150a086c68515550426086810910711a364118a3b02f609c2345c82b056e1a2619f83368d0f20840f9811d082e17c2326c4a5020d07062b38ba703811236601847b18260f4c61183e9840e0fa21ccc82d091a21bc1cc436f823619320e2c4ff06dd034e410811d038a034a342c4ad151916fe2df84b28ce72a845518531837a14c20fdc11b0ce505d60ba81fa897b12f441545af96d61c3c5b6420196d62db431282008a6b12fc29a4143904207cc0a144138cd216bc209429581660a52287c2b7019614220a1c821007a050a1e6c771079a120412b41c19772137c2f0850f03811a0e56182d88cfb0304139867c8d03295c332467f91b61e72308c3f70c2119f605f84b30cf712942d2467584da19d233ccb730cd119d6141882a84db09b44154649853e096a2f5c649090114a62008a80899f100428b44bd86b602f418643e98bd60d961b284bd07d103965b986691725037e06f80e502910f3e55f8296860b0c1417d83ce847f08fc2674303862a01fc181433d84be0cf41508288877b0ef441541fb83f6051210ac529032a131410a43e189b2135c2dc83e08ce7067c32644dd8b1a1372280c50106dd149e28e85268ce303c426e4283868a0a0a128c3730db20942337caa102b62a8a199c573113a0cca335c7d90bb9191625b857909f116ae32585aa873706dc2324293891a0e6c21b82928c731b8c38687008c2f10bc27c45038c92140a082c7e9020915ce0a083308a07140c305433382820cca298c15b03550c6e19081ab175e0c6c5d8441b975e2ec4190857308351206273827a888f1f84412417182e2111a21ac08d08c50f86078814887bb1c14459870887ab18e413d42018e1a06b20f2c1ef04020792070c53107d1036e41580db067a0a2a06dc82b01c20cf441c80db06710d9e21a843910710bae1f083d507be0f741758822838307041b342a38c8a120415145278c2e149a126c4810c8a09322b2c6170ac90fae30b83ea8433120410c446d89021914236435189020d4229dc4810c8a14ea17ec4810c8a0bf209dc481027510063228400864b19142408324801719140058a711511081e0e0820687d307041f446698c2e2e12333c64514dd19963228a6c8cc7185c5c3418f831e0a2a330c437042518f619888650671063e0a0863c82af063c0ab45c78d26171a260c4f10d561484217854b098201040a082828cbf03a4264465d806a00b2149c0f1042503ce07984c884e3191430b848104e2149c203829285d71dd43b782eb105d11062f384408cab02cc415457d88b615f228cc519052d150e410803d104203a40a1c3f70285128e4138101036111761fb8280880f16bc5ab41c1880e07044178c6b0ff631b2203c407104d0706635845d18d9060e54d84a282ff060c0bf80ca82b71a640e0882682af1964260854302ae056a328c21302b61362326c0e907011916531819d14c913564138a8d1532135231fc82b01660d14198458b8a1e305228dc34b0b1512e628d8482808312e4020882080df022415e806e8c7b01042a146358606217c1824633954206f45514449816604740f984488c6303bc0a342b5890226d424282b485af120416b462395022a54311462f8b9a2d8a16bc48505ad18b60df81948c570f341e8804d104d15b6415833910d20cda1bfc82f06fe09142b6461986fe143224ac03b0086051a19ec33d0929020e18780830a1111165b5844516d9173e14b8aab157d074e5b581d316d9025604a81aa873f0e941cf8301010606aa1cac82d01de0f241ca45518962173a035c2df00d60b9a07fc0ff01c50a5e30c82968907186424142d98c320b62266c6190aa1098630c826084e3186413842938c320a4a1dbc82903560e9411682e4817720b40c980e901750ebe22d808505fd02ee41685b3084e0eba048c82509e21332026c20503c100b605d804d0059017e4178245078202441db405d80ba017c0d342fb860a019c17d433b867e0adc19d46298a421aac353459d955e128c256859c80070c8420d8003084d0ec61d888248c4f293431a8a4e8c4b2dac3898b6c8c472ab453a851681e303c44124621904a13a432382128c3f16e4109429b90521d0414d457d905e04042be461d8c8a191c0ca43fd905e104429543f987f20ff441687a11041) (ReplayFast.packedGroup 6 0x208c0fd8829067e02fc060823303be073c15b8339042a0f444148233038e06540b88821099a209c07d80f307020bb42c483910775085613a876f105d03ce414833f046603cc1c0831d092603c4111866083f71aac41241718cbe0dbc0b8853a830f000441481d7105608cc3b7882f03f6175c4118821030e19f20fdc0011052075c415876f105e08cc4048215000220a40e781d703b620ac060833f0ee61dc40fd86530ede20bc1198809099a0a944138823020219f422d8593092e03cc16781ab07520fe42c44215904220940d28823104e0dbc33e41fb842a119441080410b1d063e1a5803d0b1d061e074850c82e303a41b7850d0b5102561f382eb07c900061bd81df03ae000441580c1012a208c0fd836f09661dbc417845506ee20bc2d2838b0ba904462bb874509f50256415837b03ae14b441388250d5602543fb882f1012184c2e187cd022217942f185eb0b7d025600081d7012a03a4088876f105d025641386c30caa0dec000882b104a18dc35584f1095602fc060852d012a12ca088c50d1045025616384f10d560fdc11f846b045208940c784c1048e20bc38687af07ba1e4c3ca8616800320ac05f80c1012a195441284f1104620840ed852d03ae0dec00083f90d5a190c3f08809098e12740c385ad070217dc259823f09f216ec2b5822901ae15642ab8141051620bc3d78638812b208426688268003195441086ad0a5a0e3c1bd81d703b6208c2eb81cf105603040008821099a156c12a400189660e9c21b8171000220942eb86ad0c8a202426680910c86109412582a5104e119436386bd02221c6c3058499069e025422f81ad0eaa090c1f142558702209a0b8c825104216340b88254874f20ac060882103ae077c1bd84cd08ae209a1c7c4f1104902562578195012a182a0e1c03b03850dee309882b017e03040ed81d706f6190c412437b874e184c404837b03260e3c41381a510490e9e40481d70bca178c41184af074e12cc06b882f088e198a1d3c50d0ede20ba1c7c38110450dee06b876f105d0d8e413810106c503ce07380f286eb06ac2cc80370afd0b762b88826859b20a421b87df0a920b72117cb5f0cf210a45b6412d904620bc080840906f60214096822e847f0dd40c982cd045208fa1b9c453071d090e3d7882f1046090c1d3425d81120b520d4c0fd057102be2e3837309a606b2036c0af00660972031c06300da06a22e1c64b0b8510ce1298432842f175c10b804d104508260fb82088aa720ac1ad868a89b320943f084f109b1043e04d810b021e20e22a6c23d06160bfa2a5c06901ee06aa292c82906820c72118c4190461060613481808943088c094446182e603bc0a642ab8c3a0aaa214c6790a4a1c345b54231905a06ac21382308207040c08084a0869f1c6c23042fd8082152a067c82101de05cc06742cf905e082c361816d0086125c02d41e38b721aac0f1429185222934054853d144e289443e8a4e82af196c0ab424d849a209213ac2730be10886325854c842b088410a410d85fa043212ec0110851090617e8552834b1b0c30c40ab84ba0902038c2cf034a02ac03841fd83fa0d3a018c27500610dfe38b837e8a031c5c28045ab801e16aa127c24f175d168619f85a08c6b007400c809e8c3b008400f809e8147088c3f0863b0145185610586c3034d0e9e2f487af105e116c1d34593905e116c20b4399874a18d204ac08d05a901e641285930c3a1acc30a406982da010c04a406180d201840d4406780f2019c0d4423184620e62127cbb10642093a306c82d044601dc2edc4270525011641287df008912c6258882489d720a41a0807505bd12c627584b0808705b4021816488cf21dc0b342258486089221fc8d30cee119a120c241044906463d38190869320a41a4843f04660b9a2cec475105508be137816d0086016a049c82d035608bc0494553821a0f3a0afc08d02bd07fe5db81fe893b154c412418f893a063a29dc103043505ae4118599035603dc0b544bd8b3205b2182c82f02e605dc2cc823d060910b641386c308590d3e1a7860c885313d42ed42db8912208c51d8a4305b50c9653f84d51536167210ac42904290bee1ab824505f50c161828414821b0b5c2448a430d022a04192810d104905d60ba882086f720bc121837b0979057e320815e849b11b41264149951a14ea067c1491041027e5268a4f1046027c067467b8966179c026463190420e942cf86308c4720bc2d984148c1b0fd430642d5904e040416a46178d86188a2b8c0890cc90a7e1f58566847708ec14f829c8ad71ab430b45458ae2230c2b542a58d5a15120c0c13108f20f92067c181035502d606780b5084504d60568336809706ac152804b053902c64178c0f079602c2096c13502590b6e16d8667880a1a0202fc82f08a6017a332c82708aa04040d341eb904e11540f542db89220b6c3154013905e114c009412d825a064a331c8dd0fad187e55582d88be319ec0c945df86a6056200dc01b003200742f845a396ee15922c3c4b9095a209228cc0b30bbd138e0a584e30c3d13f61a28586855f021c2844207840e0aba22bc457059a10ca1f0c69907c1058e0b18824849b1464342824c89cf12cc1da43558c022d8a1a3cbb706a9058e27886ab02c50ba61748346883f139c20f44ef8b460f3a269c4ef09fa134a32bc13b060d)))) (q (q (ReplayFast.packedGroup 6 0x4640b480df07ea103c04c4349905e08f41e3842285db076407140eb837e13a40c980eb0b610456551811515410b665a18164827f199c0eb413d827e04f4353419f86da067a15ac4b307790aae3b7882e84630aec202852883db26d409d8485056a05fe1d083e302fe05ec4108a2505761092079c05701e505fe294817e83bb2a5405f419f858210ec1bb406b80d608c202ac82d00aa176a0bfca8d152a107c16c40bf8b9e02fc06340fb968603ea0b2cb4b073903ee07d822f0bf6133a07dcb4316be08bc33c82ab099d02763b4809c81db20bc22d839a813b13142af819f09961dbc361882d1056082c417809d01da118c12b40ed905220b441083f7104e116c08080d703b2072c0ee868f01c6125c07d8089080e02ea04ec6c3104e116c080882b01ae082c0ec847303ba11c434784a302d20594044809d080607b441482b7067e08cc0bf81f905ce10dc21e80ed107209ac1a9856c83db118c14440ed8b66064c1cb80ed0991067e3b486c3104e10a4265819f105220b411986c3104e20ac19f82b70416076c18683bd06a60d64132826b03121dbc41782890202116c25181bf05da16cc27a83bb0b82043c0f6419f8ede20b44108829046620ac15b820b105e04040cf840f03b60474206830d02d20d241dd8353087a183a214c55f098a118c12b439d86f60e721d5c82b056e0eaa212ca8d152a209c30f82d9017e107e53a84ce882f109c040441384d20cfc2cb40a1904e02140ad806301411036411811d0b3e05a2203c4a50b410ffe1c58b92849b209453a863b14fe09321fcc82f06da105a1ecc21514ee0c92073c0e7082e06aa1c7c8250c860e3a0f0c20b0d8607821e7c43b086508ee208805306be08ea10fc3ed043d0ee62d1828b079d0c6618c882a873b18941ec828b880e2d7a10bc04f0056059a0f3c8290e36107a0ebc1d70c5628ec121405988ee0162049c39d0125067e145882280b3016441083b91045031e53a88250b9e0dcc2568a8d099d02b641083f709c50166063876f105e0994056826b070e067c10b88090ed220b41b68029104a10dc354864300b20ffc3534059904a031c321876f105e12940cf8265015a09ac1c3820b0a22088c02c86030cda199441140c788ee0994056826b070e12940cf826d0a221dd43e987d5000e082c06381e687cb26d4242835086330d5c12f868a859b133c20282cc826b04d441543138b320c4c18c860e87c70b7c26a43df8486133a1cdc39b105d04ee09d862b1476195a19cc2bb0a520ce4512426185ae0b7c245821504c10f7616b82df09161354130436386c620ba10cc3a104310f665bc863c87a32de432e43cf96f215921e4cb770cb9092e300824a86f718045b243758b9a092a16ccaad05b10dce55683ce85230a44542400b8522002a054c0a915050b7e0548a8485af02a400542a385461452166c2a30a2d0aee1518a8083af0b5c248418785ae122209dc13b092101960328826802b00540eb4157823a0dd2086c10d030d04b6044812c824b19640ab40ff824a03fa07dc0fb1041098e1b9882e82371f8416640f5857603d2036c26300d9038e08d80e2847309b41bd41eb8e360b7a08bc23903d5045608a8116876320241ff85c285b711f4415424996860922130c68304c109261d8854105b6289c29e80a914ea2a0c192824887630b6c513853d0152002c2458a7515050b6e16d829114750b6e0058a751506122c18f8541156e0c9441584cd104e2a3454c8aaf104620943b4882d05b60e9c05f86811476290c29e8a25023a1dbc4178289037e035c07f41138df2044a16dc9b502760b6a1d3c033025e00b6135802c874304ec2444113898a044a1cdc1010c0d08564138a8b095a085205fc66f0c6a189c05f41118d2a04421ccc3f708c10e460a882b881c703f4071438f904a13c424e414988da05221c5cb5716be0c1a1bdc5e907be0f620a4c58702910b0e27e882a80fb09b42a9407380e601f4161819909750dce2298442869f0b1c1b9433982f6208a183c4130cf10b8633c8669080e1472004c40d00110b7e3278480843f09a423a83e481f320bc07c83c9043d03fe2f380ff03250b3e00f801910520cfc18e40a3814606ca084c09108c9037616f82e501ba042208bc11707610b262f484090cfd0a9619f882a8517119c0b242898ee2095c3b9839a84df1fc4335425589ea013201dc03b104102e60de84d880cb208c41782c90a5602e4032424d951a2a52125c55d0ac2101c5b1424385ae0c1a11fc5050eba15d2113ca430d01089641480cb05c1039e1b880e680b7010c02d816c83d7008400e81ea802720bc2088012842b2a6455741fb856e0e62012c5f5004a09ba0f5c3a5045a192206cc0d90095076e00087691059075e113827480cb209c080804303d61994032854a839f00043b4882c807700ec0bb8144838f1aac11041959046014c41180fd08220592088c4ed0221061e53a824c80031dd4000417180d206c20afc5d70549009e41083f7004d02fe31984a70b01009e0b888208003000401381db03ae073c296882b017e12943b7882f030e208426688270a0e209432184cd038e1dc423284e501da10ac3e3815e830f197c07e882282e30e842cf83a50076052a07dc82302ee052c015816881eb10ec1b940e781ce03d2079c04f051100060eb81db0002061c41586f70df2) (q (ReplayFast.packedGroup 6 0x20aa034c25301e9016e000882d10561dbc417840900af0f9c0c040498116034402480a706b6033202ac0fd0439013e33982ad0371010e0c38a43027e0d4411881dc80772e7c2c28035174d00e65cf856f0ace2e9c1888b8d02c900d61e4828b07a1002e132800a80570d6c2ff402188ee0b1c31f8071094900760248168801700f41fb8229050500063b7800102661dd426140018ede0002002c477033d000605c8133105e116c08086431012001435485d70ed220b410284cd0c5220ac06b803500020c3c03080a109b20b3a000c1330172001451d800b105e20242eb8205105600744d08187148604fc16f848b099a135415b82a5090a1da441680010622190c5cf802b1686150401083f703221dd451283a90512164c03e844f013e2f040ad89b503da11dc046810d18b2118c5c780ee804320242eb81330ed220b4266882f105600ac15282330d52190c0108775051206fc2728055052609b4213804f00710086099882f040a0a943b4882d04661aa432181690eea0a2427282930042109a01ac1d509ea022430a402b80020814417845b02020d240b8804300d206240ec842708de03ac19d40218056011c140401d9012175c037882f0ed220b406b84f5056e0d2c0008233040a1aa422d8101004200740c883ef0eea0fcc1d8859300b6103c1d48239089e1a2c07981d906a606ea00ec0211012175c3b4882d046601bc00e882f01ae13d41a5820508b6040433a803b04660e0c01a85b28077016c01cc82f01ae13d4119845b075210741408189094a015c0734035894a146a010c8090bae1da4416823300de007441780d709ea0adc1a58001040a1aa422d8101004206441f7877507e60ec42c9816d02d2103c1d48239089e1a2c14281d906a6011c0dd40218ed220b400e882f01ae13d41028169105e035c27a845b05060a040c484a5008e1dd4073401d905e035c27a845b006600e42d982750bce039a002c0b9026620bc22d81010c8620244158005021e1da44164005800a0c3c35581a5040a018405084d9059e1da44164005904204cc417845b013200740bb81730b3202740028001004100760998809040a208408e81a5105e116c08080990896103c201861100762084417844b0c22100c20781690d560cfc15b8643046600d400e81ef03ea032c056403b905a037c164800503b609b419f82b7089e1a2c0e581d908e20d4c01d81ba8043166443b882f08b604040a38348803b20843088144800b116c00e8021047a0c2c002876303f5043e0008133017220ac15b882f0132043c042830f075e142412387630f221e5437f410f9042043c1fb87691059043e08787691059001641687df0d560cfc15b8643000a1534116808d064615142bc8650821f190c09986ab040a2084090882b017220bc22d810102be051c0b48155006b20bc201840f04660cfc15b8821005600d4213810f03f2058411e83ad03560a4c08c81bd02510586417845b05fe0224311410f846620841848027074a04640de810f09b20e5425084da82ab04cc41788210242190c10280b9046620ac19f82b705020584056c1f90159051e15b882f08b616640aa85930a9a0dc4044864d0b6502b60a380ad0c2610dc1734161904218c42cf859482bf0d2425e40df859209b403e81df075502e609988290172044c06f8091095d037e32184cd10561da441687e1105e1dd42c980010226035c12b850b011a037a0aec5e70969056e415845b02020b5434781890779037e10282d508de179c0ea8189005e13c42988602817302e43b4882c817304cc06f8821023a081404288291042184c3558133105e190c3ba85930b3205a41fb8495035602e408c40df8c861aac1028821023a20a4309882f0eea164c3b880df08de13640ad85310b3205a41fb849481bf1aac06f8220827b20bc1b881a882671dbc41384cd0d56209c32187730ed21dc4361822109ca0f5427f87c70f9210b40b0828d0b6e0fc413f85a681df20bc41683cb17fe30b412582d907d60702075c2f50845037e38d81c481ab2d345af8306819f07cc01e839881331dbc04c409d856e0d6c1cf40998132033c414882b067e1aac321809d1012076c06a86290266132c0af8821020e0adc09e82ab0eea1da412b84d1105a06fc19882ed0325035641588090c8602740af88210d5604f4155826504d603543b48257105a06fc07f40d59012190c04e815f0c52178c355813d104e1da412b84e507aa1f243e3821b01aa057410940cf8d56190c04e88090a42076c41586290bc604f415584f1095e037c07782ab0d56190c404809d027a20ac314813302be2084132826b019e209c0c482570eea03aa077c3330a8e153c23182568133074441580ef0c860274404815f104207cc31481330556132c04c876910590266410803d1052150c115809900ea10820e8c82b01de190c04e880902be20840f9862902660aac26581d10ed220b20e8c8290a86026403a84a481df190c04e88090d56076c41586290bc604f415584af01de0aac32186ab1012027409e86290bc612bc3f085d1105604cc0af88210996099413580cf104e08140808189088205a414b832d06561dd418240ef81be0d141de40df8c8607440ec8257079a10d416a40cf8d56190c404809d027a18a42f184af0799026600d882906820adc410831d05c605cc07780cf04b2) (ReplayFast.packedGroup 6 0x13e1a98829056e20bc0fe82ef02b20202024c82d17fe0f2c07a4033905201dc18782e4801b1dd4006401f86aa0512006c00d0ed220b2006c00d1055006630683b6802f018403380a0801b02cc1a2876f002e1f8400c8357001a097c26188270c76015419b401980421dbc41780190202116c01b80b302da081400b80d7068a20840b7801f010a015c14b806100c607242f380330191007e0b68019002e208402480210ede00dc102882f0fc2035c3b988df0c76007c3eb84af036e028c2f3819302720e042dc84c6809301243238288809302cc1a2876f105e04042c982050fc2013c0db826b04ae00bc27480490c05015641782cb04e6174402a40578ede20bc080845b040a1f843b988df0c76007c3eb84af036e028c2f38193027206cc1c085b90d3219c2027c037105e081406b80a30bce064c09c83810b72131a024c82f08b606ac29880f9081606c417a82f103120cda00fc2050fc219dc304822309d20b140c882568033008400b80370ede20bc02b8c2d07961da45ff8c0f11be0924512853d156e2f040248019003e07341908a75015208543418b430242013c38d8160809f2d5c512853d14ea02a410a86830c5e209c2e58b9f0c761f84410826f0ba217743fa806f0b46159c26f858301be081c068847b184a162c2f085d30c4a0f245c68679013a2d7c4da81691695012600b882100921c6c14440499782008400b88270b9618ec5ab87e1006e1dbc4178057185a0f2c3b48bff181e1dcc3b888df0492289429e8821156e2d0c53a818b0152074c10a85630d06013c024406f96d62db4388808e809f04ec08d83a7136901265ab862f104e18ec3f08a75031629fc0e984ef0b462d2c01c80f2807f07ac14440178ede0d144148181002e0d5c12f803e802f2e3c0108249006e2adc53a8a250a7a02a40b6876f022e005c4da813b064a1a0c09083eb14fe02cc1a2816f08e211cc410882902b604d45e0882f08b604042e081810b262d5c1888057185a0f2c3b48bff181e237c5a1862f009204cc4104049973e159c26f858301be081c068847b184a162c2f085d305b218945b581d3009e173c54a824d151a1acc2584017905201bc417845b068a060405985530092062400b84a4823720841ea8464822f2e3c0108249006e2adc512853d14ea02a410a868302420fac413863b16ae20a4188834503021dbc4178057185a0f2c3b48bff181e237c4108bc1022e1f1c5a1862f029e2e7c2b384df0b06037c10380d108f630942c585e10ba618940e9812b02c1045e5e08b8f0042092401b8ab7144a14f453a80a9042a1a0c09083eb104e18ec5ab882906220d140c0876f105e015c61683cb0ed22ffc60788df10422d0c3178117104e18ec41083450236088c13d8288822f0c9c5cf856709be160c06f820701a211ec612858b0bc2174c31281d30256057a01fc82f048a104401f804b078e045a0c8c1b70bce064c09c83810b7203c421f408f8b5e023c1004135905e116c08085c1006e02cc1a2816f08e211cc1028829056e060406b84370af608940f88139032e06242f38135005e105a0c0c829056e17ca0b7c3bd03120132039c0730355055e312815682d305a4277416d82da1da4416416d90561dbc41780d709ea06fc144882082d304ec53f40a381120b1422d81010bce028c0d340f389be2d7c2c1867901be00ec0794161851220820afc2891041056e1198769105904a62b3812882af174c079c2070bc203ca0a7c82102670f6c144412f904200f40f9811d0286052c069838d072100863b7802082571a542708602811f0e8c0a340598266075a010c03700b204bc3e980370c7617bc4158477058e02cc186835906a618fc13684f303e207dc417845306da0fe41a7808f0bf2056400383670416078420185c1025600fc0a7802102ae06aa02cc059104d055e158820282ab30b423d412f90560b1c24f4059840a20ac23b80b300b20ed4095812f0711016623b820500b204ae09581a303d1051e34984dc828b17141dc412989be04a2049c82d07ee024a09fc311022b15a428183170229043e2c1810e82671014113412d8276101405640f38b1603ca094c5d3022904865a1837481cf03ac5d184df01ce04562c185e1021f037c2c5820701e7309407940f58b06162c06f8c2505d203ce23d80d081df2ea45dd40eb974e15ba073cba71775038616b848a81bf316429940d198b20382035c06b1051005e073882e802b005c00a40cf82ae2082066c85f0259026604c882a8093084402440cb823a033a015c02b1055029e12f823a80db011c151400d801a01b2023c1d7057500de3b780cb006e00042808769105a184c144811d028500de06580cd006e05dc3b4882d105220ac1a080a7105e04041198205023a05bc023845c819b032c41788290ed220b41fb882b014e0d043ba8419056e164c2f981aa81972084000811307b6095a053c0a7000102e61b580578812015a046c6c30a420232058cc2508f6300c1e980b107d102b610c8680814f0f6c35588270ee2088204fc19706e20dba04cc25f0d11023625f8579047d01f60d180e280e328ec34681a115422a8c08a85270d3a0802000c7750001016e3f08162800320ac02d807d0c86000423f88288003000403882b703b60da203ec00100fa20bc204882107da0604415407d8ece016a038c00108f2))) (q (q (ReplayFast.packedGroup 6 0x2f0400b8553001600cc238847309de0acc222845b0202022c0c481b3036a143a025c829008620ac023c3611046014c4178411048a083419f82b7017a097c05385c901060a742388473009603dc0b3809702fa01bc22682a0808720ac4d08187104628ec02c82df01c22adc5a1831f136a00ac242833903061a0c1ba8047171a0fac03b8085104620bc03b80b9185a0f2c4d081871476016416f80e1156e2d0c18f89b50056121419c81830d060dd40238b8d07d620a4607804301da209c0f5828880872d5c3178bc10ed20a245ff81eb104e2a340218b4b00c502164108a27013205ec1208b4b06f6123c170882f017230b41e58c0f0ed22ffc5e0802e80ef1da44164047905620bc3b4882d07962ffc4d08187104628ec02c82df01c22adc5a1831f136a00ac242833903061a0c1ba8c0f017230b403b8823105e1da441680b9185a011c1e58bff1342061c51d805905be038455b8b43063e26d401584850672060c3418375181e0a245e080a103d62d5c4138a8d0c5e010c5a5814500c501de4108a27013205ec1208b4b06f60ee424782e1178200ba031ca7501f600ba023c82b00ee30b44d08187104628ec02c82df01c22adc5a1831f136a00ac242833903061a0c1ba8b8f07d61da45ff882d14ea011c411882f0ed229d403b8c2d105a0f2c5ff8ab71342061c51d805905be26d401584850672060c34180e116860c7c607806314ea20bc1e58ab7181e05ec20080c71782002a031ca2500da018a023c821144e011c5ab802680ef1da44168823105e02e44154063978201da023c82f07960c445cf89a1030e208c51d805905be038418f89b50056121419c81830d060dd41f58567181e09141ab804702ca2d2c047806310460a9c0768679104e2a2c24784ad010a12e2033c067018d01de00580bf09dd009e55b89a1030e208c51d805905be20bc53a83250d0605ec513824314fe10040638355105a0fdc08e83cb17fe303c15b80b901ae30b4052811f06b6006404180bb010e01dc185802702d607d40f7840f0806143a052c099169a03545e0802e814720ac050c3bf10d20c6203fc823147601fa04ec82d17fe0f2c05840999042208c0bd8a3b090a26d45138ab7134229d40a4402f973e00ba049c82f181e0f2c09f408f973e0c442e940859476208c242806080ff05ec1ef407b901206941ed85e504ad011e02384ef00f60902031cb93062e018c087403390522e3c312803280f718d430e81fa806720bc60783cb006501de15e82ae80eb02b42948ab7018e09040338a2480df20bc12284110845019e0bd8a750801006608e801880c72e7c1888604806f2e8c0778347006d01864d089b500560b3202bc4b304a90156147828480a315e429a404f857e0262024c0c109660e1c055403d823a097c02880c1020d00de2c58c2503fe1232018c645035900be01a80330a6e039a015c9a107c9006e00d852e8043035c07f401d856e11e4209401b968609c200bc82b056e00aa005cb8f10520484005400d85221352003c0070ed220b2003c0071055002e16c83eb0065001e3b78007105e040401b8205001a07cc08e813903321124059845b001600f40c4834501960fdc07f8283031e00bc06181b7046a20a40d587e104ae07ac0f380170a7e1362003c76f003a20bc003801b0c0e03f4006882b016600c413982c2803b1da4416401b905e209c00d87e1000e18ec2e88513105602cc161401b800e20ac05983191051001e3b78037001a04740f9801d0ed220b400d882f07962ffc0278021104e01242e58b9f144e14f4607800716ae2adc12480cb07ee050c18d80f114ea02a410a868302422d0c0c7862f171a0fac2b3803d00421f8431d81f3023a20ac5e08185068a137c61684f10b6a160c26b81cd01be1a4c1008156809f001c16d882b01660d141de401982ee0062024c0490ed220b2024c829000e063c006401d904e00fc00e800d1052001c0c7401d8ed220b200cc20d0039001e3b780070ed220b2003c82b0042209c00c85cb000e11c4239832d06560124413803f0031012609184a50eea00340f9803d023a052c0bc83f702ea050c00d80cb105e013c226888f0ed2183c18184270126033c18983930091013e343831500fe0c02024c2a904b5006600c8769105900664178019000e00340f9811d019620ac414823307ee0dc419684a500ea13ac29283850385006600c8769105900ce5cf8311025100664148007001a07cc08e803d07ee08cc019882b105208cc00683f70196001c41788270c7607cc08e832d04d61da43b887730d6600640e180e9094a06fc23240338246052c0ba8179105620a41a58473065a129403a80dd01910066414834b00660062003c82b0eea00dc00680070a32047405981e5052a09ac0248345007a083c059882f03e604741fb8123025e034c0a5820904e6054419a85df057101263b4882c800f1dd41348037156e003405289b5074229d405482150d060084413863b009e1f8427885910ed220b4065841b17fe062c10085cb173e09240908c2d0a32082c5ab8bc1009209ac13682b7000e1c6c38c810880932e341f5856709be01242f085d30c4a2d0c317404f806e003405988290a32083c08e81e5052a07cc197804f0ed220b2027c353105200f441783f703fa013c0ac8075094a01ec09e8153029901266078049105d) (ReplayFast.packedGroup 6 0x3942fe82891042289c0bd810c8027002c417836d0006209c411810108aa104412f83fd03360d8c10b8054801f208c417800b0006209c22a8769105a0db408085c11056066c10281af001e20941ed8288801f20842de8469023a0dbc1fb805d0182026c0fa8065003a126c1c3859b081e042c06d400d801620bc4158003000a209a004c2f305f20c32001c82b0eea20bc005845308ee000c160833f001a1da441683cf001e09ac00a400390561da40018823105a02e4417400380161da44128477105213c43f0882f105a0db43e988230006097c01181110012208401386b3004a006c414800b105e1d0413e80130029006e00d81ad0a4612dc1d9857305a610c416884f503c1009641180030ed22094005882f105a0db401187f90a0a104431d810304c50026005882f0ed220b41b68023104a11dc004825f105213c431d87d3006a00f408e83f700fa01241c3857303ca02ac11b825309e6078c0fa83b3052601041e183c50679006e35980270061006600c801b05d10026107845106ba0022011c2c7105e10441ab824508a60f0402f841104be0d3417d80d880432094321805a803f30940aa401b985a0d9200ccc2d090d005600c882a802300b40bf400d80220052001c00310562094411800b0fa6007c41487e100161f4c00b882b08ee1d7431d876b05360034022811d085e006c057401f905a007c41487e107b618ec355808d02c600cc0e3401f8042007c410402187b6044c12b401f905e035c163845306da11dc08e807d09660794186835906a60bdc20a815903ea10e4011401b818a01441058020800720ac005882f08ee1da441680d7000601a4060826b04ed000e5ab89a1030e005c4da8485005a0b7c51d83510672060c412882300022adc34184ad001620bc3b4882d14ea00e42e7835501c200fc00f80d706da0f2c5ff82c708ee2e7c31d8c2d181e20a45c687e105b22f0407584df0b06006c35981470316131c1008b430b562d2c2598b5f061a19e401d8b930bc22e8c2c580250a722ebc00180808037303c41783cb1342061c00b89b5090a00b416f8a3b06a20ce40c18ab70d06038401f80390b9e007c16c80eb09be160c005847710462d5c4108a27013205ec08e807d01aa139c5c98a8b003600da01cc02d14760d4419c8039104500fe194812080731004202806c806b0dfc3558771044100ce414882509e209442a8402f824e087a012c09d105d005e241800a801b2084278876b001a01e2005c82500160f6c3b982570ee206dc017882b105e002c3b4882d10460f6c12b81b7002e0092017c4651041005e00b807b0015009e31d869304f1008627885230a3e11642be818d02090076132826b0cf5005e46f80168033035c15a40179056209400580170266208200bc00b003200742e5882f0ed220b4411811f002d007655b89a1030e006400585cb090a26d401683dd00420f8c341812117822d5c546882f0ed220b41e58bff0952303c4118a3b02f602e40158a75003a30b400f83550266289c04c8b4d071600d408a8b95168601c2010c0190016172c3b4882d104e03b4411400d90421acc0064019905620bc3b4882d004e208c00c8021104a04cc00540219042047c012401781ae005a00cc02f0ed2209441680271052002c41787f90c76008427b8775003220844128133001500664118829105a08cc19f83f70032047c04f82bf00d500864118769105a20bc01780271052002c390877504ae06dc010800b02662092010c82107ee006420c859300e60082017cab71342061c4118a3b00b20b7c1ec86830ed22094130882d105e02e4616800b004e083441384ad151620a41e58bff017a2e3c6078a7514fe13bc12583eb0eea00bc4128133001500be4108a2707ee006408e811f083201fc12784b9169a0e745e0811517260e2c1af8195009d009e4128026804b035c41382050049009e4d08187136a121401682df147600ac19c818301c22adc341832910462e3c4178769105a2ffc05c8c2d02420fac01381330015009e4108099004e2d3416c8b8f10522f0405183ff012500960128020805b04b4411402782f62adc03340258bce0972005c00b10460004412402386860fea005c00b1049007e5ab801e803b208c51d8074801b176414c400b91be2adc4d08187104628ec02c82df01c2303c4178b43063e002c0ce863b104e2a3400684b50d0626d40158375090a0ce454a801d185a1da44168bff079603b45ab862f178229d4030837316960514117802e803b209c417845b1046081408081a701120a5c20481310c3603340b8837d0bea009405b80b504ce008c02683d7050d002e415801d10421da441683f7105e0f2c5ff89a1030e208c51d805905be038455b8b43063e05ec51382430a52060c34183750086006408e800b0fc213c45cf8c0f023e02e406b8c2d002e29d401684010636031c5a5837b077200e40198821004e011c5ab4033971a05942e983170b06037c10380d108f630942c58bc10bc100b60b983e102310076415882f00161da4416882300861acc27880d70ee61dc41448459007e06fc231801709ea155417e802c802f0574413400b905620a4021801d185a20bc41180bd06b60adc041833f00962d5c5c7820d1342061c51d805905be038455b8b43063e303c3b4882d17fe0f2c53a8a7f064a1a0c1ba862f07d6)) (q (ReplayFast.packedGroup 3 0x4005882f06f209a42ce80950ed220b2006c62d026d0026415800b105e00041bc802f05d50006417800b0006209c411882b0ed220b4412836d0002002c41584770011000600082c701ae066c1028477000a00a416e8057105210dc27a850d01c604e407888210b72188414440099046000c00b8485136a268451d802b0ed22094008800f0d5620b40068521105220ac0108b43104e081400587d30c8613641c781250282004c5ab862f030e00b416f84d501c20ca41ba83db09522e3441783cb17fe2f040808455181e066c0e781af0cca002434e829f0402137c31285830ba617842c5801f0032308c2f685391746) (ReplayFast.packedGroup 1 0x4128001000e208a000c76f1056000c413800b105e000400287691059000641580091042044c000882f1052003c3b4882d01ae1dc4048800c801f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808080400900000004000a000000000000000008020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808080400900000004000a000000000000000008020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808080400900000004000a000000000000000008020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 157, 159, 174, 204, 207, 218, 227, 235, 243] 0x808080400900000004000a000000000000000008020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
