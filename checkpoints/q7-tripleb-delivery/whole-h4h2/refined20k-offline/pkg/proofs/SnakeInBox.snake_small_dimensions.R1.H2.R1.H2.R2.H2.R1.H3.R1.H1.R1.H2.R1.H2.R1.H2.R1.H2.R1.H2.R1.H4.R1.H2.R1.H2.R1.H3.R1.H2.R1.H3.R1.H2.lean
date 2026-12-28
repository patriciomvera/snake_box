import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba354668c5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bd))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe45c1380)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x102a03) (leaf 0x14968b288)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x133e6027c)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0xff5f73ec)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x14c8e8)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xbbd702de)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13a8c4)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xf1ddc256)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1566a5290)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd9dac248)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e675282)) (leaf 0x1f63b4758ab))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x1776e75cc)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 18 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb2d5e2ba)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11c63126e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xea5cd252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14ee9628c)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd259d338)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x140850)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xba1642a845) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x16c6d129c)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc357f2fc)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12be50278)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12e82c)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15deb4294)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdfdb824c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x105175) (leaf 0x144681286)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1b21642b819) (leaf 0x110619268)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1be2844f897) (leaf 0x1857032aa)) (leaf 0x1be33c4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 5 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 79 [80, 75, 111] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe75c7250)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14c69128a)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xced96242)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1025fd3f8)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1686c929a)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xbfd782ee)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b8c6)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xf5de4258)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x159eac556)) (leaf 0x2023fc7d8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14167b4f4)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10d613424)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6)) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 48 4 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xb6d66234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x139842)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x15269d28e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xd5da4346)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13b66f4dc)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x132834)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)) (leaf 0xde19c17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc758723e)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0xfcdf225c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x160eba296)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe25bd24e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x146685508)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1358ba)) (leaf 0x1ba35469855)) (.fork (.fork (leaf 0x1be27c4b88f) (leaf 0x18bf102ae)) (leaf 0x17a2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩,⟨⟨(up h 79 [75, 71, 111] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c678c7)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x116e2626c)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe65c5250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1458da)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x134e6227c)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x130830)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1656c3584)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbdd742e6)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x125e44274)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf3de0258)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x149862)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x142854)) (leaf 0x1de3ac7186b))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10c611266)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x17a2844e88d) (leaf 0x17aeee2a4)) (leaf 0x1b23542c855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 78 [80, 70, 94] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [42, 44, 106, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb4d62234)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11e635270)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15069928c)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd45a1246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d4d8)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xea1742a845) (leaf 0x106605262)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x16f6d729e)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x11f80e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278)) (leaf 0x1131e3))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0xfb5ef3dc)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x16224446889) (leaf 0x15eeb6294)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x145683504)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x11161b268)) (leaf 0x3a43c86d0d61a630849052)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x1887092ac)) (leaf 0x17e2dc4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 48 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 27 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb0d5a2b2)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11a62d26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x129822)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14d69328a)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x1035ff3fc)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1696cb594)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11e80c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x129e4c276)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xf7de825a)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14a864)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12689c)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14267d4f8)) (leaf 0x1f63ac658ab))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x10e615428)) (leaf 0x1a233c48851)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb8d6a236)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12263d272)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12b8a6)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd7da8248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1418d2)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1518f2)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x120810)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13e84c)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xfe5f525e)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x161ebc576)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe35bf37c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x148689288)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11462126a)) (leaf 0x3d06e0d51a43104a054)) (.fork (.fork (leaf 0x1be27c4781f) (leaf 0x2b5)) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 79 [71, 111, 15] (by decide)),(start h 2 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x63e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13683c)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1288a0)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x149e8c288)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13466127c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf83ee)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x164ec2582)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbcd722e2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xea19422825) (leaf 0x125643274)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12c828)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1576a7290)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdb5af24a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f677282)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10ae0e41a)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x17a2744d88d) (leaf 0x1528f4)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11a804)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1388c0)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xeb5cf252)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14f69752c)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x123816)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x139e6c280)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xea1642a845) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x14f86e)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc4581300)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12ce52278)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfadee25c)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x15e6b5294)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe05b924c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x144e82502)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x110e1a268)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1be2844f88f) (leaf 0x15687c)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 45 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 42 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3ac728e3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13783e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe7dc8250)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14ce9228a)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x122814)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x102dfe3fa)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca592)) (leaf 0xde13c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc0d7a2f2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x128e4a276)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12d8aa)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x15aeae292)) (leaf 0x2023fc778df)))) (.fork (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x141e7c4f6)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x10de14426)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb7d68236)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12163b272)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x15369f28e)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x124818)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13be704de)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0x108e0a264)) (leaf 0x1be33c6384f)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x1736df2a0)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc7d8830e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x130e5a27a)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12f82e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1616bb574)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe2dbe37a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1448d8)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x113e2026a)) (leaf 0x1ba3646a8c5)) (.fork (.fork (leaf 0x1be27c4b81f) (leaf 0x18ff1862e)) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨⟨(up h 79 [75, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c668cb)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11762744c)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe6dc6250)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14be9028a)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xcdd94242)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13f84e)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x101dfc260)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x165ec4586)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11d88a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x126e46274)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf4de2258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1596ab292)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdc5b1360)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x140e7a284)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10ce12422)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x17a2744681d) (leaf 0x1538f6)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 3 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb5d64234)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11f637270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xed5d3254)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14785e)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd55a3246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13ae6e4da)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x107607262)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xc658523e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13d8ca)) (leaf 0x1d239452865))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfbdf03de)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14b866)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x145e84506)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xc21742d855) (leaf 0x111e1c268)) (leaf 0x1b235469855)) (.fork (.fork (leaf 0x17e27c4d88f) (leaf 0x15787e)) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩,⟨⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb1d5c2b6)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11b62f26e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe95cb252)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14685c)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x13866927e)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x103e003fe)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x14e8ec)) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc2d7e23c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13c848)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf8dea25a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x15d6b3294)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdf5b724c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xf21642b819) (leaf 0x1348b8)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x1558fa)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0xb9d6c236)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12363f272)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf0dda256)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1488e0)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd8daa248)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13de74282)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xee17c2b847) (leaf 0x109e0c416)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x176ee65ca)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc9d8c240)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x104169) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xfedf63ea)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe3dc037e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x148e8a288)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3484a054)) (.fork (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b9)) (leaf 0x1f63ac5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩,(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da394668c5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0x10215d) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x128820)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x14968b514)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x133e604be)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf825e)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2298)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbc5712e0)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x124e42274)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xf25dd256)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x156ea6290)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12589a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ee76282)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x1ba2744d895) (leaf 0x152874)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb355f2bc)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x138840)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xeadce252)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14f69728c)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1408d0)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x105603262)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x16ced229c)) (leaf 0xbe16c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc3d802fe)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12c651278)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x12e8ac)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15deb4566)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x144e82286)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619430)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x17e2844f88f) (leaf 0x185703604)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 79 [80, 71, 95] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c728e3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x118e2a26c)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14c691520)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xcf597242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x136e664ca)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0x102dfe260)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x168eca29a)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xc05792f0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x128649276)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x12d82a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x15a6ad292)) (leaf 0x2023fc7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x141e7c284)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x10de14266)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x11b806)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1398c2)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xee5d53a8)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x152e9e28e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xd65a5348)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13be70280)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1328b4)) (leaf 0x1be33c6584f)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)) (leaf 0x620bc1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc758730c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13065927a)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfcdf23e2)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe2dbe24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x144858)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11361f26a)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x13e25c4781f) (leaf 0x18c7112ae)) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 79 [75, 71, 15] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11762726c)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe65c5388)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x14b68f28a)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xcd593242)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x1308b0)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x165ec4298)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11d80a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x126645274)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf45e1258)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x1498e2)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1428d4)) (leaf 0x1f63bc758ab))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ce12266)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x1ba2f45089d) (leaf 0x153876)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb5563234)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11ee36270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xecdd2254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x150e9a28c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd4da2246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13ae6e280)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e)) (leaf 0xda19416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x11f88e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13d84a)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf025c)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15eeb656a)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe0dba372)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x145e84286)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11161b434)) (leaf 0x1141d3)) (.fork (.fork (leaf 0x1be27c4d897) (leaf 0x188f0a2ac)) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩,⟨⟨(up h 79 [77, 75, 111] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb155b2b4)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11ae2e26e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1298a2)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14d693524)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x103e00260)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14e86c)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11e88c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xf85e925a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x14a8e4)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdedb624c)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x142e7e284)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0x1b21642b849) (leaf 0x134838)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15587a)) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0xb956b236)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x122e3e272)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf05d9256)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x148860)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd85a9248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13d673282)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0xee1642b847) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x176ee62a2)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x120890)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x1626bd296)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe3dc024e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x148689510)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114621440)) (leaf 0x3d06c0d51a43104a054)) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b7)) (leaf 0x1de3ac578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩,(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c678c7)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1368bc)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe5dc4250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x149e8c516)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x121812)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1346614c0)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x1005f93f0)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1656c3298)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbd5732e4)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x125643484)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12c8a8)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x157ea8290)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdbdb024a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13f6774ec)) (leaf 0x1da3ac5586b))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x133836)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1ba2844e895) (leaf 0x17a6ed2a4)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 78 [80, 74, 110] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xb4561234)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11de34270)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12a824)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14fe9828c)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x123896)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a66d280)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x105e04406)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14f8ee)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc4d82302)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d653278)) (leaf 0x3c43c8730e41c630851062))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xfb5ef25c)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15e6b5568)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x145683286)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x110e1a432)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1be2fc5089f) (leaf 0x1568fc)) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3ac738e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1378be)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe7dc838e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14ce92522)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x122894)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x1035ff260)) (leaf 0x1da3346288d)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1696cb29a)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc157b2f4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12964b276)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xf75e725a)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x15b6af292)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12681c)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14267d284)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10e615266)) (leaf 0x1e234467891)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb8569236)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121e3c272)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12b826)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x153ea028e)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x124898)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141852)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x173ee02a0)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xc8589310)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13165b27a)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12f8ae)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x161ebc296)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe35bf24e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x147e88288)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x17e27c4781f) (leaf 0x2b3)) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 79 [71, 95, 15] (by decide)),(start h 1 (by decide))⟩,(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3ac668cb)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x117e2826c)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe6dc638a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9051e)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xce595242)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x1025fd260)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x14d86a)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xbf57723a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13b846)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf55e3258)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x159eac292)) (leaf 0x2023fc7d8df)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14167b284)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10d613266)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17def42a6)) (leaf 0xde1ac33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 4 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb6565234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11fe38270)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1478de)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd5da4246)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13b66f280)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10760740c)) (leaf 0x1be344678c7)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x150870)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc6d8623e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f65727a)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfc5f13e0)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14b8e6)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x12789e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x146685286)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x111e1c436)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x1be27c4d81f) (leaf 0x1578fe)) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb255d2b8)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11be3026e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe9dcc252)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1468dc)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x10616d) (leaf 0x1386694d0)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x131832)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x16bed029c)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc357f23c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13c8c8)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf95eb25a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15d6b3564)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdf5b736c)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x102175) (leaf 0x1438d6)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10fe18268)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x14227c4b88f) (leaf 0x184f022aa)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 79 [80, 75, 71] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xba56d236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13a844)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf15db256)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x155ea4290)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd95ab248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13de744e6)) (leaf 0x1da3ac7186b))) (.fork (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10a60d264)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x1776e72a2)) (leaf 0xee19c2b847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xff5f725e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14c868)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe45c124e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x148e8a512)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e22442)) (leaf 0x3706c0d51a43104a054)) (.fork (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bb)) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩,⟨⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16821e6cbd3079a2f521fec3fd0ec51d7e182830708fd1c062e487010b490ff61fd87ef07f91d3e3a78760818303043b3475d8a3e1da217ac2f506220e823adc4950ff2125a3acc5c70b921dfa3a7c3d10fde0f3a2dcc76509021fe423f42fd85fa0dea222c5b9101a16da1c7c74f0ed5053e0a7814906f100ce019838f0ed5073e3b38445092907361d3842d08d210a206ec1cf039a0e7a06bc0dd0efa035c062849681bb032406e8496817702ec3b344ff89fe1d522dfc5bb101216fa3aac5cb0b8a0e823a9c21d05950f561ea87608ea30bc415f474b8c321d2a0cec19b033a0de23a7c17d0bfa1d2e30e83a087b30f643b047458e6a0b1a393c2f3057d1c962a886a10ce91c8e2f185e506f50cb615f81998332065c1bc417d8ed617e419685fc82f705ec0be839e8e432fd46024485890a28f2364c48514751ae62428a388d6f121451b4669890a28d2211c42312a1199e211894e8cbf108c4a646538846252a328c4231291109e21389428c03109c4a045eb884e24fa2f4c4271279179e213893a889f113c49245e1889e248a2efc44f124115e6227891e8aef113c48e4575801624522b9c45f117d15c622f88bc8adf117c45d456d88be22e22b5c4511139115e22b888c8a7f115c445445988b221fa243c45910f9112e43784870896218229ec48710b901de3ac807683f307e43b6453b8ace1a3a0c9c19306f114e63b7854f0d4219da29bca4f0ad22942242ca31000228ca233c927086e24a222dc4ef09e213cc27a83a10bbe17843bf40b7816e1d9a22ac70f0d31114e44a8897071b0e343b4444f92320e9c48d4427926e24e42264425924e1eb4494409f92a6255404cc099013e1d942338766884725141d5894680c3241448188d70f4e236202fc8ed00be23ba005c00b11fe23b447784210016117422f88ff00c222bc45f88cf0016117c22888ff00c2240447288e711ae236446588bd0a6e22b2210c7a51185018647788ed114a1e6c453400b8a72018422f88c108ba22cc22d88a308ae224c2128423084e113c22984210016300c60088228017002c4184421884220fa229c4531091113e2278856884f109c4334423884621da212c4551109018622f845d08a2115c22c88d311aa230c45f88af11622294453889f111a21fc030844b084a217c430885b109e0804426406190de21a44358061090914e622f845d08a223a447588d711b2124c46788bf116214de44e88950f2e225a249c8d911ae1e7c4614487890e212c1d1884c890f1094427448587d21d8a22fc8b5075222da22ec45108b62282228c45d08be1144225842510e221cc435885f10c2216c42781e91099117e22c888088bb115c447445b88b6116422a888288b7115c448445990f2000c43d4457910e0e9444444558846114443a4423884e108c4324427889e109c42a444f88a6113c423445388a611546008bff10411156005882e88a7108441e44518846112c4314423884e108c4294427889e109c422444f889e11445ff8bfd103d1146005882c889f108441d444b884610944284423884e108c4214427884e112c5fe8bfb1039112e005882a884f108441c442588462104212842717f22fdc40c44278016209a212c4211069108e211842517f62fe440d4425801620a2211c83708431d74419400b8eb22092004c0090fb2002a20fc0090fae002a1e6c0090faa002a1e5c0090fa6002a1e3c0090f96002a003c0090f7a002a002c0050f1e001a1d5c0050f1a001a1d4c0050f16001a001c0050f12001a000c0010f0e000a1d3c0010f0a000a1d2c0010f06000a1d1c0010f02000a1d0c75f0eb61dea1cfc75d0eb21de21bdc75b0ebe1dda1bcc7590eba1dd21bbc75500150dd63a9800a86e31d44005436f8e9e002a1b6c74b00150dae3a2800a86d31c9c00543678e4a002a1b2c72300150d8e329800a86c31944005435f8af2001a198c577000d0cbe2ba8006865b15cc003432b8ae2001a194c56f000d0c9e2b68006864b15ac00343238a7e000a190c53d00050c7e29d8002863b14e4001431b8a6e000a18cc45f000d0c5e22e8006862b116c003431388b2001a188c457000d0c3622a80068617114c003430788a2001a182c44f000d0c06213800285ff109400142fd8846000a17dc42100050be620f800285ef0eac00342f58752001a170c3a7000d0b7e1d2800685bb0e8c00342bd8742001a156c39f000d0a9e1bd8002853f0de4001429d86ee000a139c375000509c61b8800684d30dbc003426786da001a132c36b000d09761b4800684830d9c003423b86ca001a11ac363000d08861b0800684330d7c00342138662000a108c32f0005080e196800284030cac00141e98652000a0f3c007064e00120d2c007064a00120a3c007064600120a2c0070642001208ec007063e001208dc007063a001208bc0030636000207bc00306320002075c003062e000206cc003062a000206ac00306260002046c00306220002044c30d0011021e1858008810b0bec004406d828e0012035c11d0001010608d8000807f0224002403d80da000201dc06b000100c60208004805f00fc002402b8062001200fc02f00090076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15ee33a876e883f00142bd4309883e0c220f5c1eb0ed90f461e88760879f0f3c3b0467b87a61d821d6c3a9075917fe2ff876a8bf717ec3b546798002047a2fec5fd0ed50dce00183728497092c3b74677874e01ba0d9c1b30ed506c60d8876a88c30eac23040bd817a1d9a128c2510edd093e127876e849b09343b740b981721d9a055c0ab0ec902960528764814302843b240a7814e1d92054c0a90ec910a61d384288ce319dc3b746238cf21dba23fc47f0ec9120624087648bbf19ec3b7456f883e1d32265c0090ead12f6265876888b319c43b742c185821dca200c4010ec50df61d2837c880b10143b143fb87f61d8a201c4030ec50ffe1ff8762861f00241874421874e12f42218428868f1dbc38287330ce5009601283470ec9011e2ef8047121a243c482890300c21084023890d00c2240c482890f081a1d8c47788f311ba116402988c288431d8403188ed11e6237422c804b9186012c3b64047904615bc47788ed084215bc47686231046011c22c88df118a15b43d484530a7e121c41e853d10b21e4442d46238ade23b4411876111b2237402384588843235c46e842108b1011e02388c282c32bcc3118af48147028c3b2415b82b605841bc48438ec2145c1c583d489472624251898a844f089c1bc484180120c3a41fc62b0c5e1dfa374c6e9101e1b8241ec83d10d915be2b788f6906720cc5e4482d90662f1a411c56f11f1114e22988988f5320b4454479d8ed20e243a84497892e1d9a3a8c76909e6133a389cba50e262e9a0bfcaa102fe2a8a30fc9db09ee277230dc76909e210c426943058ed213c4269830509d1185e579861f15e9168625580db074200141cf4575942e045450a457193d2276c3dd89dc8ad72a842e68aa286b71db43ce81ea805b00b41ad87628a671dac0c281f10365124e3aa8823074102fe05f876688ef186c30b877e88d31d443b942078eda07b410381ea88bf0acc048828688bb11a4235837a822b0454299876288a3039c0728378889f1d9c2248494884f090413485a0884b11d423b837a88471dbc111828f04950cce1d1833287bb11c4236837a878315fc37a85aa80bf1da426987f3099d017621784ca80b7110427884e4801710943d48423084e115c49a844f0ae215ac005845108ba117c48a8903122e124c02e88c3120a240c44a889700b60f043b0405d913a22c402f88c3120a240c45288a700ba0f743b1405f917e22b445e88d111ca017c47d456b8ad6232c2ba806111c115c62ba80610ae2239447e800b122d1ea604f895e884b25cc4b887a912c210944b147a988ae24c430086670bc3027c4ae44578bc21ea42b788fd08ae15c447347a9922615bc47b88ed11de244448287a9120515be22b88e311c2124c22cc44b118d115e225856b1199112e2b7883f1082115c22c883d08952106229889a907f20b4455483d907a1d8c434835b10d520f6434802d10d5001e5118007144920ee52e800514bd20e6535858314d920de41b8763165e085c5964837965a193c597483597361bf45ce48338ee62f1416b8bc290632f9420f8be68ae72fb40048bee8ae315ac4688573105a1174457456b8ae220c4229856a906320b44564453912a1da444b845300661d82417c07d018602fa416c8a50072229a20ec903120a107420b83a090572a6c5578ab115422a8c54a87c1151920a63b58187024a06ca413c3a9073d209609c815b023d208e2a685aa90430b5c164481f89e613c43aa481b8002054440d45d78bae1dfa40ec5b70b820d3c2ea83a10ba21dfa2eac5cf0ba9206e093811e903313443b4480d8d5e1a6213acb7f04ea2e022eac5d50741202637b86e6900b0ec419c83328bef0ebc1d8837a893315fc18ac6f50dcd073e0e7837a84e31da413883a1061a0c5426643078ece126418382710741141e3b78677100a19e2280c1830a021d62281c5f70ed513262648768860f1d9c24a83070931060e28185070ea906060c18181073d1fee3b3852d0886125201bc037073d064e0c781928ff31b8c3fd86ea85af0b5c399876e858b0b143b947df8cb619741bd448389061d923ecc19f0ed91cce39987688faf1d8c1ff82bd0fab10241d041f783ee07e41ebc3d70ec10d762c4858b06f500b61ae802d0ecd09ae135826d073d1f4e11c823706f11aae14682930ef90af63b183ff057a0fea2fcc5f90ed519ce339876e8833106420d877e882b1a8c34f869d0d420e8420984150efd1a965bf86a51701189e31686310741125624a87668587062416146238c4e188c1d046a78d4e1aac3bf47cb8cc619841bd47c58b0a168a3dec98f13490f863b083e107d60f5a3dcc39109cd1ec63f084048aaf08742ab40bb8ece03043d880ba8f5f1a4c40486968f5b2ebc1e58bb08f4f088c16447a595e6074457a479f96fe2e0435786b107411e6e0c482c4873b1194373403980720e743b14797958a2b6a1e3cb3b078e2cf23c4cbcf0f111e3e11682be8f1b1f14163478b84460b023afc7790ebe1a521e6c3cd17b11e261e68bd68f0f1a7c34e877e8aaf0b5416442fd86460bf2074c0e90f0a1da2098c1310aad1e1627884ea8aaf155c3b747838eca120c18684808ef31de43b2475f8ebe1d923c0c64f06b20ff23bdc3af06f90b0e16a82c28ef30c5c189847e8eef0e843aa857d0a86169a3bacb7f04de2e023b8c5a3101a) (ReplayFast.packedGroup 6 0x10241eb48bd8e960e842a685fe91771dbc37a8655115922e63b184070726100245bc29108bd22d63b585530e6217e2150c2a1050d22ce3b0863706821cd63b0838b0a3e0f42074c43d01d10b6e39a82db0ed522c613482650cf50b8625e82e1103122be3b08407070a0f52456c76f112a228a38cc719056616da455c76f0c462254120826708fd22a622084e88e131c2437886ea86d70dac3bf44fb8eca02943d580aa89f31d5427d84f8864b0cec19943078b6e16ec1928306914f1d841c3840707a91e162208784914b0e843aa855d0b81228e3b785df0c46153c450c43307410cbe311832f0ce5227e40f8755113b10cc266489b8cae19641bd4899872213cc44bc4eb0fee139a44ac6a111271a8c1d04227871a1d82112c225044d22460928678911f04fc33c45578aae1dca01ec03d00760afa071c0e301c20de2446c1290cf1222e03f86768e6708cc1188378814302843d980a28b3b030c063839e8b2b16542ce867285b71ccc16d876e83ff1d9401080c7014d05960ff86390ed5058e0b1816506f113e63ac84f90ea922262b08540910f0c8c18f868e910b2c0458187a515ce2b24569488396ba2dd2440cb5d16e1194e5a78b230ca521fe57c8b0c9077175c5744839959e2ba241bcacf15c520d65538abc9067001c548483194fa2a42334ca7d152d15d62ba8668904b27844fa482393c227ea40ec651139520364db89ca900b26dc4e845e78bce269204fc09f13011f9e4b389808fcb027c4bd47bf92ce25ea3d6c7bf0f5a20ec5a847bf906e2d7a3d6c7a90ca620e459247a98f4e20d458747a78f3220c457d47998bae209457245d78bae208c56845d78a7e207455f453f8a6e20345544537800e201454940078a6e14fc2eb8007148d14de29b8a7e8a7f1e0429f87e714191e063c087e513ed1e0633387bf13c5199e32887ad1399194632887a9137119462f387a7134d179e2d086511321168604f85e712f9027e2bb809f12d10c0e25480d30b4109f6181827c8897112c3334487889623cc2438799121515de22585770f0223d23bdc77b10652116422883290931dec424487d908a212243dcb7d171921e65bd8b8c90ef2df45c5487596f62e2a439cb5716d521c65ab8b6890df2c6435b486d95e22c1a435caef160d21a65788b0490cf2bbc5824865958a2b72431cac715b5218654e8ab290bf2a7c559485d953e2ad242dc64f15111216500848490b3280c242485793b227b242ac9d713d9214e4ec89ee90a326b44e1484f935e2712005c00b13392136005899a8ccf23cc2bb444b8cce112c4644667918a237a2b9cbdd0ae518065ed85728bc32f6c5f04047808e261229ec0471305002e023800b130d115e29e896a808f21342f086670c02011c22b8932909b14f44b7484b8a7a25b22b9cbdf0ae50f365e883cc90672f044194849977e20ca416cbbd1059211e5dd882c8ef72e643bd4845972e1dea364cb950d9120f65c986c88d732e4435c483790762d3235bcb2b0d6d197e594865e878f2c9c1e3883716690f1e1e38b42907720e441d8b21106e2cc241dc3c7167d20e6585883595ee20c65708825959a208e55d881d954a203654788058a6e29ea327ca4d0c9d17ae52585ea8bd329242f44669948a175a29bc0070cd22014521853714a5201641d8a608cd320e45374485942612122bcca110af115b6507856c8aeb282c29f40078fce19a40038a090aea2862003c007144d1f9e4f987e593be1efe4e487ad936a1ea64d187a7931a19464bc85e7813e25922bbc909090d027e3cc809f0ca2179c49589070aed027e04f89568f3323c43c0c8c511b5114e42d84528e43216422945738e4215cc4188bea8ae715cc5f947218e421e044188be88f0315cc5f8477b8ef62eb441a8ba28ef71eb45db46c98d922eac41a8ba08d931eb45da46b98d722ea441a8b9e8d731eb45d946b78d6e20dc59c46b7878e2d1a32fc65f106e2cda32fc3c71689194e32988371665194e1e38b408c9f193c329853714b5194e41d8a688c9f20e453b45eb8bd6193c29b8a588c9f20ec53345eb907229d22f4c5e90bd614dc52b45eb907629922f4c83914e5175e2eb85e90a6e29522f4c83b14c5175e41c8a70890b12142eb85751441175e0038a2e8af31b242bc8575143d15e60038a2c8adb1ae42b68575143915b60038a2a8a7f1adc29f8575143514fe0038a288a7b14f432f8047125e17aa29ec09f12b5121e24386530bd215e44964487813e2562229c56d0f52114c29f84870a7a20f221cc4390ed10d0e1a180250ec1085e32782170ec5175627784f309ea13c440e855d07420d3c2dd85d50bad1d5e22e835d06f60d54402432d8ee60bbc196471d8aba203220cc001104910563b982d50f4d0b263b9818905aa0b22161c2c30ee5047e1d1880481371a7434f8419082902060008127043e047a037c3a70136020403744d3874a1dea22ac7810ec503a606f80e8828304fc0a08454881f12a406989051206103c20685a100ce1d82268c1c70f7e07221e9c1cb0f320712045c76107a61f941ec407d8ed2134c3f384d080e70eac136807d018601cc04545358a6a002438e864d0ead0b1e16387728f230b243b9474d858e1dca15fc2bf0ee51ca61648772899f133c3b444cd899a1da233ac4d30ed1126e24d8766835f06bc3b54541800215021e5c3cb0e51))) (q (ReplayFast.packedGroup 6 0xce0198226933b000c0ed839e9337000c1d045658aca150221cc765014e01d603a84390edd24e62b58aaa918316ac460893892f7154c37a85ab118e24e619883a085130a2415048fb8ee6037c39340db8c6e18fc3b5818503d5034e4c4898b01a6036c1cf47d5880e1f521ffc76307fe1fa420148f3830e04fc448406d80da0e7a3c5c77305aa1e2a389c761076a0f52031c0610aee018c47643478ede15241a343ab87560e82233c4670e2624e2233c76f0e262de443d897b11e50596389816508ce2ac45618aab11f5264638988f2908b1c4c422486f82ca21ba329c46702ca194a35cc7130d711eb6229846702ca009448787ad16e90f1e0b283c69097114c4254575921e15d2003c453121e00940038a968bd3243c2f445eb921e17aa42dc90f10b514f6229853c88af114c22b409f804a114c04f404788a6011a2ebc025121e114c2eb8ae28a6f114c48780250a6d20ce0128453121e20ca40ec453004a2072333c453004a199a3ccc025121e114c3cc453f804a114c487853f15791f9601284530fc91e0622980250f01179e22980250bcd168622980250b4115de22980250aed0186229802500c1194622980250ca22742428c00b10a1213e005884e9077114c4878025107521f6389887c8ef71c4c3bd48498e262122364c7130d9120f6389883c90e7119c439487188ce21c232fc1650cbd1ade0b28b1b0d6d263e2338b52931b119c5aa4987876e0ee41bd45558c7a15ba098c55502621daa4c2c0a3005602a24c1c3b108e20c92011c7650532028c01180270e9d1bce37786f30efd14162848505074126063b484b1123713cc02f4801874222542ae86948bfb158c48d45fb8bf620042fe41dd86b21c5c2db41d583aa07743be403380661da20abc15102ae0de2206c905081a240a025c8c300960ed43b0492d8ed62b2c3d2892c92fb043c080497b970e1a924bcc51f090125c601284530b421ef42f384a312ed24a60bf8a9514f22a022b9c3cd108e1e242b9492789c61ffc270444b8a5612fc22544b7896e1da21b4c4f3072213921b2c36506d21a5a488c6f50dd521362a586728017114c426891112ea1c844b8800a922314f4005472192562582233cb490cca2d2a229c92708a6249c494872108ce1da2390c0750ec9114e3b784391251009622980250ec20d14390490f921e24443b54165963e2c740b289738c7e1d822b9cbe30ae525c622b8046917b22f43b5496f812e25b6154828692d7128c4b149698c62140a4b3c77305de155a15cc2b905561b924a0c039073607122a1c5430ab21502031c90500c6240a210c9410d2d0fee1bd842f07ba1da41bd87df08410e360a18209039507361bd87cb088e0732100c7430e5107a610081e907f506c61c6838b036109963b0840904ca0f5a4b2c76108120cfc45f87e38fc619ea470c39111c1257e1cb88d2917f22fc3b0495d8ec6101c1c8840492b71dac2aa838b0bf125664a887e31139255e3b183a1069e1f5a183c7670e2a0d641ee8306921b1d8c20383910801228e10482170eaa243445248198ede1da408e81470866228c18c881892ab0aac14344d3872e134a4a9c7610a3e0d043a7490b84121c54485489d8ed213c444e49518ed213c421988188b731d9438284350b71253e37e85a4929b1d84205851d07b1252e28e85230eb11e0e3b283410df611743c14949825204ea4a3c5a50656168a188c4bd0622133a09dc13b0cf104ae3b7812b0dea19ca4a2c26904ca0f3a4a1c76307360ff23adc75b0ecd2506194868e927f0b9416682ca927b08241ad48fd8eaa23f41d048fb95822b6457588fa92771d541d0854f0b55127e24f83a092732de443d88f3126f2e1c5c4877516da2dca2a2c5450a8124d61cb83dc92672dcc5c140d1931203444c544fd93b613f44ee493193262654497c4a312ee1efa16cc2d9061124b656987f195ce2bf23dcc769099a1fc426744878eaa207c3dc444b872e1382030c44b00c2121a012c721004a114a256c989095a262a35dcb7f0d762e02495c9890196262a492caf303c22bd2241c2670905248e5b08b728937126c3b349218bc2180248fc9890956262a48ec9b31375189e579862715e90ab616f82ad0bf9246e2a3854092330ae43b3415f82be05641bc49178b76201c2de4915869e16ea489c9890952262a488ca3f026229020b2cb1d02ca2c7a487ca3f0aaa290224dc4490e22113c11a849a921b085c10685bf069e1d8a47dc86d110a21bc58a88710cbe23ea484c4ef1211242e10b820d0b760d643b148a988661a8c22c43c189e222a2034c5530781019e482890300ce01a41cf431386262062484c4f50efd241e5758b00827b04f433c490180921db247fc7550742156c2e048fd8a9e169a47dc87516aa23cc47ccb6511ef2ddc5c348f58ace1c3c2e048f390fa20f41e688470bc21e2430045618ac2152432d854091e313cc1d048eb89e60eb2474c1130ef9239e0af815908a123961a887150b79238e2d288010b4d0e0e1c1837c91c313cc27348df8eaa0e842a783c091bb13cc1ca84e691b71d8c324876307360d641fd48b18ec20cfc2d288b104d21f8c1eb48d58a9e17742d348d386fe0df2468c0490ed9233e33983130bbd23362a3837a866f0cdc19948cb887a13c427448c986320c2c27448c78dea23162a988c18b4609942d548bf867e) (q (ReplayFast.packedGroup 6 0x1db2531c77303220bcc3e6478b8ee606343c547cd8ee61f3415f4a61841a1d8a52fc9af16ed230e0d28145112a1abc3b7828f11850e7637d839c94bb1dbc35085de88471dbc097842294b720942ba43438ede04bc52d40278686009c3b24a5b85aa094252cc83710fd230e16a812f044609422d0c04b09461d94069801b13ad15de31f81ea80c7012c3b188ed081a1682029c04b0aee018a025c8c30096014c3b1479b85e61e6a52bc71f153129563b586370716140a529c0450ed9161e2c2858706f529463b786f50bbd1f363e682c4897712e425d837a8aef15dc030840d11dd293e38886550dcd01be399806e949b11d4214480b8d2a202c34b4a4b87ae0f54032802713cf042405144d183de279a01ac03509a10eae0ed862d07552926557882b15422a8c2ec8a810ba610de21b8a478ada27944fc41819542060455144d183c21342522c06716c11f0e0e087c30385290e49680668d37112434d4a1f8ea2287a018c1af006206ca1e3c98d078e114c48780250f4e2c4a2b6c98d0ad9193e4c6864e8aeb26342ba4579931a15e242cc98d10b112164c684848a6f263429b4833931a20ca29fc98d0a7d0eae1d5839e94831c3c3754a3f899e12f41e7822105e907160e381c5042e15a42e04a3d96da263c5bb846710f62d844c88b5b11b71a945c34309809201443b083b511b50b4e1698308947714b42248391124d272638a89c8805f072c01781c091f31d8431b834107a1218e5408a9b10562174561886315ae219c575886f160221d44fb88f9132128e632e89e0923b27a42b8861f123928de3b4881f00f914162828768895f2624257898a8bb32a842ec8aa291b7236c296876290271a3c4098690946b2db412b44ed8a5a1124276488197062e143528b5b1101266e5bf8b810d62266a519c24b00eb01d43b44a31807e0942517c109022a0402516c1090979281e1a98942940b111c21447db8ec2215c3ed88a688371d8420d833f079d265e39b84f589ea13924c6ca0702122812023c98d008e1edc4bf4047808e265a3dbc989131625dc3db8974832b2ae40ca8ab693372dfc4cd8b8094571dbc21a8553145311644098672944714b451143bd8ede15ec401862287770eec1de837a87030324062877c86fb0e041be4a278efe13d439584ce944b1924511c0510ec526663b6818504122662510c9630fce1d944c98995125625d43df49998eda052c4cc4a1f86220e8250ec74105de1a3a50dc76707ba125250cc76706b2250a50bc4f309e2228a50ac115021e139a509cafd15fe185c56f883693f71c4400e8465093927ce22487110d1d06560ca876c823f036408f433986ba0ce24f3c1f50ef926660f881ea90af215c3b049438ece14b4227489f809201443b088f30ec5215e1c3840707ad214e3b186491285047e22e811e8f431e8408047bb90ae214c4ed89dd13a61eec4e348738fa60afa1bac9c305aa1e421b5c37506d51a163b188ed0096018227cc2690476100a135c8990b7e1d5427c844109d21a1c342844480571dbc12780a9014600ac1354871913e1da235bc6b710e517a635b88708adb15b42f4453d8a7a265a4c6c047133121ce4c68872931f26345b347a9878e2be4589464f8ca6243c01284530f5117ae2f5890f0c9e2a2a48cc5eb150d1c7e2f58a84878f0f1c4c7465f962e197a292c05513cd0ed602983b50ec5148638f8918821314843b4852502121d82290c7650a421da21dfc053077e1d8a4f1c11d13c527be3ef89f29373004c4f7498381d626e20c3c15b06f208940c3494982b2062c4a445fd8c6e27ea2bec0570ed901ae2be85fc808301ac02081a1039525664ac8768825704a409545618b0a1582392c7250edd23ce2c38982809f045c027422f82a608bc47941818ba606042ec83aa933709e44cd45fb8bf61daa508c21f031e04fc40d42d785ae0b12498c9310fcf212c3f34a0f8f0e026c28e83d4928f1bec4a34a0d8aa61bd42d14a0b8c921d8c028876c941301443b643fb87f61da2501c7730fa60b024fdc38b13f5280619f85a893f7154c398860293ef2c5432f49f58cca0b024f1c9e30edd27ce1bd83dd088612cc4f049ef8e6604ea4f6c05708a127ae3b480690e62227a4f3c05706f1278e44a84330af52786217842893070d4c4c1456f8e5e15ba4efc04f06f5270e114822b06f11ffe3b487ff09790cd64e1876e839b0cd4199404f81d6035425981cc809b0134027837893b31f7c3fc486f90de21c24ebc5a10bce1ef4495897493a32e0c352449f95fa019e4c78b11078d01963b083d50fb60f5a00ec4a1093d006e00e801b120a240c03380650ec210343b145cd9542173455147c195421f04551487f90fe194a3a6c77305821f1c3a649a78ece02744d3479388ea198c37040ab8eca02ac3c980a8939b139c3fac7f509c90b6e16d876891a712d41cc88d28a771c3c29d49cb8e2227261ee86e0938710d437b867293731c8c1c147ff8ffe13224dbc9c70c3e273c4f249798eca0d044bc48d980aa058a031c76111b2018a47cc98d11f126d65c3883c905f20bc3b3461b8ed2147c30d457193d615c44e389ce830f04e40c3888c88c708bc447433986ae118c19c8332886f276c28289dc80eb01d421b8764933709dc1cf86af133526be4c68b64934f0acc05b49a58a5613824d1c5170ed1089e28b838b07a1) (ReplayFast.packedGroup 6 0x132a554c6370eaa01a2553c145034a1eba4abc90d12ad243e5468a8310562a5450b893915ae243a4cecaf315ea24944ce8626954b04740a387ae953f1dbc2a88a5c8a83152c2b1854092d30e1c4b444ab8a9617e2194c329059912a625484ab07411fae25b82810fd60b6c3a64a9d834a051c3ea84050fc224323f5ca9d07161da21a5c7eb080907361a58425039a0dea3d7c8950d321ebc2ae84410741243e5758a9316022b4c4874a9d8ed218dc01280510ec601241da8a978ede195437a8553117e19cc45684c1115d2a2639f853a94fb11043d7449391c60cfc2494a4b8faa292a535c5230a3a1dfa51ec06507ae0d1405143e787ce0e82085c10302160402012c0250ed927ce4d68834938b2bcc0eb8af491a72a241bd487b80ea02a2428c33b07a100963b981910ee6009409a484789e6124a1f1c3970f0904d63b4838b01be039425b8637050209fc14182850e1e0ed4077804900a2149445987630cf210642b489c50afe04d4166881f14660aa41f18075099a1cac4a585310a250f8e16680a9014616741a283a907ae1d541f183c08a270f0424342cd8b7a1f842e042a98e761cdc4a541bf85560aa402889c50a4900963b981910ee60a043b482bf147a18dc38783b5009201443b1896514c61d04012889f1446112451d8927072e1f2c4f984210d2e158c1d088d3119100961408a671592144c4f880510d0a1dcc160876900920ed44598a21135223b446b8763081a258c32789bd1362212c02389ab137e15c44fe8579147a0afc53189b713f215b448c89c7101a187c4128575150620ac50b8ad710a21eec24285eb0ad6217c3cb857f010e0b4416682db16da2ee414182850ece25dc15182b31256001c546804b127220d45498ad515da20e44368b03037e2b7c41b8aff0cbe1adc5848067131e2ddc43d8847004a29e4466896c91a712cc1bd48cd8206043408044d386aa0c921d3c4b509a506fe0288763076a0e2c31b8567037e29f433c8525074e1c8c2fc88d3119928f6140877303221dcc17782be8e8b0b6c3a2825304a1174e2e983a093af21fc01289218f4a2b220a0c5690d2a1fdc0a045d189e613c448485d10741211e5b18881126e1b244248847079a1e2449049c585060a0433c85690ec60ed4387876714460d644ae888f1432112436f86d7092e16f4262869506be2084138499f86ae0c924c6c19908311eb63d68b8291032db45b98880921f2b9c4fb8afd135e019c5bb8b61170e2dcc4248b83079a1b244908863908e1e22419c2db0e62092a3d3c38b1166257c051404b933e012c46b87610ec623b420688328b43267c2d04195832a29ac431465394d628f2327c99f0096275a1e3c195133e012c1e34453832a012c4cf864e804b0654025899f131a194c487802508a61e9c586446794d6119a0b2c19514d605924b8c99f009625c24c8ca6b13211eb60ca899f009626343d64835832a20d2003c99f009626340034865832a21923cbc1950f2d027e025809e8baf0654025899f131a175a29bc04b133e14da4d6c04b133e20ca40ec04b133e2072333c04b133e199a3ccc195133e012c4c687988fcb012c3f247818096267c3c045e78096267c2f34061809601823dec99f0f7919464cf804b0ca121464cf88508017267c00589ad138920ee0ca899f0096263441d43cd94d60f323c4ca6b0f112a4e0ca8ac09357267c4d549a9933e26a250bc195158525b63b684d10efa08140f5495f8c6e0d141e848b58c6e22d2289c3bf04fe0a043b4838b0ee6257c3ec84b10a2e28cc289876d0c6e25b440f857f0eda13cc278851705061c3c50b835b0e2625941f387d492db01443b143e78aba22943f085bc87c70f8c1f385b68a2709fc140876907161dcc4af87d90962145c5198283050a1c3c22f896d0ece11bc27884f30a52112424d83a1076a144c07e86d3057e1d042104a898f96111c3474a778c920d542db495f850209fc53b8a890ed2145c1c584b114660efc31b876d07162a4c2bf84b10a2e1dcc141870f12be14ac21285130e921d1c27984f103222a3c45187d506b61c4a549c0510ec52a4619f833b07421f2c2104a8f8baa15743f086450b7a17444844a3380be28ca545c773059a0b943944a898eda0a04141827f08be1d9c237870f0a52113c3b9819108321da41df84b100a214943b183a706a6257c1bd4a8785aa063453f4a85928a1d2c1d0832b0bfd29fe12882530e51140639f86550ace1a6227fc50109fe1d6251fc33f147e245a1c7c311071d29a60be8a688f471e8c0f54a7d86aa192438c480b887e1a8c4054a7b82061342478c4f111e119de038867694ef19840354a33899e01f416d8a32917301d425e45738ec60ecc32488b912ad02163b78773059a1ca404282508a7f267c0ca804b0a6e20d4536853e860329ac424857285f70bec180867294eb01243b64a73933e012c3f287bd0e42179a1a4c349066d29c64068823904615b2537c76500e20a640514215842a0c3a536c7c1151929ae5e587411799213e4cf89ab109d15c64ea8570901f1da42e285cb0eaa0e14534831987aa1f741ec431386320c4a2d4c42704d2203c2d449f38f9a1316177874113e50bd6262884307a2090417a409388e6024c3b34a69897a0bd4267488b80e2222a4d0c76b0a9a29524cfc99f096e2682533c77305aa06341604a658092)))) (q (q (ReplayFast.packedGroup 6 0x2002583ca8d15292c164c78b7686cf2dfc5c086ad06ce1dfa57bc9090c8a175256ec0510ed92a8e4e18a66949b15d45268abf10492a8607380e508a2270c57b46c582121ffa2d0c4b30d89001646b896315ba1ef400285a08bb3270c40d45d395422a8c2ec85d295f70f7457cc56303b92bde0cc88b895e30d3c1ff4ab395660f423e1c5690f852bbe34280530086235a574c9630eca1d9c4bb892b15a124e649c8a9295cb2a5456d41df8cca2b920ebcaf315ea075c0ef877c93c32a342b589e086530d7c194493187ba1ba2136c25504a609b44984ae5843a24443b743ab93fa15e20f0c1e107551ec64ab87d50f61264e4c989a8902b1b9440a86e095c701542928ae182ae223a56ec8d70ec2258c3b287bd0c9e244c20e43038606262a56dcaab15252b463df87bc959f1db40c8893d927a1db2249c63709252b3637387fd0dd52b1e08483188eaf15fc3ab4ac193ee2bf4560446188821a8c21984f108c12b163de89bc95871adc560c0670ca52afe3de880c81bb037401b4a9d87222a72416c6b90f1320b43c441819062060441a417182e229e209bcb5b026d2af65418a94875718c41d541cf8ece0f740e74abb830a07aa55cc80d14b50ab63b18407055a1012532c55314a129364c4898b01a60ea425449e1952a05924d6c005083904de56f8ad9060100de0e581c7026e00da4c8c9f90ad926363de89bd139d24c60e5802f00d9248609c81c0921f235c3b0876311da103440e430195d621b4442886f13ee21d44d78b77170e20f418048f795d6019c436888513ee1adc32948b9827219e23d3c7610a2e1e9a445c65512211e063c0857490f721d44d788f7132120ce32a8498900f1d042b481c089271d54249475d867e16923abc6550eae1c3c3fe89108eaf1c3c24c47458cca12643b747278e9623fc1d08755100e153420f471d832e118a36acad515ce284c4908afc8d8b111c4f0433387760dec1aa83328d7f19840354691899e1334084887a8657154c37a832a89ff1a443b7443b885610ec52640e181c2222a0c1c18309fd1a4639888ba8cfb10c403e4559931a0de22a2c2db10660b04038819c898f1cbc395877e88f71dbc2a986f50e6219ca221c9ad0a7e20d40bf8a78885300943b080490ed9106632a889502810cae219867c850b20c441a42838a8e1592140c4b3096a0dea13ec61d0bf509ee1ae8a7684d3276c27b89dc804b0ed401241bf867a102404540cf8ab2151203cc37b07461d5a01fcaa5157100ee2218428804b00943b2875d0c6e00943b2803b08ca1dcc3b6819104fe0a043b4838b0d8a12dc5198abb007e01dc03c876d032212dc07281be80f3112413488f10d5e15743b6870f0d2a1a4436986d50d7e1cec2b78a8f157901de128824f05b622e201fc76d032210644f6403b8c6e09fc1408283050a1d9c4aa82b305461dcc3b681910ed20e2c36284b7146600943b28abb010a11ec13488f1000a033c16d8833098e094401d803f0d5e01dc13d827d00f1033e13f828105060a143b3895505661da41c586c5096e28cc39380250ee61db40c8847b04d223c42ae84f30eca2aec3b7879f0c36189c4b08457008e213c4d589b1137e1eec4e389d30c3e27a442c808516b6013c5468b6d05620a8c4bb8b0917721c3c25e807504960b541688ac9019e05f4391874b0c16162c281832b0b81033e56f80cf01fa27c2067c9fd0af217ac1a083d106b6083410286850efa24c43df89a9137626dc4fc856d12322a6442e879710ce21bc43a890f0aea209440687bd1312033c4c5447b8ed209fc140838b0d8a12dc51980250eca2aec141828512aa1dcc3b681910e1e1b5c5328735067a11ec47887ff05b61ca412887410e391c9e3b980df0d8b18dc140874d0ee600943b2876907161db40c882bf15761dbc53387450e820b6c39384650e1e1b1450c8abd80a21d8a19cc08d06711c9e3a2876907161db43b980250eca0a043b38abb0ede299c3a6819105b60afc3a086370d8b00943b2876d0ed20e2c3ff8431050209fc55d8075049e0acc3878051157a1d8c3ea855d0e3a1b5416683310656140a241c1910e4d09a63b28283067a120c1e883db0d8a0d6c1348221042e16fa3a2c76907161db43b980250eca0a0413f8abb0e8a1ffc03a824f04a6064415f44bf8aa6140a1bec4bf06f9120e3b2833d09060f6a55dcabb0ed12af61a083da95771cc4553c4350ffd0096012876c8ff71fdc553454b92ea152c3b34307842e1d8c3b383dd06b214b422a87fb07220d741834ab9954e255a559c24107a901761c5873100b922d62368443147122263b982ef111e213622882be86fb0e641be47eb842e08344ab454b8fca2aca24dc54b111104d61c588b4815b18dc2a985a2804b00940c88772804b00943f58773157604d43b4838b0ede1cc455c889d144601443b18049076a0a0415f80ad0ede1cc41c5870f0caa112444c825f0e82108427484e107421f541cb849b06320f7436384c310992aee3b980250ede1fac3b3813501592ae614088fa89b719343228786815b09fc1408283050a255432a87690e620e2c1da870f057e1d045528aa7009201443b187d50632042428b851d0a46147c0808115015a255c05487e10c9a191403a84050f0e133426d8696956f24941cf81db95e6076c57a4ab58dea15fc3764ab38f7a25ac32744cb8c96) (q (ReplayFast.packedGroup 6 0x2bac4368885049e1d8c3b487610afe222c32a8135059204dc4c2424f96b617a458489f7135e16643b78299049e01c4571459994f220c441a86d500ce2d845dc84668b2f0b444b6459183220bbc15f80e515c50936126876e84a3029421c86c4849b09443d5824c8a8b2914233454395d2203226cc5910eaa10ec19944d785b60b542fc44198f0a0e82026c04d00921db211fc2db05aa29a211ec8f109b2135c210404d809a1d84387823d0a220ee428783b706cd08f63b48761009a145c1c586370eda210c1e8833f06760bdc11f86650cc21dcc25d819101fa08f211fc04d0e1e1db411f80510ec50d9e3e586e8847f1da43b987610c6e210c28b838b07a20cfc11f80df0ed2298c17b423f8ed21d8431b88430a2e22bc1c583d1067e0bdc258852b01fa1da41d3833b107e1d041e0857f0a8508f61608a6705b629a2026c761076a013209bc3b50ec1026e44c83c1074101363b6813712c6115c02389ab136226fc46b8053144226a44dd857113e227f42bc8769013619943b68773032223ec4db89f90ada246430f89c70caa2d6c5dc86631612213c3dd88590bd61d841c5863716da2b7c3b28b8f12ca10341d387cb0b0e23cc19d876715d21d3c42b892b011e2034084879f104a15d4541882b1536285c42e88650b2e01342a284d2826f01443b1409b8eda026c028876281372ee43b4876d0e1e04dc3b9823d0afe26c446b8053144226a44dd89f101be26dc4fc856d138e039407384b70c3e1d8431b896516122db45c783670ed21dcc11e80df0eca1c3c09b86eb12561b64360809b12c6115c02389ab136226fc46b8053144226a44dd857113e227f42bc87690ee6037c4db89f90ada24644e380e501ce12dc3b681910ec20e2c1d3861f081a18dc4b28b09109e1eec42c85eb00a2015c29288ed161e270c000880d07ba20944bb8575150620ac54d8007142e2174432841910ae13cc19d837b05f20bfc266823f06d110663b4877301ce270c25b81910ec218dc3878b8f0f3e16645ad87310bfa25644bd8419103516665b68adf0b310d9e37386f50df21dbc5ad85cd0ec20e2c3cf8407115e0e4427983ad0c56226428e837106cd1fa63f4805a930b1dbc37a809a8b9b258c22b8047135626fc46b8053144226a44dd857113fa15e448c8191109e1eec42c85eb00a2015c2928b0f138620344128575150620ac54d8a1710ba21942cbca8315be15ac5888b0702c915164b18457008e26ac4df88d700a628844d489bb0ae227f42bc8919109e1eec42c85eb171e23b4587880d104a15d4541882b1536285c42e88650ad61afc0b283dd12ee001a11fc7411041026e3b0863712ca0e2c54b82f706e20c64291809a847b1d94387876d0dd6023c3b487610c6e25941c5823d021e0404084831914c60bda11ec7690e1e1d943b689f10dd6023c2cb89b111ae014c51089a9137626dc4fc856d138e1dcc3b0838b074e187c31b896516122db456f8b8f107e1d042a28765011e165c3b988d700a628844d489bb13e226dc4fc856d138e24ac3b0838b074e187c5b68bb912c6115c02389ab137e235c0298a21135226ec2b889fd0af224643b0840d0c6e259442787bb10b217ac1c58b8f00a2015402b88ed161e270c406874d14ce209416d8ac9026a15d42fc85cd16b62a0c2a3885f15360f743cb8977000e05945bf879f104e08f411f8985115d151650285870dce1bf437a8b5b1772258c22b8047135626fc46b8053144226a44dd857113fa15e448c87610c6e259442787bb10b217ac1c5876500a2015402b8544940b12cc5028447085610841b483a093972d6c0b24985821226122cbc7610c6e25941c58a9705ee04542cb46eb94321d9c3b4876107160e9c03583dc8afb1d0441f41378ed21d841c583a70e1e1d943b68b09136227c43b98bb9152224ac2be84b701be03942bf888b0dd61be45ad896308ae011c4d589bf11ae014c51089a9137615c44fe8579136e27e42b68919138e187c3b0840d0c6e259442787bb10b217ac1c58b6d15be2e3c028852511da2c3c000880d139620944bb8575150620ac54d8007142e2174432856b155605945498b7f17021e7c3568407115e0e4427983ad0c56226428e8531026d15f638787690eda1d8431b896515221d943748093071615f4531810f05ee165a2bec70f0ed21db44d889f10c3e2c2446b8053144226a44dd8b6d15be2e3c4e389b713f215b42bf888b0dd61dbc5ad86fd0ee6258c22b8047135626fc46b8053144226a44dd857113fa15e448c8bb90ec218dc4b2884f0f7621642f5838b0eca15f402880550a8916662b581648b2f2b1c080454593862c3c5338545101a2b242fc88250b9a16642cb857510be29e442b8a830f2e19a43cf8a9b02c92a46374876107160e9c3b3806b07b9289e51387688a871f545488543088e0dea41fc77303221f3204dc761071618dc3b785530e6217f42ef869d01360c641eb851d067e20fc27f441b91e2106c4844a978ec218dc4b2838b0ede13fc3988a9711310bde3b784ff05ee17f2413cb7f17021e7c13c8277104d2c460ba88b8949f1bd4527404d8f42039402647098dd61c2437c8908865315741948698826f2db45c786f306ce04da138c271092d2c3e46b876112c61d943b188ed081a193a450c6a10aba1a62283c8a10a0d2c363b980df0f992c2e0f38145034a) (ReplayFast.packedGroup 6 0x86425b87690e6217f44ac86b50e95086601580e104321db402887630ec21da42fe8619026a06341c58731073618dc2a986f5076a015c02a89650e661d2c47884330ffe0afc34884690a461d0c22c847706160dc427146b580b2259212cc25f04b20afa2eac7d1058111de3b086370aa61bd43b48731026a17f41c589650e9610cc3ff851d08ee1ad419584590cca299a25cc5d509cd01763b484b90a2e017224dc65b0935215e03087be90a712d44f748519532213e55786d48a9b06340f8854c9037064440d4825811e25f210cc21900921db22d6c8f109990866070802b0e1e1d843b686370aa61bd43b48731071617f430e88250afe077c42784b710e2227448b85ad04321d2a427c7610ed204d40c682ef057d209638786f5056e1d9c41284710afe27641d38a090ec520962bf881490370bbc15f480f8ec60d6429688528fe31da44d8861f15711f2653c87b08b5f1bac57544d58e62172c40f85af09aa1a541c488948f7b1cfc2b3881286031bac18047b995da2c02265c73d09951ec6334856b15b50c0e18189888f5729344184581931212a44c5419b833604ea0e6c3b9011a0732269ca9d0ec501be072801100dd036e06d876c8877198c25c843a876316041d884d28bd721642f54485890a17aa3d1c85910b51786242885a879b0f342f0479b942e2192375ca1715b11b5650b8ad68a7b14f44d54047808e26aa2bcc9ff0af11af64ca89a88d5328f43b046a7950a1daa342c6850ec1130e3d8876285eb130c17a469195461dca0a0c13f02811a263dc869086eb0dd43b9465990e61dca325c0450ed906fe0df87608a83195c2a0449b8bc6126a19cc0d50671190e4af87608c771e6c3b9411f811a047a319c14713c517fe04689828b53003c4dc45a184360244148895485ef148c17b45738cb216822b7c4b311690e9e1bf83a6826b04d43b5454d8f461db218cc3190ec1151612085a8843f087c4a444bd8daa24b21f2cafd0a890ede5698aed160220e456040e18eda012407042c38a9a107c2ee85db12110386070802b0ec20b0c1db83b90f960e6425e42c38e1e00ac07086bf0ace1d8431b82c30676089c3b443a387362692099c1330cf10e662238a8887070e641c1437d8ec614ac2b942c38e7e0b0a1a5c6a917010bde31d856e85870df4469423d8c661bca113c2270ec1038607080490ed906763b786f50aa619ca070c7730ec20ed4161823d01c201443b640e181be043c3b086370eca023c3b1876d02021da4084805500ae259445784ff138603840ce82f3161908f63b9802b05861db411e80510ec21d943328769071619843318637011e1c3c3b185f7074e25943e583a3067609ec3a783d710ae042417b870f0ec6198c1c583a70f9609ec19d85870cc217dc1cd873f0c6e04542ff892707ca1104192834b117a1af42a689990b450bde08080e508a2239c0ce88b8847b1db43b282c3011e00ac387876900a21d841da876107161d8c1d3839b0e7e18dc4b28643022a08f434684bd07460cec13d874f07ae042417b810111ce2a82321c7610c6e1d8c4b2838b074e0e6c39f89270bfe111c220864b0c86161c25e828306761d3c4a686850a461a22346c44709661392344c55f0d4e1a622ffc76307361cfc493840108821f543a5855f0c2917364e182c084f7159c13d45c384220dea2cdc2d50e9915b61c983ac86971d8c3ea834b0fad144e2e583510b8512f62c3828306f50f4e31b86f907a512ee3de880487a7148c2b742c7941e1d82161c76700561dcc3b681910586199447d876904aa01443b142c38ece1124544426d93ee2b0a12ac73f073614b42248926847f1fc432f41c5821213ea09bc68d0d12144c16640fb944226a2015c901005501365568a92806b05d449e402b8ee61da402681370eda07143b786eb0ec218dc28b838b05de00ac25b84b905860b1c16d85f90a8e12ec4c38850805704dc026876d038a1dbc37582ef032208fc3b18255041a064417787690ede1bac3b086370a2e0e2c16485cd0f220afc2bf854d05b603c407d84bd0bf6287c03a8035067e25144a7802a847f1d8431b87690a2e0e2c1d988bf063208fc3c84255809a0bbc3b481370eda07143b786eb0ec218dc28b838b04aa12dc25c82c3058e0b6c2fc85470b36261c1e84255809a04dc3b681c50ed21dbc375876505321d8428b838b00ee28cc12a819105de1dbc37587610c6e0e2c13687610c6e145c1c5874f0b361732136c763041a0f4c136800311e2153431685570bfd07163b086370ed2145c1c5870f0e6215b409a86f50ee60624177838d0afe2b3432e865b130e0f4419d84bb0fbe0c4440781c507051bae10e8772826f04dc3b946e98c3e2792362c76712ee24ac29f46c186ba2722342c7d50bee0f5a183c397060d010e34280530086235a2e6c79105920b6c2fc45998ec614b422a43fd87a6072c4a0821707f915d61a684048adb04d43e485fc849f0b2456441c58072071209bc04d04b204dc3b6819111f504de3b680510eda013412b82590e1e04dc3b68191009a096417782bf11ce03944478524826f01243b287690322258c22b8047109e26ac4d889bf0f7627c424289c713a6187c4f489fd0af217ac3428a21135226ec4db89f90ada24642b5885f151a2a645578a1710ca0bbc56f8b8f161e2034412857515062a545558a9315b2))) (q (q (ReplayFast.packedGroup 6 0x2b6a0e2c9650389184e30f8a5a8b231dcc10e85908b5f1dcc3b7821d0b2107163b288270f3e031c01081c5114d113e4158a9b10ba1e6c56f89e0884315ac41a435795d20e3a18aca790ad62a04557879b13c10a9e56f8a7904da1ec42d7886a84db29e43d882850dd612f4575888504d9066e27d84391459059654689c712c6115c02389c113a6247400587bb13e20eac2f588610ed226c44dd89b71322246454c8aaf0f362c2456f8165152a2b742108a82800b1a9c0cd80050c261d9c25b876d14460a9c38d84490ed212cc3b987d9062a12dc3b68a23054e1c6c22483dd00920c8c18f88870ec21a5426f857d0ede1a843518add076a130a18ac44f06ae195418a43578ede1f343a0888706ae0dea3a1ca070ecd184e012876100921db2237c5530b4500163b380050e361d9c2378a190ec601443b645d185fa1d0a2e7c0fd00ae1962290c0e501ce053c55042dd89c20b742744005800a1d9c38d88b514321d8a0acc159117100163b3819b0e361a9c4ba87730a422e3c238846d0e462ee40028add0ec6182c30985d0800b1d9c2e7852d0ece25d4353819b0ee614845c7847108da2ee43918adf0fb200142e789f10ed22db444c88b514f21da430f89c712c6115c02389b1137e274c4f483ab0e3e25d44bf88ed00c21efc35e89bb136e2644540882b001621542f08a9b10ba1e6c3b68209161205d43e0803503d61d845878639076a0e2c1c788bf13d619a43cf89ca8c271d8c3b0840d161e235c4b1845712fe23b403087bf0d7a271c02389c113a6247400587bb13e20eac2f5852d0eda2b7c584844916da1da44d8861f113226ec4db899112320e3c541882b153621743cd8745029605fc02b86130ede2d6435286550e6205944ac8007123e20023a2c9b112c62a3454a8a8d0ec615fc2b5852f15b6012c3f64613954215f22e8c52d0892221c2e8460b80921db22e8c93509c1173e45a8762800b11c4236872315be2ee400280510ed9001647680048a5f244c48f88bc800b29e44f889c712c6115c023800b0ed2187c42a85e10ad62a3443089b1137e274c4f483ab0e3e2a64557879b161225fc03087bf0d7a26ec4db899115022a5456d86eb15d621b444289f70d6e194c03384bd050a0e3c4688004850b2a342b582848a431db401280490ec11086587838e85bb0b7421044638ed21cc41c58517143e017c2e785d083371a9c3b987d9033614843b382ef0a5e1f643e7876d1036039c072816308c617f2297c46f01fa0c2221ec9a11299071e3b681c71035066e3b9876d033608cc11885248337066c3b984b710361db21fec63706761dc217dc4b70f9a0b1415f876f05b619942a986f505f60c52184c7cd0e8a0afa0cdc19b0ec201243b642df8c16184c307861103b61702130c0e701ca11440ab8678838f08cc292419b8ece1db4184877303361dbc353876d038e08cc1188524838f0bbc2a987d910361e443b480e701ca0b6c130876907161e4416d857f0dea154c31b85ed114a069c0ab8069118e27ac2d185c5103e287c1e483ad00720e4453081c684c329542c88769071615fc31b876700d2231c4f585c5103e287c16f862f129614bc27384eb0fed076e40f87f50879066e3b6819b06121d9a0cdc773043a0bbc3b6883f01ca076c0cd852483b727c43b287730eda253c3b386a7004a1da44d8896308ae25d44bf81db00a21db20edc8ed00c21efc35e89bb136e26443b18359043a1f641778b090ad620fc072861f138e011c4df89d313d2002c42a83ab0bd6094c5648b5b17722e3c54681db15c629e20edcadf138e274c4f483ab1232217c3cb8a99155e1b54575886b10de14b45408a9515b60984569888507fa2b9c4fb89af08ce2d840338afd03b618b457a495f85de27b441f494f8ee61db43538767043a1da439889590fb20bbc164855314aa20fc07286370afe2b743b1852d129e0874571494f92f62262464c8f110cb18b44d047f1937626da249c57f09251a9e3b686a706121d9a18ac5870629094e3b7821d031a0b542ab825304991eae3b7821d150d066e0ac819a849f1dcc10e8aed15a60bbc127443d887a2192210c697084223241d046a7885200aa1c7c9c70fe1076e57e8a1303b61eac41a427d8ed209f43b0838b0c6e05f428b8311071e1a9c51f494d8ec21da428b84b1143e172c51f4949977205924a2c7610e9e0cfc1f34719805a1c624a0c4b1073614ac166881f09cd13de27b868888571da427884b308561332188c3110ed124f61c58517146524b616d8a7e91ef0ed4084831883bb159c32481dc9197187c41148bd8eaa0f9a10cc21900921db2432c8dd10c909f61c4827c843308640128760916b01443b648a58eda015c444489b8eaa22941a785be8cbf2bf432f488f8faa0c6237fc6ff0d3a177a439c4bd0cbd13f627e841c90e3246454c44e395fe197a188c38b0a2e0c4221ec43d09e2138a2acc7d30ab121963aa88ff06a2245a42dc89511361a5a42cc3870c3a180a213c761067e109c1eb47fb85b61d323f6c8350fa31bac25e88f680fb12c4478807c8e870e2c28b87fe8d6b201437443b78d6e0eda300c44908410f361e686008c331fec58545fd8a4a1db2271c4eb0fda232a23bc9b7132111a625284a70efd07a63b1839b0c9207a419944598ec218dc19d822684331db4024876d00561d8431b80510ec6) (ReplayFast.packedGroup 6 0x12e00280b305562e3c15b8a8d0eca24ac4b18aef0fce264c4e38457008e27044e9891d00161eec4f883ab0bd62c243b489b11376273c4db899112322a6442e804b04da1dbc5ac873104061dcc3b6804b033e0c04059420394f2154c37a857f0ad62a045248a950f362ee456d86eb076e185c2f185e510d20f744378ae9071e0a1456a8aed160227dc4d7846716c2019c57e8839159217c42d182030e461f7c17c819c876f27c43b2892b12c62bbc3f38993138e115c02389c113a624741d58769136226ec4db89911232002c3dd85eb056e2a3454c885d139e29e4524879b15020aac5c7876d16122b7c3a2838f00920144587430180ae01543998ae301ca206a136c76904da1cc40598773043a1db4025819f000a1d9404782ef0602154c37a857f076e01243b643b78ec20e2c31b8069118e168c2e2834510361ca425b82490486279c50f43018b221db2136c04b13e21d94002892b12c61dcc57787e71326271c22b80471382274c48e83ab0ed226c44dd89b71322246400587bb0bd602cc15b8a8d153221744e782ab171e1db45848b5b02de29e42b58a8114922a543cd8adb0dd609b430b85e30bca21a41ee8bb904a6093c4378ae915922c041c78ad313ee0a144d7883907c909b600280b3056e271c3b2892b12c62bbc3f38993136226ec4e789f10ed2115c02389c113a624741d589b7132224645468a9902de29e45248a8100161eec2f5885d0f362d6c3b682ab16122b7c0bc805104232e3c587838f17721d120bcc0490ed905be2d7876c80971db40288769000a1dcc05982b7043203dc3b088d7055600ac30b8b5b13e21d94495896315de1f9c4c989c708ae011c4e089d3123a0eac4d889bb136e264448c800b0f7617ac5468a9910ba187c584876311da2c3c407840d071e25dc541804b10562a5402684210f361bac56a886915da21bc58089f7135e05bc00282ab0056185c5ad87690c3e26c45c782b7151a1d9449589c712c629e42b5883b15fa019c5b08bb908cd05be3b682190b5d03de024876c816727c43b280051256258c3b98aef0fce264c4e38457008e27044e9891d07561da44d889bb136e264448c80b30ede19543b6871b033e002c3dd85eb1612023c30c8211056605e40ba87c1055207ac1ad885f0ec61d84587838b076a18fc1c78a8310562a6c3cd816f15be178c2f2873f0ace0e6455280f711a505be5c787c10ede1a945ac8b6d04da1da43b786550c321d8431f838b0ede1cc40ce816f00ea10cc525426d94f219a44a4421181661dbc32a871b04da178c2f2856707320dec1ae8211141616da136c9f10eca0014495896315de1f9c4c989c708ae011c4e089d3123a0eac3b489b1137626dc4c8891900161eec2f580b30ede1a945ac8b6d1612182c56e8761161e00941c78b8f15062ee422740f784061a12059c9f10eca001449589630ee62bbc3f38993138e115c02389c113a624741d58769136226ec4db8991123203dc53c8a811056002c3dd85eb153621743cd861f0eda1c6c0cf8b09011e09b415982a5057605e40ba8b8f03d60d6c028805700aa1d8446b876311da2c3c4e1840d071e2c4455087b10a4a233449f86eb0cee02d40598977020214fc0838ad50efa2bb44e281ed10da2c0456489f717720eda136c57f0e3609b42f185e50e7e159c4698211141616da136c9f10eca0014495896315de1f9c4c989c708ae011c4e089d3123a0eac3b489b1137626dc4c8891901ee29e4540882b0ad62a3454a8adb0dd6002c3dd85eb153621743cd876d16122b7c575886d177205dc5c7826d071e01240288b0e855301443b641778eda0094024876081ef0aa4180871b0ee62ee436c86d10eca1db40cf80050c161d840128b8f02ee03da180cb5b0e361dcc3b2876d033e00143058761004a2e3c0bb876d0da20c042f185e507320dec13d87ec86031d94495896315de1f9c4c987690ad62ee4047860b0ec22db40b28add0fa21d8a154c7650ee61db438d819f000a023c3058761004a0aa415282bb02f2052c0f5805700aa122a154cb8f05520c0432a8bb90afe03da180cb5b13e21d94495896315de1f9c4c989c708ae011c4e089d3123a0eac3b489b1137626dc4c8891900161eec2f58a8d153221745c7808f0c161d845b68b0915be2b743b18b0f071e2ee43e88300891b1db40a5808f041207ac02b8055091714844e188cd127e1342154c76d0bc6179439f856711a6084c53b87f481ef03dc2f185e50ace0e641bd8211103903de4f887651256258c57787e71326271c22b80471382274c48e83ab0ed226c44dd89b71322246400587bb0bd62a3454c885d0ad62abc3cd876d0c161d8431b86190e620e2c30f8b0915be2b743b18b0f071e2a0c54a8adb0dd62bac436888513ee1adc3298067097a20d40258977091a122c238846d100203dc18f888715f61a54166857d055219b425b84d490031d8c3b087690bee214c4b284d31001207650585b6900322741d047f580a21d8a0bbc76d011e0a9415d8179029605dc0f5805700aa07d44e18a8b04c223344b647ed80a21d8a3e8c3b5038b1d8431b81c48f9f243c353ca5b0c3e1da22ebc5d713ad14de29f8537009a1f42180ca8310562a543cd86a706011d1653c87b1050a1bac25e8aeb00ce21b44428b6110de27dc4d784668e3710a407046138ed2207430946a78ad6)) (q (ReplayFast.packedGroup 6 0x12c428b838b0e62133c277879d062201741ae81cd102a0e843a487470aa2156c23185c1083e19043598a2680ef195430c40278e1e010c21487570afe07143b08637000a01dc15b816508521c3c02187690a2e0e2c0f480270bc6179439f872311a61f2c3c9855f0c1a2b343a487470d1a1bc420d40278ee61dbc3b68027045608a429240278e1e010c2148165038a001403b80270ed229e43b2892b12c6235c02987e71326271c22b80471382274c48e89b1137626dc2bc871f03d21d841c585170962187c00587bb0f4618dc3b9876d0fb22e3c07b84f109e602c442182270c8609043cf862715be2c244d882b716da2ee45ad876f0eca023c07e8a6705822b2416d81950336208c057854281631c3c14f87cb0a1e1444370402780ee1c3c021877302ca1db40e2800505761da43ec814b077e1dbc10481eb03f2089c01380b1045608a429240b1829608240f581f503de1d940428381011e03cc05240778ed21dcc3878043096207143b08517071601dc30f856b151a1d94002892b12c6235c02987e71326271c22b80471382274c48e800b0f76076c53c87a310c22c24214816517721db43ec8b8f136226ec4db85790e3e2a641018221041a02c405a88ee816315ac5468a790eca24ac4b188d700a61f9c4c989c708ae011c4e089d3123a26c44dd89b70af21c7c54c8aaf0ec20e2c28b861f00161eec3d188610c6e1c3c5dc876f0fb22e3c05881e9053e1f2c28785110dc102c642182270c86090410880b1015e112427d8251087203c416d82d700fa27d42ae8a1c849b1d8419f84090cf5084656f879b14f22d6c46b80530ec2258c4bb8ae9101a208c54082110e8a1e7c3c08417120508863b085170c6e2d6c3b18b0f07662594453880d0f3e208c108420383d21f64387820284232b7c18a40778ede2db451a821d00ed076e0ed8add0ec5080e408826d0ec20e2c31b876f0e1e08743d5892d087907a63b083b908b1076e0e2870f008610a43b48761076618dc387822708b2167c2c98acd059a076a0bcc4250cba1f7c3b1852b03d105de286850b057105be3078611128102d6258852b113202d4101816f07de05da0b7c4b10a5622643a487470ffa05bc32283f507f21e143aa82cd07ce0cdc0ed8acd0de205e20b7c7fd0e8e1d24258852b113205bc14e83f3088a16ec135831f09b22b32101c2030c8a0fd432687850eaa0b3444b87090d0e1a2c2704203913205bc44d803907e60f04403844483b71f2c343868b08950716024876c82f3242444b41778a5612c444c816f11360fa421d8445063e0eea0bac76311320a7414f878502de1d5432686450fc20f9c20284110482238c37c86f112121dfc39b84e682cb0594480876082df1e1444d41658852001438d82b70afe1dcc10c87690e1e010c258876f043a00ac31b80f70a2e0e2c27884f3103e01dc48b826f0e4e0cfc11083bf07b503de49e8768816b18442b3894080971da4258876100ba145c1c58637130e133c17a87fe8087001405a82ab009620cc025816501ee001405a82ab0ee62ee43ec82b7138e26c43b2892b12c6010c3f389931376273c4f887690c3e115c02389bf13a627a41d589b7132224645468a9914f229242b58a81152a2b6c375800b10aa17ac42e879b0afe2c243b68b8f0ede2d6c129824f159221b4569886f02de185c2f28b0113ee097c4d782fb08ce2d840338afd10720a1416f835682df02d45ad8165000a0aac15b89f10ed2187c4e3896308ae011c4d889bf13a627a41d587651256010c3f38993137626dc4c88919001621542f58a8d153221744e78a7914921e6c5408b090eda2b7c0bc80510421059605a80f70ee61f64180876c81ef2c243b689f1008602d407b876102ca1dcc10c816e82cb29e400282ab0ed200ac3b9821916b6185c30f89c712c6115c02389b1137e274c4f483ab0eca24ac3f38993137626dc4c88919001621542f582b7151a2a6442e89cf14921e6c2b58a81152a2b6c375886910de15fc1c5876f043a2e3c12b873f049a0b6c16a85fb15922b4c5768b0113ee26bc5dc846716c2019c57e8839050a206c3038609071e12dc47a81db15d102d605a876f0caa012c0b280490ed905963b08025093102d64f88765000a24ac4b1877315de1f9c4c989c708ae011c4e089d3123a0eac3b489b1137626dc4c889190e3605dc5c78165038a29e4540882b00161eec2f58a9b10ba1e6c0258bb9055223b43b18b090eda1f6430f808f02ea2b3c02b80550ec2235c58789c3154210341d8838f162209b4334837915be19dc29b80b512ed07163b2800505760a943ec848c82cb1db40bb8b8f0e361d94002892b12c62bbc3f38993009620cc2b58b5b04061d845dc816500961c6c0bb8bb90ed200145c7883304061d844f887651256258c57787e71326271c22b80471382274c48e83ab136226ec4db89911232002c3dd85eb151a2a6442e856b155e1e6c56e8763161e0ec41c78a8304da2b7c3b08b5b16122db43b2808f13c20ed40e24165854e0ec4136816500a223b2153c76d00a21d8a0b2c9f10ed226c44dd89b7132229e454088d70ec2271c4b18457008e27044e9891d0756246400587bb0bd62a3454c885d155e1e6c5848b6d0eca0a9c0b2838f16fe2e0432786b10d5e1072136c5e30bca1cfc2b388d2840701243b6419f90222952059caaf0f35) (ReplayFast.packedGroup 6 0x190c47c80a2891b0cec50643118ed21dbc16a876b0ec20e2c28b82db0eca1bf414c84b106221d44249448b87161c4a231c9770ece1d8446b840d14e5116e40185a488b3270c1bc819908af049c45c444f85de1d4a21ec2ef0f1d10ee3a087cc80b3012402c88b283371d84459851f07161fbc0cd41778eca0d042dc411182220abc0bb42838cc20a0a21cc3950c3a18521f3c8990782121c1f3442d8ece02fc3ca80c088531c3c1ae86e6884b037c3b489b10fe1108638788a0883f1d04224892688371da44d8841a83070e140c1441b938e187c53841838ed2017c0c1872d0e061552208c15501ed101616d872887f31dcc22883d087eb1da41c2898087e7172c2df43ef8b962452197c76f086a1bdc197417982f202d43b243e980ce0f963d28afc87b7162424d43d18ee617541624083889a020c27043bb8e820bbc40943b38ec20ecc45943b986fe0c6216cc2d90b550ede105830e81e30b94078403785e600da1d1c09112a90a9e02982a6865725c4327876483f714f44c4804708ae258c4b087b51315064e0fd87688057064c015424f884a093a110c5e704410a5e2f3829680fb01f43b442e18e620caa136c11705c10236046826c854b195c15240b5829a02d21c1c5e507050e4e37f876e871f22a43b7437390361dca141c5e305050d6e3b9878d057d0d5e29884ca80df0034037434b81be042a00cc76d02aa153200bc019002e03321a4c46510110cde1ea81090d510cce3878ab4814302843b24323896e0b6c16043158e822082153c54b054d0c4e02a85ce860304a43b782db025610bc3b442ff844622da170c76508ba1bec17042fd8b960dca17dc2ff0b8507b60f981ed07010bd63b6820f03d50bb63b187d507420e4c201427b84f61da2112c8d900aa015c292822511190b862168978839b086c0ae81cc85bf1d542bf875d11bd0b663ee85a684f70e143a8426d8e1e09ea09fc26d0dc902e605b87b30171020609f8080816302c407d42c38ee60644586408b81160f6433d803301a206ba15cc0510ed90aa637a87f8854f25d43b3876512c2128c56842a58a92159214fc61309fa296a14ec71710250a5e1108990850b2bfc033427d80ea10d405442738a56249a137c2e106260e82136c8170dc509ae3b982ef0e661e420e2c1c50bb6116a082c109020a0f4201dc4b3007505be3b3808f02dd02c6425876712ee25fc058425f9376275448e42578ed2147c553425386b60ed43b0424f86ba0cca120c209005f050c017422794ca1dba110c053109625fc4c989bd0ca21ba43b442198c6e2162108c5cb140107ee33388ca83bf29e414240d3845a077a068c1fb12e503364c4898b01a61d94251876701a20332101c57f0e1e07e62b386490b6d076e14b82d8839b0a444b7417982f205743b6416582ca1dba0e2c9090bba116a0bcc1790ee5066e3b0863706820f3a0c7ca31049505e656781790ec20ecc459876882f31d8c028876c82ef083c1768840816f045405b4159831e05620bac79710cd05be1c080be823312b425783a081c30464070410d821a23a20b2c7310ede1c1451541378c6e0d043b840f7813a0a1a066c0cd073d02de226848f016d02c60588721132503c6175877c81c30bac10a40b5852a117a058c7e7132624bc35e404586962dfa021c9b113761ad43b4403593ca15e2015cae106f1009e34c87f70d2900162bf802b0852009c37e870f008600145668035056e038433187230162009c38784290dfa010c5668005006a0adc01580e10bca198421286e50e8e1d24331872310221db43b4804509621cfc295839b11320eec1d18349112e0f041d0867f0d160b0a022c0450ec502c60f48768806b1c3c2148027008600ac01a80b50ede1c3c37e8acd0bca1f7c2f18179102202c43b680450ec102d63b28027053200ac01a85e50e1e10a437e8043159a1da425880f10e1e010c0158035016a1da2078c76103d218dc28b838b05fa28dc3ff85f30b5502d63b6816f008a1d8a01ac7730eda064401a404b8e3e214201ac765004e1dcc10c87690e1e010c25884290e360bbc37e802b0eda2b3433282530e520b6c468827c805715fc0258773085200ac01386fd0e1e010c3b28acd0caa1dbc14c88b50ed21f643b1852b0962226401a876103d2124c3e5829d0f09012e2bf80270e1e010c3b9842900561f6437e8acd0cca02d41778729057e12dc3b480f700960c043b6404b81e204dc16d832304e6227432587610096069424941378fbe294c0f440f18e1e2b343b4876d01e21f7c02481e881ef1c3c0218429004e1bf40158acd0ee61f6433280b505de1ca416d82bf096e1da409b8765004e1dbc14c870f00861dcc214802b0fb21bf45668665016a0bbc394876d05b60afc25b8769000a09cc07880f709e213cc24980450ec104de09b8165008a1db20b2c76103d2174209bc7690e1e1d8c295813681ef05dc26740f18ed21c3c07840b5885200ac38780270dfa010c566877317721f643b2800512562db432a876f053202d4024876c816b2a342b58a7912c6115c023800b11ae014c3f3899313821eec4e389d3123a1e8c43087610c6e2b343318323130e2c243b68655171e1da44d8861f096207a4458884313761f2c4db829d01e215e410680b50e3e23bc54c8aaf042214a444b8785108d03c625887630a5605d2058c4250ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x11c4df4483808e2702005c04700150cae195880488b30cac406437d865626f2029c0530fcd0c46029884a80c301843f3401d828e0072015c0130055071e11881c70ee508861be8760803f007c3b2414d829a0c420a7c14f08b1064e110819288af1db44af8772889714943b643e587ca1daa0bcc15d02f1107e241877281c30aec07041498292115a1c4c18908950cce0c8876c86271954199420d841a115214dc2f3083d0a0e1ca838884db0c4c3b041fd83fa0a6a06ac5850505023606a808c81d703ac1364383896a0e0a0cac11d03290fde1fb8202886301243b6401d803a10c424444858756121224cc7150931047e2c5811e86ab0184425411f86aa047a1d1c22d074514164e3861f0a851356279805c87cf1fa41f344cf956e21fa25fc70f1115122e33386a688c71d643bf870b0b8102e63b38115089a02e220dc8391425102e332847e87eb15b43b343e58e6212fa1e7c84d0ee50f2e565876b10720f9211dc23b0b6d0e261c484f30c3a0eb21bec33f0a8a0f3a187c4b10a562262162c92b0ecd0866391821881c71dcc0c882c4801b005400680110ee61f4c071404d95b601345368830856b0ad4187413d826204f2108c63704210dde34e83ca86c71c1447e435b82aa0a1a060c21703d502fe3b380c10e3202fa196c14d013a0c42189c7e307ad0a963b0840b0a3a122a0fdc74106b506560f3850482f3160c154413f8ece25d4251855481bb1bd42a487c48163161415240438eda010c06e871100461dbc18980fd0ee606442da84e0808716ac06e80230ede0cb43528b6d16b201f456f80fd077e25dc0fd800b0eda2c24024805111ae1d8c476865500a6118c05889bd138215c43dd813f0f4a26640c28a790dea1e8c5dc874d09aa010c16d8769083615e42d385170962246412683f510322b2c1be84cf032904fe18985b30ed603f4011876f01ba1fec3b3876d0caa01443b180490b560c4c1df86f50aa6089c54f83930d3e0934285850d0a361454376813f06ee05e43bf836305b116be16d874c8b571d84024876c854f0a9c40640dd8ee616ac11b82390a4a1db203dc07b01b916ae01187570edd0376179818901b9169e3b7854f14b909363b0876f0c6e154c453824d119e0e82196c5a70b5508c600a800f0ee608c419645ab81fa1dcc2d5823306e61db22d5c5250ed9169e2d382310ee5169e3b680fd06e50a6e083829b05a5167e42e885f14da2a6207dc59f11da018407d80fd0849167e028876c8b3700e447888968b230e5c3e5419986f20664490456d8e2e28622b2c0530f7d1576278881f0ab914f629e876a8abf1d542aec75d1275155e0c685568ab71dbc2a786a1095d116e10885cb067e116a212c9f1084a26422aac97f132512be257876e82a7054c33c454d94521dba071c77301c6120a2a5c341128d151e3b982ef043a0b222a1c9d313d114f63b982ef03121e4229bc773031209aa294ca8d0ad62b92290c7730312259a28cc77303220afc22487410caa1c4434b44a7887e1c34253849c86270c4c3b080490ed90c4e01183bf0a3214a429b876d00a20c4c3a087630a5614843b745378ee606443b6452980461dbc3ab45218caa1c3c01f45198ee603f428c8233046214943b6451986e61db2288c15d03d1143e388869a89fb243427dc895004d10f621e877289c31dcc15f8449077513663b982ef06b513563b988fb0f8e0d6a268c76f0caa22541d0854f14a1133e0ae8b8e80f701ec061842c899715fc44d402b824a00aa1f9c6a107e511fe241877287e71a8c4ab422b869e0fca03ec22b01fa01f41b9876c8883152416c437d8ec21d8c1d08209088103ce079876480fb008c3b7865506fa01f42af80270e1d01f603e876c86fb008c3b786a100fa1db211dc23b0b8101f603e804900a20df43b044418aee259203ec07d0ec601443b6427388821a8c32a869280fb01f41cd873f088209cc3b4407d80fa1d84024876c85e31d941a0847e80fb008c3b784cb03ce047411580fd05e204cc3b589a300f9132e35186550ace1c3c39f869885e3008c3b784330ed104ce3b982f106b504860908132892300b42268491134d0e1e32488f480bb0e1c02e44b3889a10b2257c5df0fe619c2247c435091111d623a857284571db402b805504561f4c3b9422b80461dbc3ab402380461dcc114822b0a4a1db2240c3850631113e382843512f102ee2cd8772803f1d9c06384fb003e02ea225c2d5089d0ece00d84ad135a0332011c0230ed603f43b982d50e990c1616a818906090c4614782b3050d0c1617982ca848704bc2994159825205620f4c20901b5048e2b1875f0eed008e011876300a21db207fc28f004a0a1a079c34109010286091813280bb101c30e856c8047008c3b680fd14c5008e3b680fd00461d0441f40238ee629d43b087690716145c07f80fd077e03cc011805d0e9a0b6c1d987ff062201d43d340238a5629d43b084af0eda1da4258851707160c1447080ff01fa0efc07980a100e219dc226844b004502862958a750ec21dcc3b687690a2e0e2c07e83bf01e6149400083b303d2190c1bd83970e9a20fc16d841f0ffe1d9c03a82430141008e3b0838b0a2e18dc1d981e9091e161c011837b0dfa151c4608a670e9a0b6c281424384860c42257ca750ec21d9428c83bf11f229d43b0838b0ed1126e10481ea891f) (q (ReplayFast.packedGroup 6 0x1a6e028876c8d27235c3b0876311da1a4a2cfc8d70b3e1d8234ccb5b0ede1dac564832915a6121c573886f096227dc25e8a5f093e21e4328caf315ea249422286310ca20f3234bc87f110627422f8cb610a2e1a3422283cd0d4a17c2329cb6d0ca5114e3078ad285db0ed417641d783ae114a09bc5530e0a04da34ac6fb026d1a4e206853e8d1f2d8c28b4599970e1a92183c7630ece1c54183859883ab2a340ea468d89ea1a92345c41d08b11a1e20383188cff015402b86908303127c1428925030220da321c76708921c5c1ac852d0eb504fe188813e877f15bc36040c98c920efa01bc0c70186032406280368bb721a424f886f16c221e45b98b890bb512ce52f8369971e190a15dc3a914760da42ce84b2845708ac1f3889a842b0aec10a467d88ca293a33dc369112919e61958a46842b044c10a45558aaa014a33bc43d0c9e19c65c7883c8cd32e1c36445cd85aa1732293c5270a621dfa033c86f00cd199e364864e8cc7056c45b464f8862193a329ca5f0d4a194a07bc2a301ed195e278867c8a3715ac28d460d888a127c306464b8dae1b3c34741e5970e2e0c218864b0799078e0f181e50ef9194e43a86428c1b2c1430644bd96b612f22aac7210aa919461cf899b1369176e22285da8c9f0e7c1e6406180c21c8404f464b8d920e7a25ecb61097914ee433890710de14ea321c4450c1b2e1c2edc5db079917c64da839e8bb720f41cf44bd96b61dbc25e8937107a0e7c1e6877b0b6b21e427a877516d9162e5b084bc8aaf2a342b58860878f1e6457f83c68a572bf43d44529931e21da28bc98f16f113d64d78876897b26bc5bc44b195da2c0a243caeb10d511d65758b028017002c42a446780161eea222cbb910f910c65dc8848873f2ee4431406f922e0e7a015c06f0ee500760f3801c802b0054015424384861daa210c0510ed910462ab8772876701841d9440f831216d20c5c5f10ee505460c5815086ab0d543b1437d881e1d8a195c2ab06550ca628b85be8557014c1be421b84360aac208423b84760ca41d0409f813e264a1e5c7e50b150f0653c8528877f0fbc47f424f8b96093a1dcc64908890c3e39c84f4806b271c30f803480cf2d6c3b78bb915aa2bb458089f7135e119c5b08067079614845644023804618343b98237047214943b6424f8ede22542ed8754804715fc21886430eda1dcc0c888fb0c1a010c25e802301fa0afc3a084b10a560f04243843d0b5e0c3c1df87610caa11d4210870f11761f54166833f0772158c1274643916a1d8a320c76b025222340da81b2871311441c44411851e104225ec0230edd09e65b68adf097a20dc0338b6116e624dc41e877b079a1e2435c8b8311022dfc5c0827910fd012e53c8a8d0ad6012a294ca810a5118760eb887e8c331cdc234461592ee175a309c9b1031d141e3b78731153e225428345bb95be16ea308c76d03ea07aa2ddc8850a122baa2b6cadf10d6219c57587a515921702284c51b0b7615b20cac9db13ba065428488bc8c1b1d5c011876e84f31ac413c899c8b7f2a34438860c873f16fc2de82170f85007e00f839e8c1f2a0c54a893883ab15ac4f94037806e07540e9419593ba06544ed460d8ad6213a305ca790f9219a42b645d18ba2019a304c76b15961e9452c45c3821229ba29dc9f7177221ea1bbc7070dde0dda288c2ab045a0c2a280c70f0a010b9e17382ca861702442ea42ff8eca258425685c280df00f4037418f897616aa0bdc5110ed901360268ad282e704740a388ac80db159c3878699061614ea018c15d05fd00863b7876b05aa0a6409781f10af200c40a5818f02f601b40108172833f1dac31b8131033e256a22fc15d08bd0d9e38783668c0f04c409782d88bf72b6c2b645c78c6a171c2d2415182a22242018c12f05aa00c228bc8710a2d170654085c087672b141d9837c8bf32b1425d4159845205622f8c2ef043a1ca22e0c50d0b81179e2b180268af70c742bd40f38eca10d407945dd8ee60bbc11687288bb710cc1de45798ed604bc16a81b2855b0dfc02f41af8ed604bc16a81ae82fb05f415683a086ab0d54207c9750ece23b43b088d7081a1f942074517909e24a42bc43b98a2e0ee22dac2e5059e1e420e4c5051366097a0a6c2230299070e0e187c7039115ee3b786570af514f616d87310a7916860b185a0883703440f885f883071da44a581828797106c1e544e785b60f4205cc4e7139a02e4272440f958a262c4c4876311da103c2da45d5852a0d6a2e8cadf097900be177802e8b9f02cc2dd8542827f014c09f89628b87215c55f435592ea0d522e0c84f0af216ee5368a948b73057415980f685871dcc17982c28b6b2b144b5837c8b67088c143442380ea10d43b782d5084503ce3b2870501e5014e02989930d7a1edc2b245ab8ed2187c523459f8ec623b420687e48b17296c0eccabf0e4211620e9c59d03a607641c041778a3e05da1a1c76907161cc412b406d8686063c0364035939e00d2030c06113261af43db885686ab0d544bf86bd027e258c42b45858b0a1daa162c37d158a258c25182c512c116162a98731033e04d2242c00b09061eec282848480f701ec3b3455d89e6157228cc3730a31027e1aa809e8af32ac436a456d95621baa2a1cab10f35146e55786ea8a2b24642cf450d92322a6a285c71f0b3d122638f8a9a808f) (ReplayFast.packedGroup 6 0x6ae3b481ab0ad62a344f88a7911ae0c443b0876f026e258c029848308ce178443081c90756295c05986370afe231c39886f50aa60e3c31388670caa22b43528b6d00d21714478838b16b2229c20383910bee0eb458486bf10de26c42f6887513762b2423b804b078219720d5c0510ec505e61c180c682cb1dbc3b087310716287a014c76900461db40bc82cf0ed200a4531876502c906763b785530e621d8431b838b0dea195406a855b0a9a0e3c2178685067e0cec10c88ba82f30b3c014876d05861dbc2a9819105e60afc33280510ec6038c16d82090ec218dc3b4838b07a61bd40ce822702ba1d9c0bc852d04a607ac1528965035622ec1c985a711e20f944538391121a18ac260836b09d9073611b852482bb154c02887630ec218dc3b4838b104a04241da88a704422252035c7690eca1d841da88b28087025c14880250b6500a601482cf00861db40ae876f0ec218dc3b4838b00d60ed43b0406b91661d940188097039a0a443b385b31446009409887670892088c1488711012e1db441f88b50e9a15f414d876309ae09141cb8887066e0f7c50d4043808601ac3b6805104b1010e16781e100d62e3c014804304b729e44e388d706221da430f800b1166258c029848303921e8c3b28767125625dc2b28ac5006a142c30b8b090eda2d6c3b7876113e211dc0288a810ec623b43e7850d0b9e10343e4860b10d2096c437867f15922b4c3dc85db13621b1441c425b8eda08741b9401b920a240c00d8417060509663b4876304a907861da876080d71db40c880290ede1f3417782cf171e1da412c88b30eca07843a08a230536282438884490ec21d8c47983970f9624c4443806a83c31da401181e0842721bc1094259876a1d82109cadf0d5107864e388d706221da430f800b14f227c42f0876d03221dbc3e682ef15be2c245ad87610ece25dc49580510aaa1d8c2cf8483039226c4206819b158a0eac11d896308ee142c52d869315021f2456a850d0b9e14242dd8ae70ada17a42ed4029859e1da401481e10eda1d8431b8191087a084c3b68029059e1da40f088b30eca154c39887610c6e0e2c02880310dea1d8c17b854d071e109c078850309a21954453862f072213cc31583930982149c44b42138ece112415c8a230ec6259402a80570cb21d0414d87110dea28ec1cb885b06761d0c109846e818f154c39887610c6e0e2c37a82e7018e19cc467842f0e96161c3018a0d06761c8a0f0c3b50ec100a6014857f0dcd00a63b083b514f2271c46b83110ed2187c005876712ee155424181c90f460b3c3b68b8f1612154c39887610c6e0e2c45982e70eca258c4958565158a00d4285845f15be008c4f8808f08ee014454087cf0a1a182c2e787c90b7600a453c87690ece0b3c45987651256235c18889770aaa258c2b28ac508be008c4f884771502271c3b680510f9e1f2430f800b090607243d180350a1614342e7860b15be2e3c37187a516da1a9420f40299592140c5698ae70d4a1954170819104b20dcc177825b071a00a40f042e196da183431386a305c1117e3b482cf0ec218dc2a982e70eda1614028876308be19fc3b6445f89aa13fa20fc9f11612241c3068ae715aa26c434942cf859e1db2173c761067e151413642d390de2b4c32986c113ed04463be86ab03e6041c169410b812e042c088818d00aa015c3e982cb0d710b3e22f86e50d16107a165c2cf05cd08563b287610daa113a078c18d041205740f581f30d1616e41038043013a233414680f1042a0b2c16786b888bb1d9422e844e82ef05dc3b2445f8dca1dac3b4845f08d601443b1445f8ed61b941de845f0ecd11ae0c682090ec205ec3c5876f02ba1a2c1298519057e259444a87411475117e0488043119a05740c682070d16103c15f82eb08bd0ef63b0878b0ede1da43b28435089e063436b86af05820b6c1a386c904ad0bd60c6815d040e18fc35782f505820b3c22f40f38eca1bec3b083410a3e03ac161863b08fe1dbc16d866501e610d419783bd08d60d1c3bc8051076a0dec3b1837f111d057e104896111ae25dc2b287670ed61e9456589f114f20c44029848308ce17840e483ab0a161e5c43387690ec21d9428f818901e601443b188ed0daa0ecc2bb84771612015433f85c102be2d64483886f13ee194c177802a88331d844798281072e259444c84188dcf0aa432a46e58eda1dac372867f0edd1b9632a857f0e1e2442371c18905de00ac11885248dc30e841c2874e889f113c3b246d58ec20d044a980dd0d930dfc22e43e990720fa2360c7a50f711af63d288688d6b25a43b5465d920e27dc569865b94be2b9c5c3849f0d6a199a246c6a314f900a60148766818f18dc32d865d06f6161c24640bd89a62aa2014c0c7005202f235cc15d040e117e355845e86ab1d843b1840d11da235c4dd806106a91ad65b086408d672d845c386410ccd1abe3b6823704721492345c23704721492306c9f710d21adc43a860c8c832db4352893287e71a7434f852707e5033e1bd835d019d08ee46b88ed0b3e0762036c06d07320d7411d42438c8214920dcc76b048606e435342ff92c2235c3b082ff0d151aa656985bb15ce176a17ec40905f919462048af085fb0d3c17e45db96da2d6c3b789f714be21e432885da8d4f07c455d461d84ea18720c3c76d00ae061a350c04708cd))) (q (ReplayFast.packedGroup 6 0x1d9c3b489f114f2187c51180bd148e024a0e7c53b0f2e02cc56584890c6e231c21b8a8082131d8c3b087d50ede002c11f876881272b2c2e0407b94f2235c1888003027e120c233837d0ae21e8c4f883ab0a161d8c3b383590ec223cc387876d00161da41fa8a2308921b44049822b107e0a6c50e83970ac6073a001c2190e1e2db43b6819116121d843b1840d11da2b7c2bf8b8f13e21da453c88d70622023c030848308ce178410982c3021e2094179840b0ede2d6408483b505ae0c244d886f50d4a05cc12f855b0faa067c1d5824d06320b64285876b15960e141bf85490f4a1e5c45688a307ba14ec001807b0095084e4f88a7911ae0c4447687610ec61034030848308ce178404782190eda2c245c787690a0a0eac285822b04260ed43b04213848a19fc5ad89f114f2235c18888ed0ec21d8c20680610906119c2f085050756142c30f89c70ed62b240cd879712c626c4155845908ee296c54085c10ada1f242868212848b002c2be870f0ec61da43b0865500ee12343ea867f047f1d843b5838b0c6e01a405e8aa907ca0c641b8862f129508ae10c870f16da2c243b08763081a23b456f857f171e27c43b48a7911ae1dbc5ac86550d4a01dc1da82210ed62b2c3d287970a76170423b809905560e744b142218ede195437a87690ec218dc39888c709fe11ec12684c1017508663b6823106e608cc292415d8ede1bd4398815c83e7241c4fb8b5910ce21bc3b78a4316c2145c34688db0ced01ae035815f0cfe1dba0afcadf171e1da43b0817702bd076e0f9810703b507ee0c784a304d2258c33c415d8c6e154c50688c508f6089c16c833b06be05720fcc0c10bfa06a438e41e191ae1d845698ad51596077c09b8a5b12c611620ebc11b034a0bb20d5c39509e627320cfc7610b8a1d543ea848082f30cfc17e40d58ec619243aa855f05b21f742a788fd0faa0d3c1da840281771d8420380ba80f31d94075807881771d841c28899022a23dc08040b98e2e159c405843f0cca07ec14e40998ece235c18889770aaa26c44dd400b8ed2008c00540359362097a014c9b10975002e3b6802900161d943b480990f1601643b5402980161d9404c857f0df600a4005876500b21da2014c76b14ce1994520400b8eda00d401487610ed20264005856704461c3c2bf878b00a21dac3b1819b03f229dc166802d01371dac3a682c303220b6c21d819f0736207c00280b901aa0a0201ac76d0ed200a404c800b044615fc01a871502f202ec3b582c3107e288c02884490e82249c3b086370ec628ec1cb88f30f96180426285630502026c11583eb12c9060e5b685d116c224dc5b9866717061874440417984460dcc3b64035806a01443b640358ec2026400580970052088c3b3803516da02ec5648a8d0ad627c453c88d7062226c435085e110c21e5c56f804712ee155412f83ab0096121c52b89bb119a24ac3b5874d05a21da40bc8b5b0ec623b42cf840d03361db44b182c3107e184c24589c705d62a041e081df0c3e16ec56985e910e62b9c52f83c710f22d8449b8b730cce2e0c440827503ad00d611183730ed9002e3b68099006a026441f87410586002c3b0876902f2014406a87690ec20f4c01485670e1e15fc5c78763101e02341dc864907360d5c12d828107da12e201ac67f0ed5002e04c867f0ed202643b0817900a200a4546856b13e229e43b480990586187c46b8311138e002c2f0886115921e5c3b5883f05de2db456f8b8f0ec21d8c476840d0336258c02982ab0906072423b803507822c2434c417982ca025c148876d026b1bd4111857f02f21e2c3b581350caa1c3c1c586370e62154c09b8a0d0fb2231c1fe834505820afc12487410aba028c3d781090f3a1324140866d0bcd05e610e837281331db404c87610ede1d9409b876b077a0592069cadf0f4a08fa064c05106a9026604c876b031a1dbc064816511f6003411b852481931dbc37a80290afe1da43b080d3019205e404c876b031a10f2064c5010caa1c3c2b3855b0d461a7c0288763073602341ab82cd0faa032440f838503060eb41408605016105e63b781658afe12fa069c17901321dac0c680d3087a01443b0840d0ede00a418986a516da2b2c546856b13e229e44e388d706221da430f800b0bc221843cb876b0f4a2b7c4338b5911da0594232896300a60aac24181c908ee00d454083c114ae16ec56985e915ce21d432f8a5f170e199c3208b611612290a0bcc0510ec505964768761081a1dbc3528b6d15962a342b58a79138e235c188861f0016178443087970ed61e944338b590ece25dc49580610b3e120c0e48ac5075611dc02583c1120e2b4c2f48ae710ea197c52f8b870cce19045b08b091485034e04c8acb00522a342b589f114f2271c46b83110ed2187c00585e110c21e5c3b587a515be219c3b7857f16b22e3c373876712ee24ac02885550b3e120c0e48ac5075611dc02583c1120e2b4c2f48ae70cbe194c1b980d30e1d05762a98731085e10cc10c83a0813302643b7857f0ed21cc40c888fb0cca089c0ae87670552003411b85fc81331d8431b876f00d217142a986f507fa15fc4638a0d0ed202641ed828102ca0f140bc40998ede1d8431b80290afe283437a85530ed21cc456f809904620dcc119852481330c4c2a6838f01320be40d58109078a1e8408081150179) (q (ReplayFast.packedGroup 6 0x18f431a83b50a4a000422e837f07b2017c30d890911aa1f52005c0410ee6000c07280e701be1da400582230cc61d9c12a869b0ec5002e02087730016000c3b680510ec6037c3b4825480171dcc00180e50eda002c11b852480171dcc00180e501ce056c04b876f0ece1bd402080df0eda1dac0288763073606341038769096e1d842dc8293051a026c1bc81210e7e19542ad805b0faa020c005863d0c6a15dc1da80f5042e0ffc27c8401046a12441bb830f0a4d002e3b08003096e1da406f809707361d9c07280e702b6048439f876f0dea19542ad8083067e042c3b786550006037c39f80e501ce056c3b382b30dea1da425b87610b5204c400584af01721a0c33d410b817215cc22386df0c9604f42d1408380b623c41d08a150575002e0988767073610bc180812b0e52080439682e905c604340b7844d010628e427285310dbe002a04dc0570ed901063b9800301ca039c3b581870ec205ec3b4876f02161dbc3b9876b0312000c3b0817b0ed2037c07280e702b612dc04b876d013608241da80f500ae14943b1868b03d6156409c812112ca1bd402081a10e82070c01c805b0caa156c47883a1139a0aec3b3410b842a026c3b1410995be1e9448340f391ae1d843b188ed081a1162078c9770ece1d843b1840d047503ae56f860880631dac565803081bb0fa42c5401b91ae1d840fd801b031d035615589ce81931d84206861f138e2b7c53c88d7148617440cd89630d8900ae01588fc817b00ac51782bc8007000c3b9409f8ca21d8a014c09f158a27c42d5829712c224ac014402b80561d8205dc385080e23aa05cc761067e259406e85f68163112438b849c80071da40118002813701443b6402b870a1a1a005c1c505b1000e001800b00561da43b2876d0f1601643b54093853620fa005c02b0ed21d84001800b0ede1b74227407980aa1f4a018c6bd05a500ae3b680510ec6000c00586dd07ea000c3b6802b0f162b2453c88d706221d8c3b4876b0336258c029848308ce23b43b0840d055615c43d189f10756142c3cb8063012e0a4409a8b5b0446002c36e83b10db600c449588cd151a012c52b80790c92080c47a802d013501e63b6878b1592088c5848a7915be298c41f83730e9a184c24389c705d62db44d882d115020f04437861f03b216ec52d89f703be297c41b8879030500ae00580030dba02c43b787630016000c36e8761076215ac36686d30db61b0c584876d012e27c43b4892b119a00ac4d880c900f21924049855b0ace02e408582f508b61cfc13984fb05da02ec2d88441050102e63b786a50ace2db453c88d7062223b43b08763081a018424184670bc2097c1d5850b0ed2002c36d86d302ba2b2c3cb864916b21b340ee83ef009623d44bb81950d7a167c43784bb10ea291c1e08ad30d8227dc52f8b870cce19045b083e903be122c4b1851f0e7e09cc1da819e80571d8c0018097005502c63b183f481271db40c6843c80f327c453c88d7062223b43b08763081a018424184670bc2000c3b689b104be0eac28580c9031a2d643b78b090ed22b7c21e87a501e22db454686a514ae02cc433886f10ea01e400681cd08fd01e63b786a516da2b7c5ac87610ec610344768a79138e11dc30f8a81078216ec0f089f70cb500ae3b7800300161b4c36d86c30eda1da43b0876b0aa61cc452e83b500ae015411087d308fd000e00180510ed9000e00187650ed21d8c0cd876b0eda19fc3b1802b00061d943b4819b0ed61db43b086fb0afe0d042e3851f01d6002c3b7844f042a10d436886cb01261d943b78435031a147c1e884e7068e1ffc1bf80788127159c29c875f0faa18f43b186490afe0e6c28080d507e60e1427983ad0bee18142b0406b8ec20d0428f854b0dc100ae584876d00061d943b4876303362b2c4f88a7911ae0c444b080530906119c2f0876100c623b41d985710756142c3cb876b171e2b7c07987a508ee219c2e0890713ee1adc015852116da01ac1e08ad314862b9c25e86a50c1900ae00187650ed21d8c0cd876b0f4a2b7c4f888d70622258402984830ec2018c47683b30ae20eac53c8acb0eda03cc23b85c1120e119c2f0850b0f2e219c58489f70d6e06345c7876f16b2057c32983c103e5000e00180510ed9000e00187610162000c04989f111ae0c4447687610ec610340308483125600ac584876d101e02642b883ab0cfe27c453c88d7062223b43b08763081a018424184670bc2142c40789770ed2187c5c7876b1592161430b819b0f2e2d6c4b189b114c60a5c24589c7150217043e4869310d22b4c41c886f0f72176a058c80f0ecd024e015876d043a0dca015c76d00061d8c324857f0ed21d843b786f50b0a063438785670caa156c015876706b2144c17680b909ce05ca015c7610ede1c3c419876900061bd432a855b0eda024c3b787690ec216140c682ef046200ac29240938caa1c3c37a87630c9215fc544873f07362a9406a87d5070a075c27983ad0c0a02c41d382fa80f71ccc26c4003916a1d843b1840d11da2b7c2bf856b171e27c43b48a7911ae0c443b68b09032208645b6870f00061d9c09f837d090615c423387a30756142c03d82c305e6102c3b78b5905ae0e7437a86a502e6258c2ad8093076a1d82049c1090f4a26c419581cf11da235c3b08763081a0cac4f88311027e120c1be85710756) (ReplayFast.packedGroup 6 0x1da4001877301be235c18889b1008e14141d58a5706aa11dc54083c10b7615ac35085e110c202cc2b687610ec61034476857f15be187c4e380e501ce12dc04b801d033601a44b1876f16b603cc14885e914b6077c439876d161206440b185d10b662d840128517126e04c42da86670422005c001877300161da406f89f113620d5423b83c114f22a3446b8311008e14141d58a57150216ec56f861f138e03cc52d81df10e615ac35085e110c202cc2b685e9161217445b085170b6a24dc33380e701ca1db40b181910ec21d8c20688ed0eea16845c1876712ea220c02c852f0bad005e5b6888116e62e0c3cf882700b2005c30a401d94f2002c54689f10ed2000c3b980df11ae0c444d880470a0a0eac52b835508ee2a041e085bb0ad61a842f08861016615b43b18adf0c3e271c07280e70ed62b2c56980d30d6e020c53c800b151a27c43b480030ee6037c46b83111362011c28283ab14ae0d5423b8a81078216ec2b586a10bc22184059856d0ed62b2c56980d30d6e1d8c56f861f138e039407386a500d62db443a876d1612058c5218b05170e199c320801d16c5020e3b78b5b0a422db452f88790eda2c240b18a4316c224dc3338881003b03ac0ef8a5b01e203cc00e896280d7195437a86a514f2002c54689f10ed2000c3b980df11ae0c444d880470a0a0eac52b835508ee2a041e085bb0ad61a842f08861016615b43b58acb15a6034c35b87a503121c3c3b08763081a23b456f861f138e0394073822d0a42177429e8b5902e613d43b68b0902c6290c0fc8b610996145c1c28059170e095c3b389770cce258c49587ac80d31cc431b87630afe25645068aa900d206943ce8391017618ac2e48523078a130c317852680cf18fc12180da80b31d8c296839109a6115412940418eca1d9c49589770ec21d8c20688ed12c627c446b89b1091500763b487610a3e0d0437d84650afe007401880db12160ed40cf40318afe1bec3b083410ed216942e5806a803f0e4405d400b803e1da400587610eca0ed4459401f803e03f4001401f8006007c06f8772803f1da400f80310eda01443b182548063000c3b980e501ce007c01884490ed21d84005838b0c6e12dc388876d11ce064410483b500a2015c44f8a230a4a1d8c44c8139117e13fc4e1804100b21d0418a8199039621942cd405985ba164449340418312039c22889c302722232018c76d0ee60bbc00180e70286007c3b4876100160e2c31b84b711ce064410481cb038200e412988b503d6015c5118763034609ac44b88bf05b6232200fc003003e037c3b9402f81be1dca00fc76d13e21d9c46b831112ee155424181c90756000c3b9842514f22a0428684670bc2142c2e780410ed2187c4e38031171e24ac005801f0c2e0164005801f0c2e2c24001877313e21d9c46b831112ee155424181c90756109453c8a810a1a119c2f0850b0b9e26c402087690c3e271c0188b8f12561d84017805116b625dc3b48a790ec603c40cd8a5b12c61f24305869310d2019a02cc083000603943b4876100b21612041c05116b62c2400189b114f21d9c46b831112ee15542128a8101ca27c400587690ec603c40cd8a5b12c61f24305869310d22b5443787b90bb620e4564805982b21492017c0e50b0a087c292401f9612000c3b988e713e21d9c46b831112ee155424181c90756109453c8a810a1a119c2f0850b0b9e26c407280e700821da430f89c700622e3c047892b0ec2002c1c58637096e15b41048191116a094c3b188ed01e203d402c80ef00ae149445f840d14b6258c4e181590a7e1f2430580a115922b542e885bb107227dc35b80830ece0adc017882f003d020e5b68b0510f209e45ad86a50e622274313860c80831db43b4800b01062c243b080030ed2002c018877314f21d9c46b831112ee15542128a8113e2120c0e483ab0a1a187c4d889c712561dbc1a189630aca2afc52d87c908ce178428585cf0081020e0288763033901065ac8b8f0ada16ec45a886f13ee1d8c47680c900b500c6018800301be1dca018c7670566023c001877301ce03940ad80410ee600c43b68761000612dc3b4800b0ee60e2c3b78731113a020c34d876307360ed42ff80c68107002c2a987690e621d8431b819105de17741c681a70d6a2aa2020c2910b6500c6018800b0ed2067415c876280631dbc5ac86a516da27c43b388d7062225dc2aa848303920eac001842514f22a0428684670bc2142c2e7856d0ed2187c4d889c712561d84005834312c6159455f8a5b0f9216ec2f4887516120ae44fb876311da297c06486b28017002c07e800280170104005876900061dcc06f80e50ed61d843b188f30a5a1db447383b50a4a07a400081590ede1bd432a83fb0ab61062005c0410eda1d9c4f8876900061dcc06f88d7062226c40238505075629e456589770aaa10942e08a810c3e271c0788a5b0f921a842f0850b0f2e002c5c7809b0ed62c243b78b59010600c204dc7730ed6000c07281590a49020e473818d01ca039c02b85250e6604ec1048537035207aa02fc76b02121af45658ad301a61adc56f8ae70f4a290c25e805b16b2151c3528b6d0c19016e2f884bc808301443b6400b80161dcc3b5804100b61dbc00180e501ce061a02dc7650e0a1d843b4844f0a3e0d0400180e5096e1b7c36786dd0eda1a6c3b1821506ae)))) (q (q (ReplayFast.packedGroup 6 0x26e2b5809a809b0134573847513ee297c06380bb079a030c5c181811245004e43a80c5002503ee08982e9041e0ad2078c1330466149202fc769070a00ac25b805e8027213c00940eb90ea12ca06dc76d1422115a009c907017e27dc1e68a5f018e0e7a003c19309162a0c003400f801e004c2ec40d38622155409f40cf971219c2064cb870861031e5c38670818b2a0c28640c3971e20b205fcb8f088902ee5c7884481731e5c24340b38166219a05bc54310d102b6155857081432b142b8409b95b62b5204cc44303a9022e0dc876c810f1f2c06740858b9a1dca015c02b0ed1020e353876c80e707641534015801e0052035c40f0ee501a654688d7062223b43b08763081a011c24189770fca0b142b889f1075621c42df851b1596183c1a1804080cf17ac2ab4061845a0bbc0c4822f079d017e27387fe80bb1dac39884aa803726c446b896300a626ec3b2801b0ed1016e04b85d48053147c014404b80aa1db2023c061027d00b63b680030ec2160c2c483070d4d00a6250833d091d00763b389770051005e25b80c309ee01ca005c9c70c3e27ca001c00301fa1db4005876900061dcc06f857f003a047400b84b70e7e1c3c1f380510ec5007600b800b0afe01743b68003096e1da43b0804b0eca147c13d86fb0afe0d042e38017003a18dc14186950e5e1cac38084130be61dfc39e86470872159a00ec0030ee612dc3b48761070a012c3b2851f01be13cc33a807514f2002c54689f111ae0c444d880470a0a0eac52b896100a610941e08a810a1215ac35085e110c202cc00b827b05b60e540d2805f16b6007430f89c701ca1dac5658ad30e7e23740d584e50ece25dc58485670e1e016c2bf8223013a28942db802d016e09fc12581290a49016e5c7805b03be296c07982ff07ee23ba02ec755141623d2025c76d0016005c02587550afe289447a404b8ec21da400b804b09e6017445a87628097007402f80170ec2069420e8067171e002c4f8876900061dcc06f88d7062226c4023850507562b2c025876b16b615ac5468a790d4217844308a570166187c4e384b70e7e23740d5876712ee026423b83c115a601a4584805b07ee077c47783ca80d3002c2b58a8d13e229e446b831100061dcc4d886a10bc221843b480df008e14141d58a570166012c02f8b5b0c3e271c0788a5b03be2c2402d406780061dcc3b480df002e15fc07280e7096e1db404b829104461dac16a839509e60ea40c681db02c61cfc20a8a25050e23740d584e5010e04543b3844d0546159c05f80c50b3a078c09681b3010a07b202fc05f0ed2005c3b08585003a1bd42bf806700d201ac028876c80d71da43b08003096e1dcc06f802b0a46147400b8395003a03940738763101e02ec3b3876d0c42168428088990a621e1a034c06900a21db2034c00b0ed2000c3b980df002e1d8425b802b0a4614741ca857f0ec6192405d86210c4a159c0b2889906e2118a033c75505b219ac290850080bf00743b980170ec21da42c282d50dea15fc00184b70eca0d0428f84350eda00ac178818d0eaa0b7c1b182670c0e0b64045866f0786095a02dc6c113ee1af42f483e900b500763b7801700061da425b87610afe1bd400e8731015a124c13d83c9050500763b7805f003a1d9202fc8b50eda005c00587730ec21da43b78585000628944f880df11ae0c444d880470a0a0eac565804b003a03ec1e08ad30d822c244fb856b151a29e435085e110c2295c05986bd16b217a44b1861f138e1d8c476880f081a1b143b3897707d224ac3cc8b610a2e1a342cc866700be046c0b0869680bf1bd42bf855f0fba23f4018c3b5013d00ae1c2891a803b1db402887610ed2147c3b68017144a0d0437a857f0ec60ed404f802a802f000c3b484b70ec2005c3b2851f003a00c430d865706fe1dac290805e8063005c3b287690062066c45a876280bf051c08e876506821bec3c1870f0cc2048a018c0030ee629e40058a8d13e21da406f88d7062226c402385050756295c00b896100a610941e08a810a1215ac35085e110c202cc02f80030ee600743b582d50312005c3b280e501ce1d84111876d116a058c3b180670061017e5c78b0900bd007653c800b151a27c43b480030ee6037c46b83111362011c28283ab14ae005c4b08053084a0f0454085bb0ad61a842f08861016615b43b087650a3e2b7c30f89c7096e1dbc5ac8177026e17a44bb876b159615940c487a515a62b9c069801d095a254435d8abf05b613d452d81df106e14ac5b08517170e199c3278641107a17745c7401d8ede1d8400b8765001604dc53c8a8d13e21da4001877301be235c18889b1008e14141d58a5712c2014c21283c1150214242b586a10bc221840598b09003a005c3b6800b0afe1dcc3b08765026e1dac0c487050ed2113c28f83410006039407386cf116a058c3b180310c7e03041da83ef005500765c7805e802f10840058adf0ad62a344f88a7911ae0c44001877313621a842f088610ed2037c02385050756295c059861f138e12dc3b0876306aa11dc54083c10ada16ec00b8b8f003a066c034896316b603cc2f48a5b03be21cc25e8b090ba1007600b8b8f001629e454689f10ed2000c3b980df11ae0c444d880470a0a0eac52b835508ee2a041e085090ad61a842f0886101662c2402f401780161c3c53c8a8d13e2) (q (ReplayFast.packedGroup 6 0x1d9c3b2892b11ae25dc06983110906258c2b280a108ce27c41d585eb0c3e00bc4e3898d148e14542df80b916122b74020803d15ce11d44fb86b7151a1d843b1840d11da1dbc5ac86a509ea02fc1e689b1073e014c085402f80261d9c3b2808f0eda043c0278057005e040408380370ee5013e3b98adf1592004c3b387651256235c4bb80d30622120c4b185650142119c4f883ab0bd6187c3b689b10bf2291c28a85bf01722c2456e804100aa015c01e8ae708ea27dc35b804e806f08243b3810f011e064417980e100aa00dc21680ed00fe0662027c0df0586013c23f405395be0a1441b861f0131013e075873316d9004e0098add0ec5013607280e7029d00f6546845280771dbc5ad80ce80530d4413888e480271dcc3b580bd0026019402784650e221d843b786550e620d2437b8335063600a428385f70fb617d400f4013817a14b401e804d002604a4029808106b202f4296803d0ed6004c3ec804d0ec204a402980e90eda13c4224871107161274186803b0bde133425b84df00ba20fc177888680771d9405e852d08921c4424a808f093a032c01e876b002601343b080030252014c14c876d071600ec02b8055029e01c4090403b8a5a1c44026876b0076044c08b80d901fa0dbc322809480cb013c232876b0eda0194043876d03221d8428f852d0716000c1d283af072e083414d809301ca015c0ab89c303d61014068835901621ffc23e8734810f03cc06d87cb06f6000418f84c5107e039429240658eda04740c8804f0a5a11243b0876b0716000c1d380f301b6021c0f380e913f60fc41ef80fd00ca18e407140878ec20e9c027876b01860e8406d808681e70ed43b040db86721d82040c76d08e20f743e58001063e131441f80e50a49014e3b587610ede1cc421986a30ade15ec1bd83dd06a60d74192404d896a0f8a01ec761076a1d843b58637017a095400987d9009a2b7401e808106b21db408e85d30eca000c46b831113e2258c0298485090607241d5861f138e1d8420688ed01aa291c28a8b0904aa2b7c29684490e222b243b58115092a1274313879f0742032c0478175136203cc52d80c5109e241c4fb86b701b61d9400182990ec21dac1c586550e6215441288503068a0c9c08284fb015609240c540db96b613d405f83cd073e031c52f80db16d902063b6847107ba1f2c000831f098a20fc0728524807b1d841da876b06b21d8431b876b0ede1cc432a8add0eda1f6429684490e221d841c5895d010211cc1ee800106420c7418f8503077600f40a2862d066213ec1c685bc807b1f543eb803d07aa0d8437e85230ff2177c1b782c6807b1db43b087d5066e00f429240818ede1cc432a87650a5a112438887610716045424a849d0742141c065808f0e4a1bf4128811b04f9013646b831113e202f44b18053090a120c0e483ab0c3e271c3b0840d04aa000c56e88ed01aa291c28a8b090eda1dac00987d90eca2b7c29684490e220e2c56483a5075e12d41cb8899132e249c106829b09d61cec27780570246189c1d08175021a1e7c14c80931386039407c845101ea2a2c2028729029e055c040812713620b4454685bf03d62db400280f306b201dc48381ef076e296c5ad85e901ae2af443a825102e20132086c7610ed60e2c3b786550a0e08f40864123881215d2086c76b0ede1cc432a83a10a0e154437986290a0503a6074829b0f9902563b28003053213c429684490ec20e2c24a849d094e032c047830d094a131c12884c9068a148c1f084690e6e249a009c7610ed618dc09483590eda06443b2852d08921c443b0876b0716000c086876f0532004c07181ef03ea015402b89c3029e052454583cf00e20254175812280271dac086876f06b21d8400983a70a5a04ac3b684490e2211c41ee87cb0002158c50e883f01ca112a095c0b102260c5c01d811701b2158c330842901fa143c1b686450c9a1862094c3b50ec1048e06b81218156029e053811b868a041201dc52d06b202c4186876111e61f2c01d837a82271d84479836680bb10ac1ae899f06f5004e3b083b50ec21dac31b876b017a04345ad876f0ec22b7429684d300ba1db40c88b09074e1124009876d0e221d841c5840904ca045408983dd0db2046a009c3a1002611c42368086823b14b444c8a3b096e15f208dc56311c904361ac8761074e15bc1ae854107ba0c941bd405d8ec21dac31b80bd0ed61db40c88add16121d841d387650a5a0e2c269805d0ede2d6c009847108da11cc1ee808706ba00042b187d50742043413288e4819f162c2da80bf079a0e7c06380cf0eea2db449140e381c61db2009c7610a5a134c2e9835911ae0c444f8896300a6121424181c90756187c4e3840d11da0354523851504aa2b7c22487110ed60e2c56481150c4e05f43cf817505b626c4437818b01e62db452d801280bb195402e83be822b1d84204834d04da097424e40eb8ede2d6435280ea81c7052c24d40bd8eda037c179811500a20b0c07182db08160d643b787610ed602f43b0876b0c6e259205ec4990dea089c27f84730ab6093405e85230a3a136a08ac3b50ec1044e1048003029606443b2876103d6015402b80d103ee053c5598345012a170a086c2090006052c14c819103d614940688071066d03f607e837a8217162c06340fd86ba2be2061c7610a3e06fa05dc56b0bf5) (ReplayFast.packedGroup 6 0xe2c564800315ba1d8c3b3835911ae0c44476840d008e120c2338963015a27c41d58067151a001c3b681550eca1c4404b82950d4a25d42cf819116122b7c4d8801b065202e400a89c70c3e112402c852d00ee0a9c24b8581053e12a404c803d04a220e441b84b100a6138c58286b710f203241e6839f0cd22e0c4918b59044605b407f403395f20c1a00ac00701be11fc00682370a49001e003876880271db40c880e2800f008c003401180220394042400f896a0ab2005c92b136217e2003cadd0ee6004c00189990026000c005812f0eda06340f880370ec21d8c0038a0b002a003c00e83a5074e1a441ba89c30bca09840dd8578803b159c387808d0e7e1f2c036401580061d8426a801f03a215e2007c2d5031a000c20883f904c6003a005c013000626643b786f50caa156c00180070ec61d84505800b0afe0e1c2c685930b1e12bc35188950faa0e141da83d680171d841da809e800f2b743b9876100061db400989990ec6005408f819b0afe1c3c0c281f1006e001c0d7803312a6163c16685690ac6003c4ef8451074a1a42003c76d0ec600540cd8acb0ec2000c00989990df6147c2bf856b11ae0c44476840d008e120c2338a8d030a1e9456f8b090c3e27c43b78b590d4a195421a867d0ab625dc01a83ab00ce05d4437800716122d643b1801503362b2c00987a515be235c18888ed0ec21034023848308ce1db40c2800313321c3c2bf86fb0ede10d401a89f10756019c0ba886f0cfa25dc2cf86550ab620cc321851f125611e400e846102f216fc1d0810913ee017c01c400792c2001c3b784350caa1bec3b0851f0006037c17982d7076a1654457805c800f271c06a8a470b7e04244fb80eb09ea2db405f805f079a26c408c839f0016001c063809b01b900e65b680ea802b1dcc4b180130eda000c01b801500a201fc5b6803b00261e9456f80030eda26642b588d7062223b43b08763081a011c241846712c602b44f883ab00ce2a3430f8765006e005402889c701aa291c43880b300fe2db458486a5010e1d9c4bb804112562af44d880690132042404d8038807726c458480130f4a2b7c001876d133215ac46b831111da1d843b1840d008e120c23380ad13e20eac0338a8d0c3e271c06a8a4710e202cc5ad886f00c601cc52d8abd017604244fb803b14be127c43c8ae7017e00f404d83cd15960e7c1c58637018e2dfc5c0804504ee1ab4358804d075204740668977001501362bf870f0ec2132c3aa864d0c8a29ac4a2403993ee2b9c35b849f10ea2c141b440158eca000c3b6801313321dbc3528b5911ae0c4447687610ec61034023848308ce258c05689f10756019c2b58a8d0f4a2b7c584861f13620cac5238871016621bc0478b0916b2004c3d28adf00061db44cc856b11ae0c4447687610ec61034023848308ce258c05689f10756019c546861f0656291c43880b310de00dc031804f002a1d8c29680030eda26641ac876f0caa1bd42ad857f0e1e06143b080df05e6013416b895d02e6093c261803900dd00564e3807314b62af405d810913ee03ac5b6807b0e660052047c76712ee0104034892b157a04244fb80eb09ea2db405f83cd073e031c2c5849f15ce026c00580df046203c2043c6550006004c3b6804f030a1a441ba89c308a213142b4815080ff28441c44015802a1142028c04b00a101763b784350ec2147c31188ab112a0cf4136405181be270c182404f80aa1db2026c3b50ec100de02b876c802f08a40cb81488027004c56e87628027004c0cd876a80271dac00987670ec20e2c01b80170eca000c14c876d0ee6015c0a5808f0ec20644104804d107e038c308825300aa0bac17281ef01a2053c1c08071014e02a200bc76b002e013c3b1819c809f01443b64037806e004c3b380170eca1db43b5861f11ae0c444bb80d30906119c4b18565125602844f883ab00ce2a3430b8b0915921d842068add11da010400e803d018a2af42df87b9016e27dc35b804f0586271c4d881d51072127c2c2803a809f1dac00b819c806f2b743b14017802e1dac56e819b0ec5005e00b8772805f1d94495896313e2235c4d88052802f004c3b387651256235c4bb80d30622120c4b185650142119c4f883ab0bd6187c01789c7131a291c28a808f15be2c243b687610ed60e2c564800315ba06443b18041018a005c0bf814b0412015c071884f04a618440f780d10172015401b876d029601540c882090c22038c3b28057011e0bbc0e380fb071a0904399888901de074c0b38169014900de5b68037053201340a789c3107e0b040388a8b05d60b6c1c08251023602a201bc7610ed60e2c3b78b590caa1cc443780eb13ee241c5798af50c621bd445f88ac802f2b7c56480130ece1d9449588d712ee034c188848312c61594050846713e20eac2f5861f005e271c4c68a470a2a16fc05c8b0915ba010401e8ae708ea27dc35b8a8d0ec21d8c20688ed009e00ec46b876b1592004c3b38977161200bc4e3800315ba23b43b08763081a2a3456f876d008227c430f80d30eca24ac4b18565131a291c01e8ae7006e0a6402783110906028423383ab0bd614542df80b908ea27dc35b8191011e0e2c35287310a5202fc1e6839f018e2c143478b6d03160bbc4d882490f9a07540ff8017106e133a027c7651256258c4f889b100a500de56f8ac90026))) (q (q (ReplayFast.packedGroup 5 0x23c2005c00f000e1d943b6800306160ac43b48023002e02440c881550ec21dac00580250ede2a2c093805708a223342cb82c0801f2b743b18009000e1b741fa40098012008c3b44009802a001c004809d00061d843b681550052012c04180570fa600043b7828f0b6604bc16a82c9004a06dc2994001800e1db400181550096015c3e9819100c21da4211870f15ba07c40608761076a1d840c8809f0ed2147c3b1811f0caa01dc478800f13be00042b18451079e009c27e8a1d0b5e13741374029802a00863b58add0ec6066c3b440178006001c0aa828b01ed005600480070eda000c3b28015016a015c03c4015800600243b680070eca144404e8add032205543b0870f002a07c4025808303fa0ed402b80c1041608143e9830b0546027c035896d07021da44668103096e1144055812502a201d401281b50af206c40d9876f05b601dc2d64015800e000c3b28295001202743b6819102aa1d843b5800b0ede088c2d980ff024e2a2c15882a300ae114446685970581004e06f834b05960442005c769000e1db4564876b001608dc11c85248017001c00187650eda1c3c46b8add11da1d843b1840d008e258c031800b0a222db44f88191061623ec01289c70c3e01dc5238013024e091c16080e50a49004e56f88d7062223b43b08763081a011c241846712c602b44f883ab00ce16fc05c81310e620e2c00386550d4a2a3404e8b0916b218cc4378875002625dc020803d15ce12c401789f70b16248c0f24013800e000c3b282950eda05543b080af0a5a09440b481eb076a1faa004cadd0052001c00a876f0446000c147876d032205543b08765012e016c0048013002e008414482af00ae1494021845100e205a449f8a7b01450026001876d15ba064400481f1003500260018add0ec61d9c1ac8007002a1dbc111876d0eca025c0aa87110ed206443b0876b071603fc47d84490a5a0fd424b86c70dae1b7c17b801b00120b6c18a83230bba14d41b28af709d10026003822300061db43b286df15ba1d8c0c888fb0a5a112408e8a8b02620d6404b8711051e07bc0fa81690836094404080d7095212d41cb8009151e13aa014c6430ec5006e003876307ea1b7c3b380030eda05543b081eb018200ca00acadd0ec6190c00187610eda001c3b280151332004c3b5805500ae1f4c02d816b004900563b3800315ba1d8c3b68191000e05543b0801503e2020c060802d006500563b580150ed21cc43b0838b0caa000c56e87630ece0d64003876d02aa1d943888191045a10f42ee88fb00b612dc0028943089201642968131048e1b1c36f8507153e12bc3408028802b2db43b487310ec2) (ReplayFast.packedGroup 4 0x1c04b8003052a002c3b6804b0ec2063402b87d306b6009409281ad08a2280a006c76700260952005c8b50ee61d84003800d013a000c005814d0ede1db43b583430eca02d411b82390a49002e3b6800d0ec61dac00780010bca178c3b480070006023439187cb00160e642888764801f1d8c3b68003000e055400687690ed6004410d80010c92003c3b040118ec21dac3b780110ec200043b587690ec61924003800d00060a541d1800e80230d0c3b2400f89aa0e9c00e400d80021d8c3b687670ed20954007800d0ed1003e161876e801b00043b1876704aa1dcc06f80070eda1c5c2b3833309c2003411b8524800300043b940098ede19543b484350ec2095c1978623070a224a002c7630ec214c439d803e80030004004876d0006001c4cc81910ed61da43b082b900aa015c3b187d311f600143b283430ede0cb40328766800b001c00180b50dba0fd2000c0070eda000411b82390a4900063b681910006001c00281550042020c02b80010ede0b2400881bd0449002e3b0811f13bd001600280070eda08dc11c8524800b001c00486d3001e1da4011800315ba1d9414a876d02aa024438781910ec223ec00b830b0562002c0f8808303fa01ac02b80c1040a25b41c088cd096e11440928151000a06d40a088290362230c16d86890062)) (q (ReplayFast.packedGroup 3 0x1db40aa808a800b1da43b0800b00061db40f8800702aa06340f58217076a006404f80050a3e015c02a87d30ede1bdc38780010ace195400482db06460b04394802b08a213ec092826302a500163b6800b0006001c02b80550fa607c40aa818d03d6000403e80190ec61da43b28295012e016c044800505420acc103800c800b001c3b6800b00061d94387876f02aa19540f8818d03d6085c3b083b500321d8c3b480010ace006c04f851109fa009c3de800509f61a7c34e84dd0056007c3108a6a801f1dcc0058003000e1db40aa804b00ae1f4c3b0818d001e00443b083430edd0046042812f01f203fa007c7650ee6) (ReplayFast.packedGroup 0 0x4024876c80031dcc00380050016000c16a800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408800400a000008000000000000004000000008000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408800400a000008000000000000004000000008000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408800400a000008000000000000004000000008000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 87, 122, 183, 205, 207, 218, 231, 235, 242] 0x408800400a000008000000000000004000000008000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
