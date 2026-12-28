import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf616c2581b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x87)) (.fork (leaf 0x12223c46889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbcd722e2)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x114a27)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c48851)) (.fork (leaf 0x1021842e851) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021c437869) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21a433865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be35c678c7)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14622c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742a84d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x16a2744a893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c64869)) (.fork (leaf 0xde1ac3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc4581300)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c31827) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3545a895)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe05b924c)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe619c31843) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae15429813) (leaf 0x123816)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11a804)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xecdd2254)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0xc21742d855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x72064)) (.fork (leaf 0x1a228448889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1da1b42682d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1bc34867) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021e434839) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x122814)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738e3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15226444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1298a2)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2644b893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1101e9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10d1df)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1622bc568ab)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe2dbe37a)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ca19431825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda19426845)) (.fork (leaf 0x16629c51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21dc33857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x124818)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da39452865)) (.fork (leaf 0x1d61ec35863) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb7d68236)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744680d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x102159) (leaf 0xf05d9256)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 18 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19231c62889)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x5a034)) (.fork (leaf 0x14224446889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe16c2b853)) (.fork (leaf 0x10e1a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdc5b124a)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1021c434851) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcdd94242)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0xe21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x18628c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xc217c2d81f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239464869)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xde19c23827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3945a8a5)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12781e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea19431825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10f1ed)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd55a3246)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x139842))) (.fork (.fork (leaf 0x109147) (leaf 0xb5d64234)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10ea1b)) (.fork (leaf 0x1962ac45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2402803004003004)) (.fork (leaf 0x1a626c49883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xe21bc3384f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1bc33863) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2b44e88d)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1ec3985b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba35469855)) (.fork (leaf 0xe61ac33863) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61ec39853) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd1d9c244)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21a432829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1101f7)) (.fork (leaf 0x13623445883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeadce252)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c234467891)) (.fork (leaf 0x1be17c2b81f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117197) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63b4758ab)) (.fork (leaf 0x10116f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc9d8c240)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8d9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe45c124e)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ca1d432825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf25dd256)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3a473867)) (.fork (leaf 0xe21b42682d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbdd742e6)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ee35c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10813d) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d452825) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdbdb024a)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021842c821) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1021c437831) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121892)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0xd219c32829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14624c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a472869)) (.fork (leaf 0xde1ac2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11f80e)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2d4568a5)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba24c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1c619c31823) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd45a1246)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da39471865)) (.fork (leaf 0x1d61b435863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb4d62234)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0xba16c2a84d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x340580a012223846010) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10716d) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c64859)) (.fork (leaf 0xde1a433827) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f63cc698b3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1141d3)) (.fork (leaf 0xd619431823) (leaf 0x131832))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xda19416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61d439833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd0d9a244)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1922a444809) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe9dcc252)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x120810)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1141df)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac578ab)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021f42e83d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xe3dc024e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1b432825) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd7da8248)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10f18d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf15db256)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232463889)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x6a054)) (.fork (leaf 0x1a224446889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1da1b43284d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c31847) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20238440861)) (.fork (leaf 0x1161a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e43a859) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635469853)) (.fork (leaf 0xe619c32863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021c428831) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xced96242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21c434867) (leaf 0x13783e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ce1bc33827) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c578a7)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe25bd24e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xca18c22825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1722dc1c837)) (.fork (leaf 0x15629451883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x102175) (leaf 0x141852))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd5da4346)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023f4768dd)) (.fork (leaf 0x15a2744688b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b826)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c658c3)) (.fork (leaf 0xba16c2681d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a2644a893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc357f2fc)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0xde19c31827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2d44e895)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdfdb824c)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd619c31823) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d21e434865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1181f7)) (.fork (leaf 0x19623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12a824)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e234467891)) (.fork (leaf 0x10aa13) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a2540e815)) (.fork (leaf 0x1722644a889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10a16f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xcad8e240)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13683c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc5b8b3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1288a0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c6786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd9dac248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12c8a8)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce33c63847)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21b43284d) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbd5732e4)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee35c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10213d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b452825) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4778d1)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021842e821) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x104139) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22e44c889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c437851) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x121812)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0xd219c32849) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x18622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5388)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c6388f)) (.fork (leaf 0xba1542681d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c54869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc4d82302)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c23746a89d)) (.fork (leaf 0xce18c23827) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee35c5b897)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe05b9370)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe619c31823) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844e891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac5686d)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4561234)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x19623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0xc21742d84d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646b859)) (.fork (leaf 0xde1a433847) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021e42c839) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xd619431843) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61d439863) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0x122894)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21e434867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63cc758e3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe95cb252)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c2344678c9)) (.fork (leaf 0xbe16c2781f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1101df)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114621440))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da3ac568ab)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021f43683d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219422825) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738af)) (.fork (leaf 0xf21dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x124898)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca31452865)) (.fork (leaf 0x1d61ac3184b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb8569236)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf0dda256)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232463889)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x102131) (leaf 0x5b036)) (.fork (leaf 0x16224446889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee39c53867)) (.fork (leaf 0xda1942682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1a433863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b235c2c857)) (.fork (leaf 0x10f1a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdc5b1360)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635469893)) (.fork (leaf 0xd619c32863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2844e89b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021c434831) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xce595242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21a433829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728e3)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239454869)) (.fork (leaf 0xde19c2782f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1151dd)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2dc578a7)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12789e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ca1d432863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf61cc1d833)) (.fork (leaf 0x14e29451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1181ed)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd5da4246)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3a472865)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x110a1f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d236464889)) (.fork (leaf 0xfa1742d84d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc357f23c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xde19c31847) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de33c5788f)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdf5b736c)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1aa34c62855)) (.fork (leaf 0xd619c31843) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd1d9c336)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d21c434865) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb255d2b8)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141f7)) (.fork (leaf 0x15623445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeb5cf252)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c234467851)) (.fork (leaf 0xfe17c2781f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba1540e815)) (.fork (leaf 0x1722644b889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f63b47586b)) (.fork (leaf 0x108a0f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xca58d240)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x115623444))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x128820)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ca19422825) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c678af)) (.fork (leaf 0xee1cc2b837) (leaf 0x142854))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd95ab248)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xda1ac3284d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba56d236)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12c828)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x10d1c7)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba16c2a853)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb035e)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae35469893)) (.fork (leaf 0x10218428821) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762744d88b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021c436831) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcd593242)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d21a433865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2d857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f88e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394568a5)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe0dba372)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b432863) (leaf 0x132834))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844e821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfa1d432855) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd4da2246)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d61b43584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5563234)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x19626c45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee5d5254)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0xfa1742d855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x1a625449883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21bc35867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e88c)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646b859)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc4087f)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdedb624c)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1b235469895)) (.fork (leaf 0x1c61ac32863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x15a29416825)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61ec39863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb155b2b4)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x11e23445883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xea5cd252)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c64851)) (.fork (leaf 0xbe15c2781f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120890)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x116a2b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac5d8ab)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be35c69857)) (.fork (leaf 0xea19422825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xee1cc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd85a9248)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb956b236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x6d05a)) (.fork (leaf 0x16228448889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c31827) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x1171a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1021e43a839) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb2362)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xce19431843) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13a2544681d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcf597242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac738e3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x129822)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe17c2d857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a815) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10e1e9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee39c5b8a7)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021f43d875) (leaf 0x1458da))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ca19431845) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x20230440841)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10c175) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd65a5348)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da39462865)) (.fork (leaf 0x1d61bc3582b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2744888d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12b8a6)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c72869)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc3d802fe)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1ce1bc33863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba3544e895)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdfdb836e)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35462855)) (.fork (leaf 0x1c61ac33863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb355f2bc)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13623c45883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12a8a4)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e234467851)) (.fork (leaf 0x1021842f851) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722844c889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1021c43786d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcb58f240)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21a433865) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8c5)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1dc33837) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12581a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1b43582d) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbc5712e0)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7)) (.fork (leaf 0x11018f) (leaf 0x14b866))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf3de0258)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a22e3c36906ca0ed229cca0f061614e22e2c34506960f922e1ce851d29148e2918cf48b83148c67945bf8a4633c22ddc52319dd16e62918cec888f111c60345b5888e30122d9c447180516c62238c008b5f111c5ff415382a62fe22d0c15317ed164e0a98bf48b23054c5f9458f82a62fc20aac15517b516360aa8bd88b1705545eb457382aa2f522b7c15517a515b60058bca8ad713e45bd456189f22de22afc4f916ed156627c8b748aaf11cc5ac44e389c62d222aac4e3168d13962728b3a89fb139459c4459965613f422c8b1c8a9b13f458c454b93fa1a1a2a4ca010bf9151e4fe85f2827727ec09d408793f6021a02cc9ff00b100fe4fd803e883f107c5074545936218b43b145439426272c2a0c801121914fe50180a1086e03b229cc415080914d6503871715361c52297c3710769149e0788a028a4b341c4018d088a4733a40008cea8a332f743418bde8a1f074450344e9940603b401380f2892f237c47083dc80bf0ca402f833088f7281437e8a990df5117e5a88b5308af18bc5044155979e106c5e8415397da2fbc0a8c1510d421a8c505815514250546503815102a6282c3528a1288ab2f7452b8bde88a73024605817f82fe062c50286c7140d111e5fd843b17f909165de8bbb14a62e52005c00b17562ee2005c50f048a13e45be84ef16de13a45af84e3169e1154229845708be11ec223800b1d263a4456f400b80162bb2223c44715f511ee23d8b0488bf117c589445788ae2c8a229c4531665115624b8b40848b13e4277847309c613945c88b9316fe2e045bd8b6b16da2d845ad8b491676146422c845516362c7458b8b0b048a2c2228ccb2b164a03ac501450f89f213bc2398ba5174e2e5427f8b8d16f62db45ac8b51147a2d4a27fcb9516fe292c5c044fd89fa2c1c1f88b0889fb115458544f996e210945b944ef88e613a45ae447389de13e4239845908aa2cb45978b2716362c7458b8b0b046e2c2227cc4e5167913be2718b4a89d313a42728497167d13a62718b4c89cb2cd40018b3689c72d0c1fb8b44892f114c2398b3088a7115c2298b2088af117c22b8b1088bf11ec22f8b0288f711ec24b8e911d1e2b7224bc00b15d511ee2238af888e7114c22c8b1e88a7115c2298b0e88af117c22b8b0088bf117c2398e8f1d1a2b6a239c00b15d1117e2238af688b3114c22a8b0c88a7115c2298afe88af115c22c8e8d1d162b6222cc00b15cd115e2238af488ab114c57e845508ae3a247438ad488af002c5714455888e2bc2229c45308aa3a2c7448ad688ab002c572445395e6111e4ff8aee801727ec570400980122a5c005444580122a54005444380122a4c005444180122a44005443f80122a340054007801229bc0054005800a28bc003443b800a28b40034425800a28ac0034003800a28a400340018002289c001441b8002289400143f78002288c00143f18002288400143ef940227f450d43e593fe27ec50c43dd93fa280450b43b593f627fc50a43b393ee002a1d8c9ef00150e764f6800a8737277c005438d9312002a1bfc98700150dee4c2800a86c722fc005433b9176002a191c819000d0c6e40a8006863320440034317901e001a18ac7e100050c263ef800286071f7400142fb8fb6000a17cc6bb000d0bde35c800685eb1ad400342f38d66001a178c6b1000d0bbe357800685db1ab400342eb8cde000a174c63f000d0b9e31e800685a718ec00342bf8c32000a15ec61700050aee30980068573184400342b78c1a001a159c60b000d0ac63028006855f180c00342ad8c02001a155c5e700050aa62f28002854f178c00142a58bc2000a151c5df00050a6e2ee800284a3176c00142458bb2000a11bc5d70005089e00385d50009088600385d30009082e00385d10009082600385cf000907ee00385cd000907e600385cb0009073600185c90001071e00185c70001071600185c50001070e00185c30001070600185c1000106ee00185bf000106e62dd8008834716e400441a18b6a00220cfc5b1001106762d780088337163c00441998b1a00220cac58b0011064e2a48008831b151c00441858a8a00220c0c543001105e62a0800882e714fc0044169888e00220b3c44500110596220800882c710fc004416185f600120afc2f90009057617b800482b70bd4002415985e600120abc2f1000904ce177800482530bb4002412785d60012092c2bb0001048e15c800082430adc000411f8562002208ec2af0011046e156800882330aac00440e58552002206fc169000903760b3800481b7059400240bb82c6001205bc161000902d60af80048167057400240b182b60012057c159000902b60ab80048157049400040a9823e0002053c11d0001029608d8000811b04640004089816e0012042c0b500090206059800480ef02c40024075815e0012039c0ad000901c6055800480df02a4002406d814e0012035c0a5000901a603a800080cf01cc000406580e20012031c06f00090186036800480bf01ac002405780d20012024c067000900be03280048053018c002402780c20012012c05f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x162e47a8a1081df03bc50140ed81da280a2afc3f70c35133e00485bc899313242678a1c89cb162c2af8bc5048a2f1c5018bab175e2e642728b7f01aa2e022afcbab0abd19f66ce867d1b3d20d6504862d13621a0c3ac41ad835a2812419c9cd0e8e1c7a417ca130b06284c0a784ee9053034406683b49043281c0a181df03b5206e501829f009a03b240ccc3f0e4631021ccc35b0bb60e62079c0f314051f6e3ed8b288abf157c5d9462f8c5e396240bc62f1cad117e22f8b548f2f1e5c5b2481580720194195481386160c3c4bc894a9023282c050829f0445203e504878b0eb918664ad89610c31203671a89751c6d0d366ac834d1ab5202e649878f1929202650487890cf61d82403cd9d1122367a402c4e907c9056619481590655200e395820507de1fee00283e48ff3333c10d8ccc8feb32846518c93192a321c5368c7e8efb1df450547f3859e0e3a3f8ca0b0b060264111405580aa280a232c45108ba119450887ef92be1d5a3f6c5db0fd70d6c20a83968fc328244ce87690eb907660ec8a068fbf05340a58a0b0f96281a3eec9ab134e287a387c35b081117ae50889b5059e11fa201c40914fa100a2b6c9790bf6252a2b0ca110596130c24145579416028427fc58304450a7636586d107b9086e14e8a028433086c10c83b489f31b7c37083dc896b12d450944ef8a561c3a239c3f10bd5115636d86d507b9111e50884c10c010556504876115521d720a9c6790eb103de5018527148203da074c3d3079e2872005c4550fba111c0a984e317d605542b08557001611cc27784f917962f3427f80e917022ef43248b5281d32d645b6856d16fe2eec5b080e9140515b65bd8b6916f22e3c5d08bab1769155e2ab8b890ada09145ce45618ada09142b08ba1176e002c5e647dd88a6305222acc29184e1f7460b845518311f762718be70b4216d42c6c4531825138e2c687dd0abe2edc271856117451f765e4855f17562eca2afc4e3173e2e7427f84e588b22e12271c4590aae2e2a22cc55f0fba1f7c27184e50fb611623efc45f16ad1f763cb8b668fb7280c5928055164d1f6666d800719b91f5e68a80051a2d1f566918d25061e283a3e9ca031b9610e46e447c18fa61f045088e2b12ca38b23e9ca051c56144471647c19c561434716462f8c5e39543808e528c5f18bc50847bb9cea111473b456b9cfa002473f45618aae2e3c2b5879709de2daa2abc5610f76117c2ab47bb8f2e2da2292cd090a4a284c1728d068447088c50547a9941226bc34087588f3f05140ef81d88f3b281c0f180470bb11e5e5b080a316c507565dd8bbd0cca19841f741d19aa635946b38d591ab635345418d44815f281c0e880af03a91e561f7842507c91e164d78739133d1d9e08683e48ec7000418387628ecb27844b0894c8ec70b14160475792a62b144a647538c4e1d8a3a8c75f1411136e70784db1c211d3e465874d92be25423a5c7070e910c665088323063223e2311c84b0c46186a3a4c82108091cb650489b10eb5133670784cd1c211ca63ab8a0885db281c35382ed0e211c9e1ac835107c91c8610281aa8e3f265c563899e8a5f0db4297422d845a282a38ec94d156a255238cc9cb11aa265a38bc3c102660f1a387c2e309611c3646688cf07b91be637c8a048e0f107450747019376282237dc33100be2844243847f02be02ec1f24407941e034c2d384068ddf04a41f246e586ee0f9401b80e68d8f08340c785a70526099235dc14d044517ee40e881f07b901562fd8055140d1ae626184c507c91ade06080c507691ad647b8a108d67257c4b18a11059e0ca2358ce0f123e3842357c89d11420fba356c1370c011a9e3868a068d4b2844262813709051a8e50884c5026e1212350ca1305b6130c34bc4bb14b212d234aca0b028e08e41124691992608fc64a46898cce19a450f46879cb6162472e467d913222541f746758c1a265a338c8d911ae0f72337cc4518b503d607a8a028c33270c30c44dd89ba2872336ca0703b629642ec44419c7e1104720426794d2099a335ca03052603da1ebcd9d07ae367a331c0f7140503c65018a3f01e1197e5078407150e100a051c0a31405196e6bb8d888cb3375421f8dd68c9f397c327465194060a5c0784443888639a2327c4431ccd19364898a128c97284c4878ad11225190e36789e512a51906365860c880b10145074393872629cc1ca463f92f2253a31ec95115a6253a31dc71d0e42287a318ce0f098e3842317ce530ad23952221ce6308863992314c851092d1836428860c8c3b278c4fc46199392287a30bc74b0e920f7230aca890809184e4f388d512a9184615f83dc8c1f1b144ab460d909e0f720edc1db140d0ba617482f307dd182e3868ab10e1d18262018a0e8c0f200c5094605880e283a301c7bf141114d637285348c03120c53984848bfb324c11a8c948be70d6c20545ef942617442a144b7896e29e425c45e986120f722f3c29704dd0bfe18282ff07691796508847f090e02ec26183e48bc7106c3a186770ce517860a784b08bbf1d0c4d889988bbb106c33b86cb0ce5176e1ea83d107c917660ea8a068baf1eec3e08a1e8bab20ac561882e8ba726c44da838e8ba3236c46e83dc8b9f1d0c55d83dd11b626822e6c09b0445172e34d88dd0ce50dde07d80fd07c90dd61bb837507691726505822d14b6) (ReplayFast.packedGroup 6 0xcae1958a71065d0c6e3ac831b0d69244e33f875a92231ecc36787ae921f15a42b1899c8e03032438041ef83d207bc2ed490d923624741f74909935e26622a9c553121102ee50882cf08fe20f405d87ec845b282c1158a43045924262b48998920f23d4479808307250b0e161885491ff0b8442a48fd826e06ca47dc217042a0ed247cc03311a123de163885491eb077c0f185da88c70524429446188c611841da41ab835629740d648f383be078c1f248d381a610c420748d1859e142c19447f38ad226bc50885c7082a1fca380c29104ee05bc13846978d2e284a2b4c7010ad2284245bca050072078c0d847ef8d9e1fba457c9ad11962662455c8d111a60f72443c739141121fe46883158ffa1f8a181c3150606218243ccda707ad21d66ae8d7090e734d46a447d99a6a353a3eac7d90fa9200e64c8cac8ff3326465947db8b1e320a3ebcc6d19051f466368c888adf15bc62d42ff85fe30da3e0cc1d186d16e617f8c308b23307461845558a4a1fe46af45258a4a1f5c6a545258a4a15542c885b919fd14962928d368aab1eec2aa887f19891eee3cb8879195d1e5e2d78875193516be2c788731909163e2c787db18dd163e2b787c118b915be22985af188d114e17f858f18650bfe2b78453183d00ae007800d07e2013c17f802a818310e4457407987ee030403f820f00f11e561ac883710820d443ca46ab8e4a07f4401468f8fa21a3a31cc7d10c7118be45b88aa8bff260435545ad93d627622d5c9eb126114ee4f585fe887b27a44974117887a045a045c43d0115017621e805c8a2b14ec28a40418a760102121c5ad04850a0e2d5828288b3116444344fd88b22ebc27e87bb178515be22c856f0f2e2ec2220c4410c5d1f4e3e9862e91db383470e48db9c16387246bce0d1c3523267058e1a918f37ac6fe48c59bd637ea45fcdb90b7d22f66cd8dac917736646d648b99b3636aa459cd991b55229e6bb8d8a914735546b448a19aae35a244fcd551ad522766ab8d6a913716cc6a045239972148a44cccbb0a4522566488ca49123323c652488f9922329a446cc6318f1222e6328c7a8017002c629488980163142443cbaf0add11664438459170d221e5c18b9a8ad739b42b545b59cd615aa2d0ce6d1ce116367358e7089c7138c61d454d89c630e2005c4e3001630f2272c54d1841138e443858d0b6a168427284e317d1221e2a68c2491071534611456b9cde15aa221ce61088518be727862e902f392c40b44419c5211023e9ce270881170671185c08b7f371c2df45bb9b8a16ea32ccdc30cb21f4c6e746598cb2376a3fccd470faf149469945b39a0a16ca2d8cd030b61164e68085928fab33f42c845258b721f543eb8cfb0a4a342a3ebc7d71a311f563ea8d268a47332c2914573999215ca2acccc70ab11f6666185548b7321fc2dc87d919821fe466847d98fb2337a43fccab10f3325c43acc8110e731ac3edcc590f83310c2d7cc2f0b1f114c60d456f978213f2229c7bb08a616bc2c78be1177e15ba229c45318191eee5d6879797062e5a22fcb1708bd170e58a845e8ad7170c2b587bb1cf515ae2b58e828b87170c3cb87bb1cf11e5e2b58e808883110471e87c11c6511062208e468b83170471d87c11c6117062208e448b7f16fc3e98dd28b7f19646ef45bb8b761f4c6e845bb8cb237722d9c5b30b76149468945bb8fae34822d9c7d51a5d16c62d885b30a4a34422d9c7d71a3d16c63ea8d2c8b27164c2d885251a1d16c63eb8d1c8b271f5469545918b22164c2928d0c8b271f5c68d45918faa34a2291c5230b221fe466c45918fb2339a2b9c5c10ae61fe466b45738fb233922acc5bf0ab21fe466a45598fb2338a2aac5bb0aaa1fe466945558fb233822a6c54d0b6613945f285928a9b114c60844fd89fa16c42c8857317c513f62298c0e88bf15643cb845f0aaa13f42a687da8d0b1a1450446ef91a619e43a182b4883f36fc20f8dbc887310e450142c180020cc402f86ef058121c650783730862100a437ca0f082a1c3a243c9af142226d416784868257106c2288131025517ae4d785ea8c470fdc3114721940a00e4390486d87ee027c03c46ad94221314356486b87ee01fc1b080788c3b106c0c1814b02550026004861c8b97106c2e54869878e29e41e44761879629041e246578cae2a7c32e475f94121d84550875e82d710ec262814503be04dc0b540f181e203d2300c601142102e621280b88e231c4450344b18962284a3c1c78314151dfe3bf8a0a8ebb1d74504475b8eb62822433c76114111e063c08a0a8e271c4c50347158e2a281a37fc6ff14091f8e00087e290cb23e45084863922e284a430c90d142516de48a8a12888b11142db440d881a283a205c40b141d10262048a0e8d53054450086a890ab000416046378146280431b447f88fe2842429c41b0255112621f84488d7b10ec35e484d87ee01e2423c3f10055075e0eb8a0685fb001417e483d890e284223ec47d1421120e2418a10890312045084485890a284241cc4b3142512ee25d8a12897312e45094673887605aa0e9c1d3140d06d60da8a04835f06bc50241ab835628120d8c1b1140906ce0d98a04856b106c33942298452282a112c2251415001e00382b4845708ac505475991fa284237ac6f514091bf637e8a048def1bdc502461b888a27c22dec7591411))) (q (ReplayFast.packedGroup 6 0x1cee2bc8589133d180e30187a884271cec1098a0a95ab27344cb4205940603ec04b80f283fb30fc62081fd040a0f92562c0a107812b0e4d785d3059e2842560c2cf09f60ca255fc1ad016a06ba4f3c2c9066125f607f81011439231e0a0885282c305841f248c5940a1a044af86f68b87380446485c10886170c7038e170b7e205c32789e714e522fe019817b0359220e2d188ae8a3310ec1f744e58a3230b45038a051832079c2728c351891170e2e1897c883f107c45f4659883e19623eac51911051e5e4c987d48b27264c2c9445f8a32117c3cb8cb28b63264c2d8489b9326226a2a6c5190a99223628c84e485ff117c28c82fe89c7146427145258a32264c22f85248fb7146422f87da8b5f146422f85ae8aab117c28c89930aaa35c22dcc45f0a3216e23ddc51908be1eea445c45f0a321e5c656456f8a32117c2b744538a32117c22942458a32117c122458f8a32117c2c78c88901b002c44647d38016222a2e0c5c30fa511062e184408b7f170c2e045bb901a231a2cdc80d118915fe20f85ba8a3b107c6dd85be899f20346f34435901a37a2150c57f0a3a10d4150859b099d2ad63228647092d2ac61da852f05c20f02556c183030e0ed2554c2cf082a0d6c1c74aa79426053c1154aa584da29441374aa38dba15b2550c7410e72282c1488a7f14a209b254fc7f518ce31c23ccc79b0f320fba303c78b02a90b961728606953b212442583dc87270d6c2ed8392953735643ca8d5a87c700c419543db87b60f8c50e4a99869600dc1974a97860e0c341da470f941e10643874a9593ca2452549c4190725100e2018a0e93c735f41eb89e29523282c2c1814f04492a3650785a70a712a2e0c4829104d92a2670b8e190d623804702434988be1464229866f0ade20646164347868e0d2450e4a87940e0a440a781d894ff1ce43a08a0b04260a4413745f3941e10642f94a178b86382450b88ed0882170453ec443102e193c5394a7b89f2252a39dc73b141129be2d485a30e3d28ae48f84d714252226507830b0c2b1074302c6150c09002e28c8889145630ac4c08a6f001528ae2a6800a9303079c60b480d9bc2238c6f1451997ba20345ee8bdf13021464504498182722812406ca110d0a2f7a2e1c80d142638dc4c08a2a88bf29ec22f85f10b8529ee50285c3007a117a539ce730ad529be27284e28c9702f414b864a94d3206460c4a5f84fa26ec2de4a5b941e032437e44ef89de284a495c92b12520fba296c52d0a42253a52bc1890316253247ec1df11f9294e4fc86d707c929364e688d51345292e296852112a9292616d83d10ec10c5e18b85b694830b8c21683ca947f0f74338869d0bb91bf637e8a0e947b273c4e84a3388ae18b41ca4a2f939e16141e54a2d88ae18b41c9467f8cfe2a744894045805a01144234a2b92f2281a489ca090f12244a33fca090f1219fc3a8491990022462514c50d1421289e285850d140a0a7431e42df858e0b7a179c5bd05e61d7216fc2df10a92896019884685730ae415b86528c17182c5034a238d7212da03dc09300f50c5e18b886094431e3c22c456581d215941cb4a1b896212e416d80dd07c9271e04d807893170a444c54009938e002250cc3a1073e1a5a50bce171c3218c46ff8e04942b0c3418389da8fcb1f943f1435986b20c9a0facc3f03ea3102506ca13028a131425b479199261e4464a4507903230b42c844458a0e1112339c1450ce52806504878b0c561162222c5670889278e6c084fd9b22368a22cca090eb62a943ae424588b2091427e49bd941e03244f189bd081127fe4d78a08937709dc4dd8a0893fb34e46a6472f987e1cbc62049498cf615163df8544928725244a1899893f7383c4958e1093f3020c1ea839283cf30fc0f38c4087cf36741f38d9e93ef28141f288f3006a1fda4fac5870af227424f9ca13096a29dc25c49f1940627be05080ec93db30fc3958c4093d716142bb89d093d331a463849e3883a283a3c9cc930f263252357cd9d0d5e367a004c977001127862968a068983284c2b884c10969277e50982250972130435c84bf046628724edc20d041e0ed2415c82b158220b2325c27702de09a2177c2ef05f2192a4eccc3f0e4a31024beca131c0218c44648e071c2e25f22c3c9cb0b0e284a4bac4c112e909ee13d8275143927464ce8ad313351e363c3878c937b10c450149bb8d0228124dac2f50ea126ce501829701d91e363c68a1e935336546d3407b80f621324c9ccf705a233e24c5c18904c9262650780c9083a101418683070431261e0bc8a1c8dfb106420242b38dee0acc37e496192b6258450f4985853a25324c1ce071c2d20c6400897110610fb61f683e4930338d42968e3692fb1f4c2e08443102e163432785b492eb12fc50e496d8f160fba49ec93d14250a6614c8a1c92c70a4c50149598d7e1b0c1ee494798e2321a2fbc5f712f220b24a0c6250abd24f625f851b097124ee310855e9273099452f826a926f280c069829701e524ce3dc891a9263282c2c1814f102124be50180d3052603b2173c5bd05ce1d42063c83f1076287a061c0c3018e0ed2493c96f12b22552492c5770b0a265a48ec2110e01246e36087ae8fef28140d78a5503691b5e16683d1072d063e0c781910a5d1b4e36b86d307b91f9e3f387f70fc5245e228844f0769245636c89791295) (q (ReplayFast.packedGroup 6 0x2e162c1809907892e0e50889170d7218025bec8d512e22552596ca090c5a2cb23a4ca0f06ce10543a44b7b85220992068c0d1009a211a5bcca0316ef02845814b758d321bba57ec97915f92dce1e5807107812dc62bb8585133d103e20a835b081d2c5e4d8884513352a2e33b8ade919f233c58b49e999421fd440589e8948f247c51583e491cb143447288e308fd1e663cc8a0893172a2c523898a8e6330fc3988c40908335644208d5a9247327c63387d6915b383c708892311592dbe23f8139827228225b6c00507dd02c65058293045202c41114b6b8f8a16f25b4c29304452d9e3a1874507b91af633d87890e361af25b2c69d0569293639c8a4c96c72cfc4cb4b618ad2158c4cf45118a1a1444508895f14092d7e0508431078116ee65f87c51979138e2dd84e314ce30d2271c4e31899299e61f8c41185a299c6154b5d9ade2cfc6b648ad9c1e22b47084b5b92fe25c45094b59941226bc2de4b5794121d044d8862d02721ed42de454f8ad2153c4cf4b55919628425a9c4fb058a0ca25a8c1e503c228725a7c30f08092ace4aa8ab312952d3650489b10e7211625a5ca03086213a25a4c415059e017a596ca0913621efc3a18b2c8de71bc437985bc968f385c6ca8e071b4e2c9c5224b13941e0d6c2168b12968b30643e08a051892312c0f38c2b0b21099e13382689627283c1808b1296870bcc1f746a7940e11543534b4192f2183a34fca130d3e25cc4304473807a11ca59fc373141d1b0e2fd86c2962710542064a6d953a2bc20f9c0c9111107ae0f581f30bb50d366b0834d15b126164d68992912b257c4c2488f912a223c6498c95191631fc5368c7c93bf28244d782e69327266455e89a0900b277c505459b940614bc2188717100914765898a1080af284424181b3035a015c35c44358a3a10d22c9c51d0b3515662ac85928a9b153462645bb89c6313a21ac4350b7516ce21a8df88b6316c44c985b31a852cf62d88d3e967716c469e457f9b6e15fa58ec0d71639278606a8a0292ff25fc4f047c58f8a2822582c0d51405286e50d8a1295e3071c5824a2789f6289a3f9c9b10fe50c4e50585830132172404483c485bf0c4c1b282de8a8315045094aa786de283a4ffc56913fd29ae2b48af0910716a44414587939e282c4e58587154d23f647e8a049377283c2168301081509f613b827d13761bda33fc67f14112626535898895eb13ec285850d140a1b3c3ab491d8b46247243fc84f10fd28fe0e68a3e8a3320dc39388410a3124867078e11099a2bd2456c4e1124112ce10780d706e221b2004c8ad00110db6227836d05c21d8a094ca130252057c25946c98e7a19dc36482b48f4f084c0bf87a704c9021e22b80868f831f543e04b39940602540794b2394221434591461b8c36282a59bc29314152cd64e589a09667034c2044b319362267222ec9cf133906060c08a1c88b7116c22e83b4965f1d044cc4b2d8cee16f2499c7cb0e8e24ca595ca090c5a2ca63df87a8964f36d42bf4b2591c2177a028c051108d2c8e25f883c964321144d88b1f8e7228f258ec0d907692c6e2f883289633032407348c5940a17b44624b178cf20ad258ac8d514dd26de1f889da8c370a4c2e44503936e186a222ca11088a28744ba850310792c4e240883d0272143437b41139412044c2de4ab995722842588c433081d2c3e06b884c961b0a445034a3f838a070439a8a3e946f032c06783b481eb280c0798a3701e91c36386871c883f107c2cd4b0b9a6234e2584c6b114252c1e1aa8357143928e6229856f0cde079c6154663940603cc51c86628cb3368c267c4cf1b6619620fbcc3f03ee3102544ca0300a61942083cbbd1776041c5014a73942237b46f98e0911da17042218a730c9e205c54485be86af35641ab8d5a960b1c343f487e286ab356c1aa8d58950735645418d5a91b31ac47028def1be516962d28a0e8f031b7c46c894a8eff28140da8a3503651cde3c08aab0efd18d639b863512752c0e501829301e515064b88540960305dc0bd83b495ff25cc57ec45512952ae6340895f0d69044e55c8728821f25d408781130d712bee0ae83e48f3f282c63e880b0d23321c64e45fd8f3e281a25cc1e3036d12c634885fd1439055e25881570971202650487bf10112be6504878908b11326018832881ff03fc08084c906ed1fd665187f518fa321a136c26d148e0992361c5f90d862bde2f684728f271e443c983ee95eb134c50e46bb9416160c35d44dd81962b9a26dce0f1c22136c26e4af399261e6464a4683940a09dc0d7420383fe080c50e413982721a0c5024ae7813a2132490c4c709be284c1f2892115cd2bc64d889fe902b056440a83e495df385c6da8e070afe291621a8df6923f135448f8a128d0b03b452280ee826b28240988135140a1ecc2de458b94221a142c54a7585ca1d8251dc3c714ea0f121c8c39714760e42576c2cd07c927fe57682cf13fe2842576c423072d2bae05083c693471d044d889a295c72b8c50343e180060f841f24ae9807606b2573c00307dd075e50381d7146e0762572c7b705cd25ee0ff820301d1150e4bd854295c7011c570c29f0a1d2b7e502813903611ede3d987b7035d122609b84c509112b76293806d01d904e609c868514212b6e10284e90c231c5c1f242ab85560c243084ad99a8a358c56bcd3110e5) (ReplayFast.packedGroup 6 0x14bc6268b0098bf32d42b94c5d941e16a462dc43101a614bc2014c599c1e291c7084c5780762fea62ac06515f5314e6248a8a9597253c565894a98a314442858b5512a5313e70784cd1242124c07484270795313654b88fe988f05dc2dd49dd8a5e27724f3c34513cd3116149826e930b232c4c24c43948a133c3434c3d8d563102618c30f186130ee6b08be4987326c43a28998986f00ec3414c33853e14fa30ac3010c29185e4e686170e3d30c65fd8a0e985f16443374337860a0cda187c30f141d30a61a282fc878302741e0495192a22adc4aa4c2782922042612c4df1c21308e2188829080530864148ae6983f19bc63948e591ca253a60ec66f0fad306e2188a02982b10c40698402982734ec6a64c1186b618da607c7d7178506166b08be51b0105ce0b9818503651c9661f8c4103fa109439248bf917e2812606cd8d1b0e3002605ce051b0237cc6c88658981332c42ac4c078cde31cc643416187962dcc0b04c0580720d2c1964c03814202c2600cd95117a21e420f8b27119229147038a359c2e16fc22048558142206a16ec2dd10a90f261ed809307910cc61988a35065d1eee3dd879696bb033404e80ec89bf137c27083e48c0b181450748659c1e21947084889941e02fc444475f9b0636441eb8da284ff09fc0d745f58eba1d6c3e28b5c8a7714ec2fa467b8cf61d7a526c9b11499268e46a89e51396268a5ffc87310e92ff609c875e97f7107419446858d0a280a597c9b1165d2fe66498bd719292cde1098739166e09925fbcb691415155e24a8556934b26944e84bf59ab2031c6ad492b8d320ad238dc83d090615a449546c383761b0a37fca050e3619ec37f4bf38d02044a0a9c62d1372054a2a0c5411425233e36a8699119d2fc60198a25037a06c234fc8010d3d2fbe2188a02862b1fa418a4bed97ae0f921f0cd9d1b3e0f9c1f086ae82bb05741e14beb8fd21ffc3f147258e4a1cac1f74be98fd221fa2bcc5890af226825f3cc93193915064e9854089db13b450749ef886227ba5e7c42507dd13b65e784ed09d6280c218865e8a730d6c29c4bcf81a6280a021c739139a2742016c02d00852d7609c81b294e720dc1f74847851209a219bc033108e0cdc19648178bf211ca327c8170c9d06061398aa482cb0ca41968165030128e602a805881ab2f3c06a8a388d0f1a1c53945c38d0e170a50bc687142d0d265e780d5069121d65ae887488bf03545e7845e914f2d74453465b96ba196a17fc0d505fd1f6e06a8bcf0fb516be06a8bcf0b5d16e606a85b88f7703545e787ba911703545e7888a8adf03545e7856e88a70354229424581aa0912337cbcf0cdd163e5e780d50b1d20365e7880c80172f3c0058c6318f5110e34384428c9f1a1c3274be596ba35ca5b7cbcf18c12a2e5e78c5e94fb2d746ba41198cee04e454581190359293e0aa8a7c8bef200443140438086211a15cc2b90bed10362028a4f081908d611a822492db1e244b6402b806600aa34fc9d30d3d29f63ae875f0ad22dba4c3c03301a124ae09c85bc82070a340818b38827f04fc42945558906261c0cac47f032a120a292cbcf16ba03542928875136a1552220c687088229f2432ca47084a24aa2c5c13910ca2b2c2c54be38a2206ba574c51112be2ba45024be1948e20e23fcc7f90ab12f76502803b17b920ce46a883297bf26bc5974bdd940a04c4030c50b0359009e01380610cd92f6e505814f045905060a0812d10a52f662858326936b2a0c6a246878d0e26d45098e5b13aa3972343c687141526d672d85851cb91f4e5e78c610fa51fd664687f4921705442c2890b13e507be4f288d5133d07ae0f781eb01d10be617c89b497af1e3c11e8a0a97ab283c1878b050c1210c45014bd38dba05d450342e98b7a0ba43ae4bd18262118a5e7cc550426315a54fca0b18fe322c54f4bcd941e032420e8404970307042fc8b80930716fc2d98982979701841f24bc98862280a5e3c5a90b4626825e2ca451c0d132621184c89787200c3cb403d8be200f45024079813e0d8403c4bc1940a0a1c139822d046204741f28039035d290e1e48a4307952efe167847c9773324c11c8c9494ff03240b7827714fd2ede11e8c67192a31c43484bb58526034c49c4a81941e102c54084089317169c4c54bb3817e102a5c0c5fb10552dfe59f8415081518e631c80d596fe2e0406a8a02976331cc643892296d302845b44baf967635425d6c0bf081127761da809f078118e65d582448c6f283c2068a5108150d4e36f82b485a70b4c3b8839b0c6e275c31c89dc821304241a98448974f00bc012832c974b26c439c89ea971b280c1498b8c974328441f282cd0bc92b162c18ac495db2bb42ed8ba107c92e8e1ea809710d12e8635c82fc973f35643938d5a973b35940e88d591ab6210469c883715e62e6e2ac8c9d196114666ac85191ab50d761ae83b481b7036c1f24b9986be2e4a542c3c1150a0f0a5c5cb8b132d2e5e4f184ce9727176c52483c7012e0f92308c0810c212e465088137098a11f25a1c80f16852e3e098847e80ef0e3c03b83968b77053409545598b7615623cbc5bb0f2d15ce2dd8572913316ec44c45238b76148a292c5bb0a4915562dd8554971b280c218835b014221a427485da97172aec4d04b8987ca176c16483948d771aec1068a0a970f28441da81311705)))) (q (q (ReplayFast.packedGroup 6 0x99c508836d0a16072450a89db00660ca420a41c9940a016432b8057141e29441338a1106da160c19c8a5902de0a440e785bb0552088c04f81c88673281402c80570cae283c1338a11141216a45928a5106da142c2c189b116b60ce40bb817b04ae2c041fb809f09662a8c47188df092e1a942fc833d0b9201d42cd4339940a016402b8a0f04ce28442dd833907fa0fec54b809f096621a41c4433980b2195c02b8a05141e099c50882a914a2165c0d1850b0b06280c050829316d2155c30d826f093a033c241827303360ce211fca5106da2814285816f047e285412589db006612a4512423f852228140b78a5914a2165c0d1836d0a16160c2dd826f0f8a09cc1a6822317b6027c54b83b500662fc40b28139047d12a60de81ae847f08fc394434d94121ce44e887730eb90cf639c89d10ef61de43534339834a0592154ca090c5a26c439c89d10ee61d743e28aa50526280a133c2670672283c15443398672351413386571196281402c80571b5e283c2c18e491952319c5048b5b110616a410987450e8617ec565895517a60cf41b688ef0b760d341fd830d152e277404f82e509521f8c111865f16190d365048657140a016402b8a0f11962d6c2d488830e861d142fd895518ce32a47248daf04ce0ce46a28acb0a220cf420a8bd3042616ec5288329006614bc205843114050cf619e8e011106084c698834d1262280a1a6cc19111a138c3e98b6f18ea223c291889b0c722d145458a9f196a15cc59d8d51113a31fc6388c87173a29f445388cb16b616a444187430e8a17ec4aa8511140a2b2c5e982130b2e068c2c18e1f140e30ac32f86db0b222bc43f389ed05ca32c42ac8d391a9a29045f28d6114060d541ab80a1016212c41a64a419bda160c6068e0f1c22125426a835b189e2f041ea8b84942f283c1ad84ad882a102a19ec8830426160c2568b6914050ce65028a0f067a0ce419884148cbf232c44185a90e8a1d0c2fd8afc84cf195c4658a0500ae283c504862d13621ce44c989d104a21dcc0aa87c504ce034c501426784ce05dc0bd8c5d1405185630a8a0e89832eac122432d940a09dc0b786a113ed07261da8a971449031e16d876080af283c1ad8057182a280a02bc057141e0d6a02bc0590cae28245058739141e220c32f859703462e940e48057018e10c450140c7940a05bc52c8a09141618b4508850b0d4a1ce44d884c10926033c2418131082a0e1c31b886914aa280a02bca0f00ae10c45014057983222346158c3509c61f4c5b78c6718ea223c65485231412282c4058c7d1916328465a85730b6234c459d8a0500b2195c4d88ba5141e1ce44418a110a16197c352862d142e35146a8889d1b5e18c46f785a913a227244e181c91c02392470f805709260b6c067871b0f86031c6b28a7d114e30345f28d611a9a34e42ac8cb10f3e31c45458387189221a4501809703f9015e5028a0914162e9439c8b730796015c5208c6080af220c5028a110a161a941b68a5114820cb4098848300ae1254125812a976f22cc6ca8c6494ff0b6c1f24a55813a2a5a260c6a1140a142c5b984c118de0f9445b803902722dac0d74a418782280a196c3b5152e00cc512832d174e2bea50bca41060230142ed465f8cbe283c1ad465f9412282c39c88e3141e094460a8a02818f28243168a091ab2356c42080c7106e1ef45a14657941e168c1b78c15140518463378005176e07f22efcbbd02162eea1a6cd61069a2a6c3cb89d918f516962138a1c819f284441e8a55090100ae067802a84e30a5c138453182da2f421fac9e5165d09462d485a3136226620e4c9b1008506d66198a0281e7202c63f405d8fee06d409c86b480b3284c02c8a0f141223544f28a17165d016650285a5141e282c02c8a0308622ed40698a150cbd01662ef8a0f1426235450489b10b4a282c2d48a51178e26642c4821300b20fec1fe8a0301420a4c0588b4b045218440794059941e01642188a0280b3284c46a85df141226c450785a91332084c2d28a0b178e162452881a3140a09442858b5b140602841498b6901622d2c11480f3125e020402a834103920f9429887170a7a0fd402e8329006601622efca0f06de168c60a8a02881f324c64a823984722fb2128c5a5141e09442d482a9941628141548a15176a280a154ca030862034c2074251941e284450988d5141226c42d28a0b140a2d6c1288a050b4a282c50782110b462ed450142519332268461c85df042626fc4e285fb16fa2fac493894b15fa25745b38bd3140e09441548aa114fe1f1432b8689140610c40508936976710c45d94a3588622baa50bc36f0b46305450149ed98fe327449189ed15e5200e3cb8803047b324c64a8af3047a08e43fd48ed9c0e285c4768df31bde1ac451a4bad88622eb213fc1e104fd2f262d98e06949b2c145e484028a9301542a445a59426282452689b100861694507836f1406305660a8a0e9077356441d8d5a990320dc1a887970e4a31ee60e880294e735646ad884114e527b64f6866e985f0b945424ad9983228145038c2d03ce30ba030ca0504ee0182541cbe515062b6263ccd4d187531be4798b51084e2dca1e0c431078131b61ad80e910d10186502803b00c131ae1ad80e907950446088810e98cb369c20f8b27148a170a631c493092213140b0428b851609ba630c17b02ee) (q (ReplayFast.packedGroup 6 0xcd650487db06690d4e56b8058866f13ac4b58b2100ad0cd64058bc285bb09cc47e42a78cfe296212dc0d3052e1e9a100c7c118a5066661b8a0482e71fdc56f8b6a82c723944a540338066282c39c8a08822f169c507403394aa283c505803314262cfc5a28c1b0806034c501411590ee21ec4134033940e00cc4bf8a55140a212c4248a0f0da60cd408a851f06022794628826304c20cdc6028a030a3e282c3a38a070f96279442588490da625fc08b88e311ce252a08bc51f140e097c13089e5108a283c2168a77109621243698b3f12fe0b7408b8845141e10b44248b3f10962b1c4658acb16e229bc1e083b50836050454e8161054e242c35341178332284208ac33514aa00cc50581a31096281c42486d3108a283c3a38b3f0f9625fc50284ed04c2096c12982630b52314450187610862238c24d8499102615b432f8b7302c61a641a986a70e2a04e402a81730e421dfc07b853304021aac330853d022e04523b0c431140e1b4c4bf8a0518a21d1c3c888e1092e17ec2fc87608f23281c36987cb102615b447f841b0d320d4c353813900aa22fc58e4761940a2ad42398b5703590cd652a8b3f182a280a0cccb57154100ce0198a0b0e7228220b2c41d137500ce019833d140504666048c710f3d00ce0198a1114aa283c424884b140e05942d385a908aa232c08c416594aa2cfc60a8a028233282c503856d0b162822019ca55108a283c4248b3f1096281c5058b1709da115419a8b0d0346165c2d488e3140e204c502850b089e122c24c849b0ada24ac501813907821d8423e8917160206640198a090232059219aca0f140a2cdc5288791066a0c0450b4791941629545078b37168a38045028b170a161a942d484ed1bde35146988e1f0c6221146c68daf1c9232a460c888d185630d45038c7d1416138c0058a051412319c4058c751122322c2d08ca118be2cec6a8889d0f2218e42c84b45939a2c523c8cd451aa234c463e858918e2321c3cf8b9d1812229c4c38d390f212cde52a8b3f182a280a58ec7c307692c5e52a8a0f14162c5c2d385a91412232c4258a07109211542c5856c962f295459f8c1514052c3660a8a0294ab295419e8a0295d71b644f28a950f6a2ad43e94a5595d6282c5908a088f2331f45058d4d187629543c88a9a95e3171c512495592aa18f436d849695d713b402b49d598fa2754505456b813a21a2221c4430ad5086610c80bc95cf1e3c2fa4aa198c6120a138c36f04e103ce3fc80f308bd2a2e172880116bd09c62188a8a817b02f41384a91967a35421bac37515cd1a265de868917752a2e2bd8aea842b282c2bd8215184d29f631687b5022517de3e8823e8b6b284c4e585f68b1b16342da4a6d95be16f252cca9b03be17d252acd31187601646ac8d5b190221ca1f9c3f317cd1cf63cf8c0882a7282439e87b502a523360b48a1c862b233418a427184ee05bc1384a4f848a1642520cd65118128c61b38a25882a10324f6c33d1405277604d884c91cf281c40e85fb104a239a4ebcc3b00b221044398af3178527565048c671016303a016c02d0769261e4678c009247365c6d3481b808e1ae2308c8291035104e61f820118810fce63f8a0b13da184449141638826102c0b18330866b0c0419a83f3066125ae2d18a0e928330f461f48e78d321a9a44cc1c3039a29b20f9ca0f0b4e07ca2d8c8990b61148e29185b09137226444d45a18a46226a221c4430b411636221858c914f29f445348cf94fa361a460ca7d1b0915362a68b6e89c7138c5b74573996e15ca2c4cc4b151516162c28a1313aa1624505451d819e1472452c36f1499222e6118a0e8beb11642fa4843975a283a3e1cb5d14051b0e3a08b368a7314e4507431590860c520e0c1c10d851e5e0dd8b808e6b084c550455391c6154a140c7c50501140e3e18502867b0cf4507458b8e6a233a206c40d141d152e2c58a1085bf113c16f44b7896e284a0bdc1390a9504ee09c813a805705ec015457f8afe1e5a3f3c30d0fcd1a3e347896a842f085410b8a9686b300e41ac417182e205b41da488391161e5a3f3c171130d1f866128e0e8a07229428147d38f961ccc3d74771844601bc1154729941e0dbc5d6469f8d3e284a337c66f1426015c4d18a088d1732743fc41038206280a11fc23f17611566098882888bf117c2ac466f942619bc46a80571396283c502868b14122c5c4d88213178e2ed4501468b8cde015c5058b21141119be507833d1405197e4098c5118ad195e34d86ee8b5b19bc3e8457f98ce222a27ec5a309f90cbe2e2832e8aaf230450844fd84222ed2272c25b04be088a254c4fd0afd06c60d98a31036112762728a8a87672d1454540599ac62f9202bc05713ca015c02c849d14120fd446588e3140a284428586a50e8226c44e888d511be27ac592862d0f6a2ad45ab8a4f0b7a0bcc2b0854b07361a2c2d684a90f5e1f841d989d68953281436c8bd309f2281c45b894107ca028c3b88bd714160a44548449d941e0cf4501434d91e2239c4a8433d86de168c60a4339892e0fd20bbca0504ee05dc5ee42a99a7231e2133c20f156108fe0798c9c839306740cc8a1c80af072402c8057141e099c508836d047e083450a8b1d0c0a105211fc1c9140a015c5078bb51405072602c865700ae283c1338a11141218b44d8823f140e281402c8057141e) (ReplayFast.packedGroup 6 0x10cc0298adc94bb106403f838e901f189c40742c1811201c41174121858e0484160402983b200a428749439286253a52cca5d03a529564af803b140928a603f84dc889311241d94a1f80ee31541cb49f7872a115c5948a08933726bc4cd49f395e2283a4f6c423006e2e224b2cabd0ee61d4245ecd97117a107c46485c10886193c2df8e171c0e2914593889787ae369a23dc965145104ce50180d308620dbc505829316be09c405084e902660bde05883e485eb0bdc17a847a9127224c44b8a1e8dff1efc37f43c585ca20041e244218842159c16783968977284c25d83e493d328441f282cb0bc9275611f8c089377115c5108a08804b012401280ee935b29243ce89a1940e23cc1f2814503ad261e0a7829f045d25fe02a882692d7077c0a181d88df72e3c508458f9426077c0f188f305b6163a17cc0770df50b9e17382f907dd250e567894c9273021403683c680a32ab402844498faa281c6168c35089124de6388a9f191a27a247fc01f0032025c2ed83c691cf28243df8bf281730f5404b80fb017123962978ac4837b283c0de8a130e8e2d120dec84513ca1d1c50888cb158e2dc450181171092212c27c8b3f0eae1fbc28881bd0fde28140a281df03ae15b42c58a08837b292456381bd108a283c5018431167e025c4348085126d06f61f288b7027206f20b0c1610d722d545b848bf9406025c434808501dd163e0b08696847f18e43ea8c3518a631cc2c7823f141109fe13f8a04913f0b8456248879c2e07d62df81f49107257c4a6444186b6210a079c5af01e507f663f8882836306c450241f593ca11020f6cc3f188207f45028819140e07d40f640df814603b2059c0df0166089243aca0b02862042420c74715a91eb64e685851416028438b47a78fee2afc5e5479f84262dec4438a0a86fb0df41c08a750f270f1c21c88268f23165c2ce8a1c8ec30d9c5b1475f8526276c49c44bb8d720b6425d41dd935a077227fca0b029e13fa0eec8ab133102b63af8481016a02b40ee475f81ba02cc0ee472d9186284a2c3c9991342084c2c34721813a088a377c65b11650d1616c834506850a6614482988da71d044d882a688bb1d1c22e46b58312169c27b41ed83da0f922e6c29f0b991a46508867992be232c35a466f8e822cc2061c0c30815012e1f285c500960d0a32fc0b301ba075a2fbc143045d112620d898118a5040608084488a0f31c43488c0888371f0462985070b110cde5098145098a27ca184cc6718e217dc50442a7933a2b444cc41bf940603ec59c41bd94fa2822019c033141106566a288a3113e35646ad88411aa220dc59d879302a732742b94033854e00cc2d18a0e80672d6c0df8a0b032a0cdc18482a700662814563884b141e279408b81d109f2284c62885fb0f6a18b45028a030fce10c420d81530226284409c836d076a05bc1298533037a06ca2e1c7d70c722b622a4c5110a16155c4a84491989a0ed20cac195054e168c50741a391c6252a0cec863155e19320cac337108a283c59f884910962b1c5058b5b037e0a9c0d18033140a13ac4f281d109f2252c509894f1596238c2888b57090611fc0ca8561092612440ce8c6f02de094c0d94337854e282c19b8a088a7714ec2a4453394060a5c3e144ed8f561eb44a542018c720802153c2a7067a280a153ca0914160a9c5058a0913622d6c0df87470066148450989cd03dd0a9e5908a0f00ae0dcc60a8a0283a31d1c4e681ee837f14cc0df85a3141d06fe5058a09006613b42908533066e0a9c7248b210e72212c50785a9168a06fc4658785159617ec33c86ef0eda18b439641bf942218c46f78e011b5e363450489b114161ce44058c7d183222342718c6718ea322c650800b112232a462f85b10a42387c2958d45140a05bc0f38c510c5a18e43e08c5318e21e7c6048b3d1aa222740e889d515b206fc2fa878b0f1229cc6b288a7130e30ec6a68d311a7114ce2998b3f182a280a299c4ed141600cc2908a0900ae27b4590451f8036006400e89f689db283c5098a0b14121ce45a284ed167e305450144d79aca229a153c2a7067a280a1a9cbc310162822153ca050066079c60c888d0a3e21244258455185a30d46298a0b18fa138c63b8c8b13d2002c4478ca918be16c44228d8d158e39246d78a0f1412319c39c8c71190e1e7c6048b3d06a614cc27585a9168a387c5098e010a5635146988d511a722e7444e8d4d114e0a9c6f6867f0c722b644ea887303a201647078e11119e135c6ca8a9b117a21e443a841f164e1d7c62142a7995228140f38c19111a30b461a8c53141631f42718c77191627a462f8a0918ce31c43cf8c09167a35446438d31173a002c44785b1113a229c69c8d4d14261ce46c6816f0c62142c316867f0c722b644ea887300b2233c6ca88bd10f22c9c21a85c30b66133c3af887514e61e2c15345338a3e2cfc60a8a0286a732a4502803303ce3064446851f1092212c22a8c2d186a314c5058c7d09c631dc64589e918be28246338c710f3e302459e87390016223c2d888451b1a2cfc7248daf141e28446f783530a5614843188d451c3e354444e85330b522d1470081d113aa18e456c43539416282439c8a13139a283c58a8b3f182a280a0e8cd3b03a235344538353130d14ce60a8a028a3f282c28f8a0889db13b4337451f96421ce44d8894300ad))) (q (ReplayFast.packedGroup 6 0x197e50784310e1d067632f84e1098a2d6c0ce472b914a283a220c419088106d650180530369083e03783e4812301f40488369041e2c3a331cd8d13c517a615e85e88a83282456f8ae48787383c7088929123e30fc6208b17168a2194502872b03ce281a078ca831875018e0a8814b02921504505402f805e018c07840f59406025c49c80f4810b280c05084370cc602141e14059987601644da88729807115c22c4013802a004c61044b59426051c26284b48b77276c2dd83b494432ef45dd81070cc214622f1c6990bc50726510822e82cf0e3c1ca816703913006187840a8f33089c3cc4bf796b614845654bf39422142c16786fb082a2c742e382f893bb276c4ee4a598fce0ed2443ca590a1d081e10383da811329144434075811201d41ca47218b0a273c39045e782de179a4d2c9c313492fc65038c2b10322f9a342c93718bd18a62b489570c5227421f9ca0307e625fc342481b9406130c2628377086203dc102881a97db283c0698a0280df282c04c806f04512f065e08a04979f16145e744e7861e1444273871c9127224c6ce4beb8a161b3c50248a198fe321a44ec89d114226d46a84b998aee2e622c8c6390b212b862ca859914390fce02984330d090f2e503814f15c1056e1f98c08824f049c0ad83ca97cf30d4629439181d20e425e8cc031415231e22888c692371f2c48d4a1b8052286c0ec4295804600745e840ff940603fc07a417d82fa034c3618a08850f0a1c14a8a1c96a710745a94b77940610c45bb4be58e221dd438944a394121ce446a879a86271fc425183128d7b322c65046938d261af2037c06f01120f1a250c10f1341126624c84a10a1d2f764f28bdc968b1cc45a24ad786b62b5a5eec4f91701129628c8c3a893f127c2524bd18bb60b246144bcf939a2fda5e5c5850af6267a0d5c13903552efe5df8a02978300e40f181ae977f034c5074bb1940e014c503814b0a56143a5d6c45710cd2e9602a8b5b0e16143a5cec94b16aa2d6c28743298a220ca25c7cc6701e5224e4498d9e970317ec53d4b6f941e034c501454f8b0a153a5b5c0db04592da609b847c932b2814285899496bb2ee43fd8af2932b265450249c1934e27044e84b558db225cc4a5499591fa23d42ed80390fed25f622b8392918f04bc46347f98a2213ec4a9479b8ad2158c56446ed884600ec46845d1807a1bb40d644d1859e1faa265c35b0dad117e2e883408613035463387d70c72106c1848a090ff2117c5fc8af3000a07b225cc039097104fe097813e81ff03fc26584d112f91a0e6208c3f192632545fc879b0d5500d61f288f3006a1a0a4acc95912550cfe6a68c3b067e356a443ce0711ae221a3b3c583156117864b889791426281c17085e0888311045074193813e13fa08bc14b096d0316424884b018a0a744af88cb165626543ab40c59406045c59f8c1480a30314018805082bf018c0af8767032501b6036808104492d163978bcf03d92336362817f0d9e281c148826e833b0674509419383262332241ca1102621144241484d919621325a1ca0502de066233ec67d00060fb259cca0f0862285a0cfca09136218b43ae419b81ca066c0cf8a1c966f036c0a283e4966b10641c9435f86be26620eec84903b92aee501809d169522ae455884d935e2b22047c07d011e2132517c6ad13a911762b4856308b91e0e02380f68eab243c16d8a2e8d6b0c2c35a4539960a2aec29c42f78b0a27343d688ff05ed1a76505869d16ca1d543c14b3183be04dc0db4abb8b4e283a4abc5690aa2267a4a1c36f16c5155e288894312ae13ec2ab45b5942625c42da4aa1962a2a6a53dc8d512e2252a4ebc1c3037620de46a897114f51296252850e8683272c59a8abb132d0cfe61d89d7106e3562076c341067e03b2532c8cb0f090c5640e831493ab28441f286b915411df60a8814f0ef9259e1858b4892c700f432e4311862223e2454ca05026e077c0d8488b953a2cba1a4c60d0e3103561a480d514090f0e17183c28be3283c297888a8adf01544b180ec8a9b153461f84e3111a306460b8a65188109065048a0b0f1e09022a3ca0f082a22a2286ca110a1a259a289ca0508f6144a01fca050be200fa092c03d0a8d0486092812081e703cc50444918a5e124222fc45f047f15bc11f4051802201424b5c56f13a91eb64e587ac8dff1bfc502454992d6281a280c5010a9128c65188a0e9653140462849a3908a268a29bcb5b0a6d2b264cf8ac913311cde39b8a0a8173020c05c40df8436037a1f6c3ed1b39106e20d83b2963b105447c45a58b4a31aa33ac1c3039a272c33a4b17803a00640f64b158046007c0f643c38b060f0a510c45713621ce4510474d8d8a1d32543ca0702de2a1a56ac09f15aa21322f5c5690bd62a3c5df4b0d81c606b242ac855140517865ad89711426160c2f04af194060a7c5684ad99426160c3504ad78bb6290a56ac385078d2b4650180a116952b3e4658bde835706ac502405f89f6017a563ca090d022d9c3df8b5881b7076401480da957b0acc1734aaf8f9e0022208c41708222d42035c07500d60892038c08900e20892550c2cd019d0fb66cf83e707d929f650785a714b529de3a089af133d203e508845701061e7635c871a8cff28244d7867e8223203c504410f940e0a5c3ce410d821e044408686b894eb189c5a14a6f9406) (q (ReplayFast.packedGroup 6 0x86c50184310f86284411b870906da025c5078a1106da015410d8a0308621f0c11b87090c5a26c40b889b10c5a28444f2805504c6037c3d285a30c46097c130813507e20ce424b8a9d16a61dd42ee4171940a142c3f3817116ae245c33681350ac2156c4798b2115ba0ffc45f4097859e025c50882cf141e10541ad821b140610c43e187b504c603dc56e8b39061a2a5c48b825f0b3a09842cb861d118e19b401387ed03d61ae423a8a2d166d025e502850b0fce05c448b83b50cda1f7c09886fb090607840f188870ace1ae429480970aa904d648b83b50fbe04d4429460996de1822455ca030862028449748978cda078c5cc4237941e0d6c60a8a02820b08dc082472b960a191c322872b10e20ce229fc7c90a7d1a1e633894712dd198e7248d7d1b02365c44b88bd164e37bc21a86871156198a586ca9d0da52896507835b144926e66338c1c92df27745988b9a91a71ae450c48c392de256c4a7453b8862283a215c30b082a234a092c9710f010416156812481df230c53b40979406025c082842b01dd049629d812485d300ec58642af855e0ba24a5c0a313650c261878971129508f65d5824518ce31c46438a0914060c2434581558bbe08f202bcb5b1566015a01bca091372055422c80370eb52f862188a0e971f13ec23d8beb129929b66158a07101a16e45364b5395061c7a450ca0918ce1ce463888a08b9b321c4ee40899c021f546ca83d71172369c20f8b2701110cce167833288c31734505436b86d6283a1e6c5db06b60f32209c3c10fce1182103cc3f1882104c10381ec967b041c0f64b3b8d7a31a449b4525918e1a841f2421193de280a099c591183a2f0c6a28bff14421492037ca0b0422280c0998293086201ba1a9ca110ac610541a949df83da307a177ca09135e277c3a882ef07dd0d761b0835c94c71b0460e8107128109ae1378a6304d52cde3d4871a868b14ac029843306892b3e26b823b0fad29c62c48bf118311326167830d099126264c48a0e936b293c60e480d9856203229fca41114e08ee4da8d4c809f280c027853e845302642ba823b045129b660f8a690d7d299e3f88b6a94a7125c54a4783940603f43c14905920a2f82514c9931332084c49844db8fc2041426d46398bf62aca2c4c63918a61624533859084cb034c14b826493d31a8c4f44887910e281a4eecc6714122e6c3dc880b18fe30723dbc7b714d905ce502850b02e500de3e281aa805f00dc017832691db314c4c082448d0f16cc4768686931310b41808a16923730744c086c08187030c50743df86b6294a063c8f3018e0f6647983d907be2d4246ec799153d23462c88c1c85830b04091428d83d607642ec8145008e176a11aca0b051a08d21c9ca090c5a26e4473407386b60e4c36b807307c912162428a710901233e6438152848b0914629858914ce293a406cc0d186a16245f88c19149d08065028c171032080220dc80d083511263808799111e1af422448c18e021e644478a9f08910bde4e582f68c53154431442ff981a0bfa453cd67118122766b388ce8faf359c45347d59aca233a3e8cb3d11391f2659e8d528f832cec44e4573993e15ca3dccc9f181115362a68c748f63153463b400b8a9a002a271c4e318e91e662718c768e03138c00540d581aa1f42360c0d50fad1afe06a8c728c7318e43e0461b8c721f52122c2450f8100d60b78034847f08fc5c74123966e281a090c123024116ee58085ba8bd700344ee45e38bd62842079c23f01e5174636087c90f621eba2a1c8dd0a850de635f85e2860b282c050861a82fb169c0be41dd827217420e3c1c703b90146182805085af0d8451442d38b0a0b4a095c16d0255004e1b88012852b0b5c14a421983f61e6205eca0f01a2168c05e821906f22622342ca9d04a118d62d48a0e843b34c410e453993ca2b3a291ca971671130642886348837223c20d444998be148a20dc6850a450ece47188cb0ac1087620d889b043a306444684e318ce31d449b83b31756091220dc21d18322234271800b111e319c63a421d843a138c3ea8bab048908760058c6718ea223c2d0889b195224dc507821d13ca32a210ecc0f043a1d1c3dc8bab048a112448d853916ba282210eca0b18fe322c65084c11412280c5fc8bb919261074068841b01a20874504441b980a1b3c50887011756091420d8c17007605bc468830f060e204c53d8ab51426070410f85ba8e0311245d5824489832fc426087d4843f0fdc24b421d8616169c148874101922eac122841b0e02305c10689db043e087401d859b109a2d4c5084c0f975609143ea841b17e2305c48e86bd141103460188187061a0342606c2450fa930164f288cb0fdd1c063ea841b17e21c0460b4b5d93ca1ecc399891b0d9e2ad43228b458bc615b235eca0b18fa202c35e40e781f6020c0734b3197f22c5c3988b5c9657142c5984b0f93ca23544204ae58d82168c19c84970bc62a72478cded11e237ba396cbcb0b061cb2541c33d140529365018097127203ba494cc0115f904ae0a5812a8b5f2cac50841fd8b5e07f248fcd451a9a03c2452c35b1499150e34d85428b6b1ae426f85b486a72844167836705f107f61a981fc90e7108c561838f05a20b3c55c4595867a280a0b2c165141d105e5078595082e10223fdc1070bbe1fec0ea46638cc6133a432c30f1671) (ReplayFast.packedGroup 6 0x280a00bc66d002e292447942a38d3a0a5c3d789b30556028c3be8b9c82c3280c02a874113ca284c507843102c21b3c1518a11012e0a5c299891101a62ad41b68aad10ca2ce42768a9702962e9215fca9d0e3e19dc2ee876d0a890a8e4af88cb0ead05865018a0f0862284c05a8b3f00aa1d044f28a0502c22e8c1518a13016a2cfc5018a0f0862281402a853305990a8e50889af11962dc452488f3012e1ed414b816f01a61ebc151866d10ca0afc52942cd982a05a412f812a82d30db452c4161940a058405a86d900aa283c501874113ca05d45098b3f08622e8c50889af11962dc452488f3052e19b20b0ca0f1406034c50980b5167e10c45d186d9140a05d402a816102d20a5c501416981ee19b401388f503be23cc35c8b9305b60b3417e857d0ae212640b48b510ace27520b0c9e50e82015405a8a13141e28140ba86d914062cfc2188ba3135e232c5b88a4911e60a5c33641058a9e2e4a05ac0b5141e280c21888d500aa2794069810514160bcc42040b5940601543a089e5142605843678097052e24445078ab5160a10c4455875701ee14cc505895f08f628441b6833d16ba2ab45978999004e19b42b485e3082a02d40394219861e28445098a9708ca04bc506860108f614b20b0ca13140601543a089e5140a058404b87b502de0a8c507843101a6086402a8741012e280c4f287b5142628140b08a0f01a610c40828a0b054605bc36c833902c2283c4f288cb0b462f7a19cc3ef14061d044f280d30862168c5978339156a252c31143ef86b62e8c5098a11086210541f788f3052e19b210cc2970f5e094c2d1865115ba191455a8539124a1d5c508851106b623f452483e510ca294c0134161940a284c50180550e822794507843101a605bc0b08741140a025c0b78a03141e10c43da8a1313ca0d6c5d184051406283c2188a1304320d6c5d18741140a05bc02a89e501a6041450586d9052e149c336802703be23cc5c983ef0afa15c420844058f5e0a5c55a8bd509da24945ad870b13590586508835b135e232c5ef89eb01ea05844798749122a0a5c3364161942626bc4f58431003a008c16d816108261a5a10cca0f0e82025c50189e50f6a034c151862d00aa280c21884030e560dbc4a5855f067107ee64a8219192500860118021173d07e60fc81fb14e5089e110822714e5006e00c801b173d0fbe1ad83d10eaa132a1cec46f08d629721b3cd3106f504d63a0813481df2734077431d96da07b201bca9b003e356428c831d0c561e2c01b42a3854a0a8c3d74363940a305c39789b485e70cf450142ad9a9a16da092c8d513ca04944eb888a848f0c2c51241dd8b5a27720ddca03086204120a4cc3511d904d64f2884c820b280c14f89f0815731fc156408d826a0414322873f07ee283c20a8a1308be1ed402a808d141e0d9c2d18c151405023658781d113ca212c59f8569135e1ebc4888a110e0a062c50282cf17d62dbc2658077072e23cc1e7899504a6091c1398279080a100c0ed85d9152e10bc04680ab0aa904d650581050c8a1cfc0dd83f7038a283c509845f0f6a04d419e8a02826b279446a87af1222222c2f7825f04a6294409a818b14160b3c5f5899517821fac5b085f7140504d650880ef14062ce45e78149152d04160828a0f082a284c0ee8b0f03a2279406f8b3f0ad226bc50882cf072e25c417988a514061eac09a42f3942607444d78a11139a2794587873308be1ed402a89110f5e281438284f903160c0c0a8899511ea091c0ed421592da0fba0eec33d140504165058a0f00aa04145828a03053e27ba082ca0b141e284c22f87b500aa041450785a3141e085450141058e82279446a829112221ebc50282a50e0a1b7c0c58b0d104217bc12f85a704a625c42fd89510a022f0408280ef0bee280a082c5db04a60d6c20a87b514220b3c51687ed0ad216f4179813902f6077408280610d1a19543178363073a151a2fbc35b0862028417b45ef86b63054501421594620854183830d0be117361e885db047217da257c4751016054a253cba9149e319c60e4475983e11d222fc7a1012d0bae509845f0bde0bac30643498dbe0d2200bc4af094e221a00ac017002a2a5c4f943ef8ea60fba2dbcc3b113915ce03b8a2e8ac3319c60e430992ce0c245a4452386d216ea206c9e50e32235433a8b3f10a213e420684bb86160c2219bc33709750b0e18382c289d72d2457d83308907319c638447598fe321c4dc857287ff31fc3438a0a856334c4158437b9a7214fa18bc9710c710ac6157833f0e5e3072157cd311a9a0cfc61d8aa118390ab660f85cc846f307c2d641ad8fb201620b6c2b1055a1bd204bca0f00aa08dc4f28097035a213429c88cb135e267c38482af141e280c218821b06e6161452687c302da232c4f287ef04c613d459c416d940a2924479866d02da098c29142af942607444558a0a835b08dc2d18a0e82e30c2459c4105940a142c129826100c2258c0d640e38a9e1fb204bca03142208dc4f28a0f0e12086c3da8055012e283c02a88aa812f282c3e387cd012e284c46a8971139a250c4ab80df1552105416784570dae01dc1cb81350f461b3c502810511e605d42ec81db132a13ac0a880e30b6e218418b865d0caa208c15783630c260dec3ee4135941e10c44f2826310ca2a0453d40df950620ca04bca0f00aa))))) (q (q (q (ReplayFast.packedGroup 6 0xc310890d02ea2f720d5c9e5016a2df42888a0511520934507841906b627e40d58569099600d20d5c74106b610644fc851111521ed45028277006a147c1e88b35145a03840d585bc8047008c0a1822504721d72126c027016a0494507891d140908665d98a0e837b283c05f8864833702641ea814082eb0bec2a54169923a28120a0c3c50f25039618786ec819b17544168439185d02d65018a0f01a6005c0138a13140602d46028a11141e10c41ad89e5113e1b3c4558583008e05c45d186b9049a292420a886510de102c10c83f7024e2acc5ad826101420a7c2c1814f01b628544c340b584b228444658a0f1406279405a86d9122a204c14740b59406281450782591bda28440cd835b1426009c050843110d223d45d58c0d0e0230641228799111e079c4f28c2d149e307c3fa81bd140a079c60f8415135e0d6c5098027014210c443488f507a60f3c5d1889f0b062d7c3da829f07ae053c7008d450e82363436f86e102ea2a740ec866d1b5e35f428d849b0926011c7078d3102e2226c05a8a050fce02842c188fb019a261c0a080e515c217c205acc670b5a12bc5d787c10cb622cc20f88c9016a369c6ca8a41044e07e428c80d314ea05a20dec2a3150d066e50182cd141e0d6c50980271406028421888691746160c5af829f029e22ac02381710d72281409b8a130e822794167850b02de066c0e78a0d11c606f2166ca11067a14e2151cbf7061e0a3e432826314490966507835b1426009c50184311746227c2c189e51156011c0b886b9049a009c5098a050b06280c50788ab008e05c41ad80a1086221a45af829f029e05bc0cd424d839e283408288e31052219448a41bd8aa611345ef847c8337281428582cf02d623d41e781d9132a14a428d849b033612220d9c35b014210c443488f50b062d7c14f814f0db205d433681d9008e14a428d849b02e205ac11880e90ace14241678488824f1b3c55a8126835f276c4984169941e160c0a784ff09ca2854302412d8472116208bc7071801009e0138bed131104165098451022d038e36c87d281130dac1af402793ca009c46a897101122acc5018b6f10c902260138a0b139a23543a089e5011203bc0e88b63142215a407140eb90ca280a071ca0f16de28140b78a0b13ca037c1678415072e26541298bef0805022619e8a02806711345d186a3145e011c44b40279416005c3a089e50f6a00cc3678c0516ba280c14b808911c62ad45b781270c4221945078a1314060d6c2188ba307ee28441b682cf155a009c35c871b08f614b425b814b152e285a044ca0b00662eac6068b5d185a30d447687990d7a202c63e800b1122280c14b8c050e8234c444d808901d600cc4f28a0b14263014508808914062dbc4328ab316b60b3c5ae82970e8205bc08785fd01c6283a075cc17149e04147248a0f0906321c0a9835b14222dbc16783d71afa280c50989e51b1a36bc60a80eb04c21a2c01380e3162a1582093c8e1092e17ec57b4105867a280a013ca03008e009c07b40e381c605c2044c62d169a27943a08b5314061b3c3da87690eda1ebc2ee833d0c8e222a019ca13141602245018d8d18fa202c50281e711960f5c5d58c1916de21945758c2d149e091460f8c87111a1e6435e81530e0222442d881051c9200cc6be8c67183a1a2c6d780eb942628443188def1c3e03aa019ca0502de280c5078be116ae0d6c5d188cb1422281428582cf076600cc25041059196284414b816f11c6284c55385770ac614ec5d1858f0cda011c2858a2e8113049c6be8a0b101631f460c888d0e02224450281e714261d044f28e1f14062eac12287990d7a05bc14b8a0f06b6105421880d3174621945758c2d149e307c64381530b620cf4724812d135e249c29c8a6516e221c44e189c91b5e18dc5248253094223cc0828a4b0cda37b4698851112ba011c0d78b430d12316418f8b951ab21f6c044412d9406034c218835b052e28140b78a110a160b3c082824d025605a404e84dd157621a41c28b910fd903ae3e883670cb62eda066ca0508620d6c5d18a4911e61f9c3bf81b308620d6c5d18a4911e6033412c866d008e03ac5cc812d156106ce3bf8139140a1f9c218835b082e2ce420185510ab616640d98a051782011c28283210cda1fac14780e883672e640968b59152e115c1ba4105859e2814285843106b626545e088fd020a1faa093ca0f140610c450589e50e8226c41668a1316e2034c07a8127140a05bc3f389e50e82284c4d88b7116ae142c45b81b304a63052093c12704a63052093ca11140a05bc069843113ca282c4d882cd0e822dc419e8b2f054630540de803305a20c9409388f300b906ce2188a05142623f40d983e50b1e0b6c1e08916859b0dbc1b9899280bb2f8c02e412f94220b3c1ad836d083a0f7c52e8917076a04bc24240f19a76353407842a39196279459788491096300420181bd09f22fda0fac27700762caa0b8c35b08622e4a044c68b1a8a36340ca8baf0cb634e463c808882c31d2c53d40b59c3e39240fa8daf15dd025e50982db098620e2046c427078d005e3a089e51406058446a80170d9e025c4888b0502e1005e0b088d5016a280c02a874113ca281404b87b5011a05bc507843101a606ec50589cd05e60744151816100aa02d45078a03011a2cfc2188ba3140a05bc36c8017052e) (q (ReplayFast.packedGroup 6 0x1abc42b8af8831b063428942f5983a2cf448d42b38e6e30b210aca050f7e0bd4159821486cb0cf4501435f8f1219ea15bcb0b159d08fe15b823e86a70fa41f58a1c869b19644c142f992be11ec17c4333883e0cca1a4ca110a1627a21a2c3d7064722e4491859306450c7e163831e867726045f34339848a2604123431991b60c6218ecbc506390cde03f87f2866726a4191432591b60bcc3188dfe85e337cc17842ef9a621f02174c2ef1b22107c174832391922c9c190c2c7178a0c7e221831d9c2e0c4a18cc2c71c2e1634189c5bf05850c262d988d685ff16cc70442f3948a235a178ca451c110bbe6ca88ba85d336546d442cd8e022242164c701111d0b1e72485c08587392432742bb8a4a284a151c58512090a7e31a8628851f2adc1a44035806a281210bc217141d03e614f80f8819b0044066408b8116283a0fac16f03e9015e02b8a0e802b0054507422987fe28220e6c3010689032e06585ea838b07140e6895883df26bc2f141b38c8e06ca0e3c365058504be1148a0a81ab02f406a40e18a86284a028c1c3038d00360068050817f16a45a740bd8b121afa054c28f002e02fc05e88d50e82279433a871910a213e450789a30832272c5b18a110f3607bc15182cf15860c2403b8a5d0b6a121c23e80a9152e03845fd410586d2271a05fc1051406284c0a7812f141e02fc050858309ca197a097c12f141e0d6a097ca0f020a280c05f8af1051e284c05e8a11141e041400b8b21140603444e38917059e106405f89f90b06197c248826104be1492082ca0b14060aec5098a0f140602fc00b828f14162c8420c89e5017a28441ad89f9108610c410c836d10ca0c3414b826104be206c3c182d7025e245c1da845d020a149443d887716b60efc1f942bb851e005c3a08a0f1642106405e88d513ca19d438c885109f2273c5b18a110946283c20682cf15ea01dc18485b5107a11f4278813916ca2e02154c44b01fb148407e42a392e22bd42ab881f0ce10a3e50785a31406283c20e872884e3284c2958336848f0bfc62940bd848e005c09a80bd140509662858332849b2d6c0ec4247940a30145078247002e167c09a42479112280a11fc2bb0de908f610684510a6108ee227891713b61c8210bc3010959076e5058c7d1016233a0cec31316d5005e00b8a03141e169c0ce41d1824a08f2087c10f02e106d616388f7073e0e5a0d9c6cd15ed03f627d86b48017002c4478c670a9903e605080fd008e02fc21880f88363052c27741ab921e1bea0cfca0f017e197a0cdc19b099d06761238a0e83370aa44f141798e5e1cc418e41759b1a21e40a08d9482d3363445983d682831f5411d889c824b2ef43328bba81df31fc6a28d8d0156307469c833f1a9a22746ca887881bf1b644bc8aca819b280c05084310c21030636c863e816b09dc574408b883a0862043ca210669008e183802280af10c45994033808e19b2013c09907aa28ea012c5dd0bd1008e01d850b058a2fea00bc017004e2fb40da401793ca02d446a8971002e2acc5b788651405005e502816f016a00945088017141e0c3c4f289af0e82235450184310112105431b4017983205a45ca80b5004a28446988a0503ce23544f28b55185a2df44ae892713ae25c43c089af0e82009c3968d45002e387c5018bab053e028404480cd02820f4447a8023140a25c4508850113ca1e0446a8b55135e1ed43a080030072011c56f87b70cda0c6431082ef0ffe2f72011c5db081e15245078b5f0956008c54e838300ad008e6be8dff1b5e0f5c050829f111a1c042c48799111e164460f87f5113626bc3a0872d0d621ed46c6833d14ee03bc4e289bf18fe11d40118689047e1f043108c6706ce196c3dd88b301e2198a012ca03004a2dbc4324025804e280c050829f004a02d44f28a7b11aa2d5406f8a050a1605a44b880170e820b3c0198569135e283c1ad81b3082a2aa403b80c10b0a16040438a03140a2d2445b8b4b060e1562043c7ed026e152423e817909c214dc431853d0ffe022c41b83f7010d030620a835b059e02840668a8b06b21fb409b847d033a02ca019c2cf1406028414f89e512e21e045be8a7b11aa2d542858bcb011207440f780cd138a26fc507837f086206cc5458415078e209c19d80c1116222d421e85ff06b2176c21d80b30d52193447583231259009601389e5016a0a442b1857b154e25c45be88d516aa2814285801714060284066837f004a26bc4d589a7131a143429d896911fe2a141e380330b560b9447a886310c20c8c0a882f103b624b402384de804b02d44b880270af6280c05082910ac6037c502850b0f6a1d04507843104e22aa447a84570f6e00943ae85bd0b9a0d342ae821706a5037e05a8a050a16009c5078125061e2d2406f4125816a165409240df93ca1d0446a89b11796283c06f87b514060a7c050843102ea1b4c59f87170c12098c07a83e50286089411c819e82eb283c46a89e50e8226c45e580df154e01ba0b4c169037a280a0b4c0b512e2235401380170e8227940d58a11135e1cb4044819b004e02d40d58a11140a283c3a089af13ca05a4502891d024905a65be8a550a2225c43c08169054e05d40ef819882eb106450889e50e8223544d780890f6a28140ba801d07a20b245c48a3316b204e41744175942226bc502874111e60f940d885410f6e) (ReplayFast.packedGroup 6 0x2ea45b38427048a2b244cc899f096224dc6388d8d18be0bbc32d88b3004a31fc6438b9b06ce34e44d48d4d164e10d446482c708860b0c2df8e17178a2f246f786591b2236041ff8ac680c7305c4468c6709c60f5c20e82491afa284c3188e01015207cc70f8daf057e34c46a28365043a28146548a0b0d7a1ce462f82ef0cb60d34054824f0b2e16746be8365043a32a460b888d18ce138c35e8c5f05de196c1ad8a0507e60f5c20e8249142618c470081f31c3e36bc15f80c9000615a45358a5d07a60f3c0f881eb05ae30b45f38c710e7a0d9c45c81211b1a0ea41d283ab0d2e17cc60084bf152e2acc14c80630499093e6be8365043a02a46548c17111a319c27186bd18be0bbc32d835b07ae10741248a130c6238040f98e1f1b5e0afc0648003140a05440cf870f0e96109c2178ab3049e25e46c68c2d116608521a6cac916e2363435088b303da0ba455981bd17520914638873d06ce34e44d48d4d164e10d446482c708860b0c2df8e17178a2f246f786591b2236041ff88e6804b1dcc3bd802508b10be65ad8979143509d65098583029e24f405480c9083a088c2cb859d05220d6c124836d0ad229ac1c88275154a083450a89db0186011446942e989c61af462f8baf142618c47008b5b12f228346168b9f17ce290463889a90e7a2c9c69c84351a9a232461d82c71b02110c6c8834d05850b5e362875710260be210ac12104290afe31a819f1405093e50983bb074a0ef434b842112e909261ad89f88447181450a8b7a8243138c35e8c5f07ae35f42b489af099637bc0f6841f17ce23240904215942618c47008c17111a2ea412287990d7a317c5058739101631f46a28a051afa27e41eb865b18ce22cc638873d06ce26a4593843506322f2432c8d911b0203c45e187bf022205e4253418b81220f920b0cc17175609120abc739139e2b245b1807f1585036e2fd8ab316b625e40ab80da82a309d4423411784921cf205fc3b500621acc3ab4003940a06240c58183030e045c0018a111196257c50780c90a5e10743ab80bf0e9e0d4c1c98a0a813f061c530836d03922ab2001ca0f00062354509836d155a060c0c3852f013e097416b8a02813f305450140038306061c507852f019210741b28117136229840c58189140a000c1748a7b02c212ec40e881f04ba102c30b8b670d0a282c5e585dd02a2088c04f83b90ec62ab2001c183030e283c1b28117136229845028a1306da2ab40e48a0b0e7208544c98003103e0afa001ca0514c2061c08b8a0f14260db455681c914161ce44d8818903063804318821516e21a845598b5b141a02a40c4811706ca282c4d889931092060c0c38a0f0a5e03240b283f715fa30b4502818b0eae257c6f787391a8a36bc10e8d311c3e32a4127825d00f60f94001836b0c5a071a174cc5d1405093e60a8a0284930914638421598ba280a0e4c09f0966160c0a789db0392088a0e3ca0b0e7226c45908d8d182e22345028c6714022be42718a730d7a228c62f83c5175e31c426b873d116634e40dac41f1a9a232461d82c702ea0c7208bc117141d050e4658def182e223463384e31a621af462f87c10cb60ba2090c2c718e2110c39e83bf0585045e10a837f015203241b28a0507e6061c0c1835d0312387c0c58ca9022e23544c78a130c62124452e807f0ace2a4c1248d7d043a34c460b888d18ce138c03c86bd18be1f0432d83f70e1e0e8c12e8d8d075a21aa08bc423030e060c1ae89f9019228141f98a61031606240da811712e2100c03c8aad152e00040e386050be60edc1dc85a904ba2acc3fc881f02422d9c0a18957139a088a08bc3f3036a159c0648423030e060c1ae89f90312284c248807900fe282c54987390492045c38785a904ba093c2ce854f156621ac5ad83a7141a1a5c4f683ee8807282c39c89cd16c2317450143ff9876189c28c43ef821a2c62124c18703060d7403f8a931426108c4fc80c904910dfe10a8a0506ca0fcc1f78d8d015203240c3818306ba35f410e8d310312387c0c58c17111a32a463384e306fe2354509863109220fdc03c8a5d0d7a15a462f87c10cb60e8a1bfc3f30192108c0c1818b03120d941bf81b50ad2010c5058079155a2a5c00086050b5229ec4cc881f16cd0dfe211818703060d744fc80c906ca284c248807914ba01fc50585690ace2a4c4c9863504921c3a10aca11135e28144af88cb0d020c6c3ac80c90846061c0c1835d031606243ab80bf0e9e0dfc505873904290e8e24b88cb1bde23547008ad31afa36bc4c482e8836b0324211818703060d7452e8aad152e06d42f94249885e0e8c50c886b098a043412489ed16310fce16882cf14221a044d7867887df03240c3818306ba0d941f7807914ba282c2b48b1e87df2ab454b81c7077617ca1f5c0b70c010ba660b888d18ce138c35e8c5f14161ce463e8d451a6228145d5824518e21cf41b38d3905d235346c082b11876293c61687bf022217b437f8a72866722cc199431d88862c9c18e43e98586110a1e2cc17111a2eac0a4435392e2284c0c38a610bc2160c0a78aad13b621b404f81c909fd07de60b8bab149d07c661f8c4103ee07b40f8835287831e2c30f8458877f16fc1b38b4681ab03545cd4385857a11621bfc0790bc22ab21afc5d706bd0cee19d858886eb1f1413b8abc86df387c2df436b9b3e))) (q (ReplayFast.packedGroup 6 0x232c4af89af0d021d6418d8691022e048450580a90286084c3a2874313160c5a0a1c11712e203e45028003003228441b288cb12be26bc340875906361a440908a0b01520a4450780c9054e267c17d890301fa177400f881f0bd22b1a07cca050006006450883651196257c4d786810eb20c6c34881170242282c0548291141e032431a879f04d203e43e28945127e0b9c0b6823f0286283c0648614828720b43ff890101fa2742090c365135e1a0405487390086273417d8a65141e18d406480fd052e280a08bca0f003228444d78a050d021a4409082fb022e257c46580030152050c505816104261d145b38735131605420b0c0a90192000c0a18a0b052200645088a05024226bc340869105f6045c4af88cb06361d6407e85a70eae1b4414e82bd158d054614e8895053609f20a1c143052e280a0a1c117003228444d788cb0e7228144af86810eb2048405480c90d220bec18d800301fa169c3ab829d057a239a090c117003228445028003141e0d94465890904262e2c2c280a9135e264c50582911426053c3b8822b0e861d144c580da822f18d4507835b137903f64af826901f2297c15e829c81f30dd413440198032283a05cc62d08b10236109873909fd01c64078b8880db16a42d38251129a01ae36886cb1539018e45c8c3b083e050a012c41904922c5c58a817907be2cd43c585691805007e2d385a915650066064841d004a235403889b1003210b40068301105e282c39c80f9081500661b2802511aa284c00c814f0b0602a40648003052201c41b6841d140a088c00f809901721dc4035806d0496276c0188b18803f000c00c802511aa284c0388a0500c60d9446a80a90522284c4d8836d11c22b4c39c801f133a2a741f881c913b60ed455284630f8a20d2031c063042624c450140638192107446a8a13029e2b6414889b1011a0fc41868497008a1894031845881f3284c1b9852f13d606c205cc8d51426053c2c18291136223845698739003e267454e83f10392276c1da8aa5045e118c3e2878f17f902360548a1305220db40e489db076a2a9423187c51069018e509858307ca08e425a8695045a0ee41d78a150815007e14889b10ee62d3422b86250966093424b401986ca01c450580a9004a235450980fd1c3e18c44658def1c022b4c10e8c17111a28146548daf011a006400f842507ce319c27186bd18be34c4177806310ba2d345eb80b91405018e6a28c17111a319c27186bd18be2ebc5058b211b1a1ce44d88a05134a27ac4e889c900c6135c459841f11920b1c22182c30b7e385c5e28b2713521f5461d81711a9a2ea408b8d38811b36bc1b2807114162c8439c8d45136202a401288d5142603f470f8631119637bc7008ad3043a305c4468a05195234c46338a0109c6146435e88a318be048404640639ab2356c41f8062811b35145d78a0b0e7226c46338a0118e2146439e84d71a7205a40da4071804a235420e8249011a10b41808070811b000c01288d5011a03e45014143919236041638923063903e603c8a130b06107412480c9167203e450a82bb152d048660b8bab048902366be8365043a02a46548c17111a319c27186bd18be0bbc32d8a0b0e7235141eb841d0492009446a8a1301fa387c31888cb1bde380446f8ad3140a36bc046898f1a622ebc0908d311322305c44684e30d7a317c505873918fa35144658def11aa38045698a0510fa0584638873d06ce34e445c8d4d083e23241638443058616fc70b8bc5164e248c6c08c3b056207e411381f712da0aca090cd8d1166107c46482c708860b0c2df8e17178a2c9c4d48a410a320f0424b829d028503fe16d8aec811b36bc6be8365043a02a46548c17111a319c27186bd18be0bbc32d8a0b0e7235141eb841d0492009446a8a1301fa387c31888cb1bde380446f8ad3019228146988baf03e234c4064824f083a09242b484cb03da0d6c1b28a6b079e0f4c50283f314ba36bc6be821d015232a460b888d18ce138c35e8c5f05de196c6a283d7004a235450980fd1c3e18c47008ad311960324001830f152e052c04683cf07a6284c20e80c9085e0fec1d08151127a09ec222408d8e1e16742cb808d11aa284c1d483ad075603fc34b408d9b1a22cc1748121185a1b144a781631646029c046424f9672280a0f8ca3d1b1a22cc20f88c9058e110c16185bf1c2e2f1459389a9148214641e0829d0745023614c827b1549009601280c9131101c650982e30a56283402584c30529009650282bf03e600944b88ab3037a280a012c0a903e60afc20e83650192000c5028a1306da009413a82910446160c0a7859d0b2e093c0f88373108a212c4248071165a17ea038ca130b062acc57e8b5b05f200a404c8071011a201213ac365004a26c40f982bf140a282c4c9884b10920a745a28c2d140a0afc05481f3004a0d944d88a0b132621741eb80c51bde284c3188e011c3e36bc6988d45043a32a40e3424f852226c439c8993133e1dcc3bd8b4d0bba115c54e84b3049b0fc44ed83b5154a118c3e2813912c907c64d88a13133230e4592821317b61fc406d406390760d7c5394025942618c470080a903e6387c6d782bf1a62351420e8365043a03240018c17111a28146548d7d04920f5c1f98c6709c6018c14882230b06053c2ce8597127a09d417c8ab3061e06f440e881f0be6) (q (ReplayFast.packedGroup 6 0x27ec62f8a2b05de2ebc54d865b148222cc4d4841f164e2f1446d82c708860b0c2df8e191c0a37cc32c8d911b0230ec6a68d390e7a319c6384099983205bc24e824509ce2ea40cc8ba3018d025e60c888d06ca08746be80a919521e6435e8c5f05de196c04683670e7a319c638408d9b1a0f5c1994071939e18345c5401d8106000c13b816f0076142c1678099141e0b3c001850b03ea108c04184f5142600c41878a0b0e7209dc0b780c907fa02343df802900e2007425c8131152e01fc04b409982ee1fdc13f81e5141e108c2ce83fd152e01fc0b38b18812f1b945014071884600a4038408d8006142c211803b06ca1ce413b816f1196299444185850dc61a8448387a9036e115c23c887280d70c3c47184f3129a01ac4cc40838152000c3258a02808b03144c24031815218d4001864b140500a604183d50729006639c89cd16a5000e00181bd1405003631a8a5b06b6283a001c019001a000c4718a0512e22acc2798027941e0d6c53e40198c6a067c501400d80620d9450889af140a1a0434882d10006238c4af8759142600642958143008a053c211800d061e2a64013800d0e8a1d0c2fd4027959224244cf873b167e009c17182a2801b00640068a13008a053c14880310006238c5028a1112be26bc34087590a56050c52b808d140a00c4508895f0006238c0a180a914ae284c0a7829106ca26bc3408759003214ac56482130e721d1404b826d0386213c278870d1716161c2bc80290ee20a8c16c8122811b0b8c2c180791072116c38e8029148e0264013808d0111025e47182130e8a09b42788894808b00c41b28a11135e050c00188e31416264c00c8b3f141e03240b240318006284c00c8451089e1adc4c44019941e0d9400c89b1008a050c00188e3140a00c405480c9008a0a441b28a050032284c04f841d0006112c0a7814311c6088c04b8ab3103a207c5b38b2d0d0900c65088ab9018a1fa44578b25187217ec018409794262a3c2c18b5b12f220e404b80bf04261ce453340bf8052107406489b111c6160c5648999133e2cfc06188e30ef61dcc2ee8b4d153a115c05f40c3833a285420583b90c5a04b411240bf87e212cc48b40318152084c3a2898b1129006600c8a0e804b2a4415b4019803228444d78a050d021a4400188e312be1d640228143019200940f98a0512be0d945098045029e0a440a1800311c61d5c362817f0da21b2c018895f11c61d5c48482fb053a0af4301403184261d145b387f10bf60bec5258b8b00522dac16d82a2804b0d9450889af140a1a04348895f0006238c18d875901520a4439c89930f0a0bec3b980250eae062427880fc804b0e1414e4019941e284c001844f08a2112c2118045029e0a440a188e3140a160c03c8249122e2ab454b8031017e1acc36286cb0032084c39c87450bf6292c0ab40198152000c509804501a22ea460b8a0511c6108c228844f0286112c03c8a97017e1b146168a4f122e00c4359835b07ae160c6be8365043a32a4122888d0f32319c49b8c5f05de196c70f8631151e0fcc0a78e011b5e030c09080a90006284c02280d11752305c50288e3084611442278143089601e454b80bf0d8a30b452783d71afa0d9410e8ca9048a22343cc8c67126e317c177865b18e20fcc7008117004a36340ee88b306ce26a4054844f00f22ab422886b70896387c318842306ca36bc1118b270b3a165c21a8019119237bc190412184520d9c45c81211b1a26a4593843511920b1c22182c30b7e385c5e28def08d6119c3f58c31073e05420abc09716d50546525883882432b241d28a6a81a304140688916808b281405483651416000c471804503e6050c4d889931096212414e8d31168a30b450980c5142218c470f8def1b5e08746a28e01195221741eb81c681f30d9c520873d0042277a022ca0f000603e42788365140a282c39c814311c604841b28a050006284c0a18a0b01f213c408b83d71b1a02a42cb859d0192387c1f98d7d043a1ce470088e3182e2234654863118ce009427186bd18be0bbc32d88b3003237bc022412194221a044d7895f12121a443ab82fb053a238c505873912120af44d788e6808b223427186bd18be0f5c6d7841f11920b1c22182c30b7e385c5e28b2713520d9c39e8c71048a2f9c5d48c2d16721b144094019951e113c228835b01921ce44d7846b08e20e7400c87eb1552245c54b81eb1376011433985da822f108c39c88e3109a2b240ab89cf1422045c48b8b8b0eae0fc432040f9941e02a41b280031426050c505815107ae36345028d7d0e7238044718c17111a32a4064835b0e9603e405480c906ca000c5098143141605441ad874b1b1a281410e88e3182e32a42258e1f1566048463389790d7a30b462f82ef07ae35f432d88b308460924509863106b6380460b888d1b5e067c10a40f9942237b434089af12be24243ac831b0d22295c5a082fb185a03f414b8ba9048a293c3cc86bd18be0d9410e82ef0cb622cc0548ca91b5e07cc20f8e1f18ce03e20a8c4230e72238c4268157139e2844507891716c6032418686fc828718d40cf8a028243223463384e2822f114423d84c9066e245a07cca0b101631f4638873d06ce26a45938bc511b60c6416383c30b1a30741618bc30b7e34ec48f8c0b1c3100660c38aad0b8e2972001c0f9141e281400180191422) (ReplayFast.packedGroup 6 0x6f44cb401d964e059c21a806b1bda007204fca0b08620a4c0688bd1041d025e2c180d317a22e3200ecdf305fe027c04b86b1058e380400e41558142160c4c3413d98fe2e5460c858918e2321c5058a051736056c09e8453041205520e1cbab18fe2e542c88c67183a282c0e880f2837b2b344ce416982d22ffa0b3cb27086a2f2418c8635013d02fe5d58a03162e02fa06acb9501a90086520837b0042089c39280aa81ab03540b381dc8373280c2198a1305c6160c06880a1096a0f320dbcd7d148206d20d0c0bd190d063e30d85890f32319c49b405b8322283c50180d305262ddc0688431031e084408d84091472068402d8283050106d65098e010c6202320d8c6d50cad067e1b0856a8303133449082870301018e520806282eb091c60f8ca913ba25ac0ba8c16833b284c171852b107105d60f3817483132f0c341857e81ab077440c8683183203520c3ca0b0c661e2c39b417f98e20ce4536417598ce16b2018c16f006105b66c683d7095105a6010872482cf2ef45dd81070cc225020b2ca030136023c2748ba082c70f5c491416189b211f2061c0c31b01057e26883a502a1020e60b8b9506c6020a0abc5c7042d054620a8c10829b2ffc5018875173d050e370828e80930124195413d848a31c45ca8c8717361ee40fd8082825b283c085c433042d035e1a580d681ef050404640ed821603da06ccc2b025a281a053cc2b140e281460c8591014d035e01c8258809f280c21b82e3158a0a4c0508371009d01864f2874700c1021606b80d9018d013e2c182e3085a2b44042804f01da1ae43b38917029a12f2053cc1d14d2029a09dcd4518be2ebc1b38a41173607ec54d412d940a305c40c88d082430db42f8411781e23602087c0a10ade1dec3bc860a8207232c04c40ff940610c40688b770fc2040c26d40fd8dd618f2068ca030526034c56840c39a8a030a063c36d0b75030e0788c3b144207f205fc5df03f9029e5ca80a7183902a61ad85a70855029e4ec86c114c608840ea409f86120c7a04cc95f0d8a254a04bc2f311b61ac47004093941e0d6c02b408383aa1b0203fca0f0852101a035c6311611018650386c512f21f2c4998645156a15b432181c50d3214d2028c43110dd011630d8a70806f35f41778036808703fc1f24033939e00ca003c7b1153d000e05480070522000c13b816f141e03245528a151672280a01bc3670cb60232019c8451339007670284431c320c4a006ca03052e29ba003c007141e03244c4400794160074003836511aa00344d88019008618d459f8bcc801b000c01d897106ca273446a8739084600344cf878516c615a44ff8ac314220e0428581f501ca096450f8b4314fa2aca003c003000e284400e86ec800f0d945058007003a00cc4c28b3f141e106410c8a028067007431a8a0f01921074302403183c600ca013c16f052e17f408740079afa02a46548031183222341b28a0b0e7200dc508801d135e00344268a0f0832232c4848b3f04322ea412284490f321af462f82ef0cb6032430285970be6109c0dc80271c3e37b46d78e011426000c13b816f0076001c0548ca9183222343cc86bd18be35f41b3873d18ce31c2003c08d1c1e38444908a2b09a60a240f08aa50efe017405382d1027600a4198813d02be090c1208006806f007437680028063283c018836514161ce40018037000600743764037942226bc46589090d021a4417d895f11961ce40f987570dc60a7415e87a880670a5c01940318192007431a841d0c09007650783650062007446a897114161ce44e6899f16c61e145088419061e0c2c5618ab300fe00d60bb8a96803b02a4654801d06ca282c018803514222614062808309ea0c3c465884b0e72014457e849d185a284c6f68e1f1c02000c13b816f007618b46988d450f621af462f8baf141626140628c19111a11241778daf141e2c844d8873911962dc46c6880b18fa079c633891318e200dc39e84d702d234e420f8d4d187605d45938bc511b60b1c22182c30b7e385c70c8e0f1c2238145158df307c219646c88d8317fe216c5e1805d183a078c5278171175100d6507800303ea0d94505801d1642020c018827702de0fe42cb859d07fa0fec01a8003003a18b41b289b10062282c39c80450de601aa022c365141600c400e80450106000c1fc859d0b2e284c39c8277007618b4285816f059e1efc41a871b097204344078b18806b147c0308177152e00d4236846900fe0e6201ac00304ee00ec0b787f703ca142c13f80610a3e07d45098365012616142b88a7914ca2d441e486b9069200d41ec8477012d024e19683db01260f1a04bc34f05f9007650780831b5e0fec2ce859714160d94018809f142229942c2801d11c61ce44848b3f109a37b427a8e1f1c02284c001816f012e28444d788e3061e1ce44418ab90dc60bec44a82bd0f51025e04c80971c1e3844266848d091e122c51584d309aa16945b9803511e60a2427381d8813f284c00e8083000609dc0b781f5141e0b3c285845107fa2a5c03f8a5d166a11a425c401d941e0d9410e800314161ce4018801d142221341eb8a650b0a232c4848b3f1b1a37b46be808309ea387c7008a131a8a02a465485970b3a0fec6d7809f1422232c4d7830f1572220c17d86e3053a18843d4409f9832223469880990f32025c35e8e0f1c22)))) (q (q (ReplayFast.packedGroup 6 0x11542fd88988163282c14980a10d76160c21889310fce099a04cc4311416028414986bb11c9023606e80c68113280c0548a0e803b280c00e8635141e1054049401d941207845018027142603d44bc801d0f6a1b6404486d90a7200dc06f8b750556038a044cb6f10ca2bac06081a3141614442c180a1052602cc5c68a0e803b280c00e8431141d007650980271406078407a801d006e28446f78a0b01420a4c35d8583195225e46a28d7d0c362a1405782e1140a080451b86c511ba23044328d3118be068c4a782ef175e144432d80b3141e284c2c18e1f140605c400d81c8806f282c05082930d76160c4bc88cb141e0264218841501a62814542815110ca15bc17284e7142a2a5c41680b1096605c41be8358803b32a450180370e7232a401381e101ea25e470f8d45140635f47008a130c3626bc4658a65141e36bc04c8b71011234c44e489c30862105406981511802281460c8c1510261c742c485970b3a1b744ae87990592168400e8293146a28540c7867f01da0f4c1e78aa518be228c0c087c5175e196c4b28a4111e2023200ec02703c203d44bc8d31172a186c4658099183216243cc82c90b4229944e189c9141e105450180d30e7226bc04484311802249c38e895d0d12284c5d18daf1c3e35141eb8d7d1b1a380463e86bd18be0bbc5d7865b1166052c21d8bab017a114c39e80f91a72071400e8b9718ce0aba01bc0370862283a01bca0f142600dc501861b004e078407a8739023208043cc82c9140a34c42d086c50f7e28446f789791c3e35146be835b01a62e8c43281a3129e1444633893718be0bbc5d7865b1b5e06dc00d8519017615a40884119815e10c450740af941e160c0508a8505ca284428582cf12f210541ad80d310ca15bc4168151061a28540638ad517220d643f64037901602bc5018a0f0862186c5098c6709c61af463e82cd18be16c4508850b059e18c46f7802701ea25e470f8a031c020d6c0698ba310ca046435288e3156600da08cc0f50c36319c27186bd18fa0b3462f85b1173e35f40f0861b18ce138c35e8c5f05de196c5088def1c3e35146988baf039102be30d802704021e6459d8c5f01ea202c63e82cd1422284c3188def1c3e38046338c710e7a36bc0574037983236bc2c48119006d052e6be8d8d1c022e7c52081c518ce0074638819a81eb280c0548a0e8167282c0a380b307d60892076ca7317ea1ef40b340e99422142c35640dd93b6064a057c5b1006d009e0138a07002e2822013c027141100b6503850f015e052c1f28a97005900966a28024818b1b444624027804e283c31a84150126280a013ca071426009c10987391262280a023c33f01ed009e5078047004e232c0f18a04804f281c0238a051406284c018816f01ba26c43168b71141e1f9c0748a07008e28145098a0301ba26c45b88a0f0fce00c40b7862d004e37b4285836d00da03140b840279952186c5038c2d06761e640238a0503ce30642c88c1f0fea317c50180dd1362319c2d689dd1a6234e43e482c90b421f04567871f0c5a283c5038a1314522cfc60a85a71c3e1f9c06984311b5e2dc4018816f1c02009c0b881d911fe05444328a4b03be351462c83070a2225742fa8d4d01ee01b41cd8787187627245fa40e99422142c1b6806d02e203160ef8ae702d5012e505885500d9011e5078a071406037402388e307e603146f78a11142603a470f87bf136218b430d8c2d06761e641648ca91a621684218804b06b60db45d18d4503ca305c2c88c6718e224dc62f87c1175e36bc0a8830d00da28040bc85190b5a135c4ee81b51a720ab2036c1af1415011e1f980c514221efc4d8862d052e284c5148b71011207ac5078c1510b20fc42f6881f0862034c036801f01ea194c2888b5b008e05c435c8a0d122e067c41a838708f9031646580c5121103a650782a90b5d03765078a071406284c6548d31082a0d6c21880d301522e8c4328e1f01d2280c0548e1f1426281c069886508620d6c5d1841501ba35146be82970c3630b419d8799059232a469885a11c020fcc0768a111bde18c46338c71126e317c3e08baf0cb636bc0498b39006e06dc2cb859d0e7a0d5c5cf8583029e028450a822f046231b2074ca051832079c0b7803103c626bc4658c5916e205c401385290a36292c288819d1bda23c416788fd0f8a09cc13c85bd01d228ca0cecc2d0b22281c30d833b183e319c2d689dd0f320b242d087f518be38046d78036828b284420a8a070a1600c40f286ad12f903b650382971196257c07680931496295c2cb859d051903765018a0f009710dc5038053142614ac1718297082a0d6c0698301039a2c445d183430b2e1674025814503a603740f4819d0ae20d1a0f5c9b113322cb454e40ed935e02244fb40479406011c07641e59422281c28580310f39078e5038a131422142c0b7835b06da280c3f3843100622e8c5c3809d033e0f444ca89a104f209cc294851b18d9078650781d9962629444c440e393ca038a0b3c6270c0d020e5038c2d02cd0016041800505e90746108887712fd07266d781b68313272c4d781b10c1a2742092cbab014e30ac60c8a05172a02fc0928188838f282c39e89cf1a72061c6a681c683371cf40cd41c794e6018a05fcc1917562e5461580a7017e200a0e2cd8d07ae26a20dec97b15ad059e0f388d080d7) (q (ReplayFast.packedGroup 6 0x10cc5bf81ab02ad011e39e8d391a9a0f5c3f583d50a32018a020ca11059e034c28587e717e61bec0f78a970fe6069c03485e6807b351463e861b1412282c40582cd1a6216845098013142200fc5d586c511c2237c4718daf1c3e25e439c86311bde10546be8e0110a2263c30685fb038217b43cb8955144e319c27186bd18be1f045d7865b007a35f463e8b950c362824505880b059a34c42d08c6709c61af462f87c10cb62ebc3df873914220b3c50986311bde004c70086ad0de20d64379875107da19243c481c7177a05fa01ec2010dfe31c41eb81c6801b0a5c5048739139e284416780d3082a0c04219852b05be014c020810b001a2dfc1b4890f155a1474056803d065d00fe4bc8739139e2e2c564884f10a211542b687f91256009e09c81ee800b32a430d8a07185a0cec3cc8b3b18be001c50484491422284c1548e1f14060a5c505880b18fa18c46f780d31afa38046338c710e7a1f4432d803f11c6011c50180d3000e28445098a07052e001429582df00a60734006810b06d2009a002cdaf1952280c0698007142237bc5048a13140e0aa401f8bab0f7e238c6be8b950c3630b419d87991676317c2248c6718e21cf43e8865b1c3e282c405873918fa18c47008d4506ce0d146c080f1178600146168a0714220b3c5ca81e7183a16e40838144800b07dc0024047940a3064285803102de1f9c356808307da2f0c69d853f1b5e0c8c6c0891f08662ec40ab4041898a034c1808433001a171454480490d7100fe6be861b140e30b419d87991676317c2248c6718e21cf43e8865b1c3e282c40587390026273c63e82cf142618c420a8e0117162b245b1879b1b5e213c42885d300ee115c0858d4506ce0d146c080f11786170c016c7390f7e0a743ab851103de34c409c8d3910ce35343c584a4804f2ab401640079412011c4658a0301a600fc0098047109a1ce463f8a0b0e861d144658e1f1afa32a4700861b009e34c40308c2b008a001c4608c5f0f82196c0138a0301a60c0459c40279a8a009c4bc85fb15fa2ebc60c895510fe164463388a111de23a40ad8021024a37b47088d39035a36046d78344807f281401f86c510262ce201fca0507e6257c009884d0e72282c14987430e8a084c4d788cb01a610545098a07029e17ec3ab889514ae292c12d88cd109e2b8c1e581d70b2e2f1c2bc8587009a04743b882810246036c14281290476010428a803f031a0c9a030c013109a280c39c82131262284a027c013109a1ce45018213142624c4503404b939e1ce40354047940602a201ccb3f1519009e4bc884d12be1d0c2fd860e803b0db450582910119004e5078013140a009c04c8a09011200e45018431142628441b687b5002e1d0436c89e5003a26c43168061141602845b780850ade0fd43378127156a188c3d787cf05a6116201cca0f140610c406980390c6a21ba01cca0301a610c4654861b004e004c1008799059228140448d310b4202645048819182e284c508836d0c6237bc70f8e010072282c63f88dd18be1f04633804b009e30ac06c8d4503862ebc0128daf008d021650580a10b0610c459f8717165a03d201cca0301a610c40138089013228240098a05142628441b6801d136218b439c80ed11c200e4050829301a22ddc0428583167e2a7438b893907e20f944ed8147045e1e3c5a6408593a21dcc5a64039811200740098a05004e026450480ed1756238c4058739140632a45ca861b04021e641648d310b42305c4d8862d142628443188def1c3e380463e86bd18be1f0401c8ca9172a186c013801304021e641648a05011234c42d0809914121af462f87c118fa00740768bab11c2238c405873914061b1460b89b1142628443188def1c3e380454e8daf0bda1bfc6338a0118e229cc39e8d390f922b3c07b81ad18762f0c6a680d90d8235143fd852b141900e64f589a513a236bc01c8c6715f228046388a730e7a34e43e48acf01ee06b461d8bc31a9a1b046a281070bbe09c201cc9c9172a186c01382010f320b2450280891a62168404c8a090d7a317c3e08c7d003a03b45d588e312f21b1440c8c17142628443188def1c3e38046158591183e1cf469c87c9159e03dc0d68335177a2eec0838a210bbe199c3348c3b0d7218646a68503129e351431d882512161c4a009ca130132284401c8a0b010a160c00e8a0301420a4c35d835b167228d454b8a150712004a07ac09f136e2a72023cd39008d00e650180d3086200e431a886e8073280c04c8a09142200744d8862d01ea042409c8131026e044c3e2835b01a610c45098c1516722a5c01c819e82130d6c50981110132284428583b3003a28244d8873911c603d4501862d182a165c2ce8108807316742cb85db071200e44bd801304ba1fda084c4311422142c1b684150d5a2e8c167844707ca11fc01c8387033e0424580820302e5044601380891406034c504801d1362264c425884915fa219207ac027011225e450180d314121ce400e89b10c5a1b14379894f10c903b636289b113260de4425856c8133283c0448099140a009c50188cb01a625e43a688648133280c0698431013218d443740998112009c50188cb003a284c0768089004e232c501801d14260b8c0158099130a212442584550ada162c50440ed806e2614425884908aa15b42c58a0881bb212c61c40bb8daa) (ReplayFast.packedGroup 6 0x34c21880a110ca2214440856f104d00060048025140e25e40008a050d8a00140098b211416280c14980d3108a2c945098007142201040098005000200240128b21000e282c501829301a626c42d38043142628440098b211416034c36385a707e20482021c4971592084c361805b04d501062b6849707e217b43cb86ff0b062b441b68b7713b62f4418287950102010a012ca03000a004c5908a0b1426001c01f8a108013280c0698988800300140098b2114060004471800714220024006c30d163900260038a1314160014074829301a628442858b39142a10c406384b306c20e2c0b24001800a004c5908c7f1416280c0038845171626c450985791592084c0068c39164a00240be8c670bf62bf43fe8bab12f22acc5088001008230ac6988ca9027a34e45ca861b09c630642c4893718be3514548841b0fa200941498aa3154a1f143f187e51c3e18c46f7862d100e380442f8daf05722bcc05f891f02820c8c6c1816902650106505814f0fce11842dd400d94160a4c508850b1426281c018814f0fce11843b8823b0b761ae416286970d4a0b541f240099426004c5018007000a2c845088a0b0055001e0028013000e21144578009062a2d9a004ca050f7e0312003c013000a21140258a13164a22bc46582130e8a17ec501817d000e24c4503400797d22bf2002ca0f000a001c5088a131412280c0698013001225e40068a050082238c227845100560124187830d10262a5c3af86db0daa0fdc04d83fb0c1a0f742b78b8b0ffa2204413404981a62ce2020c00714220034502850b142600244bc8a03000a0a4c16780d3082a004c356804900822ce41878307061a28543af85bb188e0fec04d8091008e15bc35c882b0c021c9c5ec81a5032e2a92015c0d305be00ac291810a8093284c0038a11001a281428586ad1952186c60c85890f32319c49b8c5f083631c400480050c6228246f78a0301a635f40098e01007a31fc6438d310f82196c0208d450276012470f8daf068a360459c8307061a16ec0488b9f175630ec09e89fc80932844185817d0f362fca020c50b082a0c0416f89e701ae062c024400d801225e450180071422284c06986c5001a112c43281a2801b186c00680450f320b246158009103200145098007142218c46f78a031afa32a47008041175634c42d0804d1b5e013c70f80531406001c00280090082284c009804d12f2284416780d3082a142c3568b39061e0c1c1868a150ebe16ec62383fb01360244023856f0d7220ac300872703522f62029cc1703ee307c3fa8c5f0f82196c6338d451afa2e540ee837b1a720d146a680c2809f237c3628a090f7e284416780d3082a004c50985a7061600e427d893505421b1c02f807f13e62c6c1f8819106221be437b849716ce13dc39181390c42145c0f7847f088e180458f89f50bea159c50e86b9092a025411a404d800e00140dc8a10809323e42dd404180121b1450180d310262ce2006ca03000e284400280090082238c0248a13029e0b3c069841506b62ce40dd8a15039e00340aa4049940600140698af0808f142c167841506b22d243cb821f152d010600480071422284c15489791406034c4328ab28013281c00480071422284c0028a03007f034c2188855005b0db40364009800a001c5048a111406004c50989cf0e7200245c5890f11c600b4502835b000e282400989cf00122e2c5088739121e238c58f82cf082a174c03b8457140e284c5018007000a28243df873914220b3c009803f0d72120409c88670f1e055450a815e807f034c578402d940e284416784150a1600c43f3823d0b8e15ca004c01310a2002447085fb11c6280c0698b3f0216001c5038a11142600140a78293059e105459c8ad110f628540e8815516b6003603a8a228013280c0038a090e72281c5088a13059e004c3cd800d082a001c5048b3f14220b3c39c80131592174c22b879b00ee269c4d58a0301a6042c6a28851109e36bc5ca861b140e30b419d879914260aa470f80050c6237bc6be8ca91c021efc14e880918ce1d5c49b841b0a22256c62f81ef1a621f045d781390cb6219c3c5876b14e605e40048a410d120d146c08bab005a16e40ba400d940a142c0188b910fd90016654861b001a01143cc8b3b18be001c50484491856004c50589cf0e7200144058c7d142628443188def1406034c6be8e011b5e00f4470803f121e07846a282ef0cb602a470f80491c3e35144718a0b139e1ce40c38a11059e18c46f78d7d103234c45d7804103ee307c023404998ce31c439e8367068a36040788bc31756029a020ca0b0e72284416786311bde35f428586ad019e319c2638c710d2619f40e3403f81a62cfc085804c807b273c5c58039007d00360098a0b139e001c5048739000a061c50882cf142618c46f78a0301a610546be8ca91c02186c1548e1f1b5e00fc47188e10092284c0098007142228245058005055200fc4718daf1c3e273c39c818718fa186c40582cd059e18c46f78a031afa32a470087bf0d8a34c42d0800d1a8a00f458f890f008208043cc8b3b18be1f045d7865b18ce31c40234049940a306428587e70b12319c3cc8449167631c462f873d0fa2196c0248d4506ce0d146c0804d121e1bec2e380770a3230ec6a68d311a7101364bc88510c1a17ec2fc81148093284428582cf0602))) (q (q (ReplayFast.packedGroup 6 0x204c4fe8b270db61b540e285a9114e16dc6be801b01ba1a1454e82f70b9d00de02d805f13fa0d541ab84b11735009e5078a510b522814009800112e2282c46a8009135e280c0dd80b11672072c50a881310222f3c36d870317962e2c1818b668043282c00780088027283c1ad8a0b0af601ba004c009141e16a420a8093140500260048a070023283c00088d50d8a204c00a8431140500265028a07141600844f080131406000450784fd11aa25cc00485a90682213c42884550ada2ca40134009941e13f40008011176a1d7c109820d142a0fc40c480091421009e07087431592009c2e54013804227846d78a0f185630642c88a051952186c02288dd18be002c5038c7f141600046c683d711aa07641ad8d45007e00dc02385a914062eac06880a108622ce450a881305ee01b436d86d5171637fc6338013153a01245488d7d1826013c377807d00c5011e507835b082a015c501403789fa280a010ca0f082a28140008a0712e6008401b85a30b5223541a0884f10a2115457f88131652011c1678001139623544b985fb00e2038434d81b10e86172c48c829f0272131c23e4047941e00dc2d48001140e168c01088d5068221444278455142206c42b64037941e10541ad8057140500865078001140e282c46a80471afa020c2d1859d0b2e29442d4803714062ce450a881300da1b746ff8d31059e30ac005861b008a23746548c5f141e076401f83d71b1a35f43778d4506b610546d78c190b2228145038c7f141600045d78021038a2c9c21a80610cb236445018b39142a319c016894702b627f40c283570aca2c1a031c1c51b2205b432c843500c32f2446d806108860b0c03188d900cd00de50785a30b5230ac005861b008a23746548c5f03b200fc1eb8d8d0dde35146d78c190b2228145038001142237b420f8d31175e00840e28b2700fe37fc01b8a028107283c1ad841500ae280a023ca0f0002235450380830b4629442d480dd008e212457f88651405011e00088d513620d6c5c582a70b0a084c501804708621eb2041ca0f082a0d6c02b8a028063281c14b816f0062053c0aa84ab058102065ca807d010e061203fca111bda1ac4021cbc505e601d2007ca0f1406003c03f820d008501fe5078a03001e09940c1804280fb351408b407580c2018c1f4407192f2207c40b83290c7900060008a02809f34c4027405987ae0162036ca0b012e280a035c61b06760112034c80d181a0522033ce1906dd018e70b836e80c3387c163405f89ae22ca02dc7d7116501663eb88b880a702f43fa4051983e1fd2027c0591139013602c8d82809721ec0e84049824a281a023c09f1405010e62d8a0e802b0544507400f801e0332008c0110029010631a8956807f16c4177403398be106c17740318062281a016c273051500ae53f83cc8027319c60c858918e2281406a8a0880030cf45048a0f0026000409a8a11059e010c3a087b5005a098c5018033141618d4509802b140a2abc02088e3156a237c47082930ba2070430683dd04be165c2ce89c10c4224ec05185c9007e14444b0871b087e25d408f8233160619ac35c83fb174d00fe021803f005a000431a8a0304c621940604041805a010c01f800104c6280c4328a948057004c00081351422010c3a087b5005a280c0198a0b0c6a284c285802b12f20104471825f188e003402385c7009628441678307152e024402480ca8097000402182631672280a020c1351422142c20a82cf0db21d044098ac90f3626c40f78b9117e6003409889170b8e1fcc03e84eb072d00ae5098013000204d45018033141600ac508403f8b4e010a019c013005a010c31a80010f6a284c09a80e31422098c55a803c805b00040268a051426281c0258a11008618d43a08013009e0c3c5018a0f005a2ad4470891108be06cc019803f141500b65038a131406283c027804b14220104186802c8083010c02784f5061e18d4000804d140a34c45ca861b140e30b419d87990592284c0098a0f082a0ff40258a11059e1d0456485d3171e07bc6338937113631c43da813908ae219c367830111861d944d38ab312ee1a243cd89b100ee35f46a28daf1c3e305c3188def1c0201043c687870f162eac0ed883b112605e41778baf09ae018c07989fc809f00040218a0304c62ce2026ca0300962844167804d008600043da87411426013c47180511426281c025804f11c6238446f8001156a280c026830f1422010c31a87b50e82004c260803309f22efc130825f04a61ebc22f847303661fdc5078a11140e04ac07482cf082a0ff454b8bd9011e315451681e480a3282c507840107fa0c1c186825f0b76023c065845703c9013e503804b1422142c50980010e82010c31a8013159207bc09889b1059e1e6c5c8804d1406283c20083fb061a2a5c3f9829700ce13a43f6404d8002280c02182631671012e00081350025012622b879c80872efc5018051141d010620a8013000204d450882cf0d9e27943da8741139e2c840208647156a01c43cd87610cee0ad41c7876f175901064f287411222130422f8777024e1b2401985fb036500ce260849700e1009639c87891291002658e89f28003280c0008635141e105404940078e72266a000ca0f00022822002c9b10e7200ca000c013000a2c845058009140600945038001108a26c43a289d112f2) (ReplayFast.packedGroup 6 0x7840018c2b175600244068a031afa283c01085a3043a34c450985a70c6a03245038013000e36341eb8865001a283c0648a03000e2194218835b083a004c01d827701ce000c50389791a8a30ac5d58009101a35f401085a3043a34c47008a130b3a165c2d38635135e232c08180df15961c746d78b3919521b74288830d060e2afc0cc80b5002e00e45cf802f18fa1af4633880b0e72228c6f6894718be2dc45cd8baf172627f4032897b03fe00440808920801b28446f78023001a319c01c8027126e36bc4058c7d128e06540a986ef083e006c59381c506ce2e6c5758ca8800f283c20e8a030192004c01d827701ce35140018c2b175600244068d7d0042168c10e8d311c02284c2d38635140e00745088def0c62008c0068c67126e36bc0138a0b18fa202c0038739139e251c0a98ca9030e2e6c0ca8baf0a320052013c1050b75007609a88cb109a084c39c87430e8a282c5518c448027000c503897918562eac004880d140635f450780210b4608746988a130b4e18d40648a05182e206436283f30206293c5088def00a2009c5098003140e008431a8a0f0b4e168c4bc8a05020628443188c2b175600244068819182e293c0288def07e61b146a28a031afa087420e8d311c02032401b880b0e72273c00988e306b62194014863d18ce144411b8daf1672054c0ca8baf007a2844264836d140610c4082858301a202844ed801d152e04fc015403d98fa061c60e85190d160052013cd8d07ae21941b6863d0346319c2888237099212bc3e086ef0072202c0138c7d183a1a2c1b381c50b26006c6d78b26804f2844264836d140610c40648b8d020a276c00e80268073282c4ed806c806f000c50380210c6a283c2d38979140a040c1f986c51406107450980c914160a4c1ad843110ca00a42c180d1014200ce31e81a3005614440594031940e1b1407e8710805f0b3c5ec8479143d00b600680c6800f000c503803b141e10740648135000e28440728aea800f273c1858ac1007228444658006804f04fc1da4021941e280c220401d9422132420e80c914060a4c08281bf076a02940178b828037284c7008631008500465208010802f276c6224015948227f4008c059030a058c00d400f901a30ac5038a05182e20645278c068003000400785a7141d003e5018001141e0c2c512400b9a8a2a44005400980d21ec2000ca09001200444f28001001e1d040a188d51396283c4d18415026a28445b08761059e0e5c5df84bb074a102a008c33d1405003e0048a0f002e281c50184310002235436c89e509760052005cd4500b634c44fe400980120004507800b001e23540088a05147e00742d4834110a20c5a00eca0f140610540494011801600240078b210e72000446a8a0f1406034c4e9841500220b3c28580210b5201041a0884d16c60e5c03b812d0026281c14b816f003a29ec43b8001100225c446a834110a220c44138055054a0bac1ac849f0bc9008650784150126280a00ec30f0039004e01e869e8023000446a8a0f01a6274c5088785000e16a4438400f867a280a005cd31141e1054501809301a62ce40008009067a27342d48a6511aa006439c804103b221944b886130a22007c5028a11059e29ec5e984d107a60f3c0078c7d17562e5430d8c190b121e6416485970996167410383d51afa37bc6a283d71b1a36bc4058ca90016082c11081d508a6014c62f803f175e1bbc20f80f9034207145cd8b2713fa004432c8d91030a02045838a9b05ba30aa007ca110862034c1498b79142a03441378073023604dc0b087908017000450883d5141e076428c861b082a024c4b880d310ca0cf446a801f183216243cc82c91afa37bc2d48d4507ae36346d78ca90b42228c377841f001636bc6f78d7d07ae363450781d907aa14646a2861b082a024c000897101a6219419e88d5003e30642c48799059232a42d088a30dde107c50888ad140a2ce42d4843106b62854633893718be2ebc52081c5164e010c6ff80af158a160c018400b98fa2cec62f8baf1482071459380110cb2364463381850a0e27f2004c1e10016004c00088d5141e003c2d4834114a225c4505800905220084187804a8043283c0078a511672280a00ecb4909d616d45b4400f9416003c0044013941e168c009401b883e2c9c021401180c20bc46ff83250c6201d2005ca0f0036294400088d512e2002c00f88651405002e507801b14a2165c2ce85a90b4607646a28ca9172a186c0088c2d00d6237462f8d31175e002c01f8001141636bc1eb8d8d00120a4463f8a051832079c0b78591180e319c01b8c1d01de2c9c21a8027001a00746ff80610cb236445018b39142a00b40108bc303f62ee43fd8bab0afd009e6d78a0f03b232a46988009140a079c6a2861b002230b403588dd18be2ebc60c85911416319c0778b271b1a0f5c005803f0036165c2ce8c7f180e00dc21a85a90b46000403f8dff0162280a010c06b0b2202ac4fe8a0b009a2ffc5838575025e053200dc009001e282a009ca0b001e0022008ca0f0026006c2d480108037282c0078008802734c40098a0f03b235141ad8001141623546d783d71b1a002463f8ca90c36281460c858918ce1e6446e8033128e317c5d780210b5216742cb8a51004e28446f7800d003a37fc01b841f14062eac07f843101422ce409e8043142a)) (q (ReplayFast.packedGroup 5 0x1bb2003ca0f0042000c50380050b4e23544b986351422040c502827714061074064821910ca12ec186830716aa1b7400b400583c2001413b8a0f083a001c064803b0c5a00842d189b11426169c31a8003140e25e40048b210e72280c218800b167e212c4248c010116115431e8afd03462b2c4708497142217e40098035013a21a4006821b04ae095417687110fee01ec1c686ab0f16003a006ca030862081455d8349070d002e50780210b462c8439c862d1362169c31a8003140e264c59289eb130a267446f8a110046002c0018a0712f218b44d886c50021002e00583f708aa28440bb88df1406281c4bc80c9092e17ec1f885f90c7a0ed45f2838d013a0034501843104361da4102859b0876003a006c2ed0d4e1db4007400b941e00d43764009800a00ec13b8a0f083a284c01080c9141600242c18a0316ee10c4050800b001a142c00a871707fa056200ac0fb06ee1e9c12e8bd0801b002c5078a030862001c20e80210b46169c31a80c90006281c50888cb001a037459f88491251004e31e8a0700621bac555871280232d343b4876d0e2a1ba43738112801f1d743ad83b102f61a3c286400b8006283c0648a071416280c509800504ee00842d185a70c6a0074508800a801b000c5038a0f0042168c2d380070c6a232c06e8a13141600244bc800504ee00ec4d8859d0b2e2c94551856d0bf602ec22a895505ca1fa4288805d157e0d6c00683fb037a290a006c03b083a315c40a8383170900265058003140e25e4002803b000e283c20e8a130042169c31a80c90d8a040c5948a11140600345bb8431001202842b7837705962f6461883511055002e03c802c800b283c0648989000a000c5038a050d8a001c5078021142618d40068a0b001632a43d987d3001e207c3228ae4801f28140018a13000e00140068a0b001632a45038a0f0042169c575400b9b5e34c45098007140a00140068a0b1016000c5d58c7d001e2e6c6158c17111a281c40c8be70f62293c0288153141e00842d1821d032a18d42d38979020636341eb8025001500365078a030862000c50380210c6a169c2d18979020628444d8841d0b3a165c064858316ee0a4c050810d001a1ce4087871f13a2238c46f8b3f1096300456d808b144e051c50a822f016e1802006ca0f0192280c2188293037e02845bb8583083a002435d859b06ee0c341f182db02b9002e6a28baf0e7237bc50889b113fa002c20f801b164e26a42db8a0114e5002605082930b0626c45e88695042602e2002c003140e008431a8a0f0b4e168c50289790206001c0028a0b0d8a284c0648a03052610c42c180a101a221940df8032800f) (ReplayFast.packedGroup 2 0x141200040108635000e282c50785a3000a23544e687851422006420c873900822d8c0018a0712e603241678a5d0012007c60d8c00800f001c507835a800f000c5038a0f0042001446a8973019201e4003800901d6007a004ca05006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400900000000000600000000000000000a020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400900000000000600000000000000000a020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400900000000000600000000000000000a020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 85, 87, 157, 158, 204, 207, 218, 235, 243] 0x808000400900000000000600000000000000000a020000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
