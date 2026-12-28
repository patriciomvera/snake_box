import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4d88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12589a)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbcd722e2)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5702e)) (.fork (leaf 0x15e2b45582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c578a7)) (.fork (leaf 0x1722dc53897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b9370)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a804)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xecdd2254)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x123816)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x106e06262)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdd5b324a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x79072)) (.fork (leaf 0x1762bc5588b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf85e925a)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1298a2)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122814)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe3dc024e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfedf625e)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf05d9256)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x124818)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d4598a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e27c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdc5b124a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10f18d) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12d82a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x104a07) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe75c738c)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcdd94242)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x102dfe260)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e29c4b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe2dbe24e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc658523e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de39c53867)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5d64234)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd55a3246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11018f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc2d7e23c)) (leaf 0x37c3f8600bf1742d85703e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeadce252)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140850))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd1d9c244)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x105603262)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x128820)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xffdf825e)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1962ac45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb9d6c236)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf25dd256)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd8daa248)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459833) (leaf 0x151872))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdbdb024a)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xf55e3258)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822e45a899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121892)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd260)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2e45b837) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12781e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f80e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4d62234)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15229c52889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xeddd4254)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd45a1246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x132834)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x143856))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12689c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11e80c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c63867)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe9dcc252)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x131832)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe45c124e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120810)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf15db256)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd7da8248)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb224a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x6b056)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf75e725a)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe7dc838e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xced96242)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1035ff260)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc758723e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12f8ae)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce31c53867)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12b826)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd5da4346)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b414)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc357f2fc)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45582d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12a824)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x105e04406)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xe5dc4250)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbbd702de)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd9dac248)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc51833) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1338b6)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f89b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdb5af24a)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xf4de2258)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe6dc6250)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a25449815) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x101dfc260)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4561234)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xed5d3254)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x123896)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x107607262)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b3364)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e23c4580f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc157b2f4)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239c638a7)) (.fork (leaf 0x20220438841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63cc758e3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe95cb252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x103e003fe)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe3dc037e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf0dda256)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x124898)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdc5b1360)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a054)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12d8aa)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021f43d875) (leaf 0x13783e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe7dc8250)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xce595242)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x102dfe3fa)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe2dbe37a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc6d8623e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12f82e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f23c)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb255d2b8)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeb5cf252)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd1d9c336)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x105e04262)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1288a0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xffdf83ee)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba56d236)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x87)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c828)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd95ab248)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133836)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdbdb035e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x6604c)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf5de4258)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c718c7)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1822e45a839) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe75c7250)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcd593242)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1025fd3f8)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2dc59837) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11f88e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c63867)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xee5d5254)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdedb624c)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e88c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12e82c)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c53867)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb155b2b4)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xea5cd252)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd159b244)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1318b2)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe45c1380)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x16626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xff5f73ec)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19626c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb956b236)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x85)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf1ddc256)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd85a9248)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x3b83806e8da1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb2362)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x72064)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a473867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac738e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x129822)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcf597242)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1035ff3fc)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x11b806)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12b8a6)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a859) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe05b924c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc3d802fe)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x11620c05803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce38c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb355f2bc)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a8a4)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd2d9e33a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x106605262)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1458da))) (.fork (.fork (leaf 0xda19431845) (leaf 0xe65c5250)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x130830)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbc5712e0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4d897) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12581a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10c611266)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150c15a44c98be614d2263c2bd13da0afa1bacdb906ea36ea261ce05080e381a25fce15064a385a25bc75f096d12f64ac897282e305c415844bb831a073225cc57f1189066e0cd85a2896f1d74158416182c226020dbc199036e0ad225ac35f13da0d82259c98d148a1e5a0dacc11036a304a258c43f11de12b2257c9690dea22f2256c43b088a264441488c087db0fb44c844ab848a08fc157406d80da131c4c544a985b617ec29d8534894f26042ad85b4894b0b6c29d85850a69128e0eb89e103a112860ad8980893f19d433b899c893b248c49382b8893726444898a46892f20c441982b0865b0cb4249c41107d1104e209894d130911e63d28478891b0bec1708487854a0a9c15744798f520ad223bc9810b7e28842dc44758e861d1c1584473853a0a64157447192fa0c1c237c069017511b612483e685430a8c15082ae88d70a1c14682b288d338dc72343d987b231ca233c3d918e111961ec8c6e88c70f646364347868e2e1a230c3471709117e1a38b8288bb0d1c5c0445b868e2dfa1b4c36916f111661b48b7688af0da45ba445586d22dca229c36916e10dde1bb8b5a889f0ddc5ac444b86ee2d5a224c37716a9111e1bb8b5288570f2457d442387922be2210c3c915ed107e1e48af4883b0e9c56c43b5876a2b2220dc3b5158d0ede1db8aba879b0edc55c438795560f341c38a9c88330f3454c441792f6125a206c977090d089e11386cb131d0f9e17982e087cb15542de43e38a4a149c4ce43e1931e1b0443f883e87bf1b0443f86ee87bb321464383db8db226321eccc67000231a21ebcb5d0a922d7a1e8c63b0c7a18fc32082b50e6e1cec4ce43cf8f9a0c0417243bd82ae26021d5c06900c50ea641a88370561009e4c38261004e09a21c6c4db13190dde5a782db16a10da65b68b6f020715844c081030ac626121aacb5d139a2d7a093cb891716049c099897f0b0226021a3cb7b060a2df2062c0c51649002e0058b35164a0d5400583c507922cd41a38aeb15f62c340058b37162a2c7a1aacaff138a2c021a3cb2515c226ec571400b879e0da41e48afd078a2bbc1de8adf076a2b3c1d5835506ee0e341d48347001639147218a5e8017002c5364347868e29ea1d4c3a915090e361c68a9286ef0ddc551435586aa2aca1d5c3ab15810da61e483c5074e0ed41db8b1116262c0457d8aeb15da2b8c56d8ac915760f441c3836915362a7454b8a8b020a2a221e8caab0a0e2a9a1e7cb1516450f361e68a8705862a221e6c36915150f26578830315e50f161d383bd15b90e9e1e283c9074e0e1c1b48aad155e2a9c54d8a9d152e2a2c07e8a8887930edc55e43c5876a2b2a1dec3bd076e0eac55f43bd876a2b321dbcab500062ada1dacac305ae2b121d5c355074e2ac21aac37706aa2a821bbc38d06ee2a421c6c3a9071a2a0a1d4c3a90756390c7208a5c8757002c53543a9868e29e21d3c355070e2a7a1aac37706aa2a3a1bbc38d06ee2a021c6c38d074e390471f8a5a874f002c534438d868e29da1c3c35506d22a321aac37706aa29fa1bbc377070e38fc71e8a58870f002c5334377868e29d21b4c35514fa0da41bb8e3b1c7229521bbc00b14c50da61a38a7086ab0d541b48e3d1c76295a1b4c00b14c90d56539834792f229ba005c97514c100260048a0900150cde0048a0700150c960048a0500150c660048a0300150c2600489fb0015001e00489e70015001600289ad000d0c1600289ab000d0c0e00289a9000d000e00289a7000d000600089a500050b6e00089a300050b5e00089a100050b0e000899f00050ad64bd897713310ace4bc8975132d0ac64bb897b13290abe4ba897913250ab647d800a855723e4005428591ee002a13ec813001508f6375800684771ba400342398dce001a11bc6e5000d08d6371800684671b84003422d8dba001a108c6b100050836356800284171aac00142098d52000a103c6a50015080e351800a83fb1a8400541c78aea001a0e0c573000d06fe2b88006836f15bc00341ad8ada001a0d5c56b000d069e2b48006833f1594003419d8a62000a0cdc52f000506662738006830f138c003418589be001a0bdc4dd000d05c625c800282ab12b400341538956001a0a8c4a9000d053e2538006827f1294003413d8946001a09dc4a1000d04e624f80068227127400341118936001a087c4790005043623b8002821711d4001410988e6000a083c47100050416237800281fb11b400140f3800e11ac00240e7800e11a400240e5800e119c00240e3800e119400240e1800e118c00240d7800e118400240d38006117c00040d18006116c00040cd8006116400040b38006115c00040af8006115400040ad889e0022054c44b0011025e20f8008811b106c00440818632002203fc23d000901f611d800480f708e40024079846e001203bc235000901d6104800080e7044c00240618222001202fc10f00090176086800480b70424002405980fe001202bc07d0009015603d800480a701e4002404380ea0012020c073000900fe02e800480570164002402780ae0012012c0530009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x20cc26b45b98b7226021f8c3f113210fa61f4899087e70fcc4c846358c6a2612318c6311309186630c89828c2f185c4c146dd8c3a260a319c633130918be31789848b7b16f44c045ab8b5625fa15cc2b913151b6e41e898e864b0c944a7444d800a1bba19bc337089902fe05f897c8db30c0c27546d38f2e2632368c001041d0c2618488148d971cb44c346c98e56261a35ec2db01d10ade15b898a85770aec4c542bd857a262a160c2c113150afe15f898a8d730b5c03140b9817225f2061c0c312f902ee05d897c817b02f44be40c1818225f2130c261130d1ade161802882bb05744c0425f84be261a35ac363131d0d7e1af898e86bb0d744c7436186c2263a0acc1591301052e0a5897e828b05144bf4141828225fa0a3c14712fd05260a4897e8a6b0b6c29a4205800e08120d7c1af130909fe13f898884d309a44c3426784ce261a131c263130d1ace41f898e8d6321044c745a78b4e25fa2d4c5a912fd1abe39189868b47168c4bf46ad9086263a355c725130d1a5e19b896e8c2b1ca44c3448592262642225c00912e5108630a898287d720e44c743b787d6264201ec97f0afe235c2d3403b807a00ec4c3848512fd022e225808b16862d1459d8b39162a25f406a8b2516522c641db809995fe0264580408b88422c9434b897d162a2c641db8aff01162c02354c1f503b10966694850f1a55050e0a1897e84a3094412c82ae813f26444a086030af1026e04f809b055d1a9e18087e705c51a965df85cb178110ce004843308a10f964c085c307c91a8e47786a1918228ec45c46058c0a2aa2210c421165910062008e0a8d3f1004704469788422cba2edc5db15a9055e0ab8ae48d2723a44604037930e00dc01f82628d0f260c26286868d171c9c4c34687930618fc30c467b9bca23c46f3466f99b20a3c66d46699822190c60946679a521eac6954077930e098403b82628cb711cc17b82e68cab175c0c082b50ca300141594649989a07e46254637983e30846088c13180a278c5fe462d8c5a2612315c2df13820ba2132c265130d18a64be80bb137a02e2313c98704d226c413246258446262a309c0a1087607620afc15f1301184648e8919133918363a287490927124c4c8460b878604741c746078df2120439244ff8b0a162c15841f983f21a4c4c2447b83be073a211c1df039e10760cb8195055d0c5e18a83170793136428843c59302157c29843a7930223bc2534377859a1eac4c54283850626221b4c5990b360ac21aac2c308f50d1e2ca858f056103164c285570c7a18c2053ccd9052e336a005c3550c0e0d1c1b483b516d60ddc211841d00160e9c1e283c916962ce45a68aff162a031457f8b3915a2029c4be40c595b22bb40628b01167613fc57140c595f62ba457c8b0f163e0314598441d883a2c2458a8b1c88472c542118b1f1666002c5a64607824e2e521aacba9174e181c5cb83551731181e1da8b6708b21184227c12717250ed6227860708422ccc1da84231641181e5a48421165a2c945a38b3b13922ce2210c3b5162a2c721dbc38716090ed61c3841d16150e1e21086070c160ed41db8605070d182e2ed8ad68c0f055c5734605931218145538495154918164c08aa700a22a922fecc59000e316a2f3cc93000a32522f1c9891942095c65145e19ac6136c6b244c38bc2130c4c78ddd11c6376a2f0c9870bc2130c4c78ddb11ca37722f0c97f1bb60ee46ee44c39bb60ecc6ee44018802381c1ad8e048803263c2618e0708023812261c4c31321177e71383371c5110ae71780091c61108e20e8b0f0856055c1e28aea883b108c2ef85db0839177e0ab8ae88bb72b444c18ad300da25f20d4c1a9130917664c189210bab151c30a415b81f205940af415795c20e34571405b9302055c02d815a8ba70c0c15945cf932224842f789128b7715542dd45cd8fe61fc44ce45c18002091c2e045c9847a0ad22e0c219041d16fe30d898286f336e41bc8dba8b6f234445f45b5919e22fa2d2c4a7056116864c7883f146e21022cec77b1315160630989828307060c4cd457b9822304c32889828af326445208912836306c44c24577917628a4461440188020d6c4c743ef87de26422bac4f50ae71a24288457192fe04941d081448adf208441182b08adb16944bf435b9266260a03ec0a1062a0b8a02fc98704d2009c4c7836306b601f402f82b28ad70e4c1ce899a86e30dc41b982b28ad30cd419982ae872b0e541cf899a8acf1cd439f82b482f714540bd85108acb073c0ec89e50cd9158e41d898e8ac319c44c145539b72220c6dd454d8f821f1415a453d919e1bcc45d43b3876623644c3453381de12d2298c5b5130114be0fd8119094506f660881bd1825149e2f185df133914962f085e71339147637882b08987381470384c3124a262a287c7b90f660ad2286c6f3106a22ea285c9cf02b91426416882b05610a06140898886f72f145ed419d86f6266a0cdc19d0335141e2ad886e8a0737bc18c8df08a0327740e744bb83e612ea27ecdb91b76223444782b489f715fc45f44e999fa3442273cd71061235ca26fce1109bd139631b898489c70c8c1f544e193120f0c14044bf897e386a26fc4bf1c31131e263898a89bb21f443d899c89b720244c644d78af6156c25444d38a2e283428c422984521b244c741ad92fe16940d685a28997)) (q (ReplayFast.packedGroup 6 0x89c63b436f86de1eea3f4c6c510891f96608864b18251f8e0f181dd133514de29b85348fa718ec3e947e194161b223efc54511020faa2abc9850c7a155a3eec54712fd1f6e59d8b3901b2036c15947d78a6a0ac23e9c64113391f466908d3680cb019435c47cf98ea089463b47cd826207323b1c04d0ec508c611886d0827b04f408885128497025417d82e10496091c20e47cb85ee0b823e4c5a3027e16a23e3c4ff117500f601e8a190ad91f166ce87c39b6237123e0c3150c550dde1bb82b28f7b17842ef84bf0bc6113c26f84608f770db44cd41538276054c289452f83be14ba3dcc63f05691ed612a824f08391ebe46b857f11de22f23d6c2e513e60b823d5cbef18091e864c384830f411e9646b868a8f43235c3cfc68b146618520cfc19f022906fe2b181bf0d591e760e689d503a505560aa856c8f3711fc1aa451b8a36284c28a4799930e233c362814f8d56053c3654797931e233c40b87888f2b0e6c30543bb87760e3a3c9c57f0b2e11ec4bf478d83ba07bc251478b83ba07b40e945bf930a157c26c89490c590d6e49a835b1315061e21081870b7d1e264c7876f0eed1e1e4c783a112fe151c47286b0899b13344c24785811e024c15747838ce21dfc3364225844e08944c54781930e0e8401c82608c6b0ac42c683548aaf155c31a4591831a1dc20a5c6710afa19b206fc97f028a272c0a540dd81be03744cd458d8b221634158477f8b0e160c158477d89020d52190c321063e0aba3bdc26313d6099a3bcc1850332145a3bbc98f0d5a1ac43608545056908e635882390ac51dd640d881d05611dce33885890cd91336266863f09cb139451186328ee30254203476f90fe220415a450b9302142c250476d8b12234446246c78492024c363476b83e208044cd4765842e1b423b1c02d0126046c35b474b8cda063434289848e7f064c0c882ae8e77086c36840fb81f61af2198c331065e0aba0a0c14113a6050a39bc16502d20aca39ac98704460ec4130440783e6077c08c81d886b70d6c203898e8d8f00bc09a86b6861b0c343fa898a844f089c36389868e5b25f406c872b80d602fa394cd051a3d1c9e6828d188e4b337c67a4723996a332222accb5199d106e20d84548e3f305c615471d982e30c238dc50318011c665f58c008d3b2fac603445b88b62f6a093c127176d19565ce8bb68bb7049c5d845c3973a2ec22ddc54b0bb630622a5c5030b86300a281c5030b762fb2281c45b0a962f7222dc45308b62f1a229c12708a62eca1d5c2d700260a841d54127888e049c5cf4029801e0034161804b095600a2264c5d102fa1952261c58d103a0b6c2ad853f099112664b6869c88cf25b424c43cd92d61fe21c3c38716520f342818b40888f0e1c22384c31655100623384008bcf119c2f345e18bc2179a387cdb71b951c366da8dca8e0736dc6e447019b6a372237dcd8d1b451bc66c68da08ddf353c23146ed9a4e34f2375cd251a791ba66938d3a8dcf349469d46e599fa344a371ccd519d51b8666b8cec8dbf0f7466043d9986e0f6234fcc3907b11a666078c228c9b30346114649981e3092312cbe317ed002e0058bd28c0b002c5e843878c0a0e1c583460596062c6a215ce1f0855118670e842a88b3387c711444f9c3a388a045c08b177510660458bb88017022c0058bbc876b10645d0408b8c0a113c230845901160ed45b4460588322e922fec419174510ae710842a897f384c25f44019c0610022f3ce010801178e6fe869e88cf376423345e19bae119a232cdd508c9177e6e9846488c73584231445f9abe117a273cd5d09ce17846b544e789ce35e21eecc8307b91176640845c88af31fc22b445598f611521eccc4907b111266238448883f311420f441b9882106a2edcbff0b872fa42ddcbd90a972f0c22dcbaf08a7049c5cd4447967e0f32093c503024e116c2298b61167a111a093c1271719140e59384c396062c5a0abca9702ad11a654a8156885711a421585df1c5910ae2158e3488d311a426185df1c55130e2158e3288cf119c6f684c31bc5119e2818df688cb11946f584c31bc111962818df488c7118c2f08d6e88c7139c6be445f88be17846b6445f89ce35ea1eec45f08c60f7464844638bce327a22fc5e31959117622e845f07ba323a22fc5e7193911762f18caa88af115c22e83dd191911762f38c9a88af178c654445588aa115c1ee8c8a88af179c64c44558bc6329a1ecc3d908aa192462b44558bfa3192224c4670892192462a44498bfa318a20fc465083e1924629441f8bfa318220dc46308361924628441b8bfa317a20cc41908be022c5b284568833049c5c843cd879a117422a844916c50f360938b8e82af107c0ab85db08360f3420c86048a67152c4c144bd904e14fc2fd853485fb355417e8d5281d30b6c09680fb01d10dce4c085c30b750d8e490898f124e248c312836281070b6c19080ed01d1018e16b808300e2018a09bc0a1031207d421f813703b108664c783730a65083e0008219063e083a004c009097912b621f84ac8c3b232c47488be8c3707e434c43df800a0f7a196c32d132111462e8817d16762ce4291865501b225f2218c3c100120c4c2188450860b073c4eb81d2822b260c30e8a0f0c3503e6182837301f20594077811489d71314181864d0f8613aa0cdc19b12fd12d625a898e89af) (q (ReplayFast.packedGroup 6 0xbaa486c0a30d7121ae06880b30bd621aa17ec2fd0de1046e37a8986810b021408d885c85270a4c482899a892b114c3f5837b02da2eaa169c2d3131a199c4c5405180a212544c048b79a66139e45b8d4709cd05e65df81791781242e342866c9213071c15a42d39a520b4c69549078042007c3ed897c920b33644818cda8527336c66c829313110a5614982951335240e14a89888eb71d6c4c646f799b619bc38289868a3b1bdc28e49018aa636b46c88d9891ff0bcc4c548fd8c66287c318435b86b6260a47dc12102460aba3a9c75312f923e64778347117123de2a388d10ac523d6516858084af095c4c4407b80f60aca478c98517f619a4475cc05183503564be8b1501a91f162ef82290f89056e0ad898080131a5400448e78eaa1d6415848e3842e08fc41f48df931e248444f4837872e20da31bcc210c6e2fec60241d583aa26fc0e6419d9b7236ec1bc819c911b30443258c128a9325fc0ef814484cb261c13289e904c503c6078854912fd17161be82b3111a1712316c9230c5900de03b80370565212e69b8dc51a9636c422f882584523672340c67311be1a5a113c98b04420aea112c225044e261a15dc98b058226e415d462d931618b41118825131d18b64c58307058117c6342862c89c3013c270406d80da25f22ecc97f074200e40a145c580060ad2299c8ef0dea212a0b8c17113050eee2be85a882e317dc2ec40f181e214cc4c7410d821a08440b8418f85ee0a7c3d640bb8be2063c4c240538176014c05e439193021a042e2418187220eea0becbbf178205f40c082b29133248424e8223131d20d60a1805d02891f3e28a8a110a311ef64c3821d04d119ee4bf854711a2168a271c6890295111e4c883ff09c50146028898881ab0e1c22380d51649176e23987ca88b7261c12f89f104cd0f5e1eb867b10690f5e4c7867b1b661c3c44c87bc82af0f5c5d5897d02ae2c542ed898106f621e422d43b587ae2eb44c0897f173205b41da8bb517911bbe33d87bc85fb0bf437744e785fa139a2fec3d70bf9106e3dd841a88af1eec22b45bb87ae1f3c2dd8c3088bb1eec22e46df8f761b7a20cc3d7083123761eb83b4824f1f3c1eb812681170f5c045471b87ae1f3c38d454b87ae1f3c2a548db8f9e0f5c2ed48d98f9e0f5c2dd8c2a8fd70f5c3e7845a88a70f5c3e78452888f0f5c3e78446870f0f5c3e783868a070f5c3e78503180d189600586248bc319ec2f044018cf610022f3c67b0bcd119633d84648bbf19ec2ef46fb8fd61bea378c7eb0de1117e17e845e88c70bf46a88462916f1fac6c442298fd6362a113c2270452262a45ac12b025e0aba458c1d5138e075a457c5f70bde26140f98891138e0752455c63717ca2fba325c64f0c960ad2454c6890b2619b23a9c0c1135e02fa3a8c7510ea60ac203cc079056522964c3828d006a099a036c06d1305228e090847a9143262c17b84c6813302644be446d887e11b244fc8190ede1ac244ec131113707cc0ea48998aa6371244bc7cf07ae114c1bd845b0d4a2eb223ec2890516266a1aac48b08fa0d5244ac98103e604040af48918bde17dc4c2818f03e6075a444c66f199a32bc65c48878fd60bf46c8898f198a262465d8ccd19d233ec6868d211a6e352c22f8d8b1b3a221c6cc8d8909ce351c6998d1d1a1233e46718ce50cde32bc39148878cf636cc419870f0bce177c441c4bf0bc6137c44148758c5e28b431645f18be2260a142c285055621d2442c2e90f5a093c3c2468b919e230a302c6711305002e1eb8605110a2eac3f8868b0015221620c800a8fe305b45cb47eb9afe20bc6c043d796ba1fac5ae8b5f0fe20f5c4c147f181e225fa3f5c98f0a662d7a3e7c15712f91eee3dd898b0f9e1fc44c342fd92fa0bf43f5898691073894215468b876a022a025c0870246012a11ac9870902181c11a868a877f04941df838e805b25f404881df005a02ea43cc6a5173121ce04a87ca90e3048c42e486d826204cc45d452f810e14ba2e3c2b1068e13ce279849106a9035659d80d516711486290887489df0bdc175423b89de13cc158422d847608b4369403d92fe171c2bf803c90d70ac4284855d0949012e025885c90c725fc15884ff10bf14ec3e4485d805a1ada0a8c13902a2144a42dc53b0b45041608280fd0a21216628b81130a211dde4c78987056a1ddc360823d0d9521564c3873311921b2a425c8d70971212647188438766263a420c21b107f08bc368483d80621ada290c23310dd0fd61fb83f48a3f148428f899c9077077c09281d08fc31f84365483985220aca032c06f00c920de1c8899a8f9b07cc3e645c58b8a16e241acdb30e1e1ef4419cdc51b8e0dd46d28dac82ef2efc0bb8bc090631a945d685c2904f260c31f84c50c2d101620283368c2f260c30b8a190c310e1e58a8386904b24844c147dd807602ea234c1df0fba260a0abc4690076055a410cce3103732e466645dd977e17745e0481592fe0464409416d977e05b45e0481392fe0acc39b803301bd204626782b48f4326042aa8875038e16f20aac48302aa1e82407cd991b5920365f38bee901707ec0e8480989fe14da2a6cd290a9a34aa402c633034e18b2400c8d711750c2629683088ffb095412782ae8ff706240c582ae8ff3077c08c81d08fe331d41148c768fdf086c15747eb9aa60c346aa47bb98ea) (ReplayFast.packedGroup 6 0xf5a04cca190132125214fca21053e221a0abc0991432055a44bca190132225a377ca210ddd1c9614f87248b77026450c85ba8dcb0a7c37244e9853e13a2093c099024d1c6e04c8a190e35152e04c8a190a95236e04c88da91b3026450c88d88fd7026450c87ea88a70264229438781320e1a1bdca1906f5140e50c80990a05189650c8624801728640058be317f112fe51084be89bf288426f4a3d853e33e24efca1917c1270e50c8bde923f0a7c67d47b993220fcc4ef83b68d7b0b844e182e88c7b0c5405082de85df0bbc48f40318c7a1ee2014c031005103d607a86bc8f03261c17d8780910728842f388828ee31fec3b84a39800e266a51bcc1d17ce1c6251ac53f11e528ce50c809911b60dec3f887ea945f20a4351479b89161e6a38ec71d083d28a64bf8039145128b638788ba84bf27bc12f4a2992fe03b40a1c3b10285289e34285e90ee528964c3823f0ef5288e4c383b104bd28864c68e0d1296383a14fccef053e33bc4c68748853f262c14f4637981618da270c4e11311287e4c88963105212122cbc6430376261208fc597023e26020dbc421036e186250dc0ed01f528665ea80bb17ad22ae4c28bfd181222aa50ac99107fe0a6c1db4a13812a0bec1704a11932210dc14d844693a326444e883e8941f00ac15940d581320352505c2fb13d1281e1dc8a06941320946d848eb930618244754a07876227fa27dc8d709f528164b38a038b261a8a4ffc98f10fe1ab24fec71f083527ee111826893ef30440dc8c1293eb025408c81df112123ae5f28c1317de23aa4f8c1f5024a077c043843903b11f3621f87cc8a572cec59c852d0a5626724f6c31501120b8a4f4c31501120b9a4f3c98d14861b4a4f2c2a905bd23fe3b087570e8a23fc17349e381320352484cbf1180a24224eec45f19a1276e1ff8323088e277c1f949d58cca309a379c6f30df20ac24e9c98f119e1ab24e8c9fd07dd273e2f985f5056126ae26d84b309b226324adc0bb12b521264608a3d117d14d64778817117d135617489c705cd0e9e2cc853482a3260424783a708ee0ac426a81508b7f0c4417882e285f3261434785be85df0bbc17c46fb883e306c61740ff80c20aca02ac2b900aa0b02041c0ff0105107e37d841e88371bec20d44498df6112234fc6fb0d3d0f6637d83d88e1f21244d58986851f0a3c13145b98b261a242dc43d79b4a11746d883d70e1e36643778d910aa637124e6c1f303990ff61fc83fd02d527261fe8336938b10e43e6436b82020daa4e0c9910e8926fe4c8874c913b26443ab48239046249a406cc1f0c6e19a440647cd913a26fc3e645e5977e17945e049bd8fca260a484cc1d17ca1c62447c7c9121216a21d1c3a31092261a31cc68f0abe18e22e2cdb91b76223c2e240a799b2336c05388388b5716ac50585a881e303c44c1496592ca26ee2fb84e2878b12441e249b98ede1b5443b49b58bf617fc15849b399b2159c66d438187960e0446049b193221d824d6c35b07fe12124d5c3b30772263c468897e8df730f40f58c3a81171bec04589a91769022e0458bcc93532efc5e08bad13b62eaa2e2cdb90b8a36ea1e5c3cb1311269e21b87cb85361f2a4d2c98f0a8e1b144d1c3eb1492158a291c5230a520ad24d0c81f131d267e26c885893330bac17f82f1133511be4be82af0f0a11ba4cbc06b0172016415f499592fe19c433d49938dea205c47788cf118918a64be8307007218a236dc98f0db628d4358497b89da13c4158416b82d6059c4cd4979931a28fc36949779186289c45c4975887e04c40ec4027930e0bcc111802692e734346e28d211b6234dc4a68824922f2e6432a897f17922f2c0b68bab0b85140604a81df03a314040e847c784821f1a48ac1f903e618ca3b0c76113190be617c899a8f8f0bcc17443c593021a3c1e2469991a21f1a324c6990c9230446098c0917fa278c5fd48f3931e24842b1485d8dfe22ea42dc9831242061a3ddc4ed09e20ea239eccd919b619bc39e89868e9721744bf82c30d6e0ac401d885a8de3245c4c84463922a263a114c4630451115e23186f0883f107c22b441988322f3237dc08b179d08a611486fa88bb08a46cf43dd88ba1eec1ee8cc28cf3117465f445f88ba32f2052cd4d08bd028e05180a4879723bc1e5898083d719e40f5897c8cf325fc33c89828bf317e42c486710e950cc600a8330913f034423a4841913e263a316c24f05322102004c8f3001111a61ad862c83cb077c0f284690b4521ae18f88408497278412547938b261e4a2c8c43b0b211e1e1cc87868c0f181c4c343ab801a0eaa042c0d310d5012602480848b8b0dfc2e24871812221c23cfc79f130d25c62f9853b0b0614d23bdc77b130d1b3611289770d9919562fe8654894707e434284a28e571cac4be487590ea26124b7c1030abe06c40fa898492db1bfc37e82b092d71b1446786aa92d30eb41d2899a92b7264421c83b692b315a436849538a7610824a8c6c5130d253e4c88744929b352c22f4947905e20a41db493b931a1d1a49cc12f126b013435b4331866220fa499c7451321029605282ae92530c4c21a82e8924f14fc29a4925851609a2290c5210569247e23e8268923724bc34b4917876e1ae4488491586ba1ad407883b30b45244e43582b092230ca419582ae91eb260c47a842091ef23dc4c7490f862a)))) (q (q (ReplayFast.packedGroup 6 0x154429b412d825a0aba363c04d0d8d2b163c2848c95871d144c6469d97ca2fbc34e8982958310f44b18990957f306c2244abd905e22e250dc9851292286a531c4db12f1254601c82fb0179139627289849027006c00c801d10251b9667386e48ff302543fc400794c6001c14943c5878a2602355c9510d5520ee043883a957710ec1258a7c91e32fbc4784a7b931233143378a7a8b6b1bcc2da491f849e247a55ccccd14c111660ab871888a32c94228442b88b210aa51dc6e714752ade05d85f707d1248e1ad89230f7107be0f78974956b107453e471f8e3a1c7c20f4ab388920f72054c0390151029669980a4956302244874a9193021a245484aaf824a1402556c67919a12a7e22f8a9f1a41018e0c980628faf07a44e4458d8b1a1f5a04dc09b121d1dd615887750a7e158a018c5e90062045234ec69d12e50cb60c8832c9557064c1964aa9906a0aca3c0c98704921e02230c5e90062187a227c44f08c12a9e4788a5e954b2cec2918b38954709044874aa1870e170a54fccd11517339c4ef47279a2a1c9a35ec29b05e61af250cc2a5054e028c50c4a899516342244dc11911352a1e59d80dd16712a066578a7482ff2efc0bf8bc094eb115451e8cc50e45265e53a8bbe923f0a9441f469f92fa265c4c54539905a17cc29c43dd8d3e0f721ecc3d907b91b7e34f86de897f0f6436f4459897e1162227c4bf089d1b9648f86e494b7247c68749df923e343220cc41913bd022e04589de889330d422449c39796270a354c0870d51118e04e846293e32a044c845c792da171a061c18d13e100ce4be803301b6030a4edc9db132116e62dc898092cb13d44b2489f815e227a198c011066122be05d88ae884b10945434823903a296a2f5c5eb10450e0638783808c5b0c7c316441780a2105a014c123005129ae1b486f311791aa60ef86a8943715742f8426d84da09cc31547db96762ce450d87da834f0a6c17b87ac833f069c0cf45f1930a13642f848d980da1ae2115c22b0da10f5e6fd83d68837236420d4a5d84820bec50589f913d91a0e52e8db8822f0a9c08b466d8d0606a62f4866c808706a402181ae822f121c4888116935f306c38e4973951224221ebcd231a6e253411483d709ce34cc68a8d1c8ddf11e43b789af056916ee3808ce70dde247c4b943e785360f9a20fc5bb083d184e0c681f50c2528ee6908a6a8d931b2451d86ae953b24441db47c39a6e1f0a54dc2f708e61eb20a8c4db02a1191e1188329131d12f62ad84bc8af73044609857b0c8d2a6621d81950f6a121c31546958d2a112a54bc9110f712a561bd869c94cf347469b8a66952707d40c6879c8f8f0a6c3e34a91892214c2547c70f07620e0440b898e935f1b54361844c8abf26144a484d90d1e157c43a4147829226bc0a343b5876a270a48bc917138528f66728a3c951b25f401c81df01791aa647d86a8945325fc0ef812114512a2e65c8a7a95131c7c60d40a985f609aa04bc0a9012e266a4e5c2f305cd1ad6235826a88a30dec2288bc0813b263c35a89cb06b900a604e8028950f0ebc1fd82ff03d20cda510c98f12622882542c4cd0aae0ad238fc66917f9174e4678817109111465cc845112fd0dfe38f841a86fb36e46dd84fd06fe0df42e94535919e14d250dc0050a45286647d81ce8373304460981b91431045e08b8a1a950726440c6843b13a106ee6088c13111a06ec0dc865083cf304460981bb037211aa0b3c16703cd117622e8db083b7076c0ec4a819222285238fca650e3d296e2f58a5a8e4b32c44c38989198a19bc3924a7f973225fc4c08bad02da29ba0a1c97f03be050a53ec09508f529ee6668a72828725fc01c814280970954025445186f602642288bbe94f330cc224407b930e00e4526403f807e01ea53bcbc91385268638783b1134223023dec2870f7929d62648bc094e7338c51e4a7187c61dba536cc1b14d929be2e1837a94db3334617841f197128ae45f8a2b11851a2e46788170d1628ac45f4a5d94ba36ea533c94d1a66299a376c6ed14d734dc17e87c3929a1f0a534c37b17e1299e27383d694cb0dec38c4a6399b2336c39e8739133916964c083470b4929866718a3d1a1117465df8bc102fa0c0c2e84a3797e22fec4788c05146d297e617841e90430dec5f88c048d17205c34542ef930e090417747a1904228f2290c7a10a411f0e38088250f861bba52ec37d06fe0aca0f3c1e70289296e2ae892694b30fd43f145458d8a233c2a24a5594aa263a29cc5390aa20e9a50dc1911435295e2a08671035a16a424081c1139e045252ac9310f2d24be497892b1339294e3378cae944328844c745458a8a2112392c7230e49294624085a28bdb17ac2f682b0949b261c17d826094971b0c4224a4793220a6c4ed45d5930624c42ea45979822165c60944a58ab612924ddc9631375191e323899c94871b142ce4937926e267247ac8f513051db640b876c91eb24c42a388f494831b9c17e49ff975627fc4c04821998a26244c38cb10cde2082411c58f0ab2208a510c7990f2d27fe46d89fe9433165c15949ff86f621e404c444b900e112a420c98f01c203942a288408baf263c36189fe8ba317442eb82b488130c0c15a43f588160fd21f9c99107ee10241f945e389b225244bc44df8bc6137a443c99107ee102c1f8449587ee0fec4cd43d79442) (ReplayFast.packedGroup 6 0x1ee241cc8cf0aed20de53b86a5122d1fd65d5898112fe2e5c3528a6e8fc334ac69486750cee1f02283c82d11de141a3e0c7b10f6e26723d3c095034d126e4c885ef1282126a3c8c6671a011e3e4b98982884301b430284208b03089410e82210b0223ca3bcc2250436085c2b185818b02263a3b6c73702bd1c7e2a388f28cc301a43a9405f80aa017a2c6c15d0206142c4c2868510e912be2ad858c875f0c2c1d7443d887a12bc2d9ca4f11750f462d9873107a119764be830700a5047e08c811f130223bc4244659855e12ac318c8b512690fae4c0811907d5185e2fe8981175a2ed431845cb97de22ac605880c8767172c0b9898085cb136c40182e482930ecc46b81488a07278c2fe8bb514ee2fc428189731305059e0b3897e8baf177c2eb460985ee2ac22f1c8d11175152e2a5871e828f051c4bf45d78bce220c26f8ac1089d0c06180897c8983260c26088f482fb289c08c897e82ef2efc5e0817d12fe1a944c08177113d175611a82b48b93037c41a8a0e880b26443ab40a381461fec4e643af875e10121dfc39b077d04b6129812c840f081c4c745b38fa61ccc1e844dd89ea06a224bc98711c21aaa096c12d13222b0a1cbc991092e285a096c12d12f90a5e21b87c083570a5c41c412d872e04c409680bb09ba0c8c1e184370b120a9c152898d0f2a0e3c1d18399130e260c33885e90be6261423a82c309020abc0d585a2872f16cc09689830bd2261426e8323085e17d42f98671026202ec1e184370b1226343ca8181071e18ac1fa83a307320e5c188899b130e1bcc23a84f109021df42b68051092205d4285442f8bd22614217840f156d04b60968741131916ce3a0898c825b25f426e812d0b66260c5138985055210dc04a85bf064618ac1898a3088670c4c20784328b670aa421b84f70b7e13c44c684dd064618ac1898a31143611d22d4c1f90b65160647089868a8719144ce44dd89ba2b0a0d4c6850351150627a8a2689971f2426544dd92fa264421b898d05521d04509898f130624c43b6898688c313a43734393872610c6145862688270bec2438ab087ef03dc15943eb82d6057a1afc78505c10d4633885470b510cc64c7854311021682196c4c508c104b60968963132104b64b3812c852302ac065427d8f4e10c2106ca57130507be2f1898c825b258c4be812d0646263c19a833315821e140f789871306081e498876c83df094c363848c83831ffc26e41ab81e203a20cfc9830a8216a40e08114825b25f456082a904a6284c4568ac10552094c2c08795130e235c3e0898d0e8e1d0c4c186710b120d4409682531582261c46b82a90c560c4c18884db0f8226343a38743130619c42c0858906a21a142f484d9129225e411886d50baa25ec23a820d03de0b0c542841d07e904b64c287b912460fec1fb812d03562b044c68743130619c427b866112f61eb44b8853b0602067c2d481150f92061c2108203056a1da449b41ab9166229c10387910f1e133c4378877035609f44e7848106aa17243cf427d930e2b0431584db065a1fd404a82e0840f25744aa88b31582260c15489230786094c2c4898d0e8618ac26d898711ae0fac18887c1147e19c41a88331156e19644e784130a2e21642888ac9090225e4248879f035a15b42d186d505060ab413e820701e2182415a8291052e240c4ce830305661dac192888b00b60e141af43319582261c129862b09b61f0445988a7065a1fd404a82e0865b25744aa8987131a260c338832d0e8e1d0c4c18671016614ec29c88630b5204540c3842104060ad43b487e0865b11d424082350c0e0d540d682b50ed2185c32e8778825b094c198832d15561e14157812d149117562ae897083df1a1412983c3159204c452880950e96060441b841d0fc607ba1f5c98d130619c436283eb1262151c2f98187108a1f243b744cb931e1dbc35885d70995160652c897d131e2b04129858911a220c41548a5d05f618ac17084db09ee22b44c789830a8e24c433886b10ac608e43b4888f0baa160432c877894b3263c4c18547126223444c386c5115a158a2b5c47d0ad609a24d2c88f0d611db64c788e1134914564b6876c82f714540bd8a70942f24fc2bc45138a32285c2894a51826210fc1c7489f82e60aca3d1c98f0a4f234440f856288631e8c23c84830a4d10564c8874486a30d444c8898d0e89080620a820108610fae338854714a211d21a8c25306a106ce0d9847c86a3260c1128351105e0c8c4c7893111ed0d4621b898d0e820fac1e1835113d604c41c743518b12261c46b897d0552260c1a8853b131a089444f874292a717cc4a9435185520fac52c83eb131a0f0c3a287b906a204c41c74a59930e260c33887950b4612044c689850bd211d450d898c949301343a54a31812a04c40f9818d030229644ba489f812a227c3d682b10602181a49bc8a7116625544ae87e18daa261c3f08855047a1cc449b887687d7260c112898f11a224c42a383eb1492158a096c13502591f863f089868b67040c2d983bc8c6315443f88a768a4f149c2b6462f8c5e18c451889848f83094c3e0420d930e120c0a988590f3e08344bd4ac5866a2b12566c35505612b2e3b7878694e321ec43e8a7095930144027851085070f6c1414ac788220daa102c0dd040920c61d0860a8aa3195453b883113850f2634283c88a6f)) (q (ReplayFast.packedGroup 6 0x3fe07f8718946b1acc4c04a2d946a263a50eca451a51268e1d8858912fd254e5fe8c0487e30c741f846e18dc23314668434f93c6170a1a5c34b069e051a456ca1b11cd1b064c786c110fe06c244dc96712a519765da8a76836306c44c7433b9b72154c19d898e806f261c4be8039060e197401b43cf95820f3a42dc7fd11591ae603486b88333063444d4185830a0664269484984a609044c389631052280a41cc1ed03ee266a2e4c9a3131d02f605e80530b91201616f84db03dd1df61ff8991130617bc41487348b8f033434785c710061df23f2cc09183d1e5e37a883884bf233c12f478f93c617f45d58bb5106e25f460d878f0fca27dc3ed815688cf094c23344098bca10221d9c5c307651d3e3a7878712d91ace07b816502c11ab640c898310b6248456546a1812a25f2329c79b0f2d097e453870f04be261a327c70f07422122164cd291a560b2451c87c084c3261434284d91009097e12f82608aab26042aa8a90845711cc4714213842608aa1c1c82f070628b22d6c6530cae1a82233c2570482193a20bc467082d0936143824c84c31c3c453826083631ab450e86b280af151c2d640419302058439b804100ae06c24a2c6f5119e16ca2a5cbe50a951e1e2cc882287470e8c3c38789130d112e4a2868d11da112a524c927098622a2395c72b132129163e08d2a936f27dc3ed497593ee194444649538b2623bc45c409191ae0242441c987044609a44418974907b1c3c1cc88c08e6b0d6c1ff88fc8e3b261c18380390e691a2e1cc83c3071d0ade4c58403059e0ada10ac215045512962f9882d0949107e04c8be50e32278c2a8869d13061c7420f8597111a00140bb40f592a6260a075c0eb01e9193e34589868993164c4c087d70b1225fa214cbc1177e304460985970c9e1322133c54713f5000e2cb8002849b087413341e9885207a2094c129049a20f22c3c94b127e274228ec7451319125e2408496800719a44468985000627dc1594433815e14742c343c183ee0f04219490b8e8a063c4c54631898a1b62048c6f5118500be048802f0c6105864c0815f136e0582461c58912ce16ca17cc65909fe0be437f85b28cb320ac37e88c285f313fc28488488497065c0ca818d0176092c243802f012a0a944c682f9131219644c0451789b2200c34284f50a2d10262ee840902ed180e301890a946315fc41488ef118123c62bf84b0913b0b8c26d81ee866f260c5f288f083c7078c19b4893817617dc24947bf82461402395c81f0e550c9649886410f7e224c192472b924223f210cc21911c9188e035872b00b2228212ec9710a76188c08a404984ba0122331c24914250e5e470871e813f027c21c839709ee0634203897c872f027c331898d09ea13c450d897d131210e43d3898b08e9096e19a8486813f2644414889d0cc619ac04f84f109da25f44c683971362096c4c5409f8cd6261404f84f7113a262c21f897d031e262244ec89d131905360b280ef029901de4c383a1007201da1eac35b07aa1212427c84f1b491aae4c387e70d5521be14d843710dd28664c7854711a208e250bc97d017e030401d81e4941f23ec23d4727825a1f5c4bf471f8e3e263a273c4e70e4e34d23bec4d90209161e2c3877c93ff264440f85ce91cb263c159837111c927ee4bf877f0b450ea64b183a9100127e6096897e93b30a6c30449a192fe03bc0b28146912f264425b40ff93c603fa04cc897013225fa4a5c94b13191fae07380e5154918d615884910c69106620c8bbf011623745cc8b9713b22f02206c97d00761032265c4cb12fd15ae121856a84fb09f44bf407980f225f2023c0471301152e2a58982895f02cc25744138482104a106c20d12fd14564b385148eeb1dd44c7441f8a06107a1dec0d10779140e3f585028c630044318419f833e25fa018c0311305256e4fc8a188a8b24c42a24605864620bc47784fa82e318140b8411f824a047a4a8c5ef12b50e4e1218392906325444be47d7848620c2185c30b0fad1f7e3ef898e923f0e844d048fd9322121452243af91fa2612107c23f041d07a60f483ae8ec709543b1432f865e247a1bbc3771a5120de41b86168aa3154448b46bd886e092435e49cd819a034c4c884b69373007400c8176803f008c00f8176912b260408c889492eb1c3c2d949738e6e051a4acc81f107105060a0897e81ff27fc3fa402582be009407f411b9312095c418811a84b707cc439809503be25d412d825d0ff524de21f8aae926b0c8c3ca490386d20ac4379897b0ef923d66e689890eae094c3a2898b0ec221cc4be42ed85ea0bb40b548e58442027245ec22505710dde69582d306ed0ece58a897d164a0dec44b8bbf178217741d987da81c7039c07188ef137115ce24884f10ae522ce08e897e90e710fc43948098bee2484242454f887e153a03cc98b05ee01a41fb8753057a016403c43bf863610fc12983be8a9f094c31e43f793160bdc03482b8877b153c40440478a16057c02383f6857f089415f402582be00941de45b38b6622f2456c2f713d122a608183bc914f2344467897f0072261a30bc617122d00fe02a803f0581227e4c8875690b7260c2fb89830a8e19c442d488b92b20aba0b8c06d02e1220e4c3839913f5083e117820e90ef258c45447d3930a1f4c2f484e490031624400484391ca210a437c35b1242) (q (ReplayFast.packedGroup 6 0x13c43dd897b01be0ef438487db029a1c7a06fc58912c60ea4276860280fb00ac5d6841913c6185c336898517fa01f44ba83dd0892306c6028be517dd032630583dd0d3a112205eca7f0c160f7434e8448815300ac5d6841913c6185c5fa866d184e0f6453c8be50b95012e4f183b28057012c59283870bfa022c015898517f627e405e80a900962c941c385fd011600ac4fc80d5196203244c285ef0afa19c406f843f0cc61d8206fc13710ee235c4b185590a1a25ea064cc2707b229e42cb8be517e502f648b880d07ba0cdc22440a980962c941c3802b0bfa022c4fc8be517e6165c1ee8a790892309c19b8965122d00ae4c480df01aa32c4414804b164a0e1c2fe808b0152245c3368bf5019202a44bf81df007202f41838125074215c441a80950055032637a889b184e0f6453c8be50b9502a605480df01aa32c4414804b164a0e1c0648965012a269a05ec0df13161d32054c0df01aa32c4414843f131204a44b086f50aee1c8427980c90f2e263c4bf83b905ba02a400080bd0b1e28ba05ec2b10ebe2632054c095060e28a44bf81df0072088c0548287017a048c237412993161d32029c649025100ae121897f07422a34029802b043a1ad20a1c7571319037e06a8cb11312037c46b809505f61d8447887ac81bf2624414804b164a0e1c2fe808b01aa32c448b866d17ea087c06f897f03be00e404a8125074215c42ec883501e2051a06fc59312c614f404a82fb01be072c3d6876081bf25fc1d881df007202540a180df106a03c40a3453d931e2564467853d0e121be451682b10ebe263210fcc2707b229e45f285ca828f00e412082fb1062014c015846b056602a410f8225028d269e37f883b83be295a37fcc270bfa022c5cb85510cda2fd41ec8a7917ca172a228c5c308a104de3dd89ba809720a402540c794f20f62025c0c7026e012c5f280c701aa32c406489650c4a309c5558bf30c920f6453c85970b9607d441d8b9713c6154209bc6ff131104a652283d8819315fc06140c780960354658843f088a15fc51740c391ae258437a88ba8097012c4f189168097012c6138b9911ba022c3368bf507b229e45f285ca80fb2fd4455404b80962e6446e808b13f22fec4c289e3122e203419b8ab280970354658804b12fe077c0438831018e032417d81290b26258c517404b93160bec4bf8989009609044d38137018610fc4df807c826f164c5174129825210fc09b824908e60baa4d3c1df158202544d3812112c6259c2468990934f184c4b189908c730e1c2fe460b97ea2fc431b40d581aa237404589e30aa219b45fa86df17ca172a2cbc98517f619a43f245658b2e26e42f289748ac313644a4863888db259c2a04281843e189a06ac98904822e6406a85fd0116002c4de8989159e1a8406a85fd01162e5c0ef8b99156e0464140809f074204b44c585610aca2e644c48acf0d420a04096898b01aa17f4045800b08da182c30b8b9912ca260a305cbf50c92280436f446d88da1d822b2c9910872269c2c4860b12ce0c8c2b4898f05ae065c2038565130a2fec4fc86010dbe145440688ef0c2d26f65278bf50c921b7c5f285ca8cdb002c5fa8648829b0ec40a6428181aa17f4045800b15ba2b3c56a8963173216245cb80d50bfa022c00588370c2e2b644c18be50ce22fcc32486df0cda0bec4b18039131226f44fb81e715ae013c18a8281151e28bc1314ad7964a2b5a336cc1f18122ff433687bb15b52b765fa86490dbe2f942e54adb8ce2258c2c4866d0ab2263427884b695b303542fe808b130a2fec4fc86df15b219a44c14ad9983e30245f28bf295af1f6c58a812695ab03542fe808b13222b544c28bfb13f21b7c5f28bf31812307c3348982901b2fd4604880c95ab16445cb4acf81aa17f4045800b184e12fc3248be517e52ade55b89e30bf92ade0068245156e00bc5d586df159e2ed44f1883717ea2f942e54ad385c60c5c4c64ab7959e002c122800d0c922fd45698ad515a62b3c005864917ea1d8c5278ab695ab25fc0178a4e95a7278c2fe4acf8116106446e8acf175527e65fd898500161934324866917ce2fca459c12d116527b63a2898c8a5b2cec2968b388b5716ac4bf452184a627b2253c981094e156c2de81390a41217e160898310be2aba3cac79513f12b464008986921b10ec3d348f792d2189a1e8c8ed07a11b26364898691e7262c18388990572089411188f69197232c3494147931e233c47940ed909a1132037c0ed028d019e033806f053a062c4864a439262290a554c2250d8a1e0210ec97f043a0e8455449b7807600e42d1441b93fa106c4de89b68cc325f43c28660947b26142f4868509991e964c386f30f4914764c8851c8e4728f4662872295630bec5584acf8ec62e5a565c225043628b2561c8170b6d2ade4f18916955f143c4c64aab8116278c2fe40838ff6020c1574a9192fe033405788e1090227ea538c1eb0ce2074a221c44f088610aa2acc559095129be12b87d505cd01f6129807c94b326443a24a5385521d141db40cf998a262437086e314a6117a022c0cf008a032a4b5c96b130d1bfe17d824113d913ce2ca86ff09e5295e09281d0949f26045d586a50cb929162e58a7894032f942e546b393020464359435786a60d5c526410f820e043c2d3430186021eb21f6c3ef14020fb251cc73f0925) (ReplayFast.packedGroup 6 0xa064c382870501073e0f58671039d0ea631985a90c5d0c9e4c3891f04c90c2612b824115a10b9e1938a77138626a41a742d9814207ec0e642d597ca260c37d83a90cd22ff4532429f848226220cdc9d107d2263c41785b682bf0d6c49083ee8187102c207847c817f067c0c380ad856a1dbc5254035806a1dea020c43f005b00b42c2858b131a12da016c8d7088a28c45d6800b130233144c488291b9a030c45d88c10d26143469f86f911da140c680898d127e34544e382e709b60b6416a80ad062a0c445928639176a260c4da843b085a37e447e88970e561d7c25480850a6e263c6c8884d10ca2ff458a8be5072e192401686750ce2183c3f08611184e304c29687e511b629e44e183dd019e2fbc2748c050dce1bec17e8aad0a7a0a7a016c98111ae13b437c89b5130a07cc4be84a902060f544c5802d00d601a4020898b000a089c16582cd07d61b4c43188108083010408c876c80830b6c4c586f904ae235c431819b0e0a1c1c01d8939055e086c42f86d3089a2042016c98111ae13b44c281f312fa12a4081853b123224744c5849d057a1604565802d12fa040c29d86f911ae077c0e18863033616ac0af850f0e0a1c2c01d852506120302016c7dd0082168c01687fa808325f44c0898503e61f7405f85a30232010229ec9fd0a6329943f8809885cf111441488d7018622ec12b85031316271c173897c8a5305cc0ac42e785ee0b9c3b04503888a235c286882911761be44608983087620a422289b50af21d4443084a889db0f2c1e188c089bb23843f444af809e14c224bc497130d01f64bf88e100f9117e4018ac886a30d444bf4451870e22aa1b0c34f14c901f6240807c86bb0d844f5835c8897301455f40d381a629dc4e189a91541112631c8bb51386293c5cc8aa080a7189402940c786f60e1c32488ab018d10f637c86528867207452441278c72049a20ccce913bd0fb66738a5a87b319e437043bd8cf2334a1dcc45f0dc10ece60e84488753307452f439788322fca1c9c41917e9002e20c800a8117022c5f9438781162fd21bdc08b0015026604c8718866f02645f8432793c6195216ec9e30bf9034e1c3865481a3260405980d301a223bc2d2425d8c020972133c56b130d032647080c8848b140c2a54243802a1982115ca391321020e47d8082802f005c115421f84861a2a10ec97b0c69055e06984ae829b290c4c5414b84822ac20a3c8091321050e3de8986826f24b434041298eae242a091c397131d00be122802e822f02cc21940df87da264206dc95d089503561c989868097264408b8a3880531a84014802b1322012c1548ac105f61eb44c4404b92ce00a6014804b01aa278c2fe808b122e2fd4336802b132216442cb833715650356014804b0056264433880db0052012c015899101aa32c406f818d11ae162437a86a1080e10e421e40df88da261206dc5910b1226140d484f1131210ec04a8763034e09044c6898b091a0b6c23a404b93c617f40458b970aa22fd4336897f0ce20354658804b0bd217cc32f8bfd11562acc47588d70b46120406d88e71319036e04a80da809725fc0258689029613dc27a80da8097278c2fe808b172e15445fa866d12fe2eb42e180df13c62e5c5d685fd01161544336897f009600ac4bf89910a8229744c4404b8096182c34e8ab281bf26145fe88ab156624241bd8565183630145f28bee81b700ac4c8843b05f626243d682a8805326244f185fd01162eac5da88370cda04a458a80df0052048c592898101b6278c2fe808b17562ed441b8bf50cda055c48387eb132e0dec2e18b990ce215f40d48bfd11562acc3c78c0517ca2fba094c60b0d3a2aca091c9e30bfa022c5d58bb5106e2fd43368981130a165c2f48ab309c628dc5cc84508053278c2fe808b17562ed441b8bf50cda048c01589910052036a091c597066e2aca06fc4f50056264421d82fb0d421eb415440298052077c21d86130242104a06dc02b0d42278c2fe808b17562ed441b866d132225fc3fa860b156624245fe843b130215f433884dd05f61eb415440c98a8e1dbc3628931108902f62c488d70b6501f64bf867104cd00ae414807d005602f4064858901b624dc4f186fe81b7309c5d6841913f20f6453c859717ca2fca064c02b175a10640648c2701be032406d40df93f20f6453c859717ca2fca06dc07d126e278c37f40c98056278c30b8bad08322fd4336812300fa10fc04a802b01aa32c405e89e30c2e03245d6841917ea19b44b188d717ca172c55980db131604a406d898b087e025412489810796037c490898f0732294419389890d8e050c2ed40df81b6262c4f1861713022f945f789630bee2eb409b89630bee037c513804b013e2e5a09bcbfd180a306c2b2837b0b862e5c2c888fd131904a646286f51312063a091c597066e2aca06fc98d0eae1af447e40db930204b44c440c980562eb420c866d0c161a7455940bd80562eb420c83b517ea19b405e802b076a1a744f18a7e817b2acc5f285ca81530ed45d684190c16278c53f407d80562eb420c89e30c2e19b405e802b175a10644f186170cda032405480d5196201f4414858912c6030c400898904ae0bec52e89e9136101f6054896301aa32c446b85890a1a19c42fb8b1500562eb44c08b25009628cc5cb8b3b1672241c01c81df023214a406d807d0c06))))) (q (q (q (ReplayFast.packedGroup 6 0x25f403e897f0b12265407e88d10ce2151c3e48057017626142368095034e03344c6898b1262151c3a3856f09ba26143388115006208cc11e874908ea097431040cd92fe19c42c488d10a8e1f24084407d80ae0634066898912fa01f43d3898a80fb26143428a3d00fa261c3c380570176263406d85370e8e252426c84750aae1bbc3798a85064a139407e87330c7618d2066c9850d0a28f403e8987119e262440b8057017625f427a80cd026e262c04e82530d8227644c68803129214945424137930e24c409d809d0f11033603e898712ce261440b88cf0f0e03344c688e682231fb409b40b9904e032203ec97d1312015c03e898b022225f44c4805700fa262c06c8985131a14b405c4111812a069a03ec24b131a1d0202bc07d022225f402b8591130904464bf86710a8e23442c487c90211015e4be807d00ae26242c8898d12921a143c385e9130e090401c881705f628f4088848b08e904462ab8931130e2a1437786c3140e0a3a084c97f0ce2151c46885890776052c4ca405780ae262c03e898707ce262202bc109022204e402b897d074e05144bf43a780fa04244c6897d131626244c2898701b214b202bc8d100ad0e8600f87da85832c541a7897d14ca106a084c07d021225fc338854712fe23442c483bb0b46052e07e82c108190426084897d1316262404a81a6828b1a84203410982120ea44be411b930e00e418382230e3a27bc5114109931a262c03e8987017326144a487870bd2259c40b897d007228f42368261056a001405c870f0742033447340d98536052a066c10910b902e64bf84f512ce25f4183817d03be051439b806b0c5202e406c851680fb263408d88cf12fa1d0c03e81390222015c4bf848b0a6e273c2c88a1a80fb25f406689890866046c1d38109102e233c08588bb12aa02cc05785b511d223b43a1807d0b22261451e85e912921a1426c8261150a1f4c39886ee8a6f122c23a44d189b62212047c9f1011e069a1d3c743139e1b144988817119e11d429f83a70a722114426885110a602b423384cf0e921952219c11b019a259c4a28109131a259c46788170dea152c23a411b823626244be898b0d42069a08dc0cd12ce251408488170dea233c2a5898d11cd03364be80cd023616344c4413b822204ec3628931025a25fc268850d013a26342198333066a096c3c2853706021b22219c727119e172429e853f0865134636287e709a11636096859112fd046e08d898c89a304ec08888cf0dea1cba08dc0cd131204b44bf88b3078626142f486c5126225f4028894902d2134409d811102361434129809d0b1a20bc199833504b6274c3c2880510a617c22c6c6c50e4e233c29e87870867042c23a411b8d8a24c43f3875902360c8c3aa88cf0865134604e8a5488671dd4085872e823704b44bf87270236233c35543a98d42101a0b4c9850bd2134431f83a8819b26344be898b13121e9c4be80cd130a1d540b480af00fa047430a41698eaa26240668985078601440988759139e0da415881f3086503364c5898d12fa26243d3897d0536262430485170a5a04c41e182f70ca6252426c8051015e12442c680cd0d0a17a4350897d03be18540b281690e5a194454240cd819a01f2329c78711cd015e338858900ad14f609d853c8c4325f42f480950b121b1446787410f5a0c0417d86530d96249c12b86210cab298c315465385f61bcc4b580fd08e918d62e6896a8c5f25fc3388547030e185a304c2530c11185e4c7897f0b1223442a38a1913490f4651583d10d9518560f981df0d4206340ec4613932212da2e2c4e9148216ea16aca9505a916ee6d282ed0b8a16ea308c7231a11155e4c289490aad182e4b1872a867702ec2fb8a14867336e419d8683067201522a8cda504b213f43e140e581c203943c4428d97fa154201ac98704820a3401a43fd8cbe199445c43ef87fa05ac20583ee87cf090421d86a107cd0e8e4c78187074516be1d98669157d0e8e3b783a2877725fc2d783ba8c0720ac4e743b394d20eca04ec253086e24d203fc07f013918064c587448bfb06c41ad88bc8bb71e140d3458593220ffc54b44c780b2131a123c2470ec90ece5fe8c050b0a0eca2ecc98b060e01a42be45c3955a1062168cd2905a234aa2dbc6fb0aca0b522c0cbfd0b0226121deccb9077916a614f848c8aa329a42a84559859a05da1f4c55904890ef61de83e88b032f943d585808b332ff46028985157e0ecc2b2858597ca29922c0c2d50ab3159437d44898e022a2c2ac4417932220640a342c1882e12220dbc98b04460ffc1604113822606da2bec98b04460ffc15c4579848226220abc53b02ad0e661cc8843134622ea2bbc98317ca17bc5f7895285e70a6c1798aa28ae3262c67f86671a12299a2b5c437148d1066545888908311566690884b0bad154660282d4807b120c01e454b8b3222ea2a0c3ff0f7112be02884ae843f0c8c10f40e989ee0b82007c00f0e7e03a222accbb08a914f60888614839b07e434281cc8a6f092417d843706bd093612689868a5b200c27a85258d0a267a286c12d0ec625fa043c0871015140e04c8a65120e265a176c9b3130e19bc4c440a7814e262215ec98b02d60bb416382bc893b261c159846b006911261738a4f173100d617d803488132eac22443eb881229921f4c419198a3332143c02f055d) (ReplayFast.packedGroup 6 0x1e1c4c680cd08761a144c68031113a2b4c36b897a811f261c320863b0b9a0f4203ec98d1316033421d8095131a003c0668031130a262414d82f7034e0b941d4807c8113205c46388e9145501f604480cd130a1e1c0d380d9130e04e42cd88e680eb06fc3bb405784860aba024c3b11342059c1f34029801e25fc468802911861f52014c98d019a10ec024800f131225fc2c4899511a226340668031011e24c440b897f11a216241a886710a8e1f24066895512ba01f44c38a5d01262e5c46e80cd12ba01f44c38a5d164a034c1c3897f11a219c42a385890f92205c03a80291262205c4bf88d10ce2151c2c485e9017d00a645582411a2a19bc0148cb117fa015c3a28dfb0cce24c469f89950076373401a835703762f9405f8bef13aa301453c86fb198a033c4ee87a10dca0fb43738d211a6e253411480770ae210441f840938662132c2d08479099e0aac43e851f0c62144c10181c0811f16cc083881712fe23442c486710a8e24c405f85f308e901de03b81a680fb205c4bf88d1019a162433885470f92015c3a2893106a2081c3a18a91019213744e787a9098a0aac43e861f040617340a6818f00ef024c04740759262151c33889850bd225241968261015901264c680cd08762634066898b0f4e2622023c97b0351003e4c6800f086e0332007c98d019a26340078047009220bc4c4812d12fe2aa44988075119e158c29f850d0e8e0ccc19a84870f0a01dc3a0840680ef1d040d3830107921bcc0a54075808e003c4c4812d12fe143403e878100ea1dc2024c323129d011e4c680cd013e26241e1825313160bdc007882f009201f44c6803106660cd414d85db0f0a0b94175809b0eae0c4418980c1023a1d8c11985690e7e0fbc03283ab071a144c2ba851103f2058402381a5000a01dc0af88cf01ca148c12140c18092262c17b809f1312094c14d809b001e0ccc19a8785131a0b942ed8031105e01f44bf86710a8e0304088875511c2045c1f089cf01aa04d402686b7007627ec3ac40d592fe15a406a82d70d1a257c3c140d592fe151c3388333131620bc2b4873f05ae01a41d5877f07760e34447887b10fa0352060c049131a003c19983350f0a262c17b829b05ca00c404f89890bb625fc2a38671105e01f44c386c70ad21cfc16b806907560e3428988d1077621fc4408523018200ec4fd875481ab147c289409f801e263419180cc813713d4074400f931a033403e859112fe003c0968988801f2634066898b12fe01f404d834502e226343ab881912420bdc2a3829b07fe0ae43bc8359001e176c4c4409b93160bdc04d897f0ce2151c54888e1131a027c4c5809b12fe19c42a38a9111c201f443785c90d76273c192409f9322184c49088190eae210416d858309521d8408486db0f920c2c429850f099e262426884b28137261c04d87271311026e4c3809b0fae262204dc98d019a261c4bf854700fa262c437809b05360924468867105f6172411289890786132406a88a5136e1f241a88a4d08b60934356839d05121ee41fc876b013e17cc2fa842f04ce05d41c288170c2e0c0c159804701ee23bc0b1851504ea1f1a04fc98b130e01f4437897f0a8e0c9404dc98b05360bec19d84210af901264c680cd05d2012403e81ff0112027c199833504b615a403880630716262418a804f0522026a04fc09f02d20ba45548931011226340cf80fd13121e5446785c90e8614fc3a3874112f611d41b483c90879067e1298988813f05a44c3809f1311061e3e48187033e0ad2174c16912fe04b44c44169931a262c06680fd853618244c4407d931a01f421b80cc80fb26142f4898d00fa29644c48253025a25fc1d381690e8e0ba44c380fd147a286c37989870d0a1d0c0a5897b0fce0c343508ad287931ea4262814d0e920c02174c98d080e03f41e4416980fa2624096897f15520e9c45983c304a626344c28a591262022418a804f129205a404f89870d4e138446785c90fbe14fc2b386ef0d5e11fc23a409f8a1a1c9c19a841280fb027c4c2898d1316262412983eb0d0a03f403e83c905d10fae12982f70a42276444f409f930a263422089670d0a027c4b3844107d6262204fc98b129e00c44c48253025a25fc350809f062e2792203c50d04a61c9c1998ac485d30bdc14d87cb05d213dc18b43eb931a1e9c066432d81ce0cb21f3c98b060e088c135815d88d611f403582b682070574250810303f221d21e4c80307510eee2fe86b0875313d41e443a7931a0274066439f8482272a1aaccdb0dee1c4c515434593220a6c2a0433f89ae22a44b84325902e18ba185c7c911bd0afe46e837b0c9a1b7c1738cc513120d3c5348c05157e033c4ee84e90dce0bf438085d71b8a36c4412894d1a6e34845458419120a26bc543871a817f1f2405f428f9b221b7c1dc89dd09d229046c8898f014e1a0c244425d801619245f28396849703cc1f589fc847b2c54229411192ae0442119c39f061506ce3f9891a829728844c34145930e235c1aa85d4827706cc235413992ce251209bc345067e25ca08accbb14f5038608a82448043008c01080a681af035c07082ec81e7039c07982ec8247006400d80a6822b179420f410993160bdc0b888a102e20afc09140fd80622634066c9910bee182a03ec9911282105a02bc97f0a8e24c43e480bb017d00c602b818d1312)) (q (ReplayFast.packedGroup 6 0x26e13983810c4d01fe38789b680ef262c41783210e6a0a741fb404d86ee0a3a025c0051322258c2fb898d130a250c34284d90c66287c4e68a1b0c1e1d7c1b48046800b10ec04d80050b2225fa002c98d00fe1d244c48005130e090450940058136164403b88d7131a01fc3a189890b1219c404d8747001e001415382a500960b6c2438785009a22d43a5404b91ae26343a186710e8e263c23a82c30902244439f82af13f603c409580fa800b2e5c46e837b00ee01fc04f88d7131a1d0c4c4812d1b9a16243388d1500961d146fd80db01361d1c3338d3f001e36444c7862b062a2c9406983870c9200145cb88dd06f6262403b862b062a2c9406983870c92136c46b898d00fe04b42c486711a2a012c6d287451bf6026c3338d3f001e36444c787eb098a133c58a833708a618dc05682db0a7620b404289710b4616641ee8a13195e0ee405e83290bb6331467f89dd09d202fc6e6886510a60d5406640bf92f2252c54140bd8ce2248c07a40ad972e262403b862b062a2c943f5807f162a263426787a906060c4c26d88d70e8604b46e685890ce23454025874501361d1c007898f08ea240c37982c3090215cc0288cc50ada2eb45098caf0f3e02b4417832b065222fc39f835f079627442c382ff08161b4c05f8282815b23741bd80d3070e192419b86370dbe114c18186711b4a37ec3338d3f1b22263c1a2892319fe02b45fe859901c20ee42e18cb909d21ba46908ccd05fa15c437680e514e5001605e80b305b617cc29d882d0a7202140ab897110c6168c13e82ed08a22eb415a803b1542001436a86bf01821c4438a80ed117d030665786df198a1b8c06083290f0a176c67f84e90dce063449c82fd122201940bb85bb07662772060c2ed1bf634fc6c8898f068a33fc2748be50dce2fbc17e8599153e154205ec8d70b1219c423a8481035a1d1c3798a1301b101de04d8591131227cc12a800f131e03a4195848700fe04b412b80bd049e1e141e7809b0e7e24440328589198a18145d6898d0e8a01dc67f8241195e37343388d15009637ec3338d3f1b222e5c06a8109131a01fc3d4809b1312093c12a873f001e263c074832b090e161c26788d7025a095c2c4882f117e03f44b888650da61ffc29d85f3098a1d144e8840b13e6221417f861d0ce2036c06081010db904260848539010a0ad412e800505ce0d3c0bb839311560ecc36f83b913ba1712084c8d70e861624338847512f612040d681448203191449740fd931a01fc04d800f131e262412782550e7e1d14074832b090e274420589f3110a0bfc0968257017a1e141e788d7048211d43038767018103a604d8591131201fc4c6809b049e095439f88d70e8619c43a380e9090e0b6c23a848113f603c409580fa81d301fc338858904ae262412080d5172e23741bd898d0e8a003c4c7809b049e095439f888700ee33fc657812d017a27cc04f88d70e86373468a804b1bf6036c3a386671a7e364449187b90b0e0fec5f2820d011609f432480c105da0ad436a86bf05ce172c5f786df01d21ffc66286e309d21b9c17e85511a422a2c4ee86a1079e181c42a89130af62ff422540e9849e090412b86710da60e3406c82db01ea1e1446c87fc81cb048c34140d98e86162423a897b028a1a8418040c1931a01fc04f80db11ae19c42c48743041a09f44c4824104ae1d1c26284cf018203d43ff847512061204282856d0f3e13ac36c82ad0a8503065cb88dd06f62f9404586490136003c4c78989049e095439f807f131a1d144e8840f0b0e01dc67f8241195e27cc12b88d70e8604b46e685890ce234540258da51bf61d1c3338d3f1b220c0c26284cf01ea25e4662847512060f6c173848100a212442e58bef0ada1e7c5d686df069e02b42cc83b913ba13a406083cb04da28ac66c88470199035646b8154819b2a2c6dd8a3a818309fc05fc1ab052a03dc0b981f102b102b62f48686809710ec007898d00fe026c4c787450096261c4c4874904820bec18e8493041e06441af404b8136012c2c8897e809710ec4c6807f0e8a026c007898f13120f1c208831d009626343a4404b89261ee4025819103261ff405687848097263403f87450136003c4c78989078e104418e84930f721eb40c8819305e21ff43158313017e1d8c056804a817f0c744498923131a1d1404f8989025a0f1c46b86710e8e1d0c1b480db041a09f405f831d131a1d143dc83fb07e6224c4c483c70ce21d1c3a1836902020db41b7834d0ed60cbc11582c3009a142423a853b02ae16ac0ba8158817f2b1c1ed822f04560b0c28484750a7625c407a818713f6215c4348769089a1c1445f40ad845e20fc1a6836a813f235c33889550365026e4c6807f012a10ec4c289890bd2136434289491436036c3a3809b05f61eb43a4409b930e1d0c23a86f306d225ec3cd8a850daa1afc3a481ef06021ffc42a87d312aa19cc469891a80af0bdc31680568127088409b407f931224344c5402980fe089a007c029131a03342c8800e811f049c53b408981de11aa03ec2790e75012610b825e806300e4024400f931a26143c3807d0e8e003c12b874f0de6261c4c480950125003e4c285e9131a136434284e5001e036c3a38787019a1d0c4c4897b06d210ec0188095062e022417d824105c61d02044c089102e261c46786c511762554047409385f6) (q (ReplayFast.packedGroup 6 0x234407e88d10a8e205c4c4801d130a02144c6894909b204444c5890d017606540cb841d018a12ac1508001042e04244b684ff01ca1a64436810309da15a41c781170462128c4f381eb155e01fc1ad82ba81fb0414098813310ba239a05fc98f07fe02fc3ab875b0bb22a7205fc98b130a02144c6894909b2243405d8195083a03141508001020604244b64087887602540888989131624344bf88d7130a02144c68135022226244c5890d0dea25fc46b812d020a26344c284d9129202ec002897f11ae26244c5890d0dea02140888803102e1d54436823b010e262c4c68989121a25fc4c28085017e0b0c47340bf93160ffc088898d1312243440186f512fe261404287550536235c40b886d09b2252405d80c5032e065448880fd04360aec3ac8699017e13fc072825109462a145578231045a0f7a043c6c1010e25fc48680bf0eb1021e04384a310b22a1209ac98f07fe04d43ac87570eaa1d6c47384ff088e251c42e4135931626244868985010a26344a484d9022202ec06281350586239a09ac197032a262c1ff88d7121a1bd4042898d12921364488841d0542000410d82bb0eb213fc07285b3155e094411889e6825b04c409985b2824f263c40b8307000a262400e898d03be06644c2894909b20464297890d100611ec2518423017621d400082170aba08ec12f811d90b2045e4c7898d130a252426c84cd150a1dbc36a81b1046e279a081c103021213fa088c989131624343ec4109931a1d62082c8d1130a02144c684d91006001418281d5039a07ec3ac875511ce13fc08281e4820708fc4c5821700020c1c4c684d9036e0ca4118875913ce039428740fd92fe26344c28005083a0c1405f875881eb19fc348899c81df0c444cc40ed950e0c6429540e183e610ec04a829f09760384097848c81d306340f9898b03aa038409782a10bb21612072c23b159902e64c38931102e125c3cc85ed01710386095819503a902fe3aa84ff11c20794411848111cd02266e28dc101120394221409d8fa2038202fc2c50596266a014c98b04460c1c0ae402591a2235c421805e801f364405f4005801e00144c68740801f262c002898d080a00944bf800f131e0a6c04e802906560ca417b878501d10276002898d001e263c4c58405005200944bf898905360274012811912fd0276049898b07fe1d8c1fb89108127024c4bf4029804a25fc4c68005080a16444c48029004a25fc002800f131e263404e8404805300144c28685131a13d44c484d908be17a450d855f004a25fc4c5800f131e046c4b3877d080a0a6c01480ed0d420bdc07440ed931a00944bf800509ea259c0ef817d01da13644a4800f131e1cdc159805701de0f2c0a4865914d61d62014c98b131e088401440e981d2262a076c00509ea25fc007898f03be05f440940e980d6131c3a94025931a009400287568123262c18382b911c601a445a408f81a61fc40474025801e263c4c580050122009423689848123001427a898b13220a6c007898f0122259c4c385f90bb22624074843b13e103a600e898681cb119404140bf9b3202fa070c08d129a113c3e28082817f36444c780bf1066177c041844f0802036638680c106ea369206acd09013634742ef88b71b8a03366cc80be816702f468e82fd01661c044a6809f141210ac6e285df013503064128702817f20946d940bd9a421baa059cd211a7102be1bd864c8017002c32640ad80161922054c6250c91027e6fc85e0813737e426f408d9bf61782044cdfb0bcd020e6fd84de80ff0e8c4c1407984ee026a037c3c9131501662c5814480af142c081404d896e2642025c5811305005e05780b30b8d00460088016805f0a6412340258ad62642011c35d131d0076006802e8037170c4c4401985ce0cda002c00f131e263400289910046006400d801d131200d4012897f03be2052023c98b00aa019c3f7403192fe09040184023800a26444c6874513160bdc4b1882911ea003c4c789b1009637e458a82dd06f62624011816d0236077c0128b9905ce0e1c32480471b4a015c65786a103e604a421f8a03198a2eb405486b3069e34543118a691a0234fc02685af17ca2a5202bc98b05ee090401c83b104461a7c13580890281011e4c680051322258c2fb8829162a2624007898f0e8a262c011811b004a1d8c39a89b100960f1c31680470ec6262c4c7811d0736080418d81e9043201ac45082c7059e01640b5806f00ad011e50188950d42020c0b28078804b1d144c580410d42063a011c989000a26444c6874513160bdc4b185f70ebe20a44e68369001e263c39a893f1362287c0258d3f12fe2e5c3508129087e010421a842d0612261c4f484d50446345459283f700aa00bc011898f044619c44c885f70e6a18b41b88321055e0d8c23182db0732041c25b40239b4a008c27184d712f5008e4c88963105226343af89cd06d21d144c5800f131e261c111809b11960b741738387001e263c4c8898d0e8a258c41485f7127e26c44c38be50b962fbc4c587350446015450f846919621d7c4e683690ce21a8409481c9039607cc48e88f51a02036c6fc807f175a0d3c007898f0d060b741bd82e7070e19243388d91131a02cc27880470ee633145fe85990cfa013450e8023003e27dc07b82bf004a02340d7407f896e0b6c29d833f050e09d4512807f0c4d) (ReplayFast.packedGroup 6 0x894111898f0a8e24842934011801626444c68745131a0044005802393221d5a008c07f130e262c6808d15131a002c4c8802b196200140988dcd025e04ac0998b9711ba25fc6138d3f012a11cc4c4866f073e2a6c18a8445164a034c0548b9711ba262403f8987000a02544c5812b025e11cc1cf8315164a034c1c38a9b085a070c0e2844506220c4c26d82410cde34fc1838d011a2a26340058991005632c40988dcd13ae04cc4bf8c27006a088c5f285cb17de29e41dc84e9013220a449f8211198a2774545809100460d6c201877d0e6a17ec2bb89b5021a042c01d89871316088c01a82411a02004410a87651b4a06e413886fb0c4e1e841a983491a1236446dc80b2807722d403486b900ca22841c686830a32144401d898712fe23441a98a170c4e0a2c06e403b9b2200ec4c3898b044600d4216824106e201cc42182810c4e12d424e828b08fa04ec02e820480e707f422288cb131a230425888ed10ce186c369869b0f6e1ec43e083cd093e1a5c4c5897d130e0c1c3fb403b9b4a02cc68487a10df606d404e402380fe261c4c58223026611140058991105201e4120812b025e11cc18389d712fe011c1fb8025116a12c410a8765093a09c413d80f7144a056401d805d02e601cc2d38547004502460058991131a24fc41489871316088c1838d011a2a00140988dcd184e261455385cf0efa1e846c8809100aa34246d28683016502660058991130e262c111812b025e025454d842d038a1114239839f06260904183898d13ae04cc09888290b66220c03c897710860094145827504e223bc201877d05de17044c288b500ca0262054c98f1b1e151c490881f11a21cac2b186b10472178c46085ef0bfe17ec104884f198a261422882b10dc629e408784e913ba2c542d881c715162eb4552857707d21e846848553016502760f388f6813311ac07b816f02b101fe03f81330262002c4c8896112fe235c37a85b2810f026c215407f931a002c4c8874512fe002c4c88095025e04ac4c5847305ee262402087ac80bf2efc5e0817902ee05d402f400380060dfa03ec3fb03c5003e6e685de801710ec4c6807d0e82002c4c38989012a0bec3d682a88017001400581f3031a10ec0ea811900fa003c4c68740801f001400580e1195e04bc0958487001e25fc5cb818d0876025418289890f5a2c541738c2701622ce405a807f164a114c0258cb9121a33fc5f288dd0116172c53c83bd131a01f43338d15015212fc1dc84e90dce0bfc3c58d3f040e27146e689ed13a21044207840b07ae0a4c6628ab880ff10ec31e80630ff9003e4c6807d0cce34544c48005121a33fc00580e1195e309c5cb88dd17ca022c05484bf031a10ec04a87ad05ce172c53c83b909d21b9c17882ff03e625fc538878b060234fc10389c50e8637340438601198a36444e889dd05fa1044207840b1b4a0674149870115160272005c005001604644c4800f131a01f43a0400f801e10ec3b182a51569003e002800b03be0464297898d130a252426c807d13122aec21d809514fa1d8c55a8301094602ec3da8a9909b607bc36a8a85027a054c36482250d8a191a005c2a9131a01f43a08005001604c44c4807d12fe081c21c821f064626344c2854f012a094c3c682e1060216fc315818109b60c4c24a8951001e294c0cb819500fa07bc1ed8131131225fc1038439043e021446b898d016e24e444582250c0e11d2007c98d130a07bc36a8131010a252426c84a3150a054c24187a51275002e4c6807d0e8202e46e6898d00fa1d0c5cb88dd12fe26143348bfb0abe2eb40058667131234540028c271a7e243421d809519fe1eb41808be505f6022c6578597097e29e41dc84e90dce003c4c48985131a25fc042807d00fe0b0c23a400f839e0b641828087164a02c46c880d316722c5417e8bef01322a9c4fe83bd19722a043e88d09129a347445b800f0c0102e66e6898d00fa1d04002812f13ae263403e8743172e23744bf89850cd22fec2af8bad0016331433389891a2a309c69f890d0876025467f87ad06022f9417d808b195e165c25f8a79077213a4373807f14e21804173834f17de2a9c1de8cb90fa233344a68229010e003c45b8d1d1a1229cc54080210495021e04280b909821bca03fc98d130a025421d87ad05f60c044bf808511ae081c0cb841d15321ed448884db03de08c4112860708e901f603f8591000a01fc08c8087017e01fc4c3898b00fa278404a8126810f001403f8119017e01f44c78989000a262c4868817119e01fc297898d0232077c4c284d91292021c07280bb13c203a40fc87f881d326344c284d91006047203ec98b053601fc2c8800500fe046403e80be81cb261427c823b0946157443a40bf887629f203ec07f131a157c4c48985129213644c582f7000a065c4f08119131602543da8763156a13bc05f891100f902fe002819713c2262c1ff8119012a1ed43b18ab509de244410d82130da209ec02a873700ad01fe21d898b017e263c0728987000a262403f898d121a03a43ab40e59316001403f818d03e625fc0888989121a1bd446b812d0876075205fc43b131200144c5890d022201fc0c681f303aa25fc46887d5025901fe21d807e810f26343aa407f812a26240438987003a25fc4c5890d131a02fc043898712fe2614042898d022226244c5890d102e)))) (q (q (ReplayFast.packedGroup 6 0xc404580d30d0632bc0298bef0b9629e41dc84e9198a277400e8bad146a2a8405382d51516017200ec347145d0046002800d03e6000c22287f8801b26240058991130a17bc4c68095003e002c4c68023012a2614499898b05ee34fc68a8991128220a44c485ef0006046408d800d1b4a004424289ff136226b448c891d1b2223d40948041085a10d40188caf004e01ac02a88a1059e0af41a58db90039009e001811903be002c4c88989130a2634499898b0236008c04a894110520044094804110261a0c2168435006232bc47a89ff1b2217bc242891d123200346d28d3f1a2a007200fc98f0e561114094401d998a26143348bfb173223740578005184e12fc4c5811b1a02002c4c889410bde157c1da83870b2e29e406789dd09d2007454580b31a1229cc6668cb9154e2f945f7401d930a336466d80d701e61cf439c80f5150900464c4800b131a02544c88445025100364c48003001626144c689331316046c0118005012a34fc6808d151322250441485ef0cd22fec08c816d184e0f1c1ba83bf1b9a00344c4800b131a02544c88445025100364ff89b1135a36440948041085a10d45cc803111ba32bc05784bf001a0b4c035855f09b222845d683b5059e2f941c38bef057a165c553805714f20f6465c83bd009e13a405e87d1164a0bf44a68aa10182299404f89fd085629d406a400d8232077c40987631316002c4c889850bde004400688e480230f1c4c2811901f2190c26c83af122a056a006c98b012601da001c00b1322000c4c687448007004412b898b001a20bc4bf800b132200144c68023127e025417b8989003e1d84108818f0ebe29bc4f48873008213fc26d802f0022095c4c4898b0016263401182f7132225fc0028095001a007c0c78041130e00ec4528b9711ba1d844f48b2501a60e1c337801d005632c45378311085a24a447a8d3f1a2a3404613833917ca33142e586e314f213a44ee8a8b000607cc0138d91007e02ec2f785770052261c0da81bd013900a637d87a11a1202cc6d2836506ce0c840d7804300520fda01fc0271b220014613800b172e003400f8989131a008c008825713160bdc4c8882f0ec227a4592897f012a063c0208987003a00ec452833904221d7c27f8cc51a0200ac33786e309d232c406988dd070e2f942e58a7913ba2a2c5f78873119610b449488f51a7e24fc68a88fd07aa01dc48c891d08d201546d2805f016634243d082d515422eb447786950a5608f2017c98f0a8e2484468872b0b9e1ac411c87a3096223042fd89b50d9a23b4086810702161b3c33d84990cea19dc30d817a8053261c19e8403027609a2013c005184e002c5cb800d003e26244c680230022095c4c582f7132220bc3b089e9164a25fc04a818f0082261c00e803b114a0ce453782110ebe13fc6628d01005619bc37184e91962034c46e838717ca172c53c89dd1516000c0f980790a8e23443958343068212c44da8055028609a4087849d04ea03dc294400381a62634011899117ca2fbc47a8d3f127e34044c5898517f6157c55385ef13fe2eb403b8d9115423694001401f9312002c4c6809513221114094401193120044680898b001a20bc5cb88dd12fe002c4c88005184e263468a80230ebe1d7447a8d3f0ec213fc04a82f707061eb41c48025008223e434c83cb130e32c45d6898f1b223314015801d0cde00ec12088ff004e0a04371826913d22f9413a833909d22c9404580d31542172c5f78a7913ba2a2c01481f3005e2f945f7898b05aa012c5df801f0efa00fa017c7a11a1202cc6d2836506ce0c7c19081590ff6016c03381af00c21272014c98d1a02262c4c8898517f62a9c2f7800300ee3692008c98b001626442228961012a26240c7400d800a25fc008800d131e002c4c8881f11a224842a387a3005e26140328069017617fc45787cd041600a44da40699322207c47e898c80cb002c4c88095088a26244c68128805f002c4c8881f1242250424d851d13fe262c2228095031e2622014c4ff0d32041c0f24025887e11144bb400d80162644414800c802724f400440039a2a02f44c680b305fa34243808115013e10ac04d85df1b8a28244a687d11a5234ac16982cd0f6605dc001400d800a02544c6801112fe002c4c88029001a004c00a802f00ca00bc0148015002600344c6801112fe002c4c88005004a01040514065930e0bec02d898503e6062c05181d7086a077401187450ec2262c034803b0af223cc450865b0806020404b8969124a262202dc9910bde24cc47e89b1131601a444c402f8052004c0068095131a002c4c8844512c224cc4c58a9b131100a60028095131a00444bf800b1322008c03987450ec21d7c3ae898b09fe0bdc01281f313121eb40208435085a261c01d8579003a0e7c03c8029062200d44c38435001626443a2898b05ee1d8404a802f042a09c413d862710860e94258805b056601ac02a82b70e6a1f8c448402980ca1fec07581d701f607ac0ee80f100521dec3138843136d00964c8893f0e8a262c17b875d0ebe13fc3b08023012a26142f780850efa244c47e8919123a26243d6843f0082232c4c3803b048211a4505839f004a136c45d84ad09b2043408588ed018a1f3c1f1851f155e0ad436a89aa80e726340058095088a27044c580231312063a032c2871311017654480b28077) (ReplayFast.packedGroup 6 0x5400086891301005600a898d0002157c4c04015801a007401e8425131a0054333803f1a2a309c4c481df012a00045d58981031a2a4c3df883b0f26228c0e9895b0f16274459281f903ee252c0d184110342102c31c84090006031c6d2829314f2010c1d58584808733fc02180411b2201244c68740809334fc3d685a905e232bc0ce83b908c20bf43808073089e020c03a8a09129a1f445458cc513b901063a1898111de205c29a80410ba6038c12b86f900de0b7c0a882b4808710944c382fb00720904061877a807b00f44c680010abe260201ec015131e24c44c6801d001a02540008981031a1efc41d8793114600f436288cf0a6a172437c853f08e900f604a801d130e16a43a04015800200344c4801d131a00fc00a80010abe260200ac98b053602544c0818d0f7e00f42c28015013500f64c58095031a069c01e86f50f2620ec29a898e807f263404a8989025100f60d381df03a2261c08d80a1131e0054024401d932202544c4898d025100360068001010225fa006c989000225fc4c0857f001a23bc042801d131626341e28474803b02540c78001013e2632006c98d001a02544c48087132200044c2803f00c2069c4c5874312fe081c4c088d7007a01f467f8d3f04b206345cb88dd149e2eac0018bfd1a2a024c35282a90e8e1eb418082fb008632bc6d2834f0dbe0ecc00e86f3198a1294046807e803b25fc46b898111de13ec4168509090208d45f2821d184e007203fcd9107b211840454061930225fc04e87d8807f02544bf8989131a0034000898111ae00f401f80871322069c03e8d91130a262c103818d06461d0c67f8d3f04a6096468a82a90e8e18345298a13052e36941fd8be5195e018425284750922240a030c00112fe2e5c46e8a4f1756000c04986df13021a945928aa107660ee423082fd130a26440c68323110e0f041298bfd012a309c3c5809900c201fc1bc80ef033901fe1de808f0e021f44044407d9316205c03780c8807f263401f897f001a26140438991031a00044c08a11131e025c3ec403f93161d02006c087132226244c38241001a284c154400d8faa261c4c48241010e26440068a13055100364bf8989130a021c006898b131a1d02006c99100022604477829b007e276c4c787d9102e003201fc095130e0bec120899105360bac1898311031a00044c088ef0afe2b0c0cd807f131e102c3c5822300fa00fc4cd4087931a262404a8128807f261c1d284308063094c0c681df087e025409281d903ee07b414d81a709de26343ab8311006200fc4c8403792fe077c41a80370a9101fe4c088ef12ce13d4271807f0bea13cc24880a305f101fe27a88ef12ce138c03f86fd010d028e2cf85b880fb0c3c1d6842700f902860c680a08093205c18388fb0092047a050c1df007211c4507409f930215fc4778085078a239a04ec6f50f5d02665fe8985175625fc5cb8099154216da045c2fd1b22263c00d808a803300145d5898111b6006204bc8170a650236613828c8033006443c882080ab2eac55080ff0fd60152020c817008102064c0857f11de020200eccaf1756025c25f83b9000a1eac6c88987130200f400e854d111a26bc4fe808c80ef364417684fd00ed00f601e897e813726443ce8a0f07560a8c0d089d0813310245d5898112fe2e5c3528aa1104101865928aa1162a0b042ee856513fa2c9453283a100c1022668e894d116e022204bc3970159024e1c980ac811303344078088811b0ef423087d108aa184417e808c812311846628078810f180c1fe400f801e03346d280d906ea021a005c8ef102e002a034c06908c20ef46948d2b05a61564146406b931e363c2a980c1019a021a007c45d0e1a01ac215809b00ea2404007408f88aa1842045c81b0fa225340458a09116e036468e807314c2113c091808306fa01d2046cd1d129a22dc045c98f1b22022a043c06b00ea021a045c0cd01b201cc227808300ea003c1ba8da5101d02061b98a0d07c901fe34489cf0ee5016e16e805b070e22ac5fe845300320ecc2148abe80f3277454587d108ae1c04039844f010601d4504894d014a34fc68e896714c2309c536407795161c043e88073129a113c50480750105003e6e3800e80eb371400740739b9a0232035cdcd013d01a627480bc804f009c4c640558a060152033c2d1059101963a28990803f10ec00f40618a6203fa009c8070025017e5df8bc102fe060a02ec68f0ec212dc26a8491062d016e047800480ab26045d6805480af17ac473405582da0d82029c3111071008654583bd004203cc2e8828c80330064602404f932228bc2c785950099012e2c784bc805f22dc3c8802e808f053c03a404393160c74306404191021512018c43713360e54018403f87f2102c06f403b9072076c4cd403185ea07844e4402f8e52139a016c315073d00a628486a2804f129c23a401f81420bca00ecbab130225fc5cb86a506c1004640f800a801b234425c400b91a215fc460400585ba1122001c3931155000600589910002263c40f89210022000c4fa88fd13190006002800d03e6000c0ef8119116226243b187fb000206240c587fd0016264441489371b9a140421a842d17ca27d4008816d184e263468a8023127e27043958d3f13620f544c58d011b221d7c42d886b02360bdc5928da5005a011c31c8b991026)) (q (ReplayFast.packedGroup 6 0x1944c640038006262401a89870482001421d8991105200044c088ef088a262c680811b17ca25fc2bf883d050206e4004c00117560e5c08d8b9711ba26044bf86a50cba172c002843f088a002c6c8843b132228c446a857f1052232c477802509ae261c337824100560bec6588095131a3454011893f009a34fc1cf802d021a331408584db164a26ec02e86e3072200245508c2717fa28741d9828d14ca118400d881b13fa0bf43e88a610e4a253468e802f001d000e002843b001a261c4c48241000226040028445087e10ec4c888ef131e00444bf80390096263468a804d0b2a0c9c66281e7000500364c584151319001e002843b13221d82001c001012a001421f8445087626040278987004626444148745131600b45928409002600ac33786e305f61d7c3ae88f911de0d1c256870f04ae34046588d3f127e10d42168bab131e363c468872b0b9e051c45388cd118e25fc5cc8003184e098c5508a79051601a44ee806705fa00843e8894d00d622dc68e8a61103615dc37d4005803a0aa44c680011302157c00b898b0e8e00c400a874500022604477803d0b2600740c68a830b0e1044002898111de164c2f48561078a18fc2848026800b001429c855508e90016006801d002e262c00a874500622a0c2058989012a007c3d682ff05e2103c02f84111b4a000401e82fb130e00dc06d8d15031a161c3a38a3f0cce32bc1808d3f19fe2eac4c08bfd04ba0014417832b0646280c3358955003224c44958d91000e03b40198981130e280c4aa8bab04ba369401b8d150e8a199c4778caf0b26136c18a8b250812000c36f803f094e009c3798059162a2e64662805b005100ce16f82570ffa18145cc88dd0cba000c36f803303ea01c40228be503760df43d58abf07720242019cbab04ba237432e80030dbe26044778a2b119224c46c88a0312aa369401b87450cce2c9455083b30772118417e80331256036c267803f0a3e1ffc0808630803300540008981003a00c400283231312025400f87ad05f6261c4178a030cca23bc2d6832b007a005c4c58037031a28fc180859300320b7c3fe803b03ea018c038806d0156167430c80cb0d7e192c4b784ae8077262404a801f0f5a0bec657800117560974006801d002e262c00a874500622a0c20582ff05e2103c02f89871302001400c82df04ae18145cc88dd0cba000c36f88ef08ce36441918bfd0822369401e80371a2a199c69f8cff164a2a841d983b908c20bf401d8032807f036c4c088ef0b26133c2b984d308ea147c2ad82850b7900ce03b8cc513b9006600a80011302007401880050646262404a801f0f5a0bec4c3882f140619ac33288ef0b5a005c4c5874515060f4c5d5825d17fa00f401b8411031a161c51f8caf0602164c26d8315164a102400186df0066000404a8989002e262c00e80150e8a00c45418411031a161c4c08593007a007c3d682fb130e0c540208b2509b6003420582ff05e2103c02f8da5006e34543338caf1a7e33fc5d580e70fd613142678185111a15cc58a861f198a11d400c853b157e2e640144033856a009c35f82c30ae616741c6806d0de100a6122807e800b00045d5825d17fa007400b898b002a1d140188a830822369401e8989012a007c3d682fb130e003401b8d15031a1d1c51f87430cce26044778caf060233fc4918be5072e00a416f825704a6093c2338d91006607d4354806300e2011403680ab03760df42ce80cb0fca014413780050dbe034466c8cc50f5608743718abf0e2e118403c8a6a806700544c48001130223bc04a801f00520b7c233825304ae005c4c5874500622f944918bab04ba2ff4006801d1506102c3d682ff05e2103c02f84111b4a00f417d8987006e34540c68587147e1d0c3338caf060234fc67f81df164a102400187ab0dbe00ec15a86d50d7e2c54283859d08ea25ec019403b97ca000459284090f56007400b898b002a1d140188a830822369401e8989012a007c3d682fb130e00dc68a8667195e34fc67f80e70fd6223455f8cc500fe11644d74029802e262c00a874500622f944918001175609745fe800d003a2a0c2058989012a007c3d682ff05e2103c02f84111b4a00f417d8987006e34540c685870e8e28fc3a18667130232bc1808d3f19fe164c0ef84db062a27cc592840900061eac36f8029024a060401d4029808200a415a86d50d7e2c54283859d08ea25ec379803380da0164248851b173233140198aa100aa06ec1d989af00fd00a63a1898111de164c07384c5099e15cc01489cf0b4a19ac32b811309a500de3a189810b261d1c247847701a204fc379821c8063262404a801f0f5a0bec4c38301002e262c00a80011302263c40b84c31262233c362806f08ea1be4023401f931a005c4c58740802f00044c080150b2600744c4809505ee069c4b38031130a17a400f86f5132623bc4c783ff002e094c3da8849157a0eda00bc90f131a005c456401f812a262400e81a7000226044c2800d130e046c00f898f131a005c02b4031803a063400a80951312069c4b380011302164c00681df0062264c4c7842507fe251c5028253024a0c8c0c084ef03b20fd40294031800226044778015012a262400e81a712ce0bdc2c9800d03be261c08d80390482263c27788170c9e099403d828b04ea085c0188871001611bc0908036807b) (q (ReplayFast.packedGroup 1 0x111400189850876264441489410b9e263c4f6898b136234043348be500122622001c005087600044c0843f088a000c027898c8007001c002843b0006) (ReplayFast.packedGroup 0 0x130625f40008981000a111421d843f0006013c4c64003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000084000000000009000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000084000000000009000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000084000000000009000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 156, 159, 206, 211, 231, 235] 0x88000084000000000009000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
