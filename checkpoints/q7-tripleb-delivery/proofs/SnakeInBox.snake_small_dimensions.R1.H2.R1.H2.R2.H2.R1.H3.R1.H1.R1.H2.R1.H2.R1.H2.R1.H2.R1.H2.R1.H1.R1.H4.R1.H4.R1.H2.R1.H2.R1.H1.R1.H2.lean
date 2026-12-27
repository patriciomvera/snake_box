import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb0d5a2b2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12a8a4)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd0d9a244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153876))) (.fork (.fork (leaf 0xd619431843) (leaf 0x107607262)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3a4738e3)) (.fork (leaf 0xea1cc32835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11e80c)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be33c4f88f)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x111e1c436)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xea1942a845)) (.fork (leaf 0x1d22c454889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x106a0b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x101dfc260)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe5dc4250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11762744c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4d62234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b22644b889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de39c6786f)) (.fork (leaf 0x15226444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219431845) (leaf 0x10a60d418)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f80e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f899) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf63ea)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe2dbe37a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x17e2dc578a7)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da39462865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbdd742e6)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f460881)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf7de825a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2444788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20238440861)) (.fork (leaf 0x1762b45588b) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10fe18268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x103145) (leaf 0x121892)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e003fe)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10616f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa3ec798db)) (.fork (leaf 0x110197) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee5d5254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x7506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfcdf23e2)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12781e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x113e2026a)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xbbd702de)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdb5af24a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc568ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615266)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcad8e240)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe3fa)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc638a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13783e)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722844c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4778d1)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613425843) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a452889) (leaf 0x185703604))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1338b6)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758723e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12e25449883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe45c124e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbfd782ee)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x87)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12e82c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e440879)) (.fork (leaf 0x1622b45288d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x20220438861) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xced96242)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x105e04262)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1388c0)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xed5d3254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe05b9370)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1358ba)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639471863)) (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf4de2258)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63d479873)) (.fork (leaf 0x19626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd9dac248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738e5)) (.fork (leaf 0x102a03) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc9d8c240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1025fd3f8)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5388)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x202384688a1)) (.fork (leaf 0x1e61d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb5d64234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf0dda256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722a453889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xea19431845) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc658523e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f73ec)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11d88a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x144681286))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619430)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c54869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10c145) (leaf 0xcdd94242)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1318b2)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11c63126e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11a804)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xeedd63aa)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15224444809) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c718c7)) (.fork (leaf 0xf21d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4581300)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfe5f525e)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe25bd24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da394568a5)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11462126a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239452865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbcd722e2)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12d8aa)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdbdb035e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b3))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x134838)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcbd9031e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb7d68236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c828)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023c4748d1)) (.fork (leaf 0x13623c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xba15426845)) (.fork (leaf 0x1d22a452889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x130830)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x116e2626c)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4f01e)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023fc4087f)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11161b434)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239454869)) (.fork (leaf 0x20220430841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x101147) (leaf 0x122814)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xea1941a825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x106605262)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xeb5cf252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11e635270)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x112a23)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148860))) (.fork (.fork (leaf 0xe615429813) (leaf 0xecdd2254)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3945686d)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd159b244)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1328b4)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e88c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x6604c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfbdf03de)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de33c5788f)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13583a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb956b236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf45e1258)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15626c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10d613424)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x13f84e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x120890)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x16629c51883) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a626c49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5250)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc31853) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5563234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf05d9256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de39c5786f)) (.fork (leaf 0x19226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219431825) (leaf 0x10ae0e264)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f725e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe35bf24e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c578a7)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d80a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf85e925a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x143856))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdcdb224a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3783f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x109145) (leaf 0xcd593242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x131832)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11be3026e)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c437851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb355f2bc)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13225c4a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215429845) (leaf 0xee5d53a8)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x109e0c264)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x79072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f82e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12789e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f636c5d89b)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x113e2043e)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbc5712e0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc78881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12d82a)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdbdb024a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615428)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcb58f240)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff260)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe75c7250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c678c7)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1378be)) (leaf 0x1121dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11b806)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b22844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf25dd256)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023c4768d1)) (.fork (leaf 0x19623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10c611266)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758730c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc05792f0)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdedb624c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2c45682d) (leaf 0x63e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11161b268)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220438841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcf597242)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b452825) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x105e04406)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeadce252)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728e3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11de34270)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10416f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb255d2b8)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeddd4254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10960b264)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ea1d439835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc357f23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf225c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x144858))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe0dba24c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee35c5b897)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12581a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10de14426)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c728c9)) (.fork (leaf 0x104a07) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xca58d240)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe260)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc6250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3946a8c5)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb6565234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf15db256)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023c4778e9)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x133836)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xffdf825e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbf57723a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x110e1a268)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2022043f861) (leaf 0x140850))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xce595242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x105603262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x138840)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1d439863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4561234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722644b889) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12b826)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de39c678af)) (.fork (leaf 0x19224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd45a1246)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1d432855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf625e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe2dbe24e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3945a8a5)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10213d) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf75e725a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1348b8)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3b83f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121812)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x103e00260)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e2644b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be36c678cb)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce39471863)) (.fork (leaf 0xe618c29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8569236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c8a8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd85a9248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xda19426845)) (.fork (leaf 0x1722c454889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10ce12422)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x16629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1308b0)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1288a0)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc32855) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5b036)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2bc4f88f)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x111e1c268)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x104147) (leaf 0x122894)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106e06262)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12a824)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11ee36270)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d8c5904f499e922c6a7cecf4916313e6e7a48b169f333d2458a4f979e922c4a7a6cf4d15f93e567a68afa9f273d3457c4f919e9a2bda7c7cf4d15e93d4e7a98aa29f1b3d4c5504f8b9ea62a7a7c4cf5315393d7e7af8a849eb33d6453a4f879eb229ca7adcf5b14cd3d3e7ad8a649e97295c7a58f4f14913e167a58a449f0724e42834f81926e09ea7bfc93304dd3df649b81149ef724cc0844f79926e01427bbc26d0dc2251a7bac8f50df221527b9c34d06753dc62f389c30bc93dbe49d803d01493db62018f6b8b0617927b4c5550aae255a7b3cf2b09d61d7c2724f65818224f27a2cc051e5e301a7a3c93d017e376c0614f5580da01927a8c1530b95377e4a182b91bbe0b027a6caf11e5a2bca7a4cb0f0b1e2c427abcaff12f62c027aecb2b0b5a2cb27b1cb1d1e6a2c7a736caa71cda3d847a98ad91ec62a545518ab31cda2b6c55c8ac29ec72b2c5648a8b12ee2a32736ce6d1ec63d4c5528f61152e3d745448f5914f63d5c7a48f4d1ea23d547a38f451b7236dc5054f459e8a28627a3cf47144d3d567aa8a309ea33d4451f4f4d9e9a293a7a4cf4914bd3d5e7ab8a6c9ec72a9c55b4e6d95722b1a7a5cf4b14663ca451a4f4b9e9628da7a9ca991e662a6a7b0cf5f1eba2a1a7afcf5f1ec23d4c7a78f4b14b2296c5298a471492290c51b8e6d14693d867ad8a689ebf3d6453b4f5d9eba3d6c7ab8a6a9ebb3d6453c4f5b94c23cc45314f5994de3cac5384f579e923d4c52e4f499e9a3d245264f4d9ea23d3451e4f519eaa3d445174f559eaa3d5c6db8db514113d5e7a28a169eab3d1c5124f539e923d3c5254f499e9a3d2451d4f4d9ea23d345164f519ea23d4c6da8db3140d3d4e7a28a149ea33d1c5114f4f9e923d2c51c4f499e9a3d245154f4d9e9a3d3c6d98db114093d3e7a28a129e9b3d1c5104f4b9e9228a47a58f4d1b5e36b45004f4d9e8a283a7a5cf4714393d267a48f4b1b6236bc5014f4b9e8a28427a4ca1f1e8f24dc50d4f45926628327a1c009137a002a7a0c0091376002a79fc0091372002a79ec009136e002a79dc0091362002a79cc0091336002a79bc00512ce001a79ac00512ca001a799c00512c6001a798c00512c2001a797c00112be000a796c00112ba000a795c00112b6000a794c00112b2000a793c939126a254a792c93712662542791c9351272253a790c933126e253278fc00b1262002278ec00b125e002278dc00b125a002278cc00b1256002278bc00b1252002278ac92500153c4e491800a9e2324840054f0f923a002a786c91b00153c2e48c800a9e13241c0054f07920a002a782c89d00153c0e44d800a9e0322640054eff912e002a77ec81500153bee409800a9df320440054ef7901e002a77ac80d00153bce405800a9de31c3c0034eef8e1a001a776c70b000d3bae38480069dd31c1c0034ee78e0a001a772c703000d3b8e38080069dc31bfc0034edf8da6000a76ec6d100053b6e36780029db31b340014ed78d96000a76ac6c900053b4e363800a9da31b140054ecf8d86002a766c5a3000d3b2e2d080069d93167c0034ec78b3a001a762c59b000d3b0e2cc80069d83165c0034ebf8b2a001a75ec593000d3aee2c880069d7315940014eb78ac6000a75ac56100053ace2af80029d6314740034eaf8a36001a756c519000d3aae28b80069d5314540034ea78a26001a752c511000d3a8e28780069d4314340034e9f8a16001a74ec4e300053a6e27080029d33137c0014e9789ba000a74ac4db00053a4e26c80029d2313540034e8f89a6001a746c4d1000d3a2e26780069d1313340034e878996001a742c4c9000d3a0e26380069d0313140034e7f8986001a73ec4a7000539ee25280029cf3128c0014e778942000a73ac49f000539ce24e80029ce3126c0014e6f8932000a736c497000539ae0038495000939a600384930009399e003849100093996003848f0009398e003848d00093986003848b0009397e00184890001397600184870001396e00184850001396600184830001395e001848100013956001847f0001394e004847d00153946004847b0015393e00484790015393600484770015392e23980089c9311c40044e4788de0022722c46d0011390e23480089c83118c0044e3f8816002271ec37d001138ee1bd80089c730de40044e3786ee002271ac28f000938ce14680049c630a2c0024e2f85120012716c287000938ae14280049c530a0c0024e2785020012712c2590001388e12b80009c4309540004e1f84a6000270ec24f0011386e12680089c33092c0044e178252001270ac1270009384e09280049c23048c0024e0f82420012706c11f0009382e08e80049c13046c0024e0782320012702c0ef0001380e07680009c0303ac0004dff81d200026fec097000937ee04a80049bf3024c0024df7812200126fac08f000937ce04680049be3022c0024def811200126f6c087000937ae04280049bd3018c0004de780c200026f2c05f0009378e02e80049bc3016c0024ddf80b200126eec0570009376e02a80049bb300a40004dd7804e00026eac0250001374e0028023000d37460028021000d373e002801f000d3736002801d000d372e002801b000d37260028019000d371e00080170005371600080150005370e0008013000537060008011000536fe000800f000536f6000800d0005) (ReplayFast.packedGroup 6 0x44e46bc5057a0ae252a8b6cd9b1e8236727b0cda31e8636927a9cf8d156a3d4c8b18f6115293e367c6916d22d63d7a8b6d163152545ae53e893b00f229fa8b4cc230df630928b3c1d3127d459649f858d0d5e192a8b1ca8b20222a328b0cc71190a321c63b8c7918d626ac6315019927e16343579018a2bf01bc032515d9e4e456e7998f24a2b3252c46b86111189455e4a5875d2251455636f878ca2a7160c2f1514f8e82453a8a8cd37077234e28a7c7471e4d45362c790110c7e074a8a5c2f5128545262f091431d223c9a8a3c9471076279c41e5145927a3a947578544a287177475e85e0a2830bdc1768f24a27f250c01c82f7057544f64a588bd13e6231289dc1dd127d44e62219137a25e251a89ac42b129544ce49e852922631acc2a14ec386aa250a75dcebb1d86177a897c8d9088e252a896c36d067944564a181df03c2079479282e9222a2552895c17502ee3c82893c9430582377c4a383b3075638cc893512991aa206446351279c223c92892ce291e49448e1ef83eb12a9448637c87a4a23f25241f7813507a144764b981b0a237078407f81b2a2333f3c7928037015d445e22681e5035d44564a183df05d60b02889c17700c944464a383e707020eaa887c38d07163c82886c8d5220d442e4a2878913ce1e2a750c93d0a8e3a842a151099f620aea883c7851289441641b8946a2071e9484e879aa203074c0ec8e0b21ff078c79250fd8d4a24ec1af90fb80ee029287cc88f0bb943de69b886b1a7143d63e187c71e4d43ce7ec878a9da73b4c77d8956a1e317ec4ab50ef835a25bc0d850ed87d22522875c94907ae26a41e84fc59f8a0f42874c93f084a10740e950e7975a07c45d750178eea405a872c5891e45415e6bc8d7b20ae23744a250e38cba196c4ab50e18bca26fc2f150df92821ac43108696a1bb1efc3dc8f26a1b721b44388956a1b323d475287a4a1af40d445e50d5805a24ea83dc7fd20f5434e5b18b78a1a32eb40f38baea19f169c7fe50cd8ff61f7a865c8f50eda432637b90c78f4a27143cf50c5818a24f2861c9410b521a6a860c78d128942fe44990aca17b0dfc81050bb8f4a271c3d15047927e1aec27d8627208d42e61038940a16f112c0d850b5877e2552859c85913d62172858c5af215f15bc2b3507b8d8241ea856c949079e26cc1e94f6d88023db2855c3cf129142a674f8ea70a91429e6b18f3d1ac942964888926a147264c10350a18ade3c8a84fc93d0472031a84ecea5204d426e4a08237206d426669b8d3910e621d479350698df223d48345097818e24f284ac7f71ff140c6818893ea12724f44ba80c0a12323044f288c6a11f0cf44d68338a06316348185011a022140c49e508d993632ba845cd031e763412840cd85210142264d7842ca10f193449f508586fe10a2841c7670ee20ce279fcf3f1b1d420679f8d8ca0bf417c4a2507f90ca218c4ab50078b4e1624803507d86ce255283dc90f124d41e647888eb12ad41de2e685d50b9541d62178991084d41c68388548a0e72504104898f203941c64df854aa0df244447886b9124d41b62e28ec30b85414e47a9052a08f411c49f506b8aea3c9a834d0350f35419e22281790855419637687a2a0c7184c2b35061888a10aa822c8fd2089417e18d89a1063941762d486a720b717b42f250598bda17c44ab50579af2115c6bd50558e7a270c39d50538df21e6a828c7bb12ad3cfe6c48f3f1b15413e2c68854a09b1aec823504b8c5618a479150499fce22f2823c8f7208b163432150358ede40d2821c69513ca1a6a820c93f0ece402447c900b0c923afc793503f9d623c9a81ec6270c4a3c8a74ece9d1e4540ee2c38f22a0731fcc3d150379282063480e50358eda3c8a819c5dd13ae177a818c93f11ee223c32186270c4a3f9c79186f510a93e0637e8f80a05f3abc793502d8b86275c2e0502b8de61cca810c94b02f24082814c7a313ee1e72813cef11e4d40965d681eb175d408e10489409f7f3efc4a25021888210b280fcfe71ee940761028940a0371acc34a5019927e188447b8642a02f1dcc79150158c42252a809c1070af6251a808c0830a0a24fa807c37f070a3dd44a5500d852e0a447904fd785463f5a805c79b1dca1e82804c93f11f2190a803cf2d0c3215b42b3500591b622fa801c93f02220772800c6010c0e3f627ffc941042a06041054ffd8b1217727fdc6f70f353fe63d189ed0f413fde0c8893e9feb23d43aa879a9fe7169c7ea4ff19e86243c44588f1124d3fbe4a588cf11d63faa7f6c73713d61cea7f5c94b118a27e44604fe9927601dc10a80a89fcf209c4148f229fcb0bfc17d879b1fc723d44a54fe188be240449f4fd98f563f627efc7e30fc2255a7eec35506763f6e18283071e413efe7df87891fb31ebc7934fd785363c827eac5891052159a7e9c5e713a617827e8c37f071e251c4738fc89f9f032c0668f249f9b265c3174fcb91d2236c2164fc98dbe219c41c4fc78ea61d5c7914fc5870a20944a34fc386aa24ea7e0c3730f561e927dfc9450f0a3bac3c44fbd9f6a3eee17e82f91e413ee649d835f1f6f01b40524fb5853a3dca7d9c30306023c827d8c2df05ca3c927d7cdab1b753d167a28c109f5b3d146074fab9e8a30327d4cf4518153e9e7a28c089ec73d8c5944fa59ec62c9a7d1cf6316493e867b18b229f3f)) (q (ReplayFast.packedGroup 6 0x3ebe7d78f6122da36827b0cf611b513ebe7d78f5f22da367a7afcf611b4d429e8538d611ebe355a853d0a71ad545de8bb8d5f1ebe35528bbd0a71ad13e167c28d5d1ebe354a7c2d0a71acd3d3e7a7916f1a013d3e8458d0c9f0f3e1c8b78cfe9f0f422c685516ba2d645bc67d516ba116341a7c8cf9122d645a4617516ba2e630f27c8d17118953e667cc8f9122d230b27c8d17318753e668b88c489f373e6c7cc916918553e668b98c389f3745c46234fa39f463e6c8b48c289f3745cc61b4fa3a2e231127a2cf451f4646ac5fa4fa3a2ea300a7d6cfad1f4646ac5f94fa3a2ea30027d5cfab1f4646ac5f84fa3a2ea2ffa7d4cfa91f4646ac5f74fa3a2ea2ff27d0cfa11f463e4c5838f9a9f433d745995163a2c63e847cc8f911609458e7ae8b309f133e248b1916b1f0e3d3c7c29176a55b3d6449d52ab870a207c4a352a99ab222446ad52a799da0d5c67551259e5e250c1608ddf224a096a878c7ad0f5243c47ec518b8882116422a918aa54b117c8905101a20224fa889cf2b0102444a951cf2d027a044c07852a19e5e1c4c37a86d4a53f250409c9180a53b3cac27484e4a2a717ac8a9529b9e5601ac032519f92821acc8cf52999e5602040325297928224548cf50f98092130487c511d83c203fc88e911a9e833d04114846aa52b062411c8145041d42be79690aea14b3cac8895129a252252a7a1cf43214941ee7a1907aa0df3d0c8374ff791ea252c47f88fd1fee109a7eacf2d1fa93fce7968ff2a32b46544a452938a5618547b35291928242e44c2820aa51f0d4c7a083eb08d54a364a38e2b1c660eba945c42d1295424e84990c4a15342a449e50079052401a821d04312814a267998098a50f10b44a55285884e252a941c42f12954a06325893ea4ff191c49f527d8c9224fa93dc645127d49e618b8944a4ef3cbc36a52759e7a227a939c839128d49c679b8710a4df3d04235526d815224ea935c697128149a63498940a4cf3ccc28f52658f162512931c78712893fc63fc8ff09f0740447c14f7d8b1e3df2930cf2f04b5497e3c48944a4bb3cc426b4f3b9e76205a92dc3ab128d496679680f0a4af0c544a2525586322512929c31b1289494618f8944a49f0c744a2524d9e6a1692925cf2b00c94926051893aa48f029449d5245814e24ea921c0ab1275490615c8942a47f3ca4015523d856e250a91dc3b3128d48e61d48946a46f0ebc4a35235875a251a919c3b1128d48c679a812aa45f3cf4206522d87ae2522915c3d1129148a61ea8948a44f0f4c4a452259e5a159a911c1d7127d48860ec893ea43f075449f4f399e72094290ec1db127d486e1608942a4330afc4a152178576250a90ac3d91291484e41d8946a42320f44a3520f907e251a906cf41123d482e460894aa41323144a552079e86249a902c8bd1295480e34c8940a40320d44a351ff918e252a8fec8c3129547ee45f894aa3f302fc49e51f78852252a8fac20b128147ce1068940a3e3152449e51ef9e5613928f6c54d127947ae2a1893ca3d3152c49e51e78a8a24f28f2c69b1281478e2a3893ca3c31a544a0517b8d2225027acc03d12853e4e7c98f5915ce2ba456f8add157224ec0698ac9159e2af4553917a9eb33d6455c8abd154e45ea8efc17323bb08e410751db998e437466451d992821a4c4ed8696a3af0a941558f20a3ab252c47b86212279474e37c8ff4a3a32d742f98b5ea39f0e0c79051cd9e8611d28e5c0c312793dae2f58f6aa3933f4c8a185ef1e4d471e3e087c512ad47166f18f24a2ef45dc52a5057a0ae35fa8e1d0571af93d667ac8ad4a2d745ac5405163a2c62a3a6f2c9430072379415d511583c607844a18f2504ca445416051c182fe457a8dfc1af12fa06ca8dec355128546ee0818e17036146e663b82e718f1457e79582fd22bd46de5d68659175d46d666387b1199146ce4a182b91c560aea8d8cfbb06a20d028d7c6b30966179a8d6c5ff02e23c9c79b8f24a3572fac8c18be8a3532eec5de8bad175e2e844cc8b98a34f190c49f51a5857a250a8d1c0a5127546863598690a33f14a4348519d8d421a4a8cdc943058225ac15e519984d20c5a7e1cfc31edd465e7ed8430a32b0f5c4d283cea327251c1348455075546463d687a912ad463e49d80ad12d602a28c6c94704d210fc1d5518b91861d544a25189927e077c0ed5187927e14048045185880204cc1ed51838d6e250411e8241127e1afc49e51819282086485c517f832a064c790517d86da0dbc49e8f4b8a02150a83ad075129539b62c685dc9f1b04e485c4f53a02643ba7a6c3290f6225127a4c94706fe0f941d54f639e5212a27abc93f0b0a194c323504da09a24fa8bcd1791eae3d8c7a48f95161a3d347a98aa71f1a2abc55c8ac09ea72ae47a98ac315ae39b45774f579eba2cda8bccb49168e45e47ab8b38a2f33e545848f9d1f4a3d6e7ae8b349f2b3e547ad8f5915ae45e47a98ac49eb72bb47ac8ad315922b2c5758adf12f22b727acd17915722b028bdcf8b155545e67c58f8d15613e2e7c5917922f63d647ad91771e9545ee8b58a82a2f3458c548517794a21304529517597ee3ce45fc517398623cdc6195171928630fc1508c40a2df45bc49e8cf706e633e28b7ccf7100e33e27afcf5f128e353c4418d509ebf353c8768d50a0af415c6bd912f1af1415e4a390571af6) (q (ReplayFast.packedGroup 6 0x4fce10d821112a94fc62b49224a7df3a0c2f253ed897e24f29f5d14524bd4e1649f865327094fa656f8add27cf037c0718f24a7cb4894791522f82d648ba9f1ccbf19a54f86033924aa7bf13fc79153dd92920a9c9cf53db98263ddc60a53d9827e40729ebc04d26714f5613c9260a7a73a1c73f91e6a7a31bb43d28eef0e794f3e9e493cd9fb21e829e5c239206d4f264e384f9275d4f1e1a8833a9d13170c74485c8a78b34bc69e53c386da0ce29e0cf4d1e494efe97991771e7e4b0c7d290811f254ef632a8f26a7770cfc4d3833aa773169c2d58f22a76f2e2c5d05341a68225229dac4eb23dd4ece75284f9254a24fa817c93d0a021e84805902f23e14ec6276878ea75b24f440093aca75f3f6479386ed0f494eb649e8501097e47aa763d1051d8e483a9d5c941203a26048fa4ecd9d9a3b0494051eda3da27148f153a9929204e49d3c94907ce43aa9d2c94b03024e8e22291f6a73f4e7c4a453a189fa47ba9cfc13f080242aa9cec941042208c48fa5265928a3c9c7ec84ed24c94e6e49f858d0a0223f48d3513788b244da9ccc58f10a94e5e3a6874912ad4e564a38579110648429a8d351127d4e4e35090c2a72322449134f779eee09ac4a2538f91221004399538d8dba4a829c5c94307de00ec9205389a44625fc91053879e464ddc7b153858b0a4a029c1c6a10b521a729c0c0e3248944be21f912ea6ff039c0728954a6fb16dc09c917aa6f723544a5913902f244d2935d17b13b249aa9bcc88f1cd94dde2da85b31e454dd62db922aa6e704d47905371928e255c83f887f24254dbe36c86e724ed4db644485f10bc14dae35486b920fd4da675091e31d1e4d2a9b3c237041d4d9639987371dc645229b1c5b10b5e3c8a9b0c02f21f54d7e07c812d24b14d7690b899f24314d6e2d790aea6b315dc7935357a4223bb4882535590362074791535387ca4d029a8c4f50caa421c4ea927ca687206c9a1534f842a05cc107534d9e4244ac951534b90ce21a4793534989de4a729a3c445225f44bc8fd5345853a4c7a9a1c6db25414d0691589872429473e1c091cea1f724ec11090faa67f08cc1228954a67b1aa434f9042a67709749305339805e04c491f5337929611140c39134a66b2514222806f24f1419e833894aa6671ac449f533183224cbe0c78f20a65b24ec110806b248d4cae0b281671e494ca603b9278a64f250c13483f7248146664a2912f11ae251c4a28fbb069a4662992c06b214944be8978457128d4c8e40c8fc526430f944a3531f8062050491f531d8a4247ba98dc2ad055e3c8298cc82110463c8a98bc821262b1bcc93b531392861f941b089449dbf1f944a1893b07de00ec90b4edb9db63b7c42a4f779eee250a988c9410b521a84901530f928216d4296917aa61b0b9c4a1530b80e649b28b5cd1319de45aa984cccb19b94c1e6518cbca60b328c65b530398fa324a980cc5318cd45ce6298c6ca2eb45d48b952b197662f2295ccbb3179d3ea69578b9c9f4f2e1c5ce4fa3970e2e8a7c7cf8f16f13d767ae8b54a56f2cf45aa52bd9eba2d3a95fcb3d169d4b0695d92c119994aee95d92bf19714aee95d92bd19494aee8d592bb192946ae8b491ab18fd45a68b8916918d145c68b892b71f463e9c60d5171a2e2315295bd2b71f524ae45f052b7a56a4adc5e552b5a5664ad45da52b3a55e4acc5cf52afa55e4ac45c452af9f1e4abc5bd4f8f9f2e3e3c5b24f979eba3e5c5a84f559e56370c7d98f549ebb3e7c7ae8b3ea33b04fc4a08143233940366df8dbd1e52012c806802aa5ff3cac036818b00c9457617b87450e9e0bb48ae51ad8bf205bc8d652fd928216d435985250d21418e2d9881d1e5a16242b89062a1633cb4411862921614bee48186e4a5f3245c28452f78492042a97ac24900a54b161ba8272a0af118408b516d88ce101a7afc46704fd458e232822e9f2b3e5456791631ebe2b927cfcf951f3e45b4568516fa2de415a853d0a725894bce8b792c4a5e334cc6a152ef9a6a3502976cd331a814bae68c8d28a5d3346469352e799ce3d3a972ccc519b14b8e6618cd8a5c3331466b52df9986335a96ecc9b19614b6e6398c88a5b331d464452d798ea322a96acf9118bd3d165ea8f44a5a72f5c7a252d197562efa967cba9177d4b365d58bc0a5972e045c95179a2f22dc27c5d17916dd3e567ca8f8b15593e565548abe9f5f364c7d74f939b223eba7cecd931b2d3e966c88d96a5934b245ac4f5ba5922d5a8bcd2c922f22d6a7d0cfa116814b269648f5b1f4a3e747c98f9516154b267d08b44a58f3e845a14faf9b2a3eba79fcd871e7d415e6bb9056a58b35d482b51c39ae6470a961cd712385429e6a690a6a2df352c85351779a9245da7c2cd471f093d3e67a8f4e9f0f33cc7c3508b99e2422c8b78cfca117422c68452c1996a4afe65092bd99224aee63d91ab98ca45a68b88c509f2330847c84f99983e3e627cdcc1d1f3545ce60c8fa2a2e33e9c8b89173182e45a46135173a2e630d28b8d17118853d165f38f449f5b2f947d64fab97c63eaa8bacbdf1f513e9e95c8fa722ea2f748d58beca2eb45d45fd52b9978e4ade5d892b597364ace5c292b196ee4abe5b08f8f969a3e5e7ae8b3a9f3f2b8c8b14f5d9ebe3d747cf8f9716062b847c74f5d9eba2cba7afcacd22db2aa455d4f8994863e227b0ca411f11) (ReplayFast.packedGroup 6 0x404c90055558fe61e6aaa9c5f31fa53dde7bb8942a4ab2514928897124a9552630b86212a91551672c8e552a8a2502aa8c6b1234d5506aa08946a22b44544a1554f90be274c42c554d808e424aaa5c94711aa2064aa05549aa7624faaa3c07912755436a868940a22b4d7401b9114aa8b1a849b19268aa87185c46d88c8aa8349cc4e6920eaa7f188447b88c8aa7b00dc884c943052a4422a9dc0f503c243baa9cc047218954de01b949eaa6b3cc479355339286251c1349126aa631bdc93b552591ae2322a06d40d2a4954be49f921d12ea488aa96c0f92a5708840d5552992860d7c9c555279eee1b6c93c5525927600dc1af9242aa47250c01b952186be53eaa8fc9410c2e1a848ec551d844e06aaa8dc037242d54661af9278a97725048c18243297649aaa8bc88f1ee954563f99120aa2716a480d5507aa0e2502a88d1832501543e2d485c8aa1b1abc987550b9032542647a88c8a81b14a4a06893aaa0f1abc9884ded9eca37b48fc4e9d9cf63b7474e550598c6320c6279300aa070d4417f93baaa03148c9d054ff91ee4812a7ed2471be64912a1ac6ad286953ee4a1826907ca4902707c1ab1c1e06baa7cc94304c6486aa7bc4bf23c553d606780d112a953ce3599382a66f220c9138295128542164a5843f2109464e4a383e5232541264a588f7209153c64a594f1071a4cdc88754f1929611149439283030a3eca99bcfb3266d3e7e7ca8f9f28e62b22a77cfbb278d53b68c186af243953ae4a1923d134a48628b5c44524f14b9e8498331293d406e294901aa77f3cd479352a9a5524efa8b7d2a922dd4a9e95392e6a90f521c953916a9f0b4aa47c2508ba54e422a963cf61258d45d69ed9174a2e33d849ed8f8922e231b27cdd3db1f354ad67b08f89256a2f3a7ccd3db1f314b569ed92d49eb73d847ad4fa19ec23e827aecf891ec23d72964cf61259145a67b093db1f1245a27d4cf611f123ea2959cf611f124aca95dcf8927b63d8495d51ab9f123d849ed91ab19254af67c48f61257953a67c48f61256a2f227c7cf611f123e3a7cbcf611f123e5a7cfcf611f123e7a7cacf611f123e52957cf611f124abc5d152cb9f164b2a979d2a925e5429e95490a6a2ef4aa48bb52eba90e4baa974d48725d13e1e9538f869e9f4a9c6748f4ea9cf521c68a54e5a90e345a8d0d1a11281538e0a281471e4153868688bbaa9bf19943318f26a9bb3c9c9a586ef10b5536e44890aaa9b3490c4b4926ca9af1d843b18f22a9ab23dca24c8d52891534e7168f24a9a3172c4e685c4a99f31dc8ae8c78a99b252420081412155532e49d83550062491aa64c94300624d72a63c4bf111e1ccaa62cbad03fa2ebaa61c94305ca00dc90c54c185320a7c79054bf928a01dc22a9256a97b252c31088f9240952ee310893ea97313e43cf52919282085494854b7928a0d4482f54b5a02615e40d954b381ba036c89150df928218844a090df0d62276434854b190324d2c90854af9e4e1ba48815179a63245e479151f3928204fc11b91f2a95b1b7c79354ab928208e48fa54a99f123d847cb91d121a5529e90b94a585c20b8c4aa54a38e2a1fcc3ef54a180ee01e4883549f927649144b79242a93b12b42558f62a93725241f781332451526603881e3036552560829494a92f24ec01d835f21f5525601d83f702a9524e4a091e12406149482554859e7e4b0c8409484a92349ec4ee91a6a16742cc37c907f11162152a47c2152521523603b893aa2f3251c46a94838db64412a45c8030fe6423a7c5cf611f16522c5a59489290645e2a45cf5b22f15226a128b38a90f252468792ab1a213d8657f901316013e267c492ad1ec14f6e9ed8942a54f4a9c4a154859b323ebaa41cfa12591520629184fb23dd51fe09b946ca8fb22dc4568854a8f7010c86a923ea8f324ec9b093faa8ef149c25c8f62a8eb1bac93b547395be034c56e4ee79dce2172a38c351068951be29185271e4551b60259466a8d73bac77087a4a8d33bbc77187a4a8cf00bc91f54659d063a348f35463a3e23a048f55461a1aa010491f545f8df22182a2ec941027e516e11f9072a1db43b44a35459806648faa2bc5eb0b06177a773cee710a951562198430a7d73a9c9f554539282086409c9022a8a3252409c944f87ce48aaa26c5eb0b02179aa25c5eb0b023dc2a24c8192415511e47a9420a88b1404327544381024bfaa20c07d27c150fe89b929b00d606dc0d7543d87ba25529ecc941046e4f62a1dc29d128550e67518ead23cd50de2f58f26a7a31e6c9e887a51d4a3c9aa1ac5ed0bc150ce47c94318a021e6aa17c6d724ed3a9e7538e9f23cd50b65d6865f175d3e5655c8f94a857315c635542996ba18145af54279a6e21f469c4ddda4da3774923542596ba05a45af53f7a7ee24faa10cfd9218e3fe43789420a8473f64863542189ee3c9aa0fc79b283b13f4791541b8b06217476585e4a8331ebc27b87a0a82f347c69654158cc23c9a9f7ce6d0b1a4fbaa09cb831715504649f858125023b242f2540f888210c2a06c0cd1279502e5d68661175d43d666390f5199150267528e9f24bd501e7588ea924bd50160708f24a80704149194ebfa4fa3afc8d34eaba1823aac88354018e5622249ffd1910f494ff60c4818b1e414fee0be817f1e414fe603f9288a7ef13e43d08eb124f94fd63d28ea50f35)))) (q (q (ReplayFast.packedGroup 6 0x1782b54c71b22915a9eb468f52ad4b245430b94f2ab6f37ccadb56a380e202bab50c5ef09565342b4fc93f047248847059166ad3b027c0509240ad373f64b1984f91ff15a664a38f4907ca384491d56978b5a43aab4ac4fd23d55a4e48a904b2a155a467739436ab4f01c4ad3568f92920fbc09c90eaaceb395c72d85a70ade161cb3a553f922a54fab46c1e503be2552b45c07f2b713d9e30d8f66ad13163c90e568789e64a72b42c6190c363c8ab41c5730ca617ac9265681a3061abc7ff567f9276032cadb567d8b164892b3dc94b0ee24812964cbdb2c362f62975d2eb259259e45a952c9a5922daab3ccb5d16be262c5a556779a6e54d469c5675a6324f92b39c2fb278d59c6900966f93f64412b36c2130272477ab35c5530ab23c9ab34c8912155386e0d58e1b0359599e03b82212ccb06acb31c98d035159862809462acbf0d141ac834b12a959764a086af0b6e45ea7dbc93b1f6e3c82b2dc94307ca097c920565992963ecc9d15657827651b285ed0bd1295595629085251e45594e3cd89f10f3959463ec95910675593e4018338ac9b3c9487f80751bd737ccad68deb2511592e09f820eac9332fc6978cd32bbe557ab23c9410432428ab22d18304724fb42f050a39282428c811525fa4be590e1ab8942a7974f2c4a05641897e58b29b3c17326cd58fe3b68ffaac7b56ccb1dd1b5199d41463da9050ac7317ac2ba85c8ac6f1fdcb1ac8030679384e0d88df51c263ec2b19cfd91e4e1bc43d256319282085485c562f869a0d0ab16c6bb1cd958ae4a388d5269652c4aa58575295958a65d681f9175d589e229926ea59b1ac48bd52d1a5a24b345d68baf174a2e644cc8b96ac4b443c9425623928e235c8825621842a3e6e0c0820ea6d30634a554f07a20a3c1c90950cf911e433aa53c9432246529a9b5c93d26d64da2a72c94720fe255c4709272a54f4a9ca724f4f9e9e5392974cf4f25d13eae7d58f9a9eb73d6c5b552eba5922db2a72d4e525d5587ea728d249f23422c6658ce09f333e649ed8f9118c158767cc8c5ca9cf3e6462d508ba116539a7c3cce51f0d3d469568f50ac37089c49d55d19cc65742acec6eb2b394fe66e893f8ac33252c0c194feac2f250410a93fb23e953561c6838329aa251aa58d4b1128d45e68bc8946ac2b085409f9366a333236c8cc55018ea213aca8055438eba550a994c94508aa4ca2a5dc23f297552561109494a89351244a55613a9aa252a9c6c81b27194e561f29394ac234e4c4a053178eda4c5ab07c61509d64c7299ed33d128158364a588d5103222fa98fc2a3263d4d4e4a4829d26a5582e44883d89f933f244a3560992760d447f44f559b7a3d52adec0492b79581e3b49500a77f1d148a0874f277d54d61e19534ac0b183c27384f123dd49ae9358940ac07184c2b685af24494d769ae8942a6871d6c9a15139a272229489a4f7f9eee3dfab00cf77126a1b8a95bd2c7256d4c2e985893aabff24f403f91caa923524449f55fd8b1e163489d8239127d57ee47a91feabf3236c8fe55f791f247f2afad22707f22552af9ce3f12a957c630b91faabdf49847905121a44223fc89055ed9296443c8fb55eb9d125082aa1c9152a8557a68879260abcf23544a555e592961d5447a9448abc725247eb95e187ca48aaaefcce31f0d577625f85dcaba357444a355db8eae13f47fc55d9927600c492155d7897a4d92aeac75511f21e82ae9c755129557469a5857724e5573e2b89224ab9b219c3788858ab973b9c79355c98bde178aae3c57d27e1571610a81aeab870e1c1c48f20ab830db41a255bfa54e4ba2adec13128cd56eeacd914b12a95696ad291b5128956e649e91cb12da425a6f5cdeb1bde06baadbc93b00e2463aadacccf2b67539c66f908aab634d548a355afab5645ea9c4d389127d56b66fb8dfd035d37ce6f98df9035d50de2f79436ab57187c30e8f22ab533b2c79355a79ba2373c6e490ff27f1562680885012b115696663832d1991568e6e88dcf27d224eaad0c8e32419567e4a086a523c2278c934514b98ee452c63c559da6aa1b6493b559b98f231dc1788942a90f31dc4d58c78a6134c24a435599928216a43579202ab2f1fec25f8736ab2b24f43fd91eaab27034c49d527da4fa274493f54d9a9b224eaac8c2a1128538c67188f249beb06ac6fa81b0ab1f24fc5cb91b72b1b2e845db558b88aa01dc0da4f9f92762ae47cf4ddb9bb64912812c03502ce0552873d0e7204a25529fccfcf27f143fe0f090feab134a240f1893eab0f0bec2228430ab0b160c44785df13b6178a9b0c93b06a24d8449d5583928e15d488255818bd616042f2557f927e518c75f902ea08b411449f5009927e13fc3139008aafb1d943b48f22aaf7251c46b94b0aadb051c6de82a3006255b2abcc94307ca0994151957780624902abac941122a3c8c825852b22f550f61f1943ca3532ef48d48b97174155ce9a5885caae305cc88b5071a0e224f2ab7c8f5225155b691f8f20aad750b4a058f26aad303e40aa5567844e085480dd01b128142d669b8d3922a242d2a6fcbad29be2ebaab2c943234a267490b55099fce5422ab1c94307ca442288ad1152ac30f944a1553587823c9443995349bcb46cc6f28f24aabf53946915399a7324962aaec52d0a563c8aaadd46920a95566808879aaa8b25042969544aaaf) (ReplayFast.packedGroup 6 0x3c8abf8ce611fb213dc84a57ef92860d5492057a7af4e251abf6c93b1286466c8c78e331f9d5fae82c8fd2afd30cf4847925eafcf252c17d971cafcb27442f057e38d6a481abf0c9410c425662befc58f22755f7647591feac3306040b99619127d433e25f90ceafb703f492c539798ee4e5c63c542f8dd650babecc58724495f5e79890fea46f48dc4a356b390025acabeac8030fee0ce2be9cf6b1e4e12cc8e457d18dde1d1439a57cf8de2431abe6c5eb0ae6172aa5cc7af29715f2e4778956af9344dc94357b596965ed2be3d7670c4242e41098940af8b0da41a4833caf875a34a9757c1ad1a44eabdad2bd2f695efe3a893ceaf7b08c410753158db64c52bddc4fd2ca55ee6af9893eaf6f37ec79256b98eaa5ae2bdad1d121a55ece4029206af63077c89d577b821e5deabd7c9471cc6399c2bb94b0aeab251c36f9754af5b1b6c37a9276a62f1b6c98b57ab8a825082bb6cbad2eda2ebabd4c5851e4d3a3607c92589d033a0474685e0a747252c17d93a2af4f0414bb5545588b65152bcad0d52f295e9639c89c10e79593e3f9964eaf4721cc79351718e8a3c9aaf9c6f9100238f628088fd2ca54b0e9619080a34b49048d28e3d2be54aa61fe94a4a117252c219845b250d5dae89b88d524b55dbebb7976b154e422aa54d76b154e52a2bb8d77125514c0ebb79302a5935dac55392c922e14ad6553976b25694b76bb792dca11b5dbc8464f5d954e3d727d4caa72ed63ea2959caa72ed64aca95dd76f2ed62a9c96492baa57b2a9c95e54e9954e5daca744f8f954e5dac7c74f97954e3e5a7cacaa71f29434ebb590d2a55f5dac55392aea5975dac9654f8baed63e2c5c08b949e7f5dc479f5081aee24202bd0d76f192d5e7ebb58b7eaf3b5dac5be579baede3262bccc4bb0e655e5e37c885eaf2b00fc91f528392964a0c4ca91f6af2723fcb2957918596424abc7c58310d25c0a9dec65327795e36082844124b557fe11a80d52bfd5e2e0879258a357250c1aa938aa2d35dacbb78aa722d24c0cbb991aaa90b5dc48539484af1343445cb4eb99d663ae48825787ae2a5842bc2cbb917063e9ab70d6e12f07235403b8944af0312fc7509364a9e75c54a7952b9a5723eaabbfc58f0bb957c64a588d72be15b8e07e96e29c6324f43fd94f69c6b38d470b8f249bc737ec6f18e30aefb3ec49ae56ef9d425bbabbdc0f324b15de625c85e6a47b250c1fb923caeef252c3ae95f8aeeb0414b715773a90e318abb8cd8111fe360abb7cc8d2ede32343ac8c8eaedf251417f8c8ea3532e9c8d4512f887e252c89b912f13fe47f2bb6c1fd03f23c92bb5cb732ece2dd2bb4c94907de4d02a70c93f17322e94a70576783062504311817b127d5a5e9559696aecb0d5419d576392960bec842571792965c5c9425237a47625f491b5761a1fe46fa6f0cde11e495d7e3599492aebb00e4884575baabe34babacc7130e2a3c8ababd2ad248155de1af9576aeab251c433920eaea7251c1348f48a6e704ec9b9574ba23a5d2aba8d2b122e9558e4a18f25006e558aba7c94704d210fc91d574d84d2486aba5d0ff1e4a01d40d95749928e219caa05747975a07bc5d75745970643445c5958cae8708e409c8219041d5d06082973cae7f0dfc2209402ae7b0884a4c573b82f627949ec57398de2553c77890c6ae6f0db419e573586da0d02b99caa7127a2b2ca398f96ae631e7c4fa879cae5f5b0c913572d92920dfc9a9572b9e4655f493b572986120ce2b93c0fd25455c9687f913a9f3f2a9c7cf5723971a2e84b685721897e200439f571fa9ce31bab8ec43f06fe42144ca9282ae3753d48495403928e0f9ca0157198d6a22349035717936a44d2b8ac6130c2a3c8ab89c07712755c26b848948ae23040c0d6570fa39e4852b86c94906fe4ea2b85c94907ca0dfc90a570982725c1e1f79226ae0b551c03b9262ae07216c4f6885c9d533aa48855701827a05047ed56ff86ce0d2c19e56fd827604d47ed56fb8aea451a9cdc93f0d764e6ab7cc941042625040c08f8ca583250430b91d8a28331dc8a08c789f133eac5db8bcca7b731dc9df8c789ec303ec92d4df7a4f237dc928508ba592422c7b093db1f124b046704faba5923eaa8bad2c922e93eb69648faca5a74b249694f45a5923d128b4d2c922d146ae96491aaadef3b042ef56f5a26e47faab0d56112915bce8e783e507b55bc6024923eaddf1fec9b256ed887649bab75c21326cd5ba640091d2adcf252c46d8755241540164a5875d20095b964a589150ece4812a09cbbb235246dca095511a046428ca8856e388aa06aab70d13711ae06aa955d2ab12914cbe94192871bd24cbaae4c4b72b915b7e7f08856adbb5b0c1f29146adb725241f7813924555b16b6489fb2d89575e38a95d6adb32d743048b5eadaf1bb43d590baadab12fc3599142ada731dc3a78c78ada343445db56cfad860f9490055a99d1256a42e456cd8f5e3a7c3d153ada75a1aec49e56cb887a49bab64c7810efa4802b63c715097a1ccab62c7810efa4412b61c3f112855b0642a89fb10ad4e4e30589410d5e541c4e59392ad7f12dc3a78734ad7b371c6e08fdaad771aec2c6864eacef34dc69c88752ced5ae646a950aa013460c80456b78b1a1792b5ac5ef1ee15acea0c93aead631a7c3518956ad5f162480f56ada02243a2b55c4b70bde)) (q (ReplayFast.packedGroup 6 0x3cfc7d7591b8b0e5572c8cc7a113d21e7ac8bcfe72a7d645625e8fe6b22760447ee57719ade4a0c2209770ab0f05e4ac359118df22004a635855a572615495a590f897e3a82b4ac6b30b664ddcb2a9694b0b700ecc2d56f7a6e648aa765d2011d965bdab16ce771cfa58b2866c529219964366678f86b2170a74bb456ef927a1acc3fd96eeb0cb1accc325909928204e4b235907ad8264162c18fd8b20706f40da5901ac3a31bac7fceaf20e163f66688f86b1f705e41c6910f1fb66262c7ccfdb25054a660c89298b1ef08acb7653b18f5e4ec2c7acf2b221d3aa6754927ab1e7250409c8f98b1e3418c79158ef8d5e16d425c8e6ca7cb4ddc9f258b9887a62e2c76c8f51fc24182c75d66d159162ce46a98b2b1cf4ddcc738f22b1d3160cb6058e7897a63963578e6cb1c714b4295955d26aa638636d9530a357250c14e91aab1bf182c9de862eb1bb15ac9124f93a26e23548fb579791ea5e5a7d2cfa51f25636e2c6984cb1b35afc79358d78b06215ac6ac9410c161abc8f258d38de25b02c68c9150e2a1c4cc3b58cf9d023c9aac7d58f3041633656f966b15b9632e2fa85f712ad52e64f494b8b06b60d492558c985265702c2bc219025e615ac63cf95257d6316642979eabdf3f6caf758c399664c12c60c2fb069a0cea830c2fb20c162fe4349102b017602c19d58bd80760d5492358bb888a01dc0d758b9886e53d29bfcadf26fe2b72c5bcfdb06895e461629790a0af415c20258b5a60e58f2c58d063316162ce40c953eb09b23f437c96c09f472e0c5c58fa3309962c69a1955cb15f330466958ad97064accba8978929d162ae3d787a2b0775a34177983aa35b46b45ae52dd896617827ccc941030258c2b3ace5f0c4a59d2acece591cba5672ab6cdc11b7e55b2969d2d31f313d167a28f98a5ab4b4c96a4f9d9e8a4b5279fcf3f1f393e9679f8fa4af375e6c96e58a9af3632b2bcfd79b19553d6e7ad979ea5d74bacbcf4fad97a63eb2bcecb692f39500644a872f28015a4e3b39692a59b4b344a05625ac4a252a8bad61b01516006c008940af5b206cbd653158ea64c52bfcd7f9129555deabb8942ae870634ba1571dae3a252ab62d6c5128d5a9629496a4a6d34da44a055d19cce5742b22c2372c894fe66e793f8aa935d9caa4561582e6585271ad61b045952063af9480ab9f2074ae7573fae7e251aae3c5a72b8d4e4e9c989409ea3404c7a857858c3a20742c5935a9ef313047bc4f7ba0263deac2ed85d2f0937f66fe8e34a5634ac48ba58a787760ef47e758a5a16a57fcc1958a390a2508ac50c93d29ea472ac4fc93f0c3e13fc3579044aa9b24f4066954cb13b12cc8f1589b8b165542c4cc06b2531614e56f8add30a64fa2c4bc2fb06a24eeaaa8c93f0a025542c4ac8690afe5c0ac49c44123ed62466698cb3197d623eb0d821924d162367f09652b11701bc88958898d62518ac43c4ff2769607603d981cb10b5c0c42f88ff22995bae09796eaa9d353a48ba588385260d54b9b5833b06634dac40c86f1a7161fe29986b90a6246447fc5485ab7e334ca42587d8d5e61ee305869cafc723ecbf15171a2e26182b91cbb7257157feaff893cb0bb6174b91583bb07643fac3cccb3197561867ec934b30c23c9ac3bd04b2d7161d67938f3721fd3eae17d8f72a56b4ad47d5564da696217a88ed11d088a5932c39c4f90f4d61c61a88fbb277561be7658856aee334ac4a38d1b21ee5dc29e2d2ed278961b636097b2b0d7434c7d158698fe65b1a896c29322595fc673397f0a5633ea486892b0b0cf43c47e9586589721772c31c4fd20e16186378985f8dbe49c2a48c93f11fa140435d858d29215e8664197a0b0bb61545db585b86aa0b0ac2ccacb1f29610e56f8add30864fa2c2bc23f041d4b36b2a92ccb0ab46dc5cc584fb09e45d28adcd371a7242641e183c122b5614e79b966a9efb219c377885ea6b34d648a350e7a2ea439c95850578812415c7be56d1ada224fac28d61f1a5d613e84092b0ab9f1834ae756d398ee31e4b699170aa0b1bd4a63553590ea54d2a43d7a1290e5412c26d78521a22eda8c4c93f04664622c25cbd11f59612669b886b1a71611e5b3979ca9f30b7ca7c51ada35a2d7aa40c4eb2901611664097a0b0873cd4b35529d89e24a72c20c0e523e160fe7b4934ab07b0b34167919ab0770ba4b465839a57e434ac1bc185030e3c82c1ac1b7036552063079480a43f263490f5833b02e34e2c18d0d3171960be35995dca103434c7d351c3a3864202981d30127b64c0ac16cc5918d55dfebbf9222b0573e9cba8582999025e846535827a696216ac12d76d1e6e55aabc2cb8d172e563c5d09784b04732ecada5821979a3eaac0fd0d3171a2e82c0ec06924955216aef92ed2abe34bc69e91772909606e2288954b033088cb6555c3928e110408283f72b86496aae5d41b2b955dc6976955f278b4f14bb8581787820f0c792545ba8b62502c0ac6af2895604e2f585750b8d573e2c595ceb023012498f580f89763d8aa02cf3901b65012c06c5212691602eade8fdab01313dc7fc500d80624032c03c031247d601611283652d95477e10a91deb0073c8cb07c4fd2c1d600635991a113be4782bffd42128323994be957fda3723132bc6d78d128d5fee1ac926eaff3116c21b9286afef4fbc9a557f5a6024c0abf9c60d0c1e) (q (ReplayFast.packedGroup 6 0x451c9bd85751fc25f3e7ec97cf1e4d6666ccc838d12866676153994f1fb96666ccc893ab33724fcad59550b3330a9cccc8305060e655acccd9951285665e280893eb32b0d54153833aa0d7251c9a592112eaa41aaa02d00302ae5012cc9d4a52246486a826c2a7209940164a58617122a4012cc8c94b0c2e663e46d9948b31b478c750983e9bd743fc6f58f24b31706f40e281b0b31323d489e572782ea5c9acc3d1e91392479a917c0712511379e790912b2e4d5ceeca78f20abef252c31095f6b2ef07240e090eea09b24ec4a1904d32ee252c3aa88f52e7655bcafc894704ca379c9558395073244f4bb390ef06aa38d60f08e34adb350a4b6c96329dff431c42c88551dfe464270dc5371591379e826997712865cecab79353128d5bce808963eae77252c47a8401122a5cecaf28355329e251c132899f26a65bcc955839507220e64b7396ff067a4eec1b58de91bce386cca990ef0356078c0f290ff044a3ec491789549c6b078cab1516383c643babd8c2332f613e062ba96ceabf3252c30b95f8a90b315c8b08c712f3e4b5c65f979b25ca52127efd6632a3955be4a587552add389e4aa968d043a06bab09d1832b714136cbb904d129624fc47c86210eaa24548fe88d5128e5b9495584011286267c90a504db2ee252c49f88f90c421d5482696e72556250cb099353128d413649f904d080224f41b6804f1c4e65dc4a586210eaa250cb09894704be4d4c1ca83991fbe0cf4856970706aa0ac41a9813f32aa0b746f38de91f0206ac70d827d22c638d2cc2c0a11c1d4136cbb894b127e1884280904cb3073fecb2a566facde5b3a7afc1e9294966061aa8344b0073f1cc01595582826552cbbc2a732ed65ae0fd81f71e4965decbb837f0802250c4cf9214b2ef0a9ccbb8e1f061e1004cb5893d009e66047138f7f04e23d7c4a183072e023e0416e82b505665bc488783dab30365ac1b6893cb2ff35148bb597d86aa5702cbbd977127549fe93d927f13c624facbdc45b224565e60c3929ab2ef65ac49e82a72b820d544a153c3854e4f0acb5d96b127565d64a3857510d2484aa0fc5011fb21bc447e87a6ad8b5d9c0c091e4b2d30dac19e5371ab564b32900c50128c623f44a39419205e4d2c2ba9201226e3e4c94197672afd5bee280946311fa251ca0c96fa9bd701c46f5596b928665ac153994f26e265c61c68fdca6e30a9c9b88307060a655a9b8d96b06aa4eeacb5d96b12855bee9a596fb205d65aecb5837f071a4aac1538f7706aa653c8878fdb030e01ac92583452022200cca888fd0df2594aca8c2a706aa0d140c3806b249640443a890950f521eac3d697f13192200c79589470a5224fcca886a90d724dc42b785751e4e65c488287df2a6219ecc7c5951928e518c9a5954126f63f84ca858f9a93a3c8a882c9470ade5d62cb8c9470fc61de4cb85371928e4dc4440894726e2238c88259518df2594acb5c9430a521fdccb58501054e6544200835521565c0483a95c11fc2658c3969652b2d7250c49f817932a2653ccb584412e4e63e2cb5c93f054e65440bc996b0fee1d442948f770802251ccb487d90f9642ac90a97010b5a5b0c83a8f931fc25fc488390c12d8a15bc2ba9633293a4d0c37c941eb2d31acccb4597389fa1e6acb4c4011eee6544153893f2c2a14a49358eb98a521be44a393430ea25fc40bc87f721564854b8085ad2d8641d47c98eb91fc24a943cd84fd1e465d64a51949d269665a2cb8d07f2a8165be7fd8f229e0f1a7c7839370b07f218c432983eae0f04ccb83596dac36491aac4c79b218e1ec4ac4596b86260c3c8fb5969928e1de47ec85752401659e350971524d14ccebb38179266649aaac6cb8b2b1a60828c2c3ef230960161f59804b2cb4adc8e89846b2c71ac47a559619fce54c2cafc947020643bc70b92329c4f389c71582dcad1724f4065968ab2bb220c90a595383c2654acadc57f27e165662d690aab2af1004a66995521556206c408d36b2a3654449d4fdf86da0ce2b79c25f2de6655609e8f20b2a30a9c7bb875512860d54ca79951122a5cb44a388d532aa4aac2108423221e5504ae0929b10d20d144318865127a40444018529212a3fd43d48fd9108a5ae4a31906f0cce1aa47ef995720fd6556153894308024854ca8835521565c04ae0893d273e245429490df2d865cb44a388d51eee206447a91052a8665541a2595791024832caac93f02f2250c1f583df06d60d9cb468f53086e1044891815d2311654e08190eeb2a3250cca78355054e1004ca8842127756546855813d1fb9653e0269344ac4304fc11f9620b29b0dfc90a594b8c2e1a84ca35949a3fa27fc8fd5947a4d227249015945976e3eb2ca1c85f13aa216ac4dc93f11fa626aca0cdf51e4964c67cf9930b27f00ec1aa9244b27b4d2c939593ba7f6592abbbc94b122a5ddac9cc93b15725ccac9bcc852f3564d6ba891b731593ad681e8eb5230d64cec568fa9236e5d42c98d2b7308d46b63eb87d522f53b9e8d392811d463b9aa05d40b298a46b2c97c355067564b673090f4a757460c9d5592b888206048fb592992923f5cb6d4faf9f5e2522c93c5010f4164967ec85fd2321648e8c19072b2431884905591f92961844b7357a791aa5e9a773c85d1dce3b34793591d855a0e0491553eda7da56527d7c29d2db55fee22897fa9e7f) (ReplayFast.packedGroup 6 0x3e8e389955cb15b2ae449d893d159651ccc5655a18fc65682869cf9f258e2d4cc2392bf21a63e8c5c192b3256a5e2495c5105aece06049355999a9c6477aa42d37307de0f6a9e6cebf279961ee294987aa2c30a9c8b0894b290a66643aa9990a90b24eca42893d06da66648b0894b220a52ec0279959209a3d946f688f512860f948cd97ef2d3a3ec404d8103251224fc0f091bf03525d9c8c5528992961d548ea95f725565daaa42c93b22c2252ccac9999209a521495583811366475449f894323360d54ca782e505be473c8958e3500d61d5447a91bf23fe5a7489b99531e4a01f494487b10df2431aa42c94332b20f942009214a2c7654c6f557fb87c60894bfd5105a2c2252ccac9999220a4aac8ea893f22c624f4027836d048647e43aa88f50df24044040920523fe1e6c3cf91cf0c5218ac3bd8f291e461ca4a98552b820a54aaba2c1030351458eccc910525564584cac91d5127e43445cc8b831f3e4b1c9758b8f174a2eec96592cf127658545e1984b25a614a466d85210a4a34ac6b6894b0eaa55bc47a99891a3a47fcbb3904b226e432c3d78783193a458c6a28943329e473c0358ed316726594ba298212c3a313ca4251639a6e34e41c991632a694416882995907ca250a882c401242966264a58fe73311521665991b529095dc607e90eea2c3250cb969958b28f05e449f567d9fce59f29bfc10303f206a28e6c36b08ba4732900d00b277961ee358987aa7bb3a2483558e18fee5012999c94b11ea47faa5ac9470dbe5d22947c453251d65664a39959333255ba769c93b044262f2c59c75d3165518e84692deb33f1884b5c5959b2b224eac46c3df30830b8c8cd5959b2b224f44a1981130826232ca8c8872d615bee43196b0b083370c6e39840b33b0d54cce588d86aa66767ed95c0b2b3250c4a3840106aa653ccac92ab071a443c7ed999d1e5657043a885290fee62342d69363266e1b6cb7d9950b11b65644a1838b071a66743a8994f1fb6443ccbc9011212a1ea4cc0836b06ce5fc43fb852906aa5704035983725564134a6191ab300a251caf9893f28826234b6183df333e5a34a3186a90d723b4c2bc94b51ea6087421b9992b11b0d54ae0919b1f623cd47ec86b328c53b4eb6196dd1d121a8c83f59599286653c4a39999209a65647958e551cba13f4c3b8ed30fee62346e39956b32b23ecbd9588d9fb63c8483a93d531193b4ecac89431e56653c7699956b2b31004cac894732ba6664cca87510a525fc4999962b31a22064c70949d30ed4cceccc99950a524ccc3a887f7080265644a3995d209a46ac59c8fa125d6313c4a1980506aa46d465991b91a364e8c64e8d45242a42ac9ee83df2e022f0cae08f9320ea47dc56484371f2a65945c89201127e2e64a70845d30964dfca7399471f424bac7c58f9532ca2e449688f9d25b2423496f90d10d422ae45c19745295260847d38c572ea245848b9979f308a32fc6538cd319764ba46678f872ee1651eca3910526aa3ae4a51877725494416200894732ba1d44bf8852932b241ac74491051dfd48063fb85290ea2251c35885012df6658c900909526aa39dc3bb87deb32b10044a190ab2e026652769cdc71fb95016a31902eb0830e34cab5261acae3c82999c18126654cfe3d890c69dff63849b18e89293a4282b66d6cd0f5e442a8f8c6a10af21722c3ac9470aea21a48a3599f82f2251c955999f20d64d2c20989e711ce451ccba98751ea561ce47e8fd930e66182c7ac4ed0c5d637e27698deadf724f435896faa99b50dc2f459a190366382cccc93b333266844a5891513ca0a9c826894306aa53344d9919b05920cf2a66d5e5128d65f67cf99649fbf586c7ef5999b342252c4f295e5128e4d4c4a159a1b3420e34ccc8fdb1286653c49d599992760a9c82699992d86250c8cd82c933016666153999932fa250acccd9990fb21f54cd092ab06fe251cc70893d2fe257cc49f999f12865334ca798f526c55336cd099990fb20dfc4a38943329e443c7958401054e5c1c49e92ab0f9e272ca4e997932a2404436d94631e4619a42b78e88b34324ec153840121566684b8095c106aa250acd0d999054e100485599a1128e24f4b8094cd122a1f3c82691f12f7760dcc4951f1854e4f5471e893f08824a0acd0c40133321f643ea82a732b266848558133122a5c043e791f1209a485449e894306aa272c1a2836706d65eec77f8401242a0f7c9418e43127a42ac826961b0cd241d40bc84372d1a3f844aa933f24c2655ccbc806b202261048c74eff9dfe0f7c9418e4328093bfecab8f2b03223fdc9aa9285293a116ca108f3520da4ab4a758fb12966019c92157bb854e666420090ab2e021f643e587d532b2668409989150f9e47c4941904d242a0e8449e97f112860d541a2836b06ce0f7c72191371396244c48695f320d65274bdd8401242a4a0c721904d127a1a7c334946320ea05e421b968d20223f8499f99792276655c2c793d51dfd5eee744856f20ea05e421b968d1fc2255410e94b500d65284cab86db27aa5eeaa02d28320ea05e421b968d1fc2255499f821d24c34f5493082772ca64044280940522755eeebdd8f22a3e324f409989cb1226243448a893f0d6214048f8946320ea3f843d0957f205e1eb433785750b92180c76959a1ad864852cccd9991275667e4a3934b20d6))))) (q (q (q (ReplayFast.packedGroup 6 0x25048cd92151c424ff48fa80a1013e485ad44c2db35116a2e72b8e5928de24f4296945cb5130b5c8fc58c3b18633429d4d2ab10324ea44a35a87927a669427b8eaf23d16a162119204b5070a9cd3d54b989f21ebc47c875529725752d40d3630b853e6e1098f9ab4ff1abc8615a7d91fe23f485e893eb4f70beccd75a79897e223c7fe506f911641bad3bc29d2e0d41be404906ea09b250c14e904cb127624c4a5527b9d623a9493d525fa4be3ddc9205a75928a39847338fd90eaa498ad39ce691cce51ccc66893ca31711048c5894aadd34044b745a719d5e3a94cc35a6f9e4612e49c3575792860a54bab59dda0226772928c34d24a13d6e7ad8b5d25d63e8459c898916bd61762d6814ab0ff251449d894306be1f9acc9c29533253b3e767987ea9b3536449d5835831660d2c2ad85521a566fe72b99beb33b0a4ccce58e38ea2638a82bc89120ad3e3e7c7985cacfb395cb3e56f1b2aa5bc2cf0cf8f33c15eeebdd894ab2af655c4a459619cba6582b4ad69512795aa638c96a8b4db252c17d9284b4671fccd195289830e4a22cecc6a133b1652eca58940b11b0a54c4657b1af6224fac9fd93f1275658ecb1893cae0f5c1c4a45185852a4612c7bc36331ed62f6c5e893ab10f1d5cc435061a0c2252ac85d90b12915f8e44697e2b4d70fbc4a45a6991221012844c94b21124a128fdc94b241227dc8fd527da4fa24fad0dda1b12814246848894aa5330c0c94c4fd58b663f526f6d1831bd95c9e1c19726b30f661c49e53d785524f5ac4cc1773131595e1559656ac1f1d5cb0753c1a782331aafdd5fb1295699e14e98c0a1af396472f894b11ea435ad32c58f02ba178ad31cf59248d698689b88d72f0654b2d2fc9492156260c90a4defaece44dc45491f6a43b1cd48b3921d1bde4efa947c217251d44367bb825d221a2512d2ecf87199e33448da8c9f2609696ea1b8fd2ac035804cba5a25b44a2512d2cc8192bf5675e19299d69fc35d9c7f088af25096566cac894ab4af51ac7935967b2ce2502a18c8fd2861695679a91dab4a7237c4718956b4a341ac4a25a4f908a1e6ad1fda3f12896936a1b8f70b40760dc8959a02b497538c8555949b292252ad24c8f50f49691eac899feb48b5644ab09340b4875644bb48942b48325049b19966b47f11140bc894500ee49e49298e0f1c5a37aabafd75f128168f649d8ddd22c568ee4a38455128e09848885a39846e4f1c10c964b055a0abc9fe5a37a63659cad1ac2a72e6968ce401833eb4633ddc93c5a2f846e460c121949312795dd608284552cc65dd29e0ccc92b4a4f02a58c575296168b637687350e8a486a898c93d097214948985a2ba55a485ad14c94504d24ca2d13c0b3015d689612e92789bf724ecb04821527f602d410754d9928a0d440369a2329b2494c6fd94d2a617032c9855a23928a0d440369278b2770854c9d5a2187de5592d0fc945088a0bec93c5189927e05e48c45a1d9f9e07b4a7a5a1ba3c2277c8bd5a1991fa13e4b29573586a25cd2afbd5f71295685ebb386210c2e446c49f5a158076250aa8cc94504d25234a8c5a13a3d6034c2a75a11a9963c82d07c5a92c715c96b92893ea97b252c48a87672bef57dc4fe94bcb41b4c644a55a0b8c2e682646b920ab2f71174cbd5a07929204f41c69194b40b25241f2837f268157a6af48f20a53301b494c5a03a9fe24fa813c7f311ea1be43b393f4b243252c47b9920ae9b250c1f2974c9dcb3b947778734ab07560c813920e9fe715bc7f95a01a26e111490450ed910643b2cffc9492d8648aacfed13711ae4a0acfdd1d1308d67e62d6922ab0732d2c59c91d1307167de0c084451c1d67d63db87bd12ad67ce448970ab3e35d9c0c68feaae43223cb9059ef9032251acf6c93f33d6373c6f559eb927e43fc79290ef1c0e54bacf4c88f2d813f563148fd4b3cf1be447a8fd90f4967964a086172621678e49d8037019a4912cf0d85d3041677e3f990bab3bb1fcc8295097aab2425a815c7f32055676e66895b2b3b3586ca4681aaaa4b185ca9259d78656448aceac7f71ff560ee0f081e330760bac1798f24aebb250c1f78dc91b965d72ce9d3bf20a96746296852b339d588e2bc9622b39f3f9c7919017254149867d88edea3af475c93053e180f64f827b0c94707ce3d844a359cd80da5362ce5d393127d37de6fb9126b393235cce259c78c2e3c8c98c857127c967163b3950ab38725049bb919eb3831a9c35a9190b37f16249f259bd844243fc6f580ff21dd44464a38105222166ee83f88812b4166e65c594e1174e504acdbc58f0b1a459ac6dc88f31b566d69a586f910bd66ceb0d976703fe49a2cd8c8030fee0cfa75cc269064161767cf92c716a6611c5c692af30ba434a8bbcd3d22ee3ae2c8ec94902660f9cc8e59af86a25702cd6c61523dd66ae4a4813307f666a61f09226b34f0fec9135855a5666152a74cb9929d1669640084f70f4d668e955837f241539de035952aade33c8498d96f0af535ea43274eff927a2b2ca3992bca94714849354de7a39e379a75cd0a725863e92a9ac35b12754a266de8fb300de492ac93c7f7324d37b6808853f23f153fe4a5862129fd41364a1834d29f565663109204a977252c47a96e4aa4354844a157938df25e4a95cd1d312955e2617d967aa56b23dc27a864ea957250410a81732955) (ReplayFast.packedGroup 6 0x3afad6ac58330c965ce3b49972b44b3eecd1254458d6251129afc11326bd63762bf98dcb54f0b7cd535ad3928a01dc2229a24b5a3252c31494bab59f1e5caa75acda41e273c9095acb88024cdad64d34b10b147b68f6893ca00707848015ac7872e0e740d54e099c12055291dd8d70b0667a491d56ef897e5bbad62d13708826522916c89124596b0e350948d2dc54e863b793a0a64f250c1af803b264d6b067f38e78b57f23fc47c9286b57b39a47328e6b11fa5f3ad5dc7550eb2624aaf0d5e112916ae635990590bc95e2e07b978ab56f2244d2f5ab585da250ac67d6d5319d6ace49e86b30a524fb2d58ce551cae6abebac87f30e6565aecb59aaf32d607cc7795aaf9de607d47924e8f9d42478c7478f26afb34ee4bec5aad8436083ad55cf7704d2251c9a5881924e56aa64a085a9233d45de69792ef22ed6a9e1319218b54b27642e04f018e663c0439d5111928e097c8885aa392822454bb385a9233d6a86389902ab53f03f46e39837088237d2751c93d1002658aad7c6af2b5d516609d82a328b14a069408ea3234d6a7649e85290ff63a82d4dc949053a6532d4cc8ff11ea5c5ad4bcf27286e3a142f15a95a7f658c2d49cf7723556a469a0976921da4f72d47d1cf26a565364a483e5329957c64a588192be159be876966eb51b3eec1a695c0a7fb44dc22a8441128a1d74ca455b98bde69ae25785e2ac031bc43d987a49f0712cc2f78fd2a39b08ec1fe91cca5f71d54a818944b1af21d4c6b52f9aece06349cd4de19c2a3782c3fc4f90f5e1e9ab89c17921dd675628088fd33a9585e49e84bf10021aec28091e6a91f0604a474f6f852665a2d28c7671cf1586619e88031c7966eea7e91c526b9629ec5394f49e0f086c9374f0f9e461bccb955a0392920e3414e93409deb476c79893c0a047460c3579022a9b33f64376875133bd45668ee929503164c6ca7757f791fa163444797f728bd68e67f394bab3ef01dccfb5209855e5e52adec2af2b79626e14e97649f370abc7dd56ebadd63e6a779c3fb07fe25527cdcf9b053a250a7cdcf9b1de624fc29485250a421a14c4d893b10023c8c37b96731c7a25127cdcef3027224f411f8f9aa8f30e347ed5a2f8b1a5332786d2ab26813bce09c894b1de6251c1f38f0d1f8a20a441382ad055e595449d893d27f6615a786d6eb0d0a1a3c4a5893f11ee59ec78691d5128a3ed44a14ef38426252c779877110323c34342868f027268bca3c8945226e482447b893f347224eaa3cc94b1de61dc440c8f0d0d0a1a3c09c9a2f128a51e449d83513472377449f978311ee4822d17c94b103219cc345868f23aa1d8449f9a2f02e6083aa3cc94b1de61dc440c8f0d0d0a1a3c49d9479278e68e449f88f723aa48248ac978334c2383ca6c931a9de7252c40c868f29fe5bac49f547992764f1c1a882ad28f13c36342852b129614b47f394baa14b05940808154b167099cd45cf4d24ad560e17d99fca55b498caa39246a2cf40442809222a34712ac2588f62ae3323d43cd4e6f8fe639bc38a87672e321f7c48a89411286252414e86f91cb2395425e888f0e661cfc17391a3128e20648b396c327723d8c49d92ad1d160d5490c8f772b0608547e15167928612f438a87f30df2223c7378949053a16acd1583551275468e25e87150fe61be44478e6f1286252414e83e50b56250cd15835512755c663e59718a96352c47935583928e551c03b97832e0a69d4ac15719ae32468c40c8947097a459ab8cc88f097a5c64d4589411cde250c38a91a312924c4c37c87f311ea1d9c7948f6322ce1ccc9c792ad128e62cc49f9161127642948488f0d11963bcab8cda8b128239bc4a187152346252414e8e571caa4c4c37c87f311ea1d9c7948e5931ce12f4b6393872e3224fc8b3873f34560b9c95689471dea5b0c90c8f7734063c3c2df8f06b40724ec821901b23061a9c49e836d33ba472caa69a03128a66ecaa55a8b9cde250c38a91a312920a7498986f90fe612f4b638f630e7e68ac17392ad07ca5b0c90c89470fe61c54737931312860a7437c9a8b2c32250c37c81491ec6223c25592ad0e7e24ec17394eb26ba485c7bb89472d860854d288f6eac331d9c7bb96192c2e24ea8d1ce551cb24ee2b92c29d1291680e49f826304ba680c8af97251e42043c7e758b392824c4cacf98b323465c4c4a24ef39cde1c547b184ab128e20644a086f90fe623d43b38e591caa409ca8a879b1de661fc3f487eb25f24bec7c1906f267a255c43f88850e7e51a4b008f26a14b251403b9a07343e3f6c12e8f212ab242928b3c9431cde1c544a4829d26261be43f983e5111e68aa90fd21f22cd68ae4a187330e7e3d8c1739a2ab50b5d9cd425617ac6208542d88f6309563f0cd28d54700ee5e0cd3a9a50ac47588c4a35a8b92861c5495588192646251c0a483e5242a12f444796c7059a3d8c49d8f5926b939e647a95fb13c24812737c52d0ece1fcc4a4893b1286395c72c946f127a39bc73c86f911ea6a2c447961707ca5b0cd3594ab128e24fc40c98130b1a517cae49102ac2f250c73987150fe61be43b38949053a14b4d45888f0e7e5b1c173893b06aa395c72c946f127a570473c8f292336387cb0b99dd2b71585e49f93792306585aadcce571cb251bc49e852d128208e449d8e7312861c54794888f2d8e1cfc17395b93512)) (q (ReplayFast.packedGroup 6 0x6a464a39a912ece5ae4dcd5a91928e6e6c4a49a912d86251cdc988f5333e5ae449f86290cda19dc34098d136221b6c4a1965530ee0d5414e98e3127a39ec739833d372e4854733973710064d044489364b623251cb5c862931a21a0433b866d333e24fc47a89493726552c4a1886931c56e6e4a282fb06a2252403b89431f6a1d9cd0f9b9b36216a464a38949372623d4d48999f2d7224fcbb386290cda19dc34098d1128e2064c3a98e312856a464a3881911ea251403b9a910a5214ac2968767204e545449e952506a211144a1940d373655747d199d135e24e34a939257083a10947a6832d33d63c94a9f8f351c1e20cc793961b292e16a47445a91928a2524b39829d12853a7e3aa8f271fb269d474f879eb1c7251c46a875510321be41aa829d372e0cf419d8803083a5af4b299a4927ea3f6444796ab31c6404cd4858e3ad5665549a691952d824d140b0914cb1a36344c715b9b8ade3f52a74c077088a54b284bc9471286251413482fb1bed3d967b28803212d54b60c2952cb26b64d4a7459859f9e0274cc25b99928609a4abb5b9788420cea892c25f22496e4edc98dc31b7a250cb928fdcb72b0a747ee50199cce3984b4d5b93b72625143aa88f52aaa40441839978b7276e4c3f986f937261d9c6de8dc31f6623d43cd901132f16e4e6de8dc31f666e4c8089978b7276e4c49e929920316e4e6de8dc329de6d7c4a45b919b8a36f4c1b8e76b71f01dca964e179c2e43bab1dd3072c7568be44786af345d639e44798e6b71b38bc92d551da026551c316951cb717460c11b926a9d57251446a86db1d556e261969256b70f37446e4821521fe01c40b991bead0b5a14a805b85927a08e4b455b839eb25fbadc0d341242a4dd444893eeb11324f4b2a98889e3f3c7c83f50c98ea64322dbfcf7723556df64a5875511f2424292cc0f5021a0e3492c59619cbe40d4cb05969854e65a2dbdce651cc21abc2c694ccb6f314a4d7b5b779eb200ec2e15b75928e239ca415b738a021fdc3cd5b71a406272c8f2558b820643fcac558c3993e4c1cc615b6f9296060494559cdb39a24eadb6c93d09721acc8f64e859d0a1cca9a8c93f0c161ac49a850d9900641a437c903521b1521ea439844a6031dc44a54f739b8636f47dd8f72b497692c4a457a1b08a5e84bb99300b6d70d54ae05b4fb69e2512d14c94506be68a2db4c945369e60da8c3c93f0d76161c8c35b67927601ac76955c3928e371412f95c2b0b36164cb25a0b91ea682adb2d137087e4242d52daa50b8d49be2298223069e49ba746c38d1d196d8e110911aaeef473c9d35863b0c624f2802c94b200a27fcbbb5b619fce252a88bc077222d6d7eac882a732216b3e3cc9aceb6bb5aac4e895c8b6b74a648875b59ac361a848fa5b5791fe23d48445b5586da0bec1a2559395be564c56e5b538cbe079c49f57ab9f8e5eaaccac88b0d72244ccca5177aabe45dabd9c6b3122623ecbd959a987f266a2bd9c88d2f656d4607f9712b69f0d7cd695b4d819a011c0645b4ba02e4122da4c077368f033401a80aea91f523c4a05b1b897e1aecd8d5a93928a2354d495b4582663f141f38819128d6d0e11f993ab6830d541499736b67f60ec8df510d84be44344a356a381965a8ad49da93220d6cf64a1803b07de0d5414e91b2b387250482599c2b67704e48515b39a6e6489ad9bcb4b23a26c52d9ad9b930956cce8ef8b96b6633ddcbf75b2f9ce239f42e359a58f5e6692d96c7510ed625142229134ad5f5abcce75b2ba02240e2d94c58f11fe5b02bdad7b51f4d6c9e95588ff08364242b97d72f12916b86bac888f0df21fccd708f0eae571bdcb955a55b4aa4f02d92c6f9111e5b1aaaac6f92aa96c8e40c9524a66b25141819334a5b30d4419d52d7a5ae4b64bb98c6ea9ef53dc49e5b218b0e666ac69c8fd31a66b5ad8fc1c3038e47e2b90c6f92e416c763fd86f52eb21ccab20c88f2c814afe7cf92beb6371404400854eb63323fc83a5b1792920fbc91456d1ada26082c60d8c112856c565a99846b627250ca60835506756c469c6955cb59b6b344a35513aa262502d87c6ad20b55bd603b81af31765bd2d86c81929756c2e22a9952b613250c1519576a55b4304b2192acb60f14ac2968fa31e1d6c16793874f2e9938ae036924a9bc7378c7e78e2b24ad6c0e92291b333755dfe9c4977eb60323fcb199aff8bd63f4ad09c93b342649b2d7ec23104762552b38d671128d520e4a3881b29056bee0b9821523e96be6d499262b5ef250435990c2b5eb25143a890c0b5e71fcc379879ab5e31ba436c972ab5df2e945dd5aed90f221ec4ab56838b025a0ac15d7b530553d2e49e86bb1e9553362d494ccaaaf555c4a35aeb84ba4e2aa8dd51b21fd531eac88295298d5c26b848948b5cf6b9c4a45ae9a26e5e0c93c5709852a5c22d73c401052a5c1ab13c35d2c4d60fe955889110bd650e9a599429e3f3c7c2a8983eb31b663449e5557a026555c4fe9212b13b24f49a5983f313960267ec98091e4d6b9649e8e65096a3a3c39a5ae3927a1fdc359991127da12fc38a871309fa5a54d3c8f22a74b1d449d289449cf339e44a55ae1897a68aad6fce8d01f2662a9d2c7670ed64e92742ce850e79638649e86b10a026382d6ec8191ef96b6e28087f720156b663fb9430b5af3c9c9de84f90c9d3afe49f86b10a02) (q (ReplayFast.packedGroup 6 0x62aa8ccc94511ce498ac92c7ad31966492c32c5b530c95e6672a97592f3164ee9fa9632add7460cdcd51c7a38e50dac2bd7f729c1614e4a085b5300150b64009652b6474afc84050798ed25552926db5324993c765cb9080adef5bdc4a451a7927e1abc8d356f787de5bda78bd591052a1fcc74250e38f5246448718601249942de4aa968d216d48d6919899f24693c664a09a910c4245ea78dc9111e363c6478b8f1d20f26c8ab77c93d0a525bba7cacf95308e5e74b3c98c6b0cf592cd9b593196724744c9858bda3a260c2d9ad2cb36694b5ed1b9a671006594c4a259439f4e5fdc96894e13285494692889449d3f3a7c4a24f5dac963d72bcfcc872f3d62a664398a8af37321cbcd561dac3a4b5acfdd61d18e1539ea7392d6b3a3539c6384fad97723eb2c10cbb930413d6e7ad8b8eb0fb3d6c5c84f8b9eb63e2a975d2eb171d5fde9758b909f4f4bac7c554a9a9523e9a95bd4a917193e7e7cf92b6a58f3e7c9634f959f2a4adac2ad6c311224852cddd9bb2489664ecc98942b45f16a4d175af1b5e23c8ab37d66f128d6a361499a8ca5ab4b544a44ec1a5563b02d9cdb3912916306bac98c0b5836b044a55777aeee2522d96db2d12956c7672f9b1cb5cb398cd725a39b472252ac59d8b312893c3ebac8f0eab5f56bc4a05787af0e2502d37d65534dd3e3e7c79854b37f397ccdf51a1a3422502ae5c8292b95496609e9258b6f36de44a059a9b3522522db5c29336d53a3609a8e8cb4b369644a55af38eca6bcad7ddafb12816c36d86894aa007400c49f5ac3ac366b0ad74c8d535d153e6a7c8942a6174c2c49d54d99cd6536297dc76725f569ded3b8948b4a369444a556878eae5a1acb0ce5932c1570e6e095c2a63b13ec30f931cb1bb2074c6e535f82ea4d7acb9c7f732e56a169559a84b53f36fcd4f588db11a250acd0c7533341621e3079886b19f3a84c6756efadde24f2a09cc4f32c94abe49e8acb28e64abac89c29d32254b5609f93229f3b5c9cb365b35a5a26cd2d9dc2193675650ec258f44b66b6cd47a258e3b1b6251acb2d96525d63e7c963553f927e2e6486892ceb2cb3e2ccb2953f31c654fc5c199431f3a4b545e2941332863e745e292d52a7e2524b0a97f6a8272e5ca09987d1291638ec7192d52a4e67445c85965971e4b447ce92d517866594cdc4de59bca04140aa59659f3e4b1ccb299fb366e2ce410c98bd15723e7c96398672a4e50b4b0a8948a85b2e5c5d28bbb175a50b4b14819730a63d74c2b8ac8ac973e54963566d928a3eecd1459d1927e67444a4587db0fa59b409f860b042a5884c08823f1296592cb10894b122a3e7cb75564bac9664ecc4d819d02fe05f447c87711c4a4664af199ef241559b65648f952dd61a3c9d6587db66e16a49638f952c822b2ab75c6a132ca2ce42d496eb30f95fde2d499d1172246a45c697f72cda3e7cc1c57f7ac8224f2ca1d53f32865fdc4a499d1ac2a6cdcce892c7167263ac7ca553f97863e74ca198e31f3e4b1ccb29b37167254fc4a5972d31b6251aa9fc949053a6d14d3b88910b1a3dd2a93c93f17324344d7759d19f426cdaa92c93f172e46dcd775365819601cc0575b118a0223f4b5d567d8c16396c2d7856d2cf96346132919ab1c72e6449f8f8b21a24b3aca1cf8b17224b42a09cb91174a504ac33c93d159651cc7ae4ec7a2fa0cf2bfbcb97127e3e2c96792d1236e2e0c5c756bd928a0becd145b938df2692276dd13708824242a98d7f12f9d546622e968cb2d731dc63c959b356a65aac9ac5b3326946862d991a0b26b1accd3c52b3a56664d2c45c2fd3115463e8c789429d833b048075b9993666e648e75b3987de6ce2c60d5913181572644795c8b5236a4449d59b7b36e545a944cdc325113b067609796ab971624a8b4ffd9ffa16242f28e832b953a56a688e7f1fa542c62c490b09d3b05e4ca9599f9c02496a7d1c83136ed6a46447894935223e8c1f289429f47250c4a48e73053a3e8c37c999f1d3a6a441bf9341242a4dd474a8945087e0beca8c4e7390061f44d1b4e958df223d4d24879b27ea1eac8088e953736460c4e486770cfa6a243998e731e463f9ca84877b2a613e8e4a486f9333e3a74d48837f11ea564473d8fa32ce625144a18355346e0cec401841d084a69243cd93f50f56404474a8f2326824dd4dcd9183336e3b6a74ec7710ece4bec3aa8e9d206a2514739835134661ccad1bc355053a0cf2d89c58327a33a149e8599f9052223c2c48f74b523251cd4888b51fe62524ccf86f911ea6a444599b130f363a549fa9a49346e2454338867d0d12244448588a5128e2064dc99673128a5d544a1835506766e5cb5e888f2fee4c5436d8ec7241e52bc43198671d165aa4748976929a1619e25b873532ae619abfbd6551e4624f473d8e7336821ccad89da91122a2524401999f067a0d544a1599f853a250ad1bda91122a2524d1b8803333e0a744a15a3792925b0cd488915116619f434486f9372623d4d2493f5346e1be447a9a9111664fd44a4867d0d12251c6df8dc736260e34b6188190df25fdc09e922d21d6691c7429942b62724fc998894911ea6a44b6189150ce219f43449b933626250cd01888f31c56c4e4a282fb1f6a250ad1bda37263625143d59b1326826e6accfc33d06aa250ad89c42136256e6e44796ab1ed63c9ac71cf6b31c5) (ReplayFast.packedGroup 6 0x91c04e8365367d45de983963b19aa3e1c97491769e83051c4a081411baa37646e08dbf1e5236f42d6961b0d461a8434f8f410cce19b4b069a111296412cb0689450c5218ac41086db1e1d68464a389451296188449f904b0ee618a431597671276245438987f30de61f7c4a1931307ca6844a7e935d36064904aa38f3532a63ddc89b8f0f255a69d44558fd9277e5aaca0090549e83051c4a09b0d1e81583649d948d06a265b27a0c9471e820f944a14f41828e2504a5d8f411bb24852a5dd2ab29753d060a38941129624542d6919f1bae37546ec83cd078e3d0449d948d06a265b27a0cf41129625143ae8941122a58327a0c943129624ec1aa89450eba24f449d949f128e586c48a9217360638fc0819ac51e8248ccc538e491c9667748fc59759282252c48a9a390a5649a2907cf832f9d60064a08529300145ae03b916aaeef25246e18dbf026a5dda755d1830d5e488286cc6a11fbd630e6e88dcf1b92586c3508deb12755496a928b833371674662b99d09daf10fc941562f839e07448fc5913844204141f381332049680e49d893d28e62ae45658bc323a22ce4c5692b127262e62dd0dba112896ece2d49814ab27564c8b450979286251c4a2843f069a425adeacdbf26624a8aa18c801286167164a199c5128e5cb4dea59c5b7aa6714dd9893d34066714d338942b407251437a88271286235436d88f53406644c49d5bb3b7661084b1799c537aa209c37a8ed7128a1d54c61959111ea43641a195351d564d2c907885e9daf6ecc1bf84211dae58bcce299752b2254144a188d5069a0d0c4019398b2eb3b5ccb05bb39dae658476b962f376624fcdea88270dea56449a089432d860f94cba950511aa58aca5a8e9f2b0e23fc27b942c9d3f23d474f550592865644ce2894505f60d3486c83429daf671476b86db1286251414e82fb069a0d0c40195049dbb31648b95399904e396472f906909ee4d2caa050d992864364ce29399127543664a28e591cbe4364dea972d0db658bc9a5954aac5f223cb17539985f645244a1520fb186250cac8893b22921084b8094daac5f671437a962f1cfe3a2c39a920f127558bedea99c5376624fcb179399128a3b744a186f51e5e24ec907873509824d149989bd52c5e250cb968ed727322514ce29bb3127e3b7446a9591104e1bd439a9017096a5b0c1f583df2cde24f4b11909d379e5f141b884172d4d483e401909c9dbb23544a1972d1dae3b7441387170e961d1c74890172d860fbc907886502f24f6499a96b1122223c4903866711914cd62d494d0a02f250cac893410842452449d5399b38a0bec7da8942ac5f671437a8e851006250c14e98c3128a0becb175bb3928623dcce29bd5104e1bd4dd98943053a67147d55bb3928a1b6c46a9a03376624ead01c29d34060e34d02966f202604f40c2888f27316ecedd999131279671672c8e5d1cbe673cce2893f202e1bd44139bd511ee4cd4c8b882b111e1c4c37a88610b0a6eaa99ad45d35b224f2ce2d343128a250c1a68e5f1cb2405c9c69bd51e5e671499a9954b38b67143f9902726861bd44a187131cbe396480b959d271a6f54413909b11ea6bcc31b88a92ece397c72c90172a2a1fcc813894505f60a7444894db215a5cbc20a841b24a25bcca5883292fad5bce89a938911ea5bca84dce8526965e5ace2ce5f1cb23974ce78827338a6f5448a909ab38b6714415888f2f2d426e4a0813f2135452614e835506756f5672c8e5f37aa4524a3e9bd50dea209c8a4893b1db23b5c4a1888f209e24fc11c9b1311ea545cc4d92d70b1e5ab2a3ed0351cb2397472f99cf0dea209c447904f24ee56444a188f52a2e163c49d893f04725d94b5692d6a293452449d578d87ce5e32d89c88f11ea545c3f99b12a09f23dc8275149a292200c3f9909db46e250a8a4c9413522223c37a9149096e427441385d72a2d427684e88b3117651f42ea917aa13b209c37a909ca293223c41386f51cba397c399873512865d6476e98c1379e16a44a29a4920a6545c3d78ee52022163c2c69149230643a284ec88f3492414ca8b97970b064272de9c9410c2e5842deace5d111e24f425f9b1d0dea3cbc4a19bd5128a1d5449d989b084a0c1c86588f5334a1eacddc894129c66f4adeace5d111e24f425f9b1d12860becc4d893ab1871d54bd6563bac76630ad53daa71285598649e87f70a521ac4b305bd39282085485c5bd190ee3c9ac67c93d097e633ca7b5bcf853a64bade6c94b206a57da8a0d14112856f06c9b9bc12f356f2e4a18f251f626e9e1aa9ba6b7934744de3d8c721015c460f09710b78b3b6c73b5bc3b18a5e7cde0d77318d56efe49e836d2a996ef6b52893cb1a3250c16f98d0b777224490a5bb98d6616a4be95bb7ac361a8485c5679828e51eabced1d1306160ee4a3857911ca2204b385753a02615e44a3843f2ea5445688a983b1285606e225981aaf47215cc6b97a29f3f3e7cc23979d2cf24afaddac80306796ece280942cb76306940d39246b75f0a744a45bad853a2522a83c60b2a0d6eae3f993d0b75323fc42f519990d24d2c7ec84ed23314b06d4892c0a94b116c22e94a4b74f00dc9ae54b1a962251add2d86b1f126084dd1d0d11e396e861a89328b73f494c6ee94d2b73b611ca448f94b1d74204a4494a8b0731154b3355e390061fdcd1b58ab89ee)))) (q (q (ReplayFast.packedGroup 6 0x4254cdd853b367d63c6b06934331e215e4350960d0df2636c49f893d0486176c473861509d64a4c29596871f9a40449a597caac1b250c4a2960d34ce2522b06d60d1d0639fc4a28943127639d44a484b5127a6d6cbf0894936b604cc1f79769245a3c5abf0c6a10af25f84a6896c30b5a4dd49168f169ceb252449f960d1d0639fc4a2893b128639d4b068945096a673449e4e758d4215e4bc297e129a25b0c73a85ad096a24f4c089adb221e3d5447e87f30df255f4aac5adba45648b478bc6f91e2d58364a489452c1a699c4a1560dac1a6b6c25f893b127a250c4a2894936b60a744a485790d424d04b61950eb5b71be44a4893b128625141af893f0c1623f4bc29adb127a60449cf838d221e3ecc0368f5520223d5cb9890dd088a494a9cfc93b128624fcbc29adb127a2524c088945273e24fc47e860b0df21fccb4c97a905fe3eccaaa9a0709fe2244bac93d12af24e12bd4c44523ed4e7e4a48943052a4e7c9c95adb927e182c29484bb0d626b6ab06c945128624ec4a4960d1292250c14e97a8ac1b0becc85960d34ed5ea64a2893b12865ea44a4969902660fbc01d84c12682489cd10838b071a24ec1f798f700760d7c17d9bc71f6e660410f8e392b1d5ea64a297a91286252409983ef26a24d2cb0257a9927a67364a48943053a24ec4a4894330220fbc9a0838d1f666734a385605927e252437c88fd053a60fec1f9340a47b250c01d835f04d24c9c4d1923cb5b755f428088fd33aa6b6cb0293bd2f5169d67418e7f29a1684622d8430ac1b0f2c96c59cd92760d4488799cd01623d5283cc8fd09fe41e2b02d57d2c096cfe11b9b70b78f0abc99c5badb75a0ceaa14cb3928526f1ab4ec94b11ea5b9a973c94b103240d4d0557ed854e423ab02d6051e4561aec3599caa0375e846535b9d96a66e729c2c93f11fa4e12c37c68921ae4d8a75ecebd30dd564e94c91d6a2ef185c4a556299296236c30b875511ea5794848894725564d4acbacb9932ea24facddcff9254a4532951c0f925455b164a1829305ca6e9ac1fd83f244d3d264a388e70db65502c78c4bd31e16d6ec089b5aaf974e24be5913aad33185c48a99c8aa1f174ca8757cb8b1e5b7a78acf152f954416b78893cb02b327cc625a31b08a62a2d66dacd226e68c299dc29926756c0e8089792ab3f331c1958cc8b437315cd0d5bc3927e313cb8f9bc33396315a7c3c4bb30054b96dd68fdca12f251c1bf894307ca0a7484b5975b06265d2de0d83130d545ce3d99730ac9b4fd4b26558f9de6116c21a9134b63348444349b1922055f867418e7f0b81686ecfd9bc29c1b252ca6b9990a4673f9c8ea55798c7618e4b60544f92920dfca274f85a5565da28e1d1c31a8a3e129adc81d26b563d64a28269087e49e2b4fc18d2d3d501e4a2940731e96886d1089429d73115475c54f78d6653dabcecb4b30ce4af4bce4dd98eaa2322704c0ff1c11609e1bf9827128d632617d834d319146be2f791aeb7033f64d9552a1828e250495086b3127a6e047a08dd51bb224fc0bc89470882250c1f2837f127655e4a4f980503c2040c91983b7314e383422e952e9bb3250c1aa893aa5433d044a3837f25426e0449f81790882051c0a08dd51bb216b4d0d8f41128e4a84dc0893f028e04ec0a08b391f426cdcbfb97e116963e2c9688bc330964b4c62794e7128237546ec85ad0a526a4449d993934065484ac78c5922e63274cfd9bc12f3e521c6538cc125ca35146b7893b128e0dfc3a8817908823474943989311fe117465991b51976334c66792e91f0e1ebca8a5a1b928e1d444a183e51282686c48a9215250e224447f959eb43724fc4a3894307ca686c8f0893b32a6586c1aa9b02ab3f3dacb558fd92a296e069508147028216b4dc0959f2ece223c4a086af2d5646b43e89814ab3f051c6ea8f41128e250449d9b810a52250c49e939308820f941bf995f06aa55e2dc0c147128204ec2d681410d5e37646ea8f4125426e0449d9393128e11044a183e506fe567c882995f06aa6c0adc0cb391f426cdc4a086af128e11044a183e506fe2d2c48a89cb242a3514dc088912b0239b4b4c8f4916723e84bfb97e11f164b445e1984b25a6313ca738943128e09a464e908d04ca43d46b79393170625043578d1d23a205e4b628b972c362ae495f958f2102315ccfd99bb12760d544a159bbb376372cb14915b2ea234ac8b9979f290e4b846538cc122ee12fcac9893c9e934a1cc4988ff06123f64a8a5699928e250c1f2837f1282245422092412d323d2491b901b0332066cbf696411279406e1999892ab272b2cac952a19bb2251c4a183e51e820dfc84b584f927e2e64868984ea5834b044a053c58882458ac0ad81511fa4f3a7c3cd2b1f0e557c9e28d3722a259dc84c80711f065fec1999243314e24f2bf0d4e133724e4c5c1558da1a25632ac7d1d1306247445e195b32726563c5cc99759742672e8688f88ab672e0cdd2563bac7656cad01d1d117862ce4d0199cb315955e649d949f2af23f3a7a0c5ad1e52051c7a09975028e25044a58f2920961dccbf0882125421bd447a90911056553abf0cf291296051c4a0904b0b5a37646ea8dd71e822454bf08617203624fc4a3894307ca1dcc314862b2ece24f449d92e72d3a250c1f28f29066249047bb99cead3b209c95099dd1eee47e4920919b2d3a) (q (ReplayFast.packedGroup 6 0x62acb0689432d865cbc90b939102c2057c90e560db6ea4d8c9ee4e438e9e45c2d98cf5936614a8e4a292a3054e390c9cc893d2b060e2c4a2835105f666c4b0692a3312e54144a1994f221e4cc47aa90112265390e4a59a0b2d321dc49e352a3a546390c09986f9273224f44008945128646ac01d83ef34424e44b4387350af21d3cd5589431c860fbc4a281330df25a1c9cc893d10024e44399950505f656a48a45aab9296235cd5584f734e240a2951c29d1285390e4a283512b06541472192a306fe5f9cd0596990ee20cea951d6871c862514951894b34165a643b893c6a547250c72185790d421be49cc893d100225141a895832556541417d914925466654aca8fed0e2a59443e987c90e265c54dc5958f31ee484489b88e111ca6b34442893d1002211cd4396031ed260ec7915acdb59a484caa38f772c0e4954bac9a4126c663749ad818d1d124374cdd5211910a24f4400894500ee59c4908920d1eee2194cc68847350e493c35490b31ed23cea7f6d595273224f44a282fb2b06390c1a892a310024aacac78fecb07713f48f44f3bb3ea3cead43c6f9127a20044219a872695563e4a2958f30763ddc8b5558f8af22514ac780773599563e49e880110d2563c9b55595a73224f44a283511c860bec95195830716250c8a485790df2200495595052d8621fc44095950e2a59443899715233a6e2c9c887351dfa00c4ab287491f6e4d440c6926a9dfb1c4c1c5893d10024aac88793311e564d44bac936331ba563aacac93d332a4a8c37c8801128a4e3c7f6972f02826554998806d1eaa4044cc395951dfa1aa4a7289571e2a3ddc3ce87bd249d390e14e8942a54714a419d55839286642c4a195832c52250cb9692a31286560c8b0829d1c8615e43509399127a583c47394832e2a6a047388f84a547250cac191610df2583414e8e430af21a849cc893d1002583c4738ead111e1cccb96948326c66a049ee8e7126a93ab649e84ed09ee18bc7569986ab0725144a195831296185cd059b0d0ee23ed2ac1d505128a560c4a1829d1c8615e4951967105f60d547bb916a9f0b4e64c88893ca547251417d835500ee63d2721d6c326814e669cc8e431296185caf24e43a732390cdbf95bd0266239ca82894306aa0a7401d83ef22c2485cb4386f925463e149c89bb50e6a5f44399874f34860dfccb895d10ea21f249325bb58fe66ed2721d399128658a44a18e4327324584c089479053a0c141aa98c9376a54147ed9bd502264cc41219a47034244ecd81952e9c87250cc08950531f6250c14e9399379e4d0cb4c83550af21a84a82928326825b0c721861526c66ddcdd84e4392860a749cc9161379e4d041ef96992a0a4a0c7218355068a0da41b8875134661be4b06824335624e644738943053a4584de79a050af24d04b378f772d865a64a82928336320a749cc9bcf340a5a64c08950536b669149a05b19a6861d441aa9a330df25834350814336ee3a24a759b19103a55748ce87cb0fb2501c39d93bf034a5a8ad58d19529b64e3cd58950102f262e4bfc90752d1a069489188ff1e7205647b258c9b0223f6c796939922c251e414e8305111e541499897010df258341219699066a4d0cd58922b232a600c79183eb07be0ffcbfc98a125254e66b43894512864e6430b86130c2a252cc649a670df21fccc60888f0e654e669cc89453022541494c82fb221e699cb4c844525054e664a59a0b361a1dc4de75a478df2182caf2960d11fa0d5414e9811379e6ed43ac8307060a51e4b80888f309a1ccc39a8585348e4f3cb7b8e911d1615e4d525505b1b624fa725d2ab2155637e73498deb1434044c5059638982658a920cf5924813f5e27f879ab59b6b3490852a392866044dad92a31fad58167419a54a547063c9515963927a14a4cb155a992860fbc01d81332d0e1be43f9969912965644d219a0527223e14ab2952936b61cd43a497d10e9a3ddc49e983b0a523edcaca8e8f09fa6254bac5a458af21fcc4a588e70ea259bc3bf92a529e15406a80935526865644d22934121da15e435086f911ce1d44a8098032dba52d49b1922510926694ad450b39e2a42ca9a8c93d0a523a8c49f86f90fe6220443f936b1f6e6214aca558f927a3bf48a784f7330d3ede49e86a926d63c5442f4ed792960bec76b5bc7928609a4d8458f78e6a27bc39c557987c6113c1b18f06af530f944a1553f9f1654fab98d3bd25694e7e1c69bd4aab33a0c8ad5adbb446473a9acd01135656bae55c8efea1cf566c8a590e69faf4a641af8fd735d63c82a66c58329995d564a388e72eaa4d2c9ac4f5f9ebe3ec2916d22d2561673614c803b07ee097cbf75397a72e6112a43cc5918d6521a78bce832fe948b6be58e7530855f865d79b53175939d66e98dd122813a0e7308e632da55f2e7348e6b2da5671e6e48dcb22815a1eb06894b2d0e1db43b799c6ad0f5834d05c94b1032682ad9fcc4f34356f4698c9b7cb38f176425e99c6a4eb49d443c9bd0ac1b58340bc98db127d6da64a281851f666da29c2d3851bda3d5aa87c4b9300566b627984e733593e1e8d9932aac1b24ec4a1960d098225249a28f870af21a8414e9bcf28f25c04cff950e9f0f250c4a4829d32e2642ac78c3551fb66eb2b06c4b72c1a4d0cc7884bb2e2a2704c6d893f0ea21a84b078f8726aa4d8cb01995b1fb2) (ReplayFast.packedGroup 6 0x472aad9d5b3284a6e92857c587215d63064a598c1240953fea7f894aa02f252c46a9b7c9d3f252c47a881911aa1d5484858c193fa47f275ac93f0eda3ad481a504f9fce413ada5db4b12953b8696e8fd8ae6339a43089730a88b182c329858528893bf677e89489dd73bac77090c6a05f55f4817550191fa16343579ad6a80f223c37c978f0b064aacdab99e8ae63163435d9730ada32e84b68541587f20f7490a58fd886a116c89a5a11886a6842c3cd8791d593c5ec868f1731f96d4eda99414b48b2444c365b5b927e18849cd507391225e3a804d3b9201241cad8cc80306da4f42d58c803372540068009190a4ef1dec93b5bb19f760d341a2576f90021db4bb75b038c561dbc9025a47869a3eec1a05bd586fe4a0a9a8c36926a163268259988a4cb1d543c1948b372565c6153908ea30f461c49f5ba597062ce47cf8b8b1f2e2e0c8e89ba4b487671cb025bb5a3a2613a8ced9c73051454669b8d3922a260cc1df80d723393ae67dd8eb8afdb24541b697ec9f0b250c1f2829504ca0b7c90d4df39be63c92d40c4c12391520e72d86252091413e8278f22a0e716a42d690729df33be44ab54e586da423a9a8c34706895e8e2eb97a2aaa35d9c0bc95509f6f0a9c183830534953bf69b993a69ffb572ca0e504f8dee413a7a3d0111e8d6a26cee9a88afbb2334bee4ded9bda6e6aa0dd41b1ffa3f1cbe751878c4a461a8cec0d912a96c8e5a59b22a6d7223cdae93ce9f5b318cc25971f367e63147c497e1299d6e8eca29ba31f593ceedae8f26b7a32354de850b39002633a927c7ff2fc56c8e59c91d136456636132923aa41b12f4ac25487a90e329ac91c4b70b1a5724cdd85ad324566ee447858d2065690644794569bb34c646ec5255a306433ab03c4bf22a65acaa7fc81929fd3ac6758864eb50f3484d43586ba0b23dc2a05d40b23a261aa909cc4f22d15e06bc0893cb07743dcaaf4f179e2e69527b4c6f51ed13e364a082131f193da67f39603911e413a7d5c29d1f554c0ea1b8f50b3b756d4ced95a526064c12d66d759375548462c6888f097e1aec819558f91f2223c37c858d1fce218280fc93f0b1a223cc4f901ea8172e5c5d0893f1f12502cdd25b8ba58e6cda7f6c94b11f23fb2b73c94b11f25b9aa70d87d29c13fb63aa91fcab2b4b0c7d24f6789fa3d9a7ebc8f91fad48763a8921cb32b10e478359a792920f7ccd34f678a463d9aa0fc7f70ea2507a90ec8fd243969c68e89b14b49f210cd2759d58eca6752727ce4f27a70d9cb2f58f1865263c2a32d46527a61702cebccc733ae3322c7cd46f31f156a61aa94c106896aae65d96d330516cc63d59064a43b1be43f9987eac530c8c1938954ab07331c664832506564fca78bcf1726093b3e9828f90b2b7656c76787512b06252c48a9990ab07250cac1972d128d3b3e4a49583128e250ccad8ecf0c2e52ec9a954318df250c27aeccbb1d0660a2a44cf9529123d72767c94b2b06425c4a453a1a7423c8aa0ec801283a41a2cadd95b1d9e58a44a14ecf928a3b3c4a49583128e487417e9b30a43b250c767992e9ec30c3c1888f611f753b3e4a4829d1285656eac189472e5a250ad98c94337324d4a7b1cd2b25e1527668f949ca5df313ca73576f8de650ca95dd2bb19a25dba7c8cccf1f21587eb0f92eeb50f587c698555faabe4bbaa4ed55f1a613ab66608cd4a5c732fc97152cf997e33527d3cfa7259d4b2e96592cea5a33e9c9684f8b9f164b42979cd6d25e5429e6b690a6a58735b496155059ade4bcab06cd6f214d64f66b792c2a3df551c8f753b1922a252ac37c68130dd609e9559826ae575cac7915199a3322512ac5cdcb2b156b7e0ba9adeb1bf3984c6f5233a466252ac92c7a93249390e6e194eeb2d7671ccb5566f87ca59bad3fda7f12815a7eb4f893eaf1b5e344a354bb86fe52eaa7bd4f7127945ae8b58944b74f6e9c4a157999cae5e62d96c76736596c7672e9b1cafb3396c72f97d8b37f396ccdf533b85f24ceadb8db71128159e61559678a43f487c49f5235a46a251aa83d507128149660c29258a4df0fb49374e8d830a3a32a6cce6529b14ade7cf92b6a8870bf4a215385927e23f49c25847839e070c9455583ab0625227aecf5d308d63c63dc9842a733190431f9918ad0f42349705987927a1404cc352a386aa250aac1d58325465a1c8b09398ad0f0dfc4a586172bc94e6695193991296185caf25399a73224f495188e72b064aacb4398f102666dfcae88e432b064aac95198f12d0e4e6449e880127620a744a153b18ea26dfc09986f911ce250c1aa803b07de69dc90b9391271e1cd43e485790e9e4ec4c9e4e439c860a744a14e438df220044a1835500760fbcdd6921727221d6439a98ab1c8563c6ac186f92d0e0e349cc893d10024a8cb0788e725561a842bc894306aa0a74c7885790d42560c37c9687273224f440092a32c1e239c9558751268614a49b1960d273224f4951960f2b064d0c9b185290ea2250c14e83550af21a84b43880111ce4aaca8296c310fe22047569363127a14a437c86132e2a6abcbac949d350e3d8cd9895409d5b3ab4cad8307032201ac49e924b2022661c76791eab2b7250c37c838b2556443ccaa8f2900624e4479192170e6a656c721560da28e3a249ee9a871d5a184cd5758f1b75a63c4b0c87592e02106420f93450062))) (q (ReplayFast.packedGroup 6 0x24f45cc893f305248b480d4e7f842a428aabdc93d0a526b8a870d4372fa64384816d183229940768c890c8a7974a64a7193caa2ff45fca2d910f29c667fc80e9bb72cd240b4abd91831cfe40cad97db2f31f13d9e7b39178ab2b5c7ca159594a54f2b24ce58b99127e474459c8b4b1dba2ae49585029989e672c5cc893f23a22ce45a58edd15724ac2d82c7f7097e223c37c97590e7d3bae7759436ab2b32ccd18959d2f365652d16c6f90fe668b48a99b0531ed3be6a558b96a0f723cc44a907aaab723e43f987670dda556c7eb97589e0b3c1477c555b8dda556a8a2c4f7228a40a2745ce8b0b953ab664e8945260e3ab4aef92a72c7a6f9a7a4d5411e923ddc79183552eae51dab42d6851e4570b6be8919aa2e7401cce28e6f1e4565be7958f55202244c4abe996e9f73252410c803b2d1e5c247dc803b052a55b41659a209f733ee4887587baf6616a43598f830d42182ca229b110a025404c69987b0ca2195c3788887121a45cc4ab58d38b52182c3579bfd31a570ae025956cb7932ce4de4550f8b521acc7c19063269650dc7a4950f1fa5634e2c698d29d2b3c9ca1b8e94b4eb69d47e9599586ca0fd4cca5c29b1b624fae13c7512fe15efe3f997bea5bb17bc96e5c25a8b67072ce5cb99127e7024ce55c23a8b62ce47d09b3723a22d2c95f9974b80f2e64e03893e9dc31aecac08ee09f5324f456594731f51708687b92e2b83f6d74b4d5c07b80e7022d4bc589352d7076a6c921d3736460c7ff50f59eee59ba7aec5f30bc94de63989378a59f3274d0d942b193a25149f192cf1eba43d2e0dd8c71e39643e49e87fb321d5f96bb38687253d634e9f798d2ab7317bcadc84af2fc938d67358e671cc61aec71a5c198d76512aa40d4810d761fdc3a888fd284267549dc8f82b82f5cc4a55893cb82b512c8c19452a0b71aac82d5c13830242e2e08c1bf3699703e2c686110d766c443fb903309664802881c58d11f21fcc737888f0df241e4ae48fe72205703630886bb36221fdc7c19200b817163483c9c012a2d7026c338b4b16724744c63981eb80f52ac5645595abbe56fcaca5c0599766fbe9679beeb80741e4e0058afa36a62bae00ce6f1fcd516ea2d96151291516ea2d949112796b064a5876720f239bcd60598f92961d74cc75a7196723e84d9f8f8934e24edaa2dc94932b604fca2d5a09929623e4d04520191f218c49005befb21a6fbadffc94b0c361dbc9055a6b9cc250dcd355bfd90d25a0adabcfd136ad6fee33f95f8b7f30dfcaf04ed99db23c8adfbc7af24bd5e2e9b9978ab7eb2504109813921716fce9559214b7e3538c8515befa5d25656bad955f2b296f5e631990137ad6fb63b1876131cd6faec14976d2ea16fa68468cbb27c656fcada990d1e7d565697190a72b293cfe6959be69fe31af47f85707b0a24bc497997071e7d439ec1490e7290d5d1ec259746b7cf614497892f31f4a5c1e9619be1a5c665fcdf09416b25b3274a438cbb32593bce7799706b7cb251cb3499ff30ca4d548355649ac924b8adf1d5df1f5b5d6c9715747b67e5d1c7d65be1a1ee34727c5cf5b1f156f7ec3e8f8ab0436e74c3e50e38aea438a78edbc133963c74c10576d9cea671cbb65bddb53e3c92d2eccb3308956769f19879236a5672c22d84530f232ecd2e592d993a64b2bf1c7f52fc5440e8818860b7b724f440098ceb7b364d4c015a57a7ea695ad92c7f336496f5e63198a92d5b313ca15525198c660b49284f4b9e9624f296bd08d34364744cba5b139dba406a76cd0111ff546a68da91a8b7031fcc49f87511e6a6e047ec92a52d3d64b6c968e6733b5521e6319486b25b32744a295b5325a676e63199daa8fb34aca0b54b18a7252c2bebd153137e3daaa58c5351ff15bce7b58fd8b24b17ecc925251989e5e8284dcc4f2035567664f98289c6b4ef479385810c9d4ace976950525663e92bcdccb32f354b26de09ba2a15f56ac85752b3aeb64b8cc9e58bd970662f4dd24f8f9f1e4acc62c92c8ae633984b98541f9cca39aca0f54839296395ca414f699cb239747b44e439b7a390adced8672c966e72cbfcd3f32fd429e69e90a6ac1b34f4b0652e39a7a65facfdcc5933f554166a29504a5e73514979516f9a8a45bac9bd93725c55e6ebcd92e2a11b423497152dfb26e4b7ac54d79b25bd4b86c9b92e0a3535e6c97052b7a56e46a2c18d83123515e86bd098a8b08b6114654540ba55648aa934d61b042a49a2d31da63127562f6c5e940aaa03182ca8058c9b192252add6c35537593e167c28e34ab6762f4ad94fb79f6e2522de8dbd11295562e6e9958aaac73e14ab1544591fa5112deadbd512954eae35793aab6076c0c4a55a7d91ea69f2beed7dd129563aec7597b4a55f4abc49e8acb28e64adacafd95f12756736ce68942a73f371c9cf58bda91262f2c15d2d325dd5316c259b3525dd6c5e9b99b16ab472e0cad194c53055645e3a89728a40f2244d2f50afa15e3c8a99ac4b70e695a9e89b88d5250d42764a588cb11da47fabbfceab2efd4e5e65386a7272d588e4a5876d10424242d04c94b0c2268227a5c4b91e955b464a588db0c223fb292fd25f24c55e76bce96d0a84b1c4c98b4ec18ee21d9c7da51c78bda17c48e35489a9126e2a9c8d3911d8248aa8a8c8912e5d3c5e6598f16ae8f5d1c7c455ff927a42d4aff823522a2) (q (ReplayFast.packedGroup 6 0x2524d1b88031ed65aacc9d5263a4c63e8c92f4ec1ae1624fc7608948a7a340d49e84ec18df2252c47a888f06a2250c14e8ec129166e4c8299a0b27ea40444a393272a425d347ac80312d7e16a435097cd1fb23c9c86e97d1098212fc84f893d013e026c94a8fbb296d5c2eb85894b27963e62c7ed8fd129551564a58949239a0a9c0c69bd506fe515421c941527a62552a0ad41512914f2e659970b129625240a381451fb6516c2d6893f031a4f2c6958bc516966cec59c8fa123a26c54a70984b32862e644a18c4f23726daccca989b29ce24f456489471a361fdcce5857921ee6744959893f12924f2cb85894b028e05147ed8943031a0a9c1aa834506ce47349ce9c2f3422443c715894b20c2072c7ff52b3928a32748da8751318a42349f197f125d24bb4a828fa5327a4b8cbad990d19766c4c44784bf22a62ae49588adf15ba63347ff85591fa2460cd809284a7975c2c4a593cb1f316fe6dfc8948a79725249e5829d12854f2eb85894b1292051c0a293cb178a24fc4a49b3b16723e84a2d8b4b23a26c54a7092b3128a46d464e8cb32e16252c0a381451fb6593ce038943189e0d54ba3834527c6537c95989450ea22f1449f894936762ce47d0945b16964744d8a994329c2612c97791b5193a518c0a3970b129606340a286f91a563f6c44785ad18c643dc2bc9c232c8a50acb8b893f28b6252c0c6939d3676474459c9829245a4da41b89b81043656ec8a0845b27c25892b8bccbb321a3d3c97695051f4a64f4971975b1a365c5cd4c99072549537e4a3844137a94f2edca8942a45b2f145a58ab924594ace4a4893f2e16252c95982ad36be4f2c49e52b392922f1449f9b3b28b6701cb8592b328b624fc4a5818d0b5a051c0a28fdb111e5f9c4a385792ce61be4b22947110063e24ce594df15962b24c8884bf28861f4c77292a52c494ace4a5818d0b5a051c0a28fdb111e5f9c4a385792ce61be4b22940728e2200c4a18c4f2566327c3a88fd91ff24a948088f552c494ace4a4893f2e16252c0c697e7128e516ca039b3b0b5a223c2bc86f92c8a476c6598bc516962ce47d091d1362a5384c25994325de6f5c87b8d1b1a56701cba392b318c650ac49f894b031a60a4acd914b20c260147ff845b35f94ace9f18cbb25d2643495956458bde12dcb2298f736b23a2a7b3c94312926e64af0570b927e5c2c10a90a2b5f705140a394ef28864c6ab85c93f129205140a385ad2e16250cc4d9a371f7a1dc44018945111e6e4c3d787ab286e5914d7d570bae1652ac49f570b928624fcb858f67128e58f449f9995127e58f4803893d1ece251cabc9a9b104e39bcb425a9b978a516c5a5893f12926cec59c8fa123a26c54a70984b1592672c62799d12c7a46e4803893d1ece251cabc88db35363274c628cb3328658748da92df07ca0a9cc6896c50b5a34ac68e88f50ece5ce4dff8e7930861f64484890f254e60a465d9bef3102456c7c198f90d5a4072b85c215214566564a48145028e0d54153818d06fe4734cca970b1fb64e741fc834528aa41f2d4dc94906aa05140a385ad07ca1fdc15388f50ece09a4ba68fbb37625d5c1629bf335364854dff8e7933e26e643ec8e2b28ee3b62abcc949028a051c1f28355054e2514abc974d37624e74162818b373248527b3c8f5127e235c40c99f12c6220643b388f5127a24fcb1e894906aa5ce40a281470b5a235ccf8939d0fee0a9cd9d8f6707ca55e4a0c912906fe3f6cb7683449ecf20643b388f5127a24fcb1e894906aa5ce40a281470b5a235ccf89b3b0af21fdc15390071ece20643b388f5127a516c49f963d12920d54b9c8145028e16b446b99f1273a1fdc15390071f766ec41b3836b25ae5064a1b9755385e68448878f5520223fd47fc8ffb0efe5a14aa584b9349e212c2f152d7ac7a25240a282a7028e6ec41b583671f7620643b388f5127a516c49f83552e7216b446b99f1273a1fdc8038c9f25ae70bcd08910f082a3cac0368f5524a6688c8088f771ff23fec3cd95d12a823c8c422884b34d6437296bd45b169624fc4a49b3b16723e848e89b152c7a0d546598c4f178a650ca70984b1592672cb0e98c725ae67448dc98c5028a0a9c0a39bb106d6346c40c876711ea24f4b9c85ad1a56235ccf890f7200e6ffcd2c87d937ce235c3b3881911ea516c5a5893f12926cec59c8fa123a26c54b1e8cb3178a650ca70984b1592672cb0e98c725ae67448dc98c5028a0a9c0a39bb106d6346c49e97391a5667c49ce90f72d86675cbd79bef319a2ae465d902924596f9ea7c9843205260a4df38cbb05c60b94df7958334aa47d48c18f829ecf2514a0c94372eaa3f6c1a28f672d865bb48878f2b2c56516c25c8fd323066d64a6896a11ce24d2c7a4562b9e463fec808806b24953d9e7b3962b36ea3954d9751299032235c3fb8949054e23d43b3900722526ffc3ec99a131f25a14a10947720e65d5c1cd9214aaf325241f28145028e0d5415389452af209a4ba68fbb3762623417082c506d6255490a844935b55bb6a2d943706aa25241539215111e0b14be9921723063d64dac94d0b423252490a9a1107f24fccb768954b85f0f24d089122b7cf466c90b8f771eb251dcb955755a2526ffc3ec99a131f25d549a596c31e9158f649f90072c7a52ac49e563db64a6444389941ca2f33eeccd7522d9592) (ReplayFast.packedGroup 6 0x1f3c3ee9bbb2d36621cadc8f22aa172524e1292fb2e1618442c682a7128e235c40c950b0af26824d3d894336d66d04e158307060a5a643e59c1722fd39fe73f970b28b624f4b9894910c226c4435d8949384a4bec47e858d054e703cb85945b2e62524435d8949384a4bec47e85ad028e0514e068f8330e27072e07d0bf381e40cc25997cf240225144019970b83b5f3c4a24e7f927a5c2cb989c2525f623f44a388192e723c9ca2d970b29221aec7c185a90b5a39fa7d7d89b128538d647c86110a0238d2820d3f7208148467ee8942b84b250ce12888f2e1616349088949201e3ebae12d70b31b6251ac6fc5790d42637a908d45b2e16223c2c69211129223f437c9c250c161abc2d49bb327de6b5c7349827383a251cdf69c2524222524b85945b0d5e66ec26089432ada6ecc44785a927de23f4305858d35ae0514dca94d931a6425adf6d5e11285707644798d2b84b70944a2921112863e64b85945b129216b40a38145383a6e52e12c6f92e1623f444792111292250c14e8fab20f26c94e1285ad0b4e6fe4abe9759128e6ff4dd55c25ae1625244a18fab384a636c84b53eb927a12fcc8787cd27d54846a2d8b4b16723e848e89b1530fa5c2c9088acb318e60c4def91b7127a6fb4d99994525a64bbca8885a90d5e66ec25e888f27de252cb3e9bb318c654049738e692f96556c68e909919b64ef46268ab9255e34acaca56018fda5802df6d45b2e16544435799bb097a252cb3e9bed129205140a38ff11f7a250adf6c94537da236c70699210d1e621c7f35b33b6667022957d2af127a5c8cd998fa8aa235444a0489430df25c2ca2d858d0b5a57244a48145028e223c4a588f70c22626cd1b8fbd0ee2200c4a293cf1fae5b9cc8a9152aa23250c9ded70b0b1a252c4a4829d2646545aa04d4092e16252c803888f0b1a23dc30890790df21fccaad97591d0a4ef410a9510a813252cb8588f70c223fc44a288db38063faae0bc94511b623dc3088655382e502493e4ff1a8b65c2c2c6888f0b5a416c4a48145028e252c7f8900706a23eec4a588f70c2241e4d6086f934661d9ce01975912122184cef873d1fde3c1277ccbc51f123be4e0455e192920a74af05b558ee24f1ab85c9432e16516cdaa8ec11f925c344a482a7127e063410c8139041e460cba1893d06aa5c247d7803b07de4aac7dc9b7f128e251447385a92a823e0c90b9199058a645a7e4c94328b65c2c44789491d8224fcdaa97432dde3eac7e48944b6ab250cdaa89451292510c153945b2e1616a449f8ec1031a64eccf9837f2bc26fec3a88147028a66747ed893d353254c2c9dc35536aa251449f8ec11292510c8e682a732765c2c35085a9031a251c2bc88e72bc624f4dc2823936d670ac1838305333a443ca71929533fe3edcd56821136ee59c41fc8f7729d60b7cbc88fb1294a68747aa55318d663e0cbeb95309eab043ca9755e386aa0a9ca2d90e12bc63d52870c9470d4216a473390e09eab583c2d486b31f06251c4738579054e3f647aa8309060e0c14a108ff929c613dc7938fd1296a213cdf24f55a7761d44bf894211e4e23fc7e89284b6ab250ca21970b1d8224fc0c68949054e0beca38989706a26d54d5982d905a20b5c808956d1eaa443c99d9a4ab6af16a43598f83128e15e435087512fe24384a109b571e4d43867359a0f2fae543c9559854a887250c4a48ec1327624fc0c6829d28860dfcaf08147028a3f6cc4954439d822524b85993b288625147e4893f128e4384473857920c61be444786a10b5206349a19b250ea25914aae97151e4608548ef8f2b335a4ed42759295028e4d2c8088fcd1fb65894afe96dea1c3626c183830533313f264a4829d28b6223cb8585a9127e3b040c6893d2dde1acc40097d7305e3e0cc4d9bfb0612251cb59857911ce1be47ec88ff109e3f24c5590e11ff1510e4a1893f2fce251c2bc945b20c6063417d98fd111e16a414e8fab28e2200cb7794430df24d441b896c72c8a501cabe93a325560e2c887964d29c64774ab6803111fe084426080b92d3e448c39a915d2ac95bbe2d4893d2dde14a438a87130fb253cac9dc943129264ec153970b0d4216a4760835525f623d4cd782a71f566d54dde59af928a66bcdfc9323128e550c2bc9b97310668dcb3499ff127a200cbc795eaa41f16a4359920eb35f051c0a28fdb335d64ee4a1888f1d825c2c49f894906aa0a74c9d829d06aa516c4479a910c2e16a40c697531f5624549c186f9204e591447a9699128e0dfc1f282692e9e5e8cd16593b928a1d54c9d837f2bc20f94dfd8147028a3f6c1a28803204e6e4c47a86f92d3245cc3d58f2b29c6097c91b921b31ae6362c9dc75511b6516cb8586170b52251c47a86f92d32542c33f993aa16724f435990b2b35f6dacdde9b94b7f72524dfc8147028a6e52760cec12e16252c30b9bfb335e4014da08942b35f24fcdfd82391d820db44a5970b12920a9c4a297ed32e266bca219a510ece5a9417c94e33512392adfdc9491d820a9c4a5970b28b624f4dfd87552fd16fee4a48ec1054e252cb85893d2d4a251472193c72a060be4d0594e31ece251abf4c94b11b616a43598f832d4a185cb0788f52d3a3f9c25c8fd30bd63f64a1097cf100613b4bf44ec192963b044a288db2e16185ca2d875511ea1be4802994937f61a344a1993b911e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a849a198b120c6239c4479b250df23c8cb8a978709d64a4c7e6918302f240449109b292275497e4a3934325f2250483189430ea26c943f983551e4613ac949829d0df2250c1f7803b128e239c447921724be5afc3ca8fd90b0667a2cc7d31125f2250448a86a1331d44be4a48943225e4be44a082952fbe48f401d9a21128e0b9c8319529127a4a6430a9b04a53354a449e92f912824a6435986a136e14a664a1912f2fbe0a5401d9a2125f225041f785b7059a489aa94d12f12860a54bef93112a520c4c12e92f91282595c350975312964a6499895ecafbf250c897829526224be44a0995b0d425d4c4a597df127a6de4bb3971d0fee6d5abefd12f36d6250aba9c941122a663a897c94926224be44a0912f122a5c744a393432ea66c94b8a5753a5f22504988912f122a5c744a589432ea6251c9c986a10b526dc48c1934320c6239c4a5888f0d421be4d928f2320ce05e4275929311fe3f3480897df2d8144be97c89410d424c44cc7912f25f2250498885a920c64d0caae9b2532cd44bebf38946b31f250430b92c1331d4c464a4894512863ed497c8941128625141af9311052a44bc4a597530d4216a4b8e894720c637dc1f795291eee0974cfe92ab071a564c49e852936f21854d7059fda5f22504cad894720c616a44a59ab733fa59c4b7b85bd1e564a647fb893d0d6614a43fb8f830bc212e4abe93552f0e1bdcb264df7a5f225044a1894506be4c4414a912f2e3a251c4a58df72432250cdb59310a4334be44a086a1127a6de430a85a930024aac8318943052a0d7c3ec87d53302486497c89410d4224f4dbc86152ece16a4c00890d2f661fdc294906312865d4c1af996f1c5623fc8089139226241c484a9af12e563bec75794371eee3c7c2e593952ead48668878f2900625cac7bb957724320f24163923e9bef4be44a08943128a0d7c9888295225e252c2229282a25f25144a18617122a5a643b3894704d20f94a5d912f1bed4c464a4894326223ed44a25311a6221f6497c8941262224544a289cb12965c744a396ef12860a743f986f925f225044478733128e0d7c2d486a10af258442e791f125f2250437c888f2c221fcc39985d7128e3a14d9290632afa3ddcc3499ad2696609cb6f9586a3e346ac8f885cb21da4902988c949128a250c7da8943262225141af99c9129601dcc7a5311928a67244a396ef1296250c14e92f91282418c44785a90d424c44ba991d90df21f5c295955d355e4e342e791ab23e2172c8769b82b0d36c949aa8f0eaddf4be44a0995b20c61854bac97671296250c14e888f06be5bbc94c83450df2200cc3487332afa5c5426093a3271a443cabb8031079248face4c94533923ed44a159c9b392250c4a2826925f22504447904d23563d642d486a12a3e5f343ed87d127a1672697c89410c2e67244a34e35b05a6ff6d8997fd3051554e2609552ae1724f425991ed0ab264fabbec94306aa00ec149977cb84b24f43599780b083250c1f99840af7b0844bde53d18df21ccc25e900711ea4f42a6cd4d906aa5d9419e830910065b5adaac76736a952b640187f3346d3efe4a28fd90f963efcd7a84ed29594be697c8949384a0a9cb859bfd128e38d44a58f57129238d44a592f92e166ff44a3837f028e05147ed992a9eaf6fe44a14e359c6a24f44a49c251eae051c0a2945b333a250aa2dd70b0c22709471a893d06da4be4a2d968312920a9c2d68147028a45e44a2969d042a2104ac0915323061abc26091f5363e4e127abd45b200e5c2c3089c251c6a24f41b692f937fa251c2f588fd0b1a252415390bf1eae38d48ef893c9eaf3d5c9c284ff0982413c2d585e29c6b4be4b859bfd128e17ac3298949384a0a9c35d9491288a38d4d88894b0302183c1bf91cd273a50548459455060e0c147db94e31eda704c9dc93f333aa5bfa97cdc2525f239fc4a58949054e59a4b869bf912855c36e128e7f12964be44a48147028a66744a158d3b38e3a0cc9e915b25c564aec95894aacd32524e1282a72e16516c4a3894336d670accce9479028a59a4c698f98a5f339fc4a5970b384a4be4b8698db128d4be673f894b384a2524a2d893d2922473497c82a72e16573c1bf8ed7282a422c4a294812dfe4fcca8090eb041e08c4a1e55cf929239fc49e9c2512964be4ae795e31cfe252ca2d893d25f22524ae79bb7128e15e4a489c25239a5c2c28086bb11fa16341538351312e0becc7e8345336261eccea8367206e428c0e781cd27e669b497f83f925565894b9795cd1e525194bf99ad6abc725144a195e31f315406a2d970b2922252473f894b06fe3b5c4a2948125f21aece1282a70b5a051c0a28f831fb6515419c939d100654043788e3cab9f251cb85945b127a1aec73f894b1292709415385ad028e0514ae78f831fb6484449e86bb11fa0d44c4b99b133aa51bc7a5902ea4232514a4092109cff2524e1282a72e16184473f950b28fe4ea4d04970d2eee5b9cadc5a09ae162524e1293a925f6251cd0497433851542ee128e7f12920a9ca859887382e6fe44a15c179292709415398872e161844e0b969d2646250ae0bc949384a39fc153970b128a702ca7255b9a2f22512c43ce7f384a25240a38145128666744a49c25054e39fc0a2814722f22514b8586112d3a209cb68950b25f623f446d99a328b616b48039b4107ca) (ReplayFast.packedGroup 6 0x3e848e89b1529c2612ca73893f052a6fe48c68945193a46d4d0d946327c64ba497c894132b61a844a18fd1127a620c4a3931112920f941bf912f052a6fe48c689452ea646d464e8d2b329a34746278b4b377e3ecc98889431fa224f4c41833525f22504cad86a12ea6224468e89470b52313c5a58e61350259dc97695051f4a64f4971975b363a680cd894fb3a2b64bb4a828fa5327a4b8cbad9b1d34066c4ad40ce651cc224f4065968b2126460cd40518da31a38047d958d5927e6354a7a969905f64c42b4cc94511ce4c443ac92f91282656c359894906fe250c1f296990af21a842d48fd1052a65344488f832fae3f6493184ed241e3a54c3088ff0dbe0b9c860919b2c86387c1d294c9265d53d698889431fa224f4c41894931aa0dfc49f9699052a65341fc83fd066a0b6c849980502f25fe4a7a58d5a5f22504cad98d50d66346cb4c8cb3189e250ca098bc316962ce47d091d1362a5384c2594e70d4216a44a48fd1052a4c44aaf8759236a239c17d8c9d28c643dc8708f831a563efc97c894132b616a43598f831fb2239c35098832a261fdcbf197f1212a2434a108e950a7a23bc36f8fd320b21f84d7a4fbf9592672cd0d93e325d24bb4a828fa5327a4b8cbad95df19b63efca89555fa6220bec4a258d5a5f22f0c4a0995b16962ce47d091d1362a5384c258c4f1596672cce889431fa224f4c418d1b2d3232cca0994e7237263548da92df2abe0bec988555f993a686c9f192e921ee34ac97695051f4a64f4971975b363a680cd8958d5a6220bec4a25699a5f2250430b86a12d3224f4d489af6ad333f444a192f912825a64c414fd192924c444a192f91282656c18482fb128a16a4350888f1fa26eccc6a9b5d1fb239cc37c90ba9fa3250c4a492f91282656c9888fd11c7e557c4a3888f16962ce47d091d1362a34742d482fb128a46d464e8cb30612336ca098c4f178624fca70984b29ce518cadf97152622109420e92f91282250c4a486a10b520c24a56894135224b048299043116240448c199b6ae2b5c5435996d52d565acc47f90bcae2b2d2c59c8fa123a26c54a70984b18c6313c56599cb28566cfc9f195df2e2a56d465d98291a56671c741975b22b63d8ccc74e3f860a0c1c17d894912860a741aa803b07de46acd9e95093672485c7bf8e3f04e268dc8b68e4934d1557e98882fb128a239c184894912864be44a0995b0b521a84aaf86af3766637cc6a8e732dae3c9ca1b9a74aabf4be44a0995b16962ce47d091d1362a16a49888fd105f625148da8c9d19660c244a4894319b6318ca098c4f178624fc5cc94e13096539ca31955f21ee223c78d9975303e6f0c9f195df1e9e64b44a1894925f22504988888f127e1a842d48309083a1094d4888192086460ca569053229a3dd2c96cab9325a1accb6a96ab2d6623fc85e592da5f22504cad91d116722d2c5e1893d159651cc6278943256264b4b0f95051f4a64f49718d2b30a13c6e59c8b4b257d557e9888fd119660bec4a291b5193a313c97c89411286504c5e1995b16962ce47d091d1362a5384c2594e728c616a4473830912920a7466d8d1b2b7e557c988842525f2250430b893f0d4216a417d8945061225244a194ad111e1be4b5c9a911e36414c40c9b931216410c3d491830d4e41fcc42555faabe1acc400888f0df243847c1982f31564ebcddc884f2969557e5a58b391f424744d8a94e130962b2cce59b3f27c6577c87b955f2a0a3e94c9e92e31a565d6a7e8d2f927263f444a193113162251ca84c94906fe5bf4af04fd1b1623f44a8489492cb6497ad8ed90d196632eac29cf5b173224fc627894329c24edca62974730a562c697c894132b6223ca849b25316212fcd8e9bd8b163542462792f91282250ca098bc332b62d2c59c8fa123a26c54a70984b29ce318cb8f8fd1193a2b2cce59b3f285646a48da98b11a3a1a84ba98cb327c64ba4d0189471a3a32746318c4f196634ac80d8cbb321a5c54bad8f9125e24c14a8297f531a63e92c58d2f92a1262c449f5853ad0e4f8cc29550fa5d232ec8e1d2ed321a470a7e8c2fb2621542698882fb1289447e4a4838d223d5f8e48997e2b003250448a8f18a6234c444a1829d1291614eadf95df25274bb48e1d75b331f5414cc75417b0a2505a988c94326220d5419d5417a5c6505c8b791c2a6234be49889393127d470e69d91c31f494c464a4894326220a741aa833aa6234c444a4512fa5424032cc7d2e3327a3e92988c94325f22504cad9311331e0a543a8912f07ca4a4c49e985312960dfc4a085290d6616a43509af71f063f8490a97f130025f3ac29c9412c1e14a43a88617122a236cc299508a527250cdb5998eb00322447359bb8a0c74be44a0960f26864ddc97c89412c1e1fdc294995b20c6250c44786f926865d6425f9bd92f0f0d54d15512fa6224be44a089471d3e239c3a88943331e0a54897995b0d4215e4bc3893d0a521fdcd7b980100760fbc94992ab1fa2543c2769bf6b00325042d4893d0d663e0cc00894711ce1d448708fbea52716a43598f83356e3f847b59420af0f250cdb5998eae2b52747b195051f4a64f4cbf8d2b282d663ecc7971512960dfc2209282acb7250c01d934325f225048319b2506aa3c8c795829d06fe250cb2d96f6abaf16d4aeb5715b31e252c97c9311128e62c62bc93931282)) (q (ReplayFast.packedGroup 6 0x4fca478e651cc60854bdc893d096a2004cc3966b2c124d9c4a25a9f92766a7cbdc893d1f06588649d97b92c4224f2892d2e5128558868c186b31ffd49369a594371e4e160c92657b992765ee44a44ea9af72252293dd27b127e645c27c8ea8af73250c14e97b906aa0d14de79b6b2c4244944a38181042a6a7cba1912531b6251aba1c93f29566264ba199991e5e0e2cd698f93274a200c37c9b252d2647dc94288ff2f2667a49fa8fc1202250dcdcd95fd0cd6068c7e194d0b53f16b42d48f98a24b5ee497c8181042a4494d4f9b87303a24fc4a4962106fe4c6cc49968111f253644a183e533f2632aa6cd44b376616b47cc5125a24a24fc4a4962129b23e642d6968128965ee40c0837f312623e44a198cbb4526f3c4479b5d2f7d5366892893f2f7206044a4837f312623e4b1096810c42250cd14829d0b52536444794b928223cea892c94912860d5497c84411d3a5ee4c4c91df053a66640a3910f07ca4492bdcc305060e5ee4a718948a187251c7088103246937b63f986f92aaa4fd46f64e478d5e512c47c93ce9c83224485557b9af72252414e8942af73477c49f98db128e6fe44a153358f563f643c887932d524cd29b3d3672f71386670c8e411c8e2552824c94b11f26562b56c94b0eea18ac90257738a5247d2bcfd8c52f3e5dccb5657eba9ca24fa784d43b33fd539610a9295127a05149a791832c2a05f4b18894b1e5a2064a7286850d1e435cb2a54e5929605140be9631127a41bc40c84bf29ca200447a9b5f0df26d543d290911e123bec46885a92fd553960a2817d29ca58c2a02d9b92989539674f8944b2e324ec357862111f20a9ccb894e525f6200c49e8501280a44c43478521209140fe7c1903f36214136b0d9598b2b7656c49d59ef88aa67bcd005c1b9f2a2d2c8e89c1ab52b6a544a05a39928a0984dd0580f9e4651bcc074fd1922a5172db2c17d2dc549d6444887f24e96e662d49b5ca5932e0cb2592eb30ce66e45a58b3923a2631c9645545855e0504a3051c5a3a23c72d05cf9f276e607c5c19a0b257d3e9e7d392d1236e2e0c97554fdb27e53f48e258a3a2c22d2aa7bcf7723553bee3f88efb29ed600e03880cb24d95a5e1a8926cae6724f4a399733159662f4cf09a0bb2b62d2a70bd1830d5e47d2dc8c441372138467088e16af1b25141a8916a9c5f5cfc717978cb2b74be4cad8940a727067ca97590386fe624abd0d35f1fb56f562209bd4b2ff3f9c8485689ae066ea4b44550fb052543a949d5df284f251c68d9427252551f6a3e997eacb3250435785a91e314226844822100ee1114b2c57fdb05a5ff28e1d2e923855ff6d1897fd2f415966b2c80f932063a32de4cb4b37915116b7e944e9d0324f42598e8123d93ece4a489432dee387c9c55311a6223ecc4a58771128651149c99a0b200b25241f2829525f225044a5861732b64014b4e88f536824aacb4b8827105224f4b0586b32caa600cdb6986535aa3a04c515a0ba6223ecc4a5877125f22504d058946a7274be44a09445128a4e4c350894306be252414a93111f66252c3b88617341623d480395452e6e6e6449e9b6535ee209cb2a55459282252c30b89152a8a3f44d1c5393a6223ecc4a5877125f22504d058946a88b250ca22803b12920a749c9835526ba6734826894526223ecc4a5877125f2250430b995b111e52b4861891112165a74dc986f926461eac3d487ad0f5e5afc9b98f271e56632c9068fe6a18751149c9904d128a4c447d9894b0ee24be4cc88940a09b250c01d904d129151164a1894926223ecc4a5877125f2250430b995b0b521a84a2290c311f26eccd3f8e7326d5430ea2292f91282656c2d493111f66252c3b8888f21861acc96e96d511ea5aca861d0c31a3a32cc62792f91282250ca098bc332b62d2c59c8fa123a26c54a70984b29ce51148da999f193a518cba98cdb2b7e3ecc4a588db0b52318c98887710c2e252456599cb295a50acd0d93e32bbe6e4cca48f3f0f561eb43d78911121656d4dcd939719755d4e97c89410d423eccba9894ab33f5114861939326220c44dccc94912860f94de38269053a0bf47dd9b99333e3d9aa22c94312924e4c1f28945378e430c988829d05fa3eecdcc8f671c02464a861d2f912824c447d9894b0ee2682a9c9d2f912823ecc988894b0ee2682c4a34fd18a56547a7d9d2f91282656c7d986af0c16250c4a48fd126221a849c990c3310639cc18482fb127a25142d486af11fa51147c1969a9f674c447d998d52a12250ac6ac94731aa250c4a48fb307de3f4414a93112c1e418c9888fd11f66250c4a4829500762514181830134420b34d9c560f9286252414a83ef00760d541838305242e6ce48c6c2c5346d63564a48fb31fa224f4b2b8943052a447ccce4fb3a5f22504cad8fb30d66635468e89471966313c4a1941317862d2c59c8fa123a26c54a70984b29ce16a44a48fd1052a4c44dfc994d1a5622447c197d723b6463464e94632c1e336cc4196c52b7e2b248ad92ed3396686c9f195df2eb64b8c8b78fa5327a6a44de9560f928a3f644a0960f0eb225241bf86a12a266de43fb97f12ece184ca108f2711fe3f2c3e590c11dd26c128c6c94706fe250c1f29bc723193ece98889431fa224f4c4192f91282656c5e18acb33962524c6a912f128e0dfc1f28d1d1966313ca098b4b1672) (q (ReplayFast.packedGroup 6 0x44dcc92843d086e250c49d807104420a741aa803b015e037406d8ef2b42b685495653f983c601c449e824300fe4fe43d890bb224164964a589152b87570c4a557a1b2b608844a599052bda443cbd05905929601ac1839979035e06fc89a5499928600ecd9e931104420fbcb0a813302aa4caca4c81793546252abc3db3d1275554ea058edaa7af251c1f38105371a500a73cc93b3212251c955837f239e252c0bb891511ea1d9c73c9bc4a8db251c1f3810504420a9c950946d27ae00bc49e81550b52519c35995529d2724f456594732911530e4a182952985441e40199298a023f64aea516ba37e06a489b976723f942260c0894b2ece05cc84498c09c5b38b48b55baf9196252aa60c94306aa3c84a6080312365422647c893eb6cb08544a29b652cd940ee3aa96b2aed31d9c4a555c38ece6962db2c07736c93b467689190b6e723f43a887f7324e6dccbf897d31f063c44c2a94211e1658e2871c5ad0b5242e2788c58d2fa63e0c7888887108a438ca1056b5a8965ad4bdf5451970667ecc6d984e9b8b24ec6e08dc52c8e252c88794511282697c44889cb12262434797894307de570c9ba9769207605e484489450ea20b343f986f91dbe6ebc7bb8e1f20ea3e4c47f92a52f2664a488396c10f563a4c2c185891e4e3c8cbac84b72f0d6ebe1698dc71b823714dd7503b9296570cc6d893eaed3252c18287f31b8237144a5910f2ed20fbc9ba95c30076697c4488f2f20ea23fcda7875132520d5490b903b254a1be4b6096bf320940ee3a887f3127e1abcaeb95ab28224ebc25b903b0bc26494c8c503b8d5e13fc81d85dcb25323fc4a587af27666462a87d3e32856543aa28d64733ee252ab23c93b122a250409c9647127e24544a088f928a2251cc94894513f25be4bf29448b25324544a09451128e04e46e38dc133ee591c1a88fbb2fca24fc47c992925563884d748feab25324544a08dc71b8a64a44a1545187025142af7d5ef2ee64954a375acda0f216142c59acca32b22448ca54dba21e536a90ed21d3735410649f87670a024102af7c52925216a76447893d097e1accd4e9bb8a9a74e348b555ada4a63774ad694d2b75f6ebcaf75743842a491adcfc93d0966661c9e6c559293d622649e8501311256ac9e653bb86121d449dd5b21927e397cd90566b8f521fbc7fc5a9fb53e2522b1ac501324e58d43d05357a6ae59aa6fcda9f129167de4a49a9f92764be40c08215353e251417d844506a262ec03b99f72c125e346fc9b9ea66f251cc3a9073266d4d9e49e893f0a0244c4ccd57b98bd63f4ad4fda9f12765ee449e9367097e5d0ca07830506120c1ca7188011f32223cd3e86f928423af4ac2540fa6ce223cba1837f0302624ca0788ff0eaa5ee449e84bf353e5884a2b96b2ae87251cba194dd2f7224f48329367097e5884d204dffa556223cbc75065af7224f440084bf353e588449d92f9030208547ec9065202213dccbc8f271e6e1b7c6ff893b0ea2626c4a14dffa54a4dec8de97051bba49b487f98bb22ce06cc8608dff1c0e4c6c792833b01be1f348f15065927641943a8989b12854196bdc893d097e2004b1091e7353e3f6449d92a526f64194793966b2c124fac7d754ddb1b624faba1d7432f7224f4400894726ce12fcd4f96211276060410a830506120c1ca718f9929ba4eb41848947353e5ee449e8ecb11fe5acc44786f931d13b2e4a397b9127a24ec10a8181353e4d9cba18307060a538ca6e8ecb060e0c14a7183092f7224f44009367097e588449d92f90302085479b86df2dae6cc43d59011254a601c8de83071bba43fc91181b30b1e37fc98d8e4120653b2e7cc83092c423b2c8de893a9d973b2ca71893d1002251c25f8fd9359e538c49e913736be3aead67d28711aa3aecac893172d2a6b3a765cecb2d4e3a9a9d6c93f0a024eb4b6b93cd0d166afc89b90871fb246f4a1d8ea6a10f24fc2c090871d92179a753c93d1002251c25f8ebb1e4e62aca1c8ea11d4e13dc4a186f324ce19cc3458f092caa59ac2b79b77293d3b2edaf893c9d7724f44008947097e3904b6a8ebb2d2a67fc36d8ecab00f5c1489b9783250d5376183830910024aac1c6947908324c6c9cd888f0df25e3cc558fd91e4e53743d18f370b1e250c8b38355300e00c46ed90feae875ee449e8801128e4d9c25f96211276060410a9743127e3ffc1828309060e538c7cc86830d0a47b48f5901136de51e420c888f21665dfc79b894321fe0d540189380b6df5ee449e9367097e5884400893b25f23e6434291eb20223a848f68683127e6a7c0c08215359e3f64b598f27254a22bc79b86df36de44dc8de9705231e377406f90ff1e4a488c70381b29fff3ffc7f091250d064d9cd4f893b2f7224f444796d52d664e947d751259ffe3f84bdc893d26ce6a7c49d8f99028a051c2d6888f2c0e4e948925acf911e5b52dd4c89130aa697cd074fffae8624fcbdc893d1002251c25f9a9f2c4224ec97c8181042a4aac1c5888f2f1e3ffcd4f92ab26ce223cbc78fd90df25ee449e8801097e588449d8181042a1a0c3429bdb23d61b7c4338f7d20225e5cdd49acf128663b4cbc962526f600c49564fff9f323ffca71806b287e65e4a5a90111e4e479c2a992a324d95d0ec6d8946a6cf24ecbdc893d2c2a57cc49f5a73a91269cc25f9a2eb53f24ecd4f9615127e) (ReplayFast.packedGroup 6 0x1abc7f0894b33ee5984cce893f1cb6395c857944eb33b55748bd8dc52dee250ab2ed705289e24ec89b8fe1129667dc7d890112cc216b409d96fd32f24dcc8878f2f1b8a4a0c6f7893f2cba543429590afa6aa42baa27c93b1fc2252c98889473722513cce69372a89f3f844a589472cc2513ab82cfe112965984b828947289e5c1449d8fe112964c444a39b91339a4dcab82c93b36fe3f844a582211d323ec4b308943367a0fbc1aa803b2d4664fc90b8fcf2e0a595cdb5999d2dfa3822b82d31104425c14c6d87c9127e52840bc911aae0b1fcc76997051d4a1e4cce94fe19fc2251cbba9a151d3d64fec9f8942a75304141109b4721fe45aab57c1e300e245aa8bcc221128600ecb518de49fc30f9cd0a8e992cc23f848bc893b122a6854c4c83e72cc223d4b5788f52eea685474f8e9907ce59849d456afb64a223c8d599cd1eee4dccb57940b2d593f8649f86af122a23e4cac86211fc145e6d0a977522f26854bba89151d32664449d810507ce0884d0a9775122a3a647d890112cc25e0c6f48f192aa64aac71291cf20924dcc01794672f2a42fc0aa84c10b5217cc2f185e10b1e460c90f88ff350a3b6cbc39162aaa724ecb3083331e323eca8bcce9f128d4ea69d491792aa6455a78cc93b2cc23a64bba9a15066637a4110817700d66d1cd9e97609bd304141f38915127e188447c995923fa4aac89b976b1c3e37a41f392ab26e648aa6f4cde91ced6856d0a8421060e0ccc49d96611f656856cfb89152cc268544a383e706fe4dd478c9a15128e0dfc49d93111c5e11041108179204a3a748b18fcf006a491278cc93f0d5e3c62d0ada1512763ec480899792eea61dcb30894734760f9c1bf93732455685649d82212eea245474c8fb12cc22354dbf9a151d4a1e4c3d887912d723a5c3108629117224fc81295a72b825d64d83894320aa1f7c9df8edead732454b5c5775922a24ec4a2977533ee4c4417d9a3f127e1884a86901eaeeb5dd474c891511f2700ccac5775927e24ec4a28351044201dcbba9803127608841a88077368e3a64bbb958aaeeb5dd49398946ab1724ec11089472f0e68ecac58f24aeef185c48a88d732913a663b38e992ece1dac4a597770ea2251484298e2aeef1dac49d9777262224fc3a89a3e9d3324ecbbb8fb11d321d9c4a5931133ee1dac3a88765347e4ddc49f86af23595dde3b39777127a1acc3ea87d7129667dc98791a12af95dde49d876726225ddc30e893f1de61d444a25777aafa24ec7d88e990ece5d9c49e87d30ed639647949a6f1eb25ddc4a58351088a4cb4af657778ea22512779cef31295562e9b0912b2b154e9e08298389f633ec44a5876711ea55528abc93b0c2e0884bb389472f0e5b148b151799276252c9d486172ece595c47a89152cc204d48bc894522ae251cbc396c512760884bb0806b339a4dca9d4c93b2cae0db44a588f50ece2454b3096e523fa6c349558829104e4ea489b894734be4e9cbbb955d07ce16a41fc83fd22f24df4c47919f128a460cddf95f92f4e5a2cbfd93d7280643fc8b18f25314e385489583bd1e72387cb2f4fe1a816520c413955d26f93ec67d88fe131b6251a7f0cfe10b5a3ec435799f7300259847f0893b26226e449b98dc51e5e0dfcb7e8fb10d5e624cdea90752ece23fc9be991b234d3f86b308fe131b63ec27f0d44f128d38267048e8c9f633ec4d595b498276519a7d8cfb1127624fc0bc9b4911fe59847f0813b005e48fcbca80bb017a6cf48804fe1927623fccfb98fb1fc223fc49d96611b8623d483a83331f653f867ed90751fc22454d544fb1b692598449e8fb1127a24ec49f8179369223fcd9696610fe664741bf98fb128e00bcc7686f9111e3fe46ff89451fb2250cb5f83ef06aa485ac8edb492cc2250c1f7991d24553ec649d893f2cae63ec0bc822112860fbc1aa803b333a647490b96a32ef63ec2c8ec8ff2dfa23d483a5b49b6921dacaaa5b49b5666d2449f4ef382f208849d1844526c264148875951b2a26ee2812c93b06aa250ada4c93b262268fc3a89554b47f08844a29a3f06a26d22b30c29d128560661f69818b47f25141a89a3eaf0724eccad822102665e0c4a59661128e04141f3844106fe40949eb87f31de664747ed925937b96476bc1894b2cc2251c3f98ef306fe6474bdd4ef39de624fc49d82af2b7a658c99c56619de6636c49f57839de624fc31088f92f0624f4b3087f70d624102bc1c94307de0a7449d835500766cf411081332d464caca4a8155128e03fc88c80772f0659c2779c93b2c2a3bcc0ba817702f2252c85d894712866a8cce6803b220942ee779976702f26c32779cef3053a250a779cef3217649cc89096e12df2656c937893b06a201dc77990bb3356088474f987705f662ec22290672f42546401780af1c7651c2b7cc93b32b608841a882fb347e00d41a890faadc303fc77990bb12762514c3b9671226e5e84aa29b3d1e4944868908ef3217624ec11096e12df224ecade949912795be6c7d949912794486c858942a4e724ec4a59b0d0ece39bc825938d235559c649d894536fe1d4408280ff20260884099967133fe4aac9398869342a3f647989b3d1e4961de9a189151cde61dab70c94b2dc2649285dc93b044204cc4a39787020a0f9c9958155268200bc73c4ef39276656c1108dc91b9e3744ba08deb128e)))) (q (q (ReplayFast.packedGroup 6 0x4d54d83856f2fb157866ec894512861f5c3ee91fd240a630489b92ab128e0f94134925b2bc23d04700966c9f8b37644a187d70fba4be4cfb920531824aac4a395e11e826d92b5bc7d70fba5adc6ec894512861f6c295852d1f8a4c4417d9a2900ee5e342228179128e50347bb826321fe4d547a999bf2e553f166ec894512861f5c3ee91fd240a630489b92ab128e0f94134925b2bc23d04700966cad6f2504cfb894b2d6e48126ecc7d70fba37644a592051f8a3764e05894a9f8b24fc7e296b6aa6f0334a9b56b7a95624f429185271fcd3f16295852d1fcd413610a904c9bb3250c6ec894707ca3f1414e87d70fa267dc9889bf9329a0dfc4a0937525422244d4896b7128e1104c02837f06aa0a74dea90211fb6117407e91152e255ade49f86af2cc25ada6ecc7d70fb61f74c6099f7128214ac2968f0d0fba1f5cc6099f7128214ac29693549e1b6684791856f337d3f164a1829d0fae1f6c3ee8fc512860a743eb87dd130e3c3409f89410a5224f4296852b128605041aa829d0fae1f74c608dd926865c047919555068a5e149ad901106d224fc2c7817931f65ec4942997b26813c364a3994d07ca3c349024fc59f8a251cc60948f0a5214ac296916126aa24f4c0893432aaa3c8c9b186f928a64044c6e9bab32f2536a7e2dbf907ca252c7e29204a7373eecd1c5c05996646d4e024dd991aa3762b30c5ef0bd65a6aa9cc0cd2a71514e3ed82fb1fb6251479693152ab93b3e4a28c9d236a3b3a93bd2770f495f1eb198941127604e4b18817d02fe4c6ccfb894b321224fc47c97c728a6460cb30939b28ba1634a059633128224ec09c963102fa05fc98d99f71296642449f88f92f8e6304a249647128a4d84d4a540b928e0f9c85f940b32463b9a9cdd633128267dc4a5893b321224fc09c97c7273624f2b30d633128267dc3b3894aac6758ccb309b0d1f6224ec4a183552eba4c44d9e96331d32252c48a966129fe24fcbb399bd226e570ab30c93b262208844a183ef2cc20d5401d92171f625d74d9e963312963f8449e86b3128e51b4ce685a926fa5d9c310893f2ec239e4ba0806b37965e2c790537d820a088448a852926fa4a5c9fe949527f6384a9a3c22101fe685c9a396669f6324ec110894307de59841aa803b242e3ec48d58e21367a3f8449e9783097e1acca7e9b6701fe4dcc2d481550be63f4a7d8cfe1127a3ec427e97831fc224f43598529321e1fecd7195d72c66252c48a96612b2e6b8c7f0893d2f0612fc35991430b664ddcbac902aab2f250cacb87132db6670aacbc93d097e1fecacb87331dc63a3ad71d6611122697a8d0c629234158ce7f0893d2f0658cc2949ae2ac6724ec988822133ee3f8449e86b30a525984b1989472e7e1104dc881050b52624cb1989472cc25112c49d893252e5d9c6fa91bb2ef958ce7f0893d1f625984bc196331d2e5c2c7968e8d071a163ca9688af356e6194b6086f71e4554b6a96913712764c44b8594e9128a6dfc1c680f9026a58ccbb382211fc224f474c8fb12cc21404bbd893b2e160e347468dc31f623f8449e96610a0224fc0de907506663ecabbdc93f03665decb9e9261294154b6b85838d12764c44a748e8d01f258ccbb382211fc224f47d8952d1bea43bc7059a932516662cccb5a93aa8e251474c966112766a4c930d26112855c2eb1997672e1564fedb68f22a55b04eca3d570b9fc224f47d88501127e271449d931104421acc2948e992cc2250c8d59b3d07de0d5401d98052e163ddcbae9217223a0b84171894536a244dc21b92ad327e3f6479a8f2501be036c8f1895509820dacda498b6b6a343fc1109b511bd558ce2d48fe1127a3ec427e96331fc224f435999f70a5245ec3ec8913121a1f3c3e591e5252e24ec1c692ab26223a647d884f727366274b8189d329ee05e474c8fb131da1e54d6a910aa9ef553c37b879329ee05e49558221081e1064c828ef32bda442c794951d27c953de0bc8e9920c26b548855703927605e47f0893d1f6213dcbc186b30a523a64740978f2e063c9c2c494f72e726bc447f98ed0f2a3ca44a290c11fb64dead6ad5471da6250ab19d7831fc224f4cfb893b0d6614a474c8fb12cc2697cd5b85a9252e45ec3e587cf09fa13dc9cd8e8102f24e8c4a29b7f2c666b549aa9072ac6758cc7ec88ff2f924302c49c37f312616a4bb3917b1b8a3bf27f0cfb12022598449d8fe112964c4411094711fc25984b8291372cba6674d6f85a930316b7e49d894b2622088449f817935be24ec988893f02f20c1c199822124126cf47d9841933d96b7e7ed947935be4a2aa38c94506a20beca74947100ee4a24d1f893f344e3c84c6d9a3ab44f04ec0179a2728cd60667f0894b333a3ec428084ff2f061abc49d93110666606418283352cba513cdbf9705226e4044b3090c50b1a130487c8e6d28f2481a862db49218a47e47ed9479306e034479680f9251661a487799a91c316676b2e944f2e0a24ec7f0894b1d323ec480896612f0665e4cce92ab07160e3488791d728ce130444785a931ca223c26088e312964dec47f978f0fe64ecccda86f92a2a1cd43a593350e656396c72893ea66b670499a599d92763f844a58fb1202265e4a279705226e3e4c9418def127e66747f0894b12760614b2e96611e5e60dc8eb946709823904d50599db33a13fc9bb599d927e) (q (ReplayFast.packedGroup 6 0x41d4bfc93a3268223fcbc9845d27663274b6c94631c6e3e24ba3942b27c6470c65d982927b601c49fc94b32b1138de59c9a0a9f3f656c4a5948f22c2318c62790d133ee2f0c5c189431f3e4edc7c4942b30966594a739bd7128e43dc68d829d1e1a5d1cb9793e330ea6aac8e15ad3b2b6252ca4799a1340a24fc0bc8943300a0d5414e894535a6111403b93a320c263f4929845d330238dc71399a702826554c7d924b20226acad02c94b12860a74c6d9a05128d3afe49f893d1d7e6382cd0c94b2e020cdc4a19bf9128e252c4a198053342523c17d894522c21fccb808305066a0cdc3b586f9334e4d5419b894b2e02250ca4797c7128e669c87b86f91a56346cc028c4f05f625148b087f3193a0c1c182833533ee2f0c59c9079127e05e4aed92ab21565fe41ff8f0d1fb64d34089918904864e4c47f979332e66282aedc94b12861fcc17d89452e020ccc19b8dd92bb6252c17d8945236a327465997c716723e84cad8b8325d64b4483c9527291e4584cfb8bc3309660aca318c63189e5c7c49f90d11732251c87b8d2b1a36250c3f9876b306e224449f81790df2251cc0282fb128a5c04741996b2c9a23fc9c490111ff21ebc7ec934b30ea5a247848161263e51e2c1bd8c527c6470c65d982928563e247cf93b6abb742acb97947930ea60449a28031127a1304aed84fd23d23f642ac949ea6ab4d547948715306e3f6ca3c9a07232a0ffc9c7979909825c6cc26893ea6ab251c87b8d2b1a36313c4a197c732b6252ca4782fb128a458463191b5193a32ccb8083370ed667dc5e18b391f422e0c9758f2326aa3cb4bc28fdb127e2e64a9398111f3e4344a62893d276e518cbf88f892e8e50ac9f191c3197660a4b69987522a26252c26d84d11fa6b32b8dc93d2ff25c6a9c9c94b127e05e49c99286a31346d46598fa132b62e0c97592d12a4e612cc159463127e43445cc8c63129624f456484fd1f2a5e4c9db91891f125d1cadd950e9e1b250c0b19344b343252c17d8945066e1c4c4a199a12e026fe2cd0d9a1128d37666ec8f0d127e41ec98c862112965d8cb5a8942aec7376498c8f0d2ece41ec49f86212ec6252c4a2837f08824a2c47f852d2b561a0433b9af2ad6b0dfc9a95af3b5e65ad298cc94133ee3764bb396311e1a24fc4a5821523ea460c2d692910fae440ea259102a0f7251c786893f1bb21f5c3ed907b129667dc4a0852d2b564c641a882fb2f5a534a98cd07b129667dc4a08f0d127e14b46ec95ab128e4d0c4a25af38c6618d4d79507b9e1a24fc6ec97670fae18844a082152c624a448fa85ad2306512c8815c05b67e7012786cdd92ece3c34294894125f208548fa823b20f65fec98c8dd92ece3c342948941042a47d49ec90e32306149c74d806b37e23cbc7918eb7111e577298cd1bf26320cdc1999114a6333764bb38f0d0a52250410a91f533ee41ec97c894b0a4e3a6c8df81b724966fc479795cb1e457016a439c04a0f73764bb38f0d0a524f644a082152f8e438c8fa9183097e4db4cfb894b20f658c40a28f412956149c74d87d70fba1f343e88947263242748aa93eb00d6251c8c1821525f20d447dd8fe92382698ca1f98352022404c8f3855d0ab6255c440981326ad4faedf88f2f2b963c8a8aac94511aa50948aa93eb1e4650dc75b8f709e1b3c344a14e29a84a412a8aac9450f564552786c93d1e1a3764a558e29128e14b474d97670fae1f6c3e687d10df24d54b668def35e23adcae68dd90fb638a44a38e9b127a52ac29693550fa21f343eb97671e1a1be4b668def35e23acc4338e651cd60d5414e93af296a45c4b6e88ff26f6485c0189452ab9b2514c7695ccad9b4fd4c7696cd128937be7148947127a52acbe38dd91d3614b49aa8f0d35220a74340866d0cee5d9c3ed9b9b302263eca2993a3268237bc4a296c3334242849ee4e299e1a376449e93112ece1f5c3e896bd86fe250cb5e91b392860f941aa829d08820dfc13291b3233600c47148e33076a03f47ed98992bd15af61aa95372d7a110474e90ff1f9e3c94bb8949f2b4e00c43d892a5232d6ad64a18265356a466a786c93d1e1a570c1aa8942ab8754dc4a14f0d9e1a0d544a14f0d9e1a251c49e94ab0a5a37644a5904b26221a043368e9b2ece1f5c3ed87d12b8643fc47a99611fce1bdc76d995321de3f3ca4f8f510bde17acd2b55c39e1a251c49e94ab0a5a37644a5904b0fae1f6c3e895c3114e2284cb086f71eee49dca5f8f4d0f49570e6ec893d295614b474d87d70fba6c1e4a58fe72bf53c36786894b0fba6c1cae14f0d9bb224f4a55894b0a5a50948255b07927a52ac6ec852d209625141a89b0700ee18a47869137127a3764a55931100ee0d443ed86290a5a3a6c98c9af10d0219b4bb390ff035a3d4c76a8f251f9e3ccc981949eb60f24f4a9b89429dab37644508e9b0a5a4c6482586290d0219b43eb87d12f8e3cd47878ed5105e3a24d2b4f0d9bb2228489b894506a23a6c98c87d70fa23c347a686f30f493c3692b8f771e1d5e36825894ab7e3250410a9bf09bb33764bc688f512955dc60ba9770af1b67dc4a0852d0a565e349aa8f0caf1b3764d3e89469e1b1f6ccfb89410a5614b478699f7128237644a282fb2f1a3ddcd8385af0ade4894c7689d5328d37664a18dd9128a5adc49f8fc5128214ac29695e105f65af4bc689471eee) (ReplayFast.packedGroup 6 0x4e4409f8f6ab6b7245449d894936b665fc49e9b4112856d6e4a4893b122a1d54346867f11ea250cd7fd161346e6d04401893d283212e4d7f920eb2ff65fcdad9a9121ca14843478685331143963aa88f50d6616a48b08f833522439479a893b25f26e1c9ac50e59fb2483c864904b21ca4d24878890b319165fed488e9f128d43963aa88f50b521acc7ec920f2192412c9a490e51ee143c6d22875511ea6a442f585ed0be243c4a23920f21921fbc825895726922334cbf5659b5223a7a830db132c82613ad48da9112913f4627b87af3231608e65991b530453afe49f862111f21d9c75f5a91b5223f4449e9061127e5964358862111f267dc28088011d4655fc25d88b31d6a45ead48da912cb36a7c4a04fd192763f44b2c945d203e45844a24e2d9c5a494a80fda831fa33f4480f8fab1285407e4a1901f128a67dc49d8fd12cb2604414e94ad35166f3c8879b95084a5c043aa894120c224fc47c9a91338a414cdc9919526464d8c3d687a91eea5e5c2c786392fb63d0c82196fb128d407e83099f71282395480f4fd1acb267dc49d8fd120c224fc4a086211bb21abc9355659acb26a7c4a05659b3ee596275fc93d0a523afa8c3d1872ca95966830893f2cb222cc458890b1222418449f86210d5e23e42c69281111e517c2d49b9b20ba5806b0090daa08f64d449f904731cd683ed0785a9237a1eac8e38fd929a2250c2598e8710026d04cc351bd91f246f4b1a5061b3ee2504d489061271a55942d48e38aacb55948a48943053a4d029c6d56522924e344a1829d26814e369c6987712764184cfb93a11102250c14e9b4136314e869d0829d12854e869d08fb333ee25042d4938d0eaa61dc49d906110325e3cc3b893b3106250abc7c88f2f1e5e5c4169b190d46250c74499e6a743346c9d098771276620c4a153a1a71a46d46598b4b1f662ce47d09b3737be47449d08c9d20c261dc66d893b21ee67dc5e18d2b2622636c5c18f1b30ae65d4c27984b30566cfca439bd727c632ecadf95df2b6a4bb4a0b5b199032223cbcb88632f1e1be447a89410b521d548de833d10066c648e99b9327ea4cd2ab2c943127667dc4a095650b52223cb61938d0eaa61dc830881907ca68dcde798751006109420e99e723a6545c81696aaaacb5594c3b893b273e250cc0892e4a73f24f440099f712824e348b099c50eaa4184d48939f33ee2504d489061271a21944319161338a1d54b5e539f90326e4cbcb87ad110a5af64a0893d20de5af4dc9933d0f524644b58890b2ebd5596447818f2d863ecc9c6987720c22064cfb89412aca4e7c0899161202603f4ce2914730ea218c4a1829d229a24f4d7291830d521ac4b8c96e921d15c6683790130eaa0ce440196bd3726511cb8c8e88b5cb67dc4a0914d271a4584d48893d11ea1be44009ae5207555969c6875530ee24eccfb89410b5255947b596ab33ce250ab8cc6a3232145369c6875530ee24ec8308819379e090cd1b841d10061be47ba914d2e31559649d99f712821acc49e86af031e61dc4a1829d07be0facde79a372f8a10741b895652f85679ed1b880333cd559683088192ac93a36746935f0b1e16a4c174fb39f6667dc4a0966f12864524c85566f8b5267dc4a09061352238e27d9c93b1f6659bc9bd989926354dee83088191d1a55962c79516acdf0abc83088191fb63a342c795169f673ecc8a4d877127610848a489429f6724ec7cf987712860d547d99bcea74324ecc3b82fb379e250a854c93d0d6623d427b90a92c7e44c49d050978df2431a71cc93d0d66223c40c88f51efa6f6a9c6c94505f624ecc3b9bcf1285687e49e86b3319d4b6615792d8b0ef1d9c94d817933ee250448a893b20c26a44c3b8e6f128a0d4417d844500ee687c9c6904b0b52251403b92692b5b383cad64e31927a1acc7185061a0c224f4cfb89410d6638e44a39a9102f211042d498c3208563fec7f87a09c7338e4830893d11ea251c1bf893b33ee25044a19311212e0f9414e83550eaa110474e912704ca3c9479896b3329a4d4c44896d49c7367dc2d48940ad7b16bc2d8941ca0c3251c0bc893b12864c4484b875520c2425c3aa894712764c440bc87f32d794186d1b88032d793e7e1839898b34f24ec4a3809f0136034481cd68d237d553ecbe8b4b17864afc78e50d396722d2c55c90d2b17f62fcaa74ffd9cde3ff283adb251ff96b4e4a086210d5e45ea94dd3111275691647a888d34894d664a183552ac547be8f791bea22701ac889935925356a2e49d8dbd1b866e52a9cd53912793d763fb9446aad33a34ab4858f1eb9588eb1187a5226e6a2ad02d4c11e49589e1f59626b343252ccad99a1340a24fcdea894721ee523cbe38c4f12866594cfb8bc316723e845c192eb2a4e612ca738d1b02f243445cc86f90fe634ac14e8cb335a61d448b091b518c641d44a5995b3342681449f9bd5128e6b4c9a191b50ea232ccbe3817916723e845c192eb2a4e2e643f98d2b1286601414e92ab0716660481c901132f2443ccaa8f2900626044cd3893d2fe213f4791856f1f3e3274222807720c263f422e92a51c4e1e0c3bf8e392cde559281cc94b25566814a479ad30ea2668449f9bd5128e250c37c87f306aa0a746ec90392f261ebc9bd93b302823c349a2803130225cbc260893d20d64f348f453b3929624fcc7d9ab2a0eb))) (q (ReplayFast.packedGroup 6 0x38fa942c94b2be650c44a2830927464b6488752db853a0d5496d928533420cea942c94b295a2ce47d09b3726224b6cc818d1b128e60145c18c4f053a0d54cfb8bc3128234ac37c888f31b624fc5cc90d1276e3e2494292ab1bfe6eb4cc0957b364a0da41b898fb0062531422298ed31fa01dcb608e270b120f7cabe92172d7e5932a62cc632856251c87b8cb316723e849759b373372612ca628d1b128a327496791b50ea2518c8e18cbb3052439c63c9bc9305e2b2a942cc4f18c6252ccfb8bc316723e84d9b98db17324edc49f90d11f1250ac87b888f0df234ac65992eb3372612ca628b4b27464a144a28c9d11fe46d4c299a712d82518c66d93e30b061d448e193f53555640ec81894aa5b7252c9889805053a0d54cfb894106120bec4a294ad25b611041f2837f2e5a6fe4ca6928b26ea224472288ff0df25e4c3d293f520221eaca1b9b9b3772460c357893d127e46ccca991151f9e44ec7b284c134c94b6e68d894712960bec4a291b5295a32cc64e830916724c445c18c4f32ca318ccfb8bc3128243dcc2c984b2e3e4b6c9779463383e668466d8d2b2b7e4bb4a828fa5327a4b8cbad95df27c66314d9f976d1f124744c6d8b993415707e6318b3930b2612cb8f86f91a3625148da8cb3193a2d2ce0f95bf25d2336c9f198c5367e5db4e0d9a7115966b645cc5c1f8b5247445a58c6316726164c25894721ee346c6598c9d128a707c44785a9169646d46598b392fc26eccbeb8b99159669c4a149c1b27c65d44a439b1d1a56509ae0fd82f1596706ce0f92cf27154b6e6278c63129667dc5e1931117062ce4184985930965c7c68d82fb128a46d46598c9d32ca250463c92db28c663149f192e9229e6e8ccd08cdb1a564a4add1c5a9111e6eccbeb9ba2a29f252c17d894516720c2437c8947295a453c4a586f9128e0bec4a2830933ee2504d0c96d730e612dcd17514fb74662acc3084b5111e1cd2e0fc88f11fa707ac17c88f0b521be44a398ab377260bc25f914f241e1b7c3a19435109e23ecd299748a71725148da8c9d1596631cc279487197634ac8e15ba3a62224fc8688b991a36252c65982fb193a25148da8c4f32ca318c63c92db28c667dc5e18b8306126164c25971f318a4f8c4a390f715963e549db8f89285660a465d8d2b238561667d092eb2a4e66e4a189858b0af4b1cc2b952737164bacde0d95b170565264a5862b0ec66522ce6d311170625044a4894304d225148b08b4b1eb6474464e825f178616b41aa8f852d8a0a741f298d1189e6594bb88d2b339a4c445c18941129245845a58f5b23a22f0c2d68943189e65940bc817722564dcc7a08b3919b66d04aa7997d257e32cc49e99b937826e8c8da8e9f20c2539cd0d938ab39b6734ca9916321de2ce49ac83a7073e0e647d095a51a3a34dc90a9b373372612ca7394c91e425104659830728c6252caa79a1b27c64ba497692f31f4a4b0c971975b2bbe336c48a96132ace24f2a64c943053a0d54a6492a123194e2e68e9be8b39b5b144a48943053a0f94c6893112ff60d5411099cd271600ecba099bd2ec24d74ab1844b072a01acd8b9373255205b4a4a51a991ea1d5437c99a5100212fc4478943352224ec4a4829d0d66188449f861721a22e645c197671d3e251cdc694cd178646a44a183552e9a6c2c8ae920f22c21cd28d4d2c723524c444a19b8b214a64c28d4d857276e65147c491a92ea2386c8b0920e9c376e3455c84bf0d66223ca6685a911ea1d5437c99a51002250cd228621173224fc30b8b832ece6a4474f894712761cd48a794473726483ca1694690e961eb485298cd2d622ce4a548e1b208546a664e8c4f33a223d43aa86f9334a12fc359888f299a5b4cd48893b12866594a7386290c56279474f8d1d236a3b74d1891a9362662bc9749aaf11ea1d5437c99a5097e1acc44794cd129245849075aaf98c66abcbfa8cdb2e0d37969b99494ae0f4c1cc5a98af321a34acb83586d989e6c4ab35c4f72cd5412e3aa85a90d66412c25c8fd30be26e344f2975f0d3e1a8cc3297d71f066a44a2388f530da3f643f790c712ae2144bee5ab18f066ac48d850a5853a0d541f28221026600ec85297411bc9584e1f28dd9053a6344b6293591f9e458cc61807f2ace584c8f05b8d92923d763aa893b3492430ce0196150b521acc44784bf1f06450c7ae50c39286430c1f29b8d0b5224f4d48893b25f2700cdc39a4921ca1d54b2c8355204e23d474f8e6f2a2a1eacdcd867927fa6524a5d93910ef21e048869126b71b700cb0a893ab8076924d489659127e700c8ea5a49b492250acbfc8f522c216a43aa997f09721acca0c97b9241d69262d49a912cb243948618755349265244699ac5371a24ecbfd92f906aa68dc1f2880311ea44f495592d526466fccddd814504060804724995f23a644b449e94192fae483a8e9c8f50b521be4dc991d327ea1eac8089b9b37721abcce0893d127e3cf4be290572f8169263aa893b0d06188433c893f2c2a250cd1b88033492223cb799b92b71b6a4474f50c3b5223a7c4a35235a7f60f9497c8f21239e03f491a90c3371a3c92872c29d12854e46ccc8f2b331153367338e6b29995966346867f1292692444789430eaa5962d24c88f2d5612dcdbd893f2c2a24eab2cc93b122a252414e868d0cfe68dcb2c8803128e1be4d2483e51fb2) (q (ReplayFast.packedGroup 6 0x16a43578355053a47947398dd92e6e24f428085210a4a23f42c69619357a6c447c190191ff65a6c76297d3109a4f928f2d7a733ee16a4357926b23ca3c2c34f9400ad57346c8e15401853a0d5480597a732ae0c2447e91610b521abca2591610b521abca0096ab279d402e40187cf06795e9ecab97a72016389496e500ba02a0a74cab92cf35565e9c8b085a90d5e0d548058f2b25ba4aacb729737067a24f440185012c6a5ce4a1991310dee3c8cae3903ea017405414e9957259e6aacbd391610b521abc1aa900b202a0a749679aab22c216a4357835525565354cac90912dca3c8489f980b2e6e0cf4018893d10066e7c28096352e72506488387a936b658fc2c6995127e259548f2500ba01647f4b6895f7226e251c82683e5238e560449e9737225e376493595b733c648d296ed015053a4b3c8b085a90d5e0d5480595f7128e0f948e39581127a5cdc6ec9bf924d55606ac0880125ba64a28e3c8912429402e14e92cf355645842d486af06aa44fc88e93b12e6e0cf449e88030a0258d480591310f52471c77098552c160f944a39bd1341e4c8498e869f0aea6bb4b645a0fb41e252acabc29d128a0bec17e82ff05f26ce4cab901535560d5414e8031263e43f498f92ab35564054cac96e52fda0cf449e88030a021ac4b1a900b0b5246042d49c18a1fb43f42d486af298a3d04b9b833d127a200c280963520166ea48c059579e42655c1aa829d1b7e0e0c7028947352a52f4b9b94311279655ecab9b490b52251497c9b65128e52f4afb99710cea6ea2da4c5a9202a0d5414e86af36925cdcbf68dd922f56d26cab9aab06aa0a7449e88012c6a24f42d486af264212fca265321927a1404d55900b202a4602dd4c6af053a5604dd493212c15531698f86af00624054d558355053a403491f893d098214044009635289a402c8c05b399282538cb185181a07e24f298fc04d263d5e9e1aa829d2f4e4aac712918136721d64bd38e25053a0d54be383ef298a5bf4a3c9b49067a0b5491354c5853a0d54be39737127a1ac4955803b298a647c80b9b7d128e44dcd738e770b522004dcf9373217e6bfca0c941ab673251417d82fd05fe53148489b39208a0e0cd308946a08b5f1c7dd9045369146064a0813923015e9e14e83552f8e5cdc49e85012f4e0a74b7b87592d7646149d5803b07de0a74110900531e60c147ed83072dfa16a4a4288912ad140169d5829d06aa5f1cb9b893d200a697c09c9181100265fc4a55a5fa30a697c4a056f7928a0bf417c96f6af4f251cbd3829d05fa0be4b7b57a7928a5e9cb478f2b3516200494f913137a15a3e14e96f6af4f1d641f78e1f060a5e9cb479a7132422502b5dd7c706aa0a746de8dc136925214822c2d50679697e80a810511fa08842809a5f112263bc82296bb03ce43bc8df8edb2a8e4c74db052f9a5f224ea988d31112754b0e9619a9132794a16d489284a5b76a4496d5903b522640a8d4d1a9129560364a5862b3019412e825894ab5636ac44a55b8db71a252a7aecf5d12956926d24894ab7f33d744a55b5bb6b6252a75fcebf1295461e8c3894aa08f411c4a55929b252252a714ce2912955cb63aa894ab20b6a44c8259a1b5226682b8dda912e3540ee81d894a9c8f391c4a55447a88e252a883d10712956b4ed69894ab48b69144a55971b2e2252ad55c8f912956f56d489bd4a3876a448e15b55b6aa252ad38c819129563f6d4898fcb80370044a55c0bb816252aa82da912a095836d48960ca01340244a557edafda252abb7d76f12953da67b4894aac07580c4a5541da83a252a7ebcfd71295611ed489846afcf6a44bf35bd3b7a6252a858d0b11295414e829894ab7276e4c4a555cbab96252ada2db451295670ece1894aa26b6a4489a5557aaae252ad93db2712956ba6d74894ab5bb6b744a55a85b50a252a97dd2fb129552e6a5c894aa0df41bc4a54e6f9cde252a7f9cff312956986d30894aaebf5d7c4a55a17b42e252aceed9dd12953f567ea894ab0a71d544a559cfb39e252a873c75512954b3e3aa894aaf4f5e9c4a5564d8eaa252a9d1da912745422ed48908aaed75dac4a55283b5224a0a85eda91217959d6b3a894aac7f58fc4a555edb52257b2aead5d5129555d6aba894aa9e36a44a785549aa92252aa6bd4d71295437e86f894aa927524c4a554d5a9aa252aa19d43312954cf699e894aa0cf6a44833557d91ea252a945da912515432e865894aa0d341a44a55007a00e252a81ad035129540f681e894aa087410c4a556c191da252aa62c8f9129555ee3b6894a9feb3fd44a559818ee6252a6ffc821129538fe413894ab01723344a552f593ee252a7bcc75512953f76469894a9d1b18ac4a554598eba252ada8c81912955516468894aa23b242c4a5513f9222252a88fc9e5129558ce414894ab6e718a44a5541fa83e25043589b7333aa56ba942d285127e252ccfb894125b658ccd459b3d262252b437c911f227e44748879bad2a8a104cda8511d92964b6c942893f295a1be488f913f053a04cc1f7922aa27f24f41f78355053a67dc4a0963335164c441109b3d2356223c25f8735227e6d4488e844128b2443c7468fdca8b33704a2c8f7f1ef24bd413a4fdd853a3f7288fc355053a67dc4a09633223e6f3a942c94b33ee250496d963335160a741aa9285127a6f3c88fd11f3016) (ReplayFast.packedGroup 6 0x23bc78a96b111022434ad0598d9e6a66347e75079927641e47548fe2a0f324ec2c18f2b0df267a44a39079127e252480794ab371a251c1f281730882640cccc8e1f247567a62c186f933d15926b249504b7c756fcdf14fada5da3eb2a47c93b1c86523acbcd9791275523e49d82fb088a4b64af65be3a5da6f8a7d6cfad2a0939ce49d99a112860a741aa833b12766684739893d291e0bec8f28945286224fc0bc9161250939ce49d9811379e620c7399284b7c76f8ca8251439e52250c4479143128a3dcc49d82fb088a37e4db49b4f31de24fc8898dc32bda2522889cdf905f624ec79489431e42444c7da89489ee7252449d8f730b6a1acc29289431e52450c7378e59208e6d94821961b2622251403b829d1c86380c4a19143128a39bc4478f731e5239648239b650b6a1acc2929043097617848378fe30df26d444a1829d00ee0d34d1b9b5522ea431c84880b71df65514dd790589c07251c8e7966d2dc6380c8c954e5a622251403b89432dc659b2db2c29d128a6d94a7794e5128d3dce7378943053a450c4a28f2912823dcc49d93c705f2538cd4a5143a2861be427b88011fea67dcb168940a68f01dc9a3894aab5b56b493c4e539ca6393472752e5a5ca24ead7dc21535f64562961d2c32c1a429aa82d2c32a0a4bca732ce691cca39ac40193aea4f749ec4a25889b11224fa9ddd3bb2ba5603ebac980ea28b24f48a2894ab1db63b47f158fbb1f624ea72bce57364154dea9b893aa34325048d0894ab3df1114cf7894ab6cb4be4db24efb9df624f2b4bd69712755ef60b997bcb22f645c841894aab6756cc95e5a7bb4f624ea9fec44127fa252a942d28512753e7e7cf893aad5b4ec4b5652ad85564ab2d41da8312756f4e97c9bd2b5a358ccd6850d79c7e435acf2d2f933ca252aca5d2f93296252ad48c17935225fe2ae2d2f92b8955c697c9570aa3f4be4a8f894aac234be4b085bfdb7fa521abfed7fd24a138d671a9486aa0f4be4a83548fa91e24ea6fccdf9128158b672b8e591caa639c49f81790b6a1acc29291431cd2250c447893b12924a14b1687512fe158b6c419bdaa28725248a1962d128267dc7f1562dac5a450c49d8943111e12ec72c8e551cae149435985b530ca4e1c7e9884f1092214cd1585b92db968ae14e835509762004d15562da2863f8c447962d127e395c72a97591cf639f449d88ff128667dc0bc8941217a4a143599865128e1ca4392871d3682633c42487ab30bd450e8a1893b128257cc49f817310020854b268e7d353e574cdc9972523e95936af9893f128208540b988012e426a7cb18964d0b5a47d4a3496eaae4b1eacb755143929212ec44785b50d66450cb928751241d5c964a1972512760d5472b8e591caa639c49f8179250a1be440094c7267a251c25d888f0b6a1acc8a18fd30a4a3ca4c419a8b37b63a0488786df10ce5accc3087590e3a3e4cd379a2b0b725b3a99ed7250976223c2da86b32286395c72c8e5531ce24fc907875937a95c9625d888f0b6a1acc8a18fe32ba61be4cd2920e9d2312ecae986f910023a444a18e9f128e2524b9295d31fc64cf484892ab26a53a4635985b5111e3f4c8a187351d22511a75cc35500ee3ae299ece9f128e250c1f2893b06aa3f7489b84bb0a4a3ca4ae98fe3212e1eacaf9893f0df26694837880137f258542d8933d2322221478087351ce21d34d5a874b1e06485cdd3919b1e4e00ec792825f20da44acc615b078df2574c7f18e6f38026324d83871324ed6fe6dfc829d128e1be47f1935327620e041aa9619285a24fc8089b0b0222373c0bb912b243e65549a2816121596fe6dfc95d3209224fc37c95d31fc650b4d85976723154126824948321be38fcb2a5b0b8222656c0f0829d128e6c2cbb59166a3176a148c5576b928a373c9a98946a317251c1f2995b0206574c90291fd23165daccaf825f22563ca4c089b6109fa24f26e7d5d311fe0444cad81e11b9e372cd9391372bce251c08183e532a60e04895817732aa1be4c1f90ad268a605c0ac9230ac4725141319622a58f250497c8b83258e4baadbdc4b736f55a6eb4d89471f4a38949a989429f4b0c1449d8fa51e5e40f42d494ab0b1a402281ec94905f20c1481e969b12763e948f28e2336ba52b44a15b5d928a52e44489b5d213225248e88b4b127634748da9aab193a32ccb6b93af1c8e55ace0a9c1912822f14a558b3915964be45cb8fa130424b24c638ef91a562e0c7d39aef210260ace024e2392925a6c4a38e231c4a48541f28942a07b3e9449d830538166d044a1569b92760be44a2969b1f4a0c144a48e9f28b95a6e17c969b060a6aac4a291e51e5e40f4a245c05a8c65d44e02569b92920c14d5582f9128a387c8f285ab2d3612f47628e7b1ce2250c8d594b9295a5b5ca1b94d12c363c2cafb908935a53c2eb6b94371e165aa43558f1313a2178c444872327fd5aa6b54944d26da178479388950e46497476887a4a11342248fa4ec592860d5425e8e231c3e0be44a285ab12920c14d5591e523563b14afb86af201651349e791a30ce25a82762d69b05f225141829aab23ca250410a91f52ece5122b4dd183097a66ea7d2d1e5286224f2c5ecb3938354af65a592bd31794b0e9618fa4b6235d9c8f29449128a0be48954e73830a3f6a8f2c3092601655e47e8ffaaf4f5e9c184995722c2))))) (q (q (q (ReplayFast.packedGroup 6 0x206c3d79ac89caf24fc2c699f7128216a48d78e570a021abcccd9655097251348be8fd9212a3b1cb94953524f65f3ac81c94706fe1104d5d9903357a6d4c87780fd1fb63ca4ccd88011ff5645e49f9a7b2ce653c4cfb8941127a0a9c1b699170b5216343578fc733ee59ccd3d89410b5224fc35793789f8f59847b850958ea24252bead4f134f60a9ccfb8941127e1abc17d9a83127a1404bea913111fa395c7e39957311153c6d338944ace769ec153893f33ee2504b399a7b33ee45844a05673928a0becd41893d0a025f54b3985d929e223f4cea9366a9e30beccfb894112764b64a4794f111fe5542b39d9f7128224ec8999672b4f769ec4a299f7128224fc357893b1ce6223c4a192852ece16a437c893f11fa52b4b2993ef28224f24bdf91e5379d6906d2099f7178662ac9888b831ce62d2c7ad9bdb128e0dfc7178b391f426cdccdc984b18c658b45659c1b3202631ca0291d11b9a3744c198d1d3342374c9e08e751e6e34acab598ab02f24a144a1556b927e2e5cab590812ea24942d20d9f7178662ac9888b831ce62d2c7ad9bdb128e0dfc7178b391f426cdccdc984b18c658b45659c1b3202631ca0291d11b9a3744c198d1d3342374c9e08e7512826decc278d2b24a158b6cfb8e73128216a4359962d097e67dc4a086b3348158b67c199f71ce66f6c4a39a7b128a3cdc4a08f271fb213dc40086f934fa64d4b168fc70f4d38b63599808b1576f6c4a3893b054e6342c04cf8330116f6e4a19bdb1ce6223c37c893b128652b4d3d894533423cdccfb8941310624f4b4a875331566ee2dedd28502f2636c49f5695911e24f440086b3097e64d4b2a969537b5668649d99a133ee25042d4893b1c5a3cdc6f6893b1c5a3cdccfb894125b62b2c25f9a5aa5b724eccfb89411e6e5f1cd4e947325b60bec64e8dcd1bca250c14e994d128e612468d929b21a22f0c5c18b391f424bacd9b99b930966cd48e88b4b1966374c9e08e75318e706cb0e9463260e1abc5cc8d2b28a25e7c9f191c3197660a455c8f8ea60f32cc6e68dd327824b6c17d8c9d33ee2f0c94d8b832f8e2ce47d092eb366e66e4c259b3538365874a318b4b318e24ec4a08f37353a51cc6f28943053a65344a398491a3643442d491d11c5a48745cc984f1a56514455c979f189e45a49f19b13260d37b649f86af2439696e2d486b3384e696a96dc94333ee250449d97c702f24b6c79b9b6b353937966f28891127638b43a88f3733ee25048b083f907fa16a416d82d7353a37b447f88fd127e05e47cf94c13172424c3599294a98324ec945838d07160f14a604de5b3ee250449d99a10b5238b479b8de502f24a144a14de5927e1abc90e4f7d9976470ac65c3550062491ad3dc94934cf67dc4a0894334ce39cc447829d088a0becd3d8e730b5224ecdd998db11fa632c4a35a7b927e05e4bf39283250a63b44a392ab34f63df4d4e503b9fc640eab31cfe312765a7476d9662b26f1acc2d49b8d129224ec4a19935326e17cc2dd8de520863cbcb2a58c99fc66c0cc6486b30b526e34a49869f0d466914ae98fe325fa12e48258fd3110e17ac800920f218e59ac42697dd12ad63464a183e531a147ce4a0817323e62522b56cfe30fe64ec4b569b06b21b24ec03580711d3e251c4a483e5321a0e0c1c091cf32aa604449e9bf928c26812c86ce9f26a6251aba3cc9d26222e0c6318cb31a3a46d45a5888f0b523d6cddc9b9b15961abcc33893f1732549cac690d1276e50acba3982927c632ecc8692e928fa608c76792b130825fd2928ccdb24a24b84adf92ed2a0a4b8cbad95df19664f8a92dc94712920f9c082925b1eee598caa382212d824f5ca0198390df2223c9b998d7337a38540a88de11e4a527c798964321e566f60aa8035005e44accde4e979f0a5dc2c0dd5d31fc61fcca8a9b070fbe1de4ca4547d9a3a52747b1947d2a096dee4479b7aaa9f4744aa7552b835226440d959799fb665e47905891a36a624296fccb325bd598e08282212cc654aab60c0712d816106de49750a8c30a7ca304ddfb1a2377c8cd984122c60b84c0d5941aba63e0cbeb94469c233844ca05687a36a5a1ac89c93b3226251ad59c93d0b526acc74b919eb02b346caef92e91f5b34ac4a38d1b21ee3eb2983d307238564de25f86b31fa55e7697c8bc332b65e72bd2c7392f4a1304d8f5697ad2e02dc8475a31b462567296fd2df326e46d4c0a5649a5da5922958d7c719b564cec9992b1127d423664f8cb321194bd659c92beab1b24fc5cc958cb42f251417c9a38b44b05d4d12554d90061fdcaa653478a022004d095365a622088403b894306be00ecda39365223243fc07f9347342e06a497a9a009c5b251403b844505f60d447165295b84e5f4a9e2c17927896896d12912ab8570854e159295351956b689595acad83078c0d4580bb0165b048fe5079a7ce4922d7bd61b042a6bda731ce63111e39ac73386f90b0641e44a0989f2fc62524b6f9079128225242c186f91276403c1f2998d20f22504220989f129205e42c1900f2b0a23fc9455585b13e25240bc8e6b1cce50dc2d4958509824a141b68decb31b3f8c74693b127fa66342d489411cba4ec472a8e5b2aea460c746919f22a613047b256df928e21a4cf48e9f2dbe05e42ba943720ba16a4dcd9153249a3aacd9587a91e2a49d439092849e2b) (ReplayFast.packedGroup 6 0x4bac739894122c26cdccdc984b1f3e2b24e0d8b4b318e422c89b91d11d3a4a2c9509b3f27c616b479488e3324e613c3598f83384e6cd4b0e9463213234ac7c28d1b238632ec6279b12b6035c4cd809ad9217a60bcc30528bafaa05e4d80928b28f244d2d80d9f7384e39cc2d689410d663e0c3fb8751097e6c027cfd08b226e5f5494d81791ce6690449d8f9f06da63ecbea929b128a3a74e1397c71ce667dc4a091610b5a1acc7c187f7211644dc59c8fa1366e1d445c18bc312763ca495088e3324e5634c02894533ee25048b097c716722d2c95f8945236a327465999f717864a6c5c197c716723e849758e7312824584d9b99b930966cd4b0e94631f0a346c74e85ad0d663e0ce1390991a564744d9f93e3238632ec6279060b00b5c4cd6c920f30c269f4c1758fbb1f660149458e012e2643fc0dc9c10b5b339ac2ba924cb24f709c3fb89410d661d4447e992735b26af4cea97851e224dc27c2d7d5128a39cc84592a1226e0a9c49d837f217a5fec1d18f8524293a7694d97d5211644dc69599f717862e0cbe38b391f424bac7398941128a4584d9b99b930966cd48da8c9d02f224ec6599a41127a2b2cddf8f9f06da706c87f961d2e26518c70098052542375c87b90931d3a5f1c59c8b4b1596631ccfb8bc325362e0ce0d893b127a5f5464e81793482424c06599eb2faa474494d8b8333ee2f0cb17984f189e6c4acf5d8db33d53a76d9f8fcf19764f8c74e96aab00b3f6caf6508bb3ee2f0c94d8b832f8e2ce47d092eb1ce625044a29161366e66e4c259b3523a22d2c3a891b5193a5f540bc893b1bb20a9c65985ad1286313ca7394632116346cc029b6b0826507c5659c1b318e686c9f192e9363a23f4bd386372aa96dae845894721ee346c4a291b5193a32cc94d8b832f8e2ce47d092eb33ee2f0c739894122c26cdcd9a99b93096313ca739463128647445a585ad12766dac695893d15923df2d8ecb8333ee2f0cc279b13363a3eb2a0fcd1b128e2ce47d09b37128a4a6c5c18cb31786507cac68d2b21ee25148da8c9d25362e0c59c8fa125d62f0cd9b9b353372612ca73946323a2686c9f191c319763c6c830541f8fee250435987510b1a23f4a0f96612ef152d67d092eb366e6cd4cdc984b29ce518c8e88b4b1efb706cc639a1b20c24f8c7be5805a116251c94d893b128660141aa89450ea25f540bc82a71ce66904a5a8dc31b7e0e3470095ed35224a2cb89833511fe11740f181bf21fe3d7ca9c8f312986553401b9c2728423ddc90b934b1f0152d694d97d52116251c49d894306aa39cccfb8941128a45840bc97c7054e16b4d2094b521164a6c49d8943300a0d5473999f7128225148b097d502f25f1c1539a4108ba116cc2e97d511fe422c4a3929b127625143a8817934823cd42ba8f5321fe1be47989423377d3cd67398dd51276250c1aa8f351b92372ca6190f522113cd64a2929b1276250cc028f851ce6375c6ea97d508b6117447f908b06aa1d44cfb894122c205e41539a411e6a5f5422e8947127660140bc8419066a4854cae83df2e36223cbf14f35b6d6394c49e94a7384e483c10e8f351bd561767ed985d250657b40a6838b320a4b14729821d1efe664aa5ad28b226a4aac1c583c928f252d46ea92172fde0b947bf90ff04ea5c4c97b8f7b1c0e53b490e93432a5e5a527c2ce731bae24ecbea845d11fe1d44cfb894122c205e42d6889107f20f3494183352e36709cbeb920ea1174a6c49d8943300a0d54bea8179054e39ccd2099f706fe110485e9bd521163e14b6283e508ba5dc49e292151fb60874ce68dd5234939ce739947b127649c4be39bad128549c6bea817924e267dc5e1922b34ce25149888b8316963d6c59c8fa1366e66e4c258f8b128216a41bf838b071a4aac64e8cb32faa4cdc84a922b2556699c4a2837f266e67dc4a085a928f60e3449d8dbd1fa244dca5a894306aa4034ad493bb127a200c7164fd1afaa48ac49d92ab34ce25141bf933733ee2504a3d8179226a23fc4a18355201a4eec49e8fd1241d4256c7d9979127a2b2480886b31f06706c7ec909534f549c69428942a8f75f540bc922b071a24ec1bf89472556699c4a29a4133ee25048f2830728f2104c98d8e7312864c441aa9285201a00c4a3d893d21fe1acc4008f530b524cdc7c198091fb21b7c378886724e24c34b6e9216a4575f549158179250a250a855d47d21ee587ca8292e31a566142bffda7d2c6e5f5cbff522ba4560a9c855893b07fa67fc1fc97d5127a0db44a1980505b65c6a915c1792fa967fe15390ab33fe48acd3394f12622251464e8891080259cc4a38b4b17063e2ccfb894119662f0cbf192950b521acc7b58f8316963d6ca9399b92f0a63bc47e8e6d2f56619a94ad84b34f64a5459c83ef12854a567d09b37128216a43598f6b1f062f0cac69c1b2f0a63bc47e97ab1cd969ee8da8f452c3a518cd3d57e3928a67dc4a085a90d663dac7c18fd9128e1fdcbf18751384e4a54a1086df11fe23bc945913735ea41ac3f187e1109e6ae2d3dcd1b236a336cadf8fad2bbe4f8c6279a1aaf575eac5645673b3ee250435985a934fa6aec7c19606a9e305e4bea56cb92760894b6557d5927e23f449f858d2faa53c4b399a7b054e67dc4a0893b0b52645c2809491235e554493f9903127e1634cfb89410b5246bc72b90c90dee)) (q (ReplayFast.packedGroup 6 0x6d12ce1d7d53385555ebea9556b4b35f54d2c5b0dafaa6c32d68d7d535a16ba6bea9ae8b5bb5f54d6e5a85afaa6a12a5ed7d5297957c6bea95f0a5f75f5497d54b9afaa52e2737d7d51cdd3fcebea8ff2b4c35f54d3050d7afaa435abafd7d52ebd47eebea91faa1235f5484855fbafaa57ea813d7d5204e252aceed7d533b93f56bea8fd4b0a75f54c2952b5afaa4ad44a559e5afaa6792ce7d7d5339d652ebea994ab3235f54cc8556fafaa55ba967d7d5259d59eebea967aaceb5f54b3a55e5afaa5792b1fd7d52c7d5756bea95d4aa3f5f54a8f5549afaa5522980d7d52601535ebea94d6a1bf5f5486f5493afaa524aa24d7d528914ae6bea92b8a3ab5f548ea5a0dafaa6832abed7d52af9432ebea90caa0635f54818894aa0d35f548345007afaa401a81ad7d520695e36bea978ca0875f54821557bafaa55eacc0d7d5330137febea8dfe9c7f5f5471f5b61afaa6d82bb4d7d52ed16f86bea88a312953de6bea8f789fbb5f547ee5015afaa4052746d7d51d19574ebea95d2a8b35f54a2c5b51afaa6d42af3d7d52bcd482ebea920aa40b5f54902511dafaa447289fd7d5227d447ebea911ea5e35f544fc894aa7635f549d851ffafaa47fadb9d7d536e545debea9176b0c7618c7914dfd9bfa495ad21d4e733a24b7a77fc945193a686cc48559d99665672d75daeb127537f66fe83b4b147628c77f559dab3a690c9f15851b0a24bc4df09504b7eb6cdc7d09bf51671395672a8e5d0a5656bac1dd63b293b5274c1d9c212a096a1ed4392e2afab5f544a44ea3927a595475158eb970663acad9942b37d638d2bcecb992f396f06de08b4aafab5f54c418179250a250ac41d883128e110498898831a3a251cdea82fb128a46d464e91e52116419c5a592e516723e848e89b1530fa523c66d8cb31ce616b4bea9a4133ee2f0c4a0893b17065c4c85e9b35337243fccbb81b9037e612c7989bbf2b1a5874a3195bf369a2b24c63984f367e4f8caef947d30464a947ec888f2da96d361b69b4cb107422c49d988337aa0bec4a291e525ca523c84590671ce616b4bea99f71786250449d86b31f064c445c190d12dfa148495f975136462e6447e931d0c3e4a74be7954735ee6b64a9552bfb7aa0bec64e8945236a32cccfb8bc325ca2ce47d0908b20ce2d2c8e89b1530fa4c445c199b930966cd495f961d28c6336c88784411a3656fcd9f93e32bbe42acc118c4f3625620e49e98831285443edea82fb128a67dc84590671282479473985ad0d66443c7338e6910026022b7ed9f72116419c4a09bd523ca0bec73985ad0d662514b7e8e671cd22004c0456fdb3ee25049729bd523ca0bec73985ad2116419c3598f8326222e0c64e894516723e845a591d1362a523c15397d5178624ec9a596fd088269f4b899ad92f9d5bf688784132dfa5f5cbdc857530aa56c2b7ecb4b30fa66e4c258cb32dfa5f3aad8c4b92b61443ecfb8bc325ca2ce47d0908b20ce2d2c8e89b1530fa2504dea91e505f639cc2d686b31f064c445c199b930965f5464e8945291e32cc49d971335b25bf4be75bd5a1160a9cbea893b37aa4b64721910f088a4a0adead7d537aa251464e908b20ce2d2c9728b391f424744d8a9bdf33ee2f0cc3e93c31592631cc18984b19664c445c18f1d34f54b96739908b027604d49728942a91f4c4484582a72faa05e4a478945236a32747398e0120ce2d2c66d8cb3348267dc5e1893b17063d6cd4189471a3a0dfcd3e8441217a6f54d5d81051a563f6c59c8dd723a23e84d8a9b353372612cbad8fa120ce2d2c8e89b1517065f540bc82a7348267dc5e1893b2b1a706cc2381d115925cdc1b6998501915d6eb0e94632b7e5d6cbea9bd51a560dfc0bc908b054e523c4a29abb34fa46d464e9067196639cc2d699f717862504401836d065e24f456486b328323e0cbff90991122653462694b4aeb70cf4d1b8c4d34364f8caef975b1ec65fbc845894520ce39cc2d699f712821acc9618f831a6e34e443a96b2a5874b8c96157ef927a661484952bf9f426c545e192bf1e395bf65a58f8b34fa23f4ac69a7ab5076a0c1538e731c0224ec7ed8dd52dfa0e8c1d397eeadfb67dc5e18b832116419c5a58f5b1ce65bf459c8fa123a26c54cdc984b1f160a9cbea8179291e251464e8cb3257e3c74d3d52a5afaa24ecd898c4d295a4a92d41d08b054e39cc5c197d502f2523cdea814f33ee2f0c845906716963d6c9e18ac930ce66e4c258f8b193a25146598b39383669ea833c2a72faa67dc4a09161128a05e4a47508b854e39cc2d697d533ee250449d929b02f2422c1a882fb20ce111403b9a83274663f422e838d07160f24b658e531c4e3944cec97e702826554cbc99052022586c49e87f7294e44cc2e98f50afcf676480997d5253605e449d908b06a239cc9d183c92d9601dc17d906708ba1114c7e82a7071a0e2c7298e271ca26a0c49e87f725565f9c4a398ed2f8e37642d699f712821acc7c194a71eb23754af69979320a4044b0d956722663d443ea90770ba263fcab959d99276422c94d97d502f24e8cd41893d0fee4aacbf3894731da1114d2099f712826764b8990ff1e621be4a8987d5317d422ebea929b1ce616b4cfb8941127625148b08751211644dc74e86b30fee3e0ce13928b25426c044a291b519663274cfb8bc325362e0cbe38b391f42) (q (ReplayFast.packedGroup 6 0x3eb278bccb31276313c8bb97c726824744ab3893d28e6405449f90d11596434c7469b732eb26c944a38e6f341a5e3498a8c9f1696252479793b1128a622ce15961f362632eca9f8b831eb6549c5cc8b391f426cdc9db994525a65874ce8979f211a346c4a18edd21364ba45e1835518c62ae4a9b91691e2e4c147c8949cb857666449d4edd927650ac76e8c6338566b4aab3db25128e559c4a295e73249559e49d917700ee5d9c2d493b12ace491c7079137364a64944a352479276250c1af85a92762559c4a49247052a3d64d5392491f9e24ec923894912860a541af8f59354e16a49d8956724924f9c2948e30a49324ec1af807724913d664a1893b1eb216a49d8956736e63a34d9289472eb21fecc079981262e3a34db9975927624d04be385a9301e66048669b25128e37fc9b785290ff61acc25f936d321e38c4d0f94371dee2254a68909d2d61491e49d894326825f1c2d493b12ace1acc2949b731d1a6c944a397590ff612fc9b692471eb2603ccc08dff26de433498b990f1c627094a1b8ef7112a534484e96b0a48f24ec4a1835f00ee16a49d89567248d4c5e49d835f00ee59fc88c93170de655f4b1157c7af8e2522d92c9492f8e6c92d69c5a935a6587aa91d52312754c2e49d845500ee4c2c6ee90ff1e496c96d929b8d220651649a093b1356624eca8f8b8326822d2c7ad8b391f424744d8a99b9364a6e345e1984b0b52553c9d894591caa587ccfd9b352c3a24fc9849103129232cc81391b52b5e6b44c0d8e6f2a2a250c62795910e265584bac978d0f621eac1aa8edd1cc64ff4a5d95a7224e54ccc5496d3201a5d1ad59c93d35666a748d08e6f33865d64db0942ea6136c949d8956e9e0f1144783561fa3a22e0c5e192f5309d58eedfe963b260a587c9849a872a09440e49d8dd91291547e49d93b112923764a8f5b25b64a5da449f93410d5e16a48815b2592765da42d4894508aa01dc9d89b2502060784ad79ad125365c448b597673366435caae5b25b64a24ecd6895af2ed24d042d496e3127a251422a807727621fcc1a88e6f204e5454dcd98b328d63f3cce7950d1fd23a348bd5b25a30624ecad797692dc6251422a807706a26c94ddf968b1e4a62cca8a5b2592765b8c49e894506a225246ec95af2ed216a422a807727626c9444786f92a2a62cc7e7926d1eca49a42609aa12f195b8e49d86b30a5225149d883512dc624ec9d885a92ace25141a8845500ee099c9a356e3a97e4ca4b7197672c0a49ac49f8ebf2c12034cd8d56e392760cdc9d889490b52559c294951f06a25fec22a8077035e5b8c7dd8f41215a41d41fe83f9268e49b470e9628a0eb224425f9aa12faa41d44a553478a524ec4a8f86b31bba49b46f99605127e12fc9a34df39c1e37cab02d76702e649aa9a0d34112853e467c89605257543fe87f9744a6834d0449f96ad297a251a714d46337ae458464f56ada68224fc80a894929764d4a9a0d3b112924d047469b732d5a24f42948e29128e5d64c0d9bc69c534d047378e292666251449d807712924d047469b732d5a24f483c8e6f341a3c3c7bb978d0de65da43fd835527624584ca79a59127625249a093b12d5a24f4bb496152ece630ca895a59ab5e6964b11913735d23c94aa48fbaa6674d04b56893d36e63a34bac99109f3b313cd0d5bc792760f944a29bc71f39630ec619137266541e69a09b731d1a5d64b56893d0a524ec4c0d89450b525ab449d835f00ee24f49d89567127600dc6e68dcb127a14a483c8e309f3b3e7449d56ad92765ab44a2835f00ee090c9a09b731d1a4054bb393b12eb25da4ad78e6f380257ecb9599dd226e3ddc801927924ae5454dc483291f9e3c94022833501915ab69a08e8d38025f54b565341b61a251c4a483e529760a749a0500d84be3ddc49d8949201a44ac9d89459332256bcd688e6f2a2a673c3d883551e563a34ad38f2127fa54ecab1550d8a5a14acce7519381fa0e0c8c94e55a02a520c72a950d3695403649d8f4120193a4649d93b12955426e84d9b3f30f16e264a28075371140eebea903ab26f5f54c9b9b671285598ebea96629fc75f547f18e91285a13f48d49988b21b5f54c86581bafaa606a999d7d526656506bea9940b01b5f54c065949afaa6522854d7d52152252aad7d7d51fc5430ebea90c31295439ebea90e6b0175f54c054ebfafaa3afadc6d7d537196fa6bea9be8b6235f54d885365afaa4d928c3d7d5230d3d76bea8f5cb8075f54e01894aae0f5f54b835623afaa588a7fed7d51ffa252ad58d7d5356158cebea9632b4935f54d2456afafaa5aba714d7d51c515cb6bea972cb24b5f54c925447afaa511abf5d7d52fd5440ebea910312954686bea91a0b5a75f54d695a45afaa69128b5d7d522d54ea6bea93a8b5575f54d555b55afaa6d52756d7d51d5969c6bea9a70a28b5f548a25425afaa50944a55c01afaa7002e05d7d538154276bea909cb1835f54c605b4bafaa6d2a74fd7d51d3d5fb6bea97ecaedf5f54bb75b03afaa6c0aa41d7d529054996bea926512953da6bea8f68ac075f54b01558fafaa563c4a54fedafaa3fb2a0ed7d528393f5ebea8fd6ad3b5f54b4e5317afaa4c5c4a54f41afaa3d02919d7d524656f4ebea9bd29cbb5f5440c894ab79b5f54de650b1afaa42c2829d7d520a56e4ebea9b92ab975f54ae55b45afaa) (ReplayFast.packedGroup 6 0x4b6449d8173355625248ef96410b5a58c49a790150d1a16cc34585b5037667bc49d92d9202a05cc10a92f93556535ca249233128e13ec8f759ef928a01dccf795c4ac834b6449d894923be5854b2051df92763c5c96c893d2956477c0a390c335f62512bb4cf1719b546768ce98329e2f250c96c893b1e2e250497c8215129205ccbb491f51ffa6fc403591bf07ca3c1c11d8dc706aa4452bb4d2d912765da478b89411b8e3ff44a483811e5e08548f98e91127a12fc3fd817323ea438c8c1888f2bde643cbd497d3242a250c12f983c9b8f3c5c4a089491b8e4c6c49d92d91e2e250497c82151ffa05cc8fa806b237e06dc19b93249ffb3ff43ec97689ffb4b6449d89471e2e250410a97691d2225240b991f523063ff4df89459284a251481393ed2022457aa2cd45925e13ff696c97691d2224f47978ffca04f1f74bb452f192764b6478b89412ed23a4449e87fb042a47cc978888f2fae6e4c8138e6f2e4250747779a96a8b34b6449d8f17128208540b985ad21715da64a4893b25b25da44a2945927b23c5c4a092f902e60854a5596311bb258548fa85ad028e4e748c1823b2a461f7c9898943053a377cbb4956f1289377e4a383e52ff644548df806b36725c3c12f88911bbe5e02a91d2d912763c5ca5587f712795da696c893b2ed23c5c9ec94ab322224f2bb4c94312764b64bb48f1712824be40b9821512920a54a918947222e0b8c1ef94f934e256bcb7a53d992924b6449d8f17295624f49ec87130e2a25040b9821523ea460c867941ca7b34b644a0817327b14a3e0f391bea22f24ec96c8941042a4be40b991172c624a3c8fa814735fa0d9c6e19bb0aa4724ec03b952331a160f6c1e9c2cae1f25241f2970eab975fd4d2e5ac792764b640b9821525f26b1cae59214b4bb327cc149a5d3075634649d92d902e6085497c98d12ec153e696c893b06be53e4a8d52d9a5b224fcaf99431127957ce49d95f31292702c811976528ba6d0ca779c0312895d964a1893b127e2524af982152046702cbb293fb1c2e4b6437c9aab295a4fd47eb9b930b1a223c871972d349a3bc4a2f502392762524af981471e52085449f90231ed1702ee05893eaecb24ec49f969b05325d92783c93b06ca3c1ab96d9bb097a6d82818d6030e5a66eae01dc032be5572e49d821525f20e8c1d081aa9ed324fc7b495cb27be40c26e3c93b042a05f40a290b8ac7760b4bfa963a9bc724ec4a2835f00ee252422a83e51bc60b0a6e1c93b1b86371c0be9b38ac4f24ec4a48945042a589a96cd2d92e5a251296cc949127657cc1a893012ed24f1c19f92d929de5824daf893cac1358246fd80b12382538aa81c93b25e2540a8dbcd1b293957ce49d95f3172e46dccad8b832a4a4edc55c8e92aa4b24ec8db995b128254944a4989f128a57cc49e947315962f0c49f8f8915726e94c8990153556579c8738e5d2415644ec899b7b304946deaf99b8b236e47445a58b9735d6607a8dbc93b127e5494af9893d28e62b2c5e18f89236e2ae495e5525927e250480a9525128e6aacc4f89451ef25122a92d3111282627c4a29525129268dc4a158e79c7e639ad1bc5a9127e6ecc78b98539276614cd559a37111e52e47328f3aaa4b627c4a2893f3556250480a95f3127a2524a928943127604cc1f3810504420d5414e985300765254a2496a326560994c2d8e33251a48e489b99a2aa4b24ec4a0893f313e25145c1894922c22f0caf98acb2c964bac59c8f95280a3274a92984b367e5a1c6318f17127a51cc66d901535562e5cdbd8ab9327252a4c75835530a654dca2498251a3a5d44adf9487305a426caef967f28f963ae49d8941313e25145c1894922c22f0caf98acb2c964baca028c9d2a4a612cd9f968718c624f4a398f1719b62e5c62698eb30f2577c7a79823b0463a7ca3e567f9e2e336cc11589f9292250c49d989f127e250480a9aab2cfe63049808f17053a64bab3fc93b127e627caf9893d12823c5c80a894712860a74b3f9811232659b4c299ab11fd9464e8c98946acff24ec4a38943127e627ca8384552be601dc49e894106a24054d5586af0b524134b3f91650b1a4dfc94091191e6e6932c4fd5f3127a2504c4f8f9b128e250c49d8f171e5a68cc2d7913f223a0d4449f901535560a74d1b8269351e6d543578587111e4fdcd268f7120b61bb473285f10f4a67d4a5f4f9bb13e59d449f589fabe624f44a097ed313d68ce49d835134663e6ca455a2f8f3e1e749809a32b51f24ecc089a8ea9df24ec6e08dc7055a53bac4fc93f202a6aac357989f0b1a6dec9409a2f097a40d47919b612b1e3b34a578f270e4e3bb4a3a5a2f9276223cd178943053a52b4daa8ee537256a3e49d8f17053a390cd47576f90021404bb7906909763a8aaf9c93b128257cc1a8893f2ede01dc49d8801127e14043589015097e461cd7b9a12abe72514af9893ea3c324ecb0d821523c16c9656598669e2f3c5cd929b0d128d68c665992df34626f8a78bc93b1292376478b893b189e45dcbe3934123a2559c49e9473202a24fc8688acb21a63a34db99759364a251c7379a0d2f1a4c5464f8b4b12923cbc9d88945311670acb0f8b9917062f0c59c89432a7e3d6ca938fa1366e4edcca292d32c3a6744bcf908d1a363b7484d92e9196640545cc9177170624fc49d91b928e6434455c9169308a)))) (q (q (ReplayFast.packedGroup 6 0x3a3696c893b36a256bc8ff913731825d9c4a086b31d1a42c42d4807706a23c8cb2a949336da12e475091e121b249b4b7a8df32026156479b924ca5f74bec49d513192764b644a49615128220049e150a9ab5e13dc85491312c7e5e32ddaccb3376a4f8c7cb8cc731e23322b61d2d912762524b0a89412d8616a48e256c3a5b224ec6e58dc9129258544a09161128a0d44b61953d128547164a192d912762524b0a894122c2251403b8351006e65b496c976912762524b0a8bc332b62e0cd3b8b391f424bac4a09b4115923e54cdc984b366a372c6e693e915723e5c8e2961d1e62251c8b08c9f196658e48ed8e291f3a4f8cc0a58f1b1e224ea71ad8791d3e327c71a5a77928625242009a76a1bf250486f852537996ed680a9879376a6c4a746ce8d29456c4e6279b12b50b24ec9559a85378a473ada0c93b1e2e6d044a153c39e2e4f0c4a38949054e24f41b68e9f211e25129e1d3c322ee2524c5292ab127a56bcb4e973512894f0e96c8f1712762524c52838307024aac49e93c326023a4cb2b91d722563b6c73b4e93a5b23c5c49d9769127a0db44a482a7211e251464e91df17862ae47498acb2c965fdc5c199b930966cd4da08c4d29ce51ccc5195b334365a1c8688d2b314a4aac59c916116964744c569b131d5a45a45cc86af20613b6ead78edab783613cde09932b14b3c5c4a4893d314a25141b682a7211d629678b9769127625248ef8bc31596592c55c8e932fee4b4449e9473314a2ce48b092b71696612c8e892d32e6658747bc97ed1d3e6d0464e8d1d189a4c44d0d98ad2d0e6c4cadf98792bbe608a7bccf1725b224ec4a491df17862ae449e98a5167245848e89733169643447bc8c9d346a0c3487395a733222e0cc56944917324b6449d9769377e252449e8e9f128e60cc8ef8bc315962ae4a39964b1d265fdc95b984b33f6347496892d32c3a45848e88b4b1f1e250c8dc9a309ef33a7c96c893b2ed225248ef8bc315962ae449e94732c963a4cbfb98a516724adcc2592d125a645848e897332c3a2d2c8688d1d1ef22e0cc569b3f2d0e56fcc4895df30466ff47c79449173168c66959a309ef33de4cc858a592762ae44a498a323be2f0c49e94731596629478b92d9127624f44a49657054e0db4bf69a352362439c1888f6102ea57c4dc758a5993a6294ad994492f396296c528e9f128d629649d93111292477c5e18ab91d262b2cb2597f7170666e4c259b352c3a3a7c68e8f1712764b644a483e72ff60a9c49e836d377e4854b7f83fd1a5662947a25663acc64b62df1db3f37c53d16d9f9be2aa7f577cc115665acca4b62df1d7692d0e6244df15641970625248b091d116966e345e194492c3e613c4a49161274e2d2cd758c9d2c822d2c5c18f5b2a4e6e345e1984b2a7e3d14dc5958d2c3a517cd0d9687316a64dcb0f58b5aed23274d8998792bbe3d3cc11d76930455b4ebb49b132da65fd4c5a8e9f28f9517ea2f85a9111e3dac7c1903aa8bf24ec78b8c4d368224f2b3dcf17127625241538e4325b224ec4a4835108aa59ec4a49b390b523ca481a945f127a483c7c18f271cd66e6ab3dce971e413c9e49d95af06a23c9c37890c70f7252fc1348942b67324ec96c894102e66ce2907d5af0b52483c7359b9aa8bf252478b893b054e0d44b9b564192764b6478b9641128240544a49449128a0d44a2f967b25566d4471f963326225a6c9ef926b2caa24f4c45904d25b2250480a82af263644acd619598a09b66eccb4904d12764b6449e836d2ff610040278de732aa48a491f9b1f21260f74cd3504d8b5241349858f37373566ee49d92d92c8225044a49449128a40549ef926b2cf638fcb199655127a0d44988988b28be5a6c22a807735561be4cdd97271bce090cb788f2900923c8c81a84ff1eca646404f98b3261566ee49d92d92c822504a248945202a4f7cb3d96330df24c4403b945f355666ecc739a390b1a223c82684ff10061c9c38f864f2f4a4a3a9efc93b25b25124a2f9641128a59ec988969b08aa58cc4a08949202a6aac9ef82af2ede622c98d8de72ee2639c0f3858d09fe193a9efd2d912763c5ca2489452cf6517c1a88e3f2d3658cc4a4900b1c8668e46f38f2927be41a2d1cd67b2c6659044a099bb31ce12f427f9068ad3724ecb4d9a38a74f24ec9d392d8acf724ecb20894128926aacb3d90912602517cd148942acf724ec96c96412892517c89b894506a2250480a9aab2cf64b64df09641128244fc88e944928be25144a49aab286224f437c988b346616342d4888f20ba6934b008860acf759eca83926b36064ca4bea986ea65301dc994920320be099cb0d8fdf24da377408197b6b4673c5c96c86f929de6aacb939955263668cc85690530c7e580aa18dbe128614e6e0a0939b32a95e164a08945128e5e14a818949128a6aac80a894736a25cd4a18893caf0b25044a49aab202a6d44b9a893d3606435cbc2936325995cd678b893b054e5cd4bf69788b44f3c5c49d94ef06a24c6c7909a27211d517ea2f8946aedf5dbc49e545f911e1634da8964112826aaca2f9b7b2695512678b94492c8225044a49bb30b522502dd9dbb330a6250a81cd03925b147564a0901523aa4bf4a418e3f26e15126ae99448a38b2e0c8e2560391222152a24d6411282512495586f92c05512680a9aab2892251c9a98942ac83) (q (ReplayFast.packedGroup 6 0x4f1ccb49b390d1e553c6ee821d044a567cd0d59099e2e24ec4a482a7278e4b6449d8949321256bcdd0894736a237049808fbb362269848484dc19e2e24ec4a48dc11b7a6ce48ef96c3255a55bc1a8967900ee377486a924301c265a415393c717862d2c7b7987d23a24bd4c18984b37be4b4c59c8dcb1b9a4fa4da08ac915726784b7f8cb3044a567cd0d556f929236f46e09b3933ca447cdd089472bca2512cf2dba1128e6794ab78944b3cb24eccf291df042a0d4403b8ddcb3cb4b6449d91df377e250435999e524dd5ff6bb489472ffa60b4bcd8e35302949be96c893b2ed22f0c93796c3169661f45c199b930966cd486891df1b9637349f499c723a26e8468d8947317a251464f835100ee6d045649675157237745cc958d2f6a0884b0e9751167267ec7c792df367e56fcd2e8c4f22d162f6dd089411d3e251a937d6c337153dbeb619b8aa3bf477c7b789453742251c74f89409edf4c4478b893b23be25241a882a72e6e2b24b618b831ede49bc5a58bc3317a6084dce9b353372612c9e1559f92760d44663959f0616664a9e1d1df12825b0c2d48cb327861accd0d8f8334a949be78b893b25b2252415396ff06a265a403b8e4326e649bc110936121f666a4b46912b02a606cad0dd7693742251c74f8c9f2c3a518cc0a93e3189e686ab3ac94127866e844a3967521bd3dbe78b94ef1291477edd089471286477c4a48e9f1e2e4b6449d83551ede0a4cb7f8215128a589c03b94ef2ae2538cbde91232be9477e8ef8ac925f34b6449d8f172ed22f1497c8b832d862d2c7ad9b9d3372612c4a18c4f32ca46e40b99ba1129258c47c68dc3028e62f47de9a431dfe60528efc93b29564b62dd0d2d91e2e24ecb618b4b12920a9cdd08941178a52acc848dc325f208540b991df15922ce45c1963137ea47d4963939d2dfe4b24c5e98c721c65fec0a39b35230608ec85a961d1f0661c44a28c9d19664b3cad791b5239e40e40359415216e48544489606a42b5da497c8b831292477c8e892152e1e0e8c6268d1d3436418281ccf1712764b64b618949054e6e844a08bc525f205ccb18821523ea6424a558ac925922e0cc5e823b273a5fecb7f90b5258e6fd4d9a961d1b86051cc388945193a473ca0a9038a0c34184df451cf9276051c8e783cd1a5601acd638d1d1e896e8649d9ba106aa250add0dba1128a4f0cb61993726223c5cbb496c316962524dd0894534926e2cdef987d23a24bd4c188bc330964b4cda08ac919663a7c68e91b5193a2e0cc5e961d28c656fcc368f1717066e844a295d32b5e2524d248bc30b5247449e186b3054e613cb2091d520164062c36db3f3122577cc369822b74324ec9e18949054e0d44dd0838105f209849ea95af00ee1154d0b83212ba64cfadd0c93b06a24f0cb6186b30b523e0c4a482a73742574cde985250a42535cdb08e5f36e6571cbea900b288d5f56bea98c8b7a73c5c49d96c312926e84da095d334924f0c1a885a90d666f4c821961b291a1154b32926d2026483c7ea87af301a154c865993ea9af4f0c29285212caa535cdb090cb0f0656bc8485ba1a5b224ec1a8894937424c4422a8e96b74324ec96c93c312920a9cdd094e306a216a4359807708aa4c44cb693c32d8664d498896c327861494ad786b32caa40d4b3d86f710024fd2cb6d0432c3665b46ea8fbb2b59538e78b893b278e0bf4a715ba192764b644a49b4137420d442d493c30d660a9c03b8455347a24ec96c845500ee4f0cca59637348a595486c90131fa9691649d93c30a4a1484db0845500ee5b0c4a49a452b5e16a435982a72c6e59547ea85892026599410a9493223a540c85f90330bca6c3ca5885f120a25a42d1edbd32c6e68f496c893b37a6586c86c8ddd22c649b48098103225658149f38fd51e52402cc315a3da08608540b9893b128a115403b83513479652e9e185250a426d84b6189492b5e16a435982a7329645dca8184f70a6a42fcb9c91c8ac6f24ecb6189492b5e0d449e186b3054e397cabd86f72cf658dc9fa5ba1a78624ecad7826706a201dc22a9ba131664c0484b5177927625241a885a927861acc15391772c22652c80395032016660ab61d2d912762524b6196151282458420082a72e4d685ed0b893aae4f4b6478b893b2e4e2514721939b21595b0e78b92d912765b0c4a3995b129269dcb0a894122c2251403b835136824f0c15385a9226256bcda892fb223a447ca818e4329de0cec8489955226e6b2c85886712f0a69549e08e8903c23d4c4a1994f36215e1649d92d92ed232cc4a49a772c2a25048b08c9f1786656c5c18b391f424bacda08ac91f2a66e4c259b352f0a5634b0e94631f3a4f8cc0a50b192764b644a39b512b5e25048489137216269142d486b320866bdc854989d21b2698c80995571dd66a9297dc93b25b25da44a496151786656c5c19a7716723e84975894136822b247ca99b930966cd48b093c30d665e14ac6961d1732251cad79131157216a4b618d1b193e251465990d11f3a4234adf92fb31826ed4aef949d1d1a58fcd8992d91276656c4a49615128245844a295af128e4becc60976722624f0cda096c31d1a58fc808915f1e5e6d448ff913727825524b9d8942b62756d465d9b132ea252a456f8add0a5e410c49d95af0dee6d448ff913731825d9c4a2807706a2586c6f996231285) (ReplayFast.packedGroup 6 0x6aac14e95d32b5e6d849329090b55724ec4a289493556251c4a1829d23260f9413495772cd96aae4a190d1278e4c4497c929137425da4d558b99259658545a58f5b2a4e622c5649b9d276e6514c15893d097e1acc40089492c9632cc64f89452fd62f0cac69b3f211a3734b0f85a9305a521c84d8cbb2bbe3d3cc9a961b2ebe55ec3799145189e676ca4e8d1b111e3e0cbeb8f26b26b4a44b0a988b127a64d498892f921a24f1c94892d912766e84bb4894500ee622c49e961512926aacbf58dcd2996478464f8b4b15926e745e1958d1eb6549c5cc93b7328a587cc16909b259660acd9f908d2bbe3d3c6599487197612fc35988012caa313c79786f322564514a7299db236d478694892d912766aacc45893d12922514bf58dcd0b521accb25807706a24784b0298cb1bba5394ada4dcd9276251403b8ed2b1174b6449d8949128a622c6e6817526360d44da88947342e44ac4a1803129f56d46da8893b25b23734bb389492c9647ec89b894500ee0d444a19a251e52435c7f98f229b9b4b64988893b1b9a53bc4a2807733d2372cdb195b4b3d3434498893c725f25da4a778dcd128e346c4a1961536a256bccf490f735562e649658b4b1eb6549c5e1984b305632cc64f8ef5299e518cadf8c4f2e3e63149f195df367a2ce4b0f954f2c756cf696c929112762524b258945367a4d926e6d2d912764c444a489453116373498d9a1708aa654c79089431276251403b8351006209a46f195d89b9b373449d92d92622251422a977101fa25241c1893b128a11544a4807706a2250c1f282692a6e37f26e6d4ef1b9a3cc49e390d12ed26aac5cc92cb2c2a2d2c7ad95271786612cc158c9f37165634d9f908d128e32ccad799e923b64f8cc0a4dcda78e4344bb4893b26224b6468d9aab17324b2cb0a8b4b1eb6549ca778bc3309660ac64f9b8b2b1a6cfc84695bf128e2514ada822101f234ac6e6974aab6b4f1c868931125f26e84bb492912c2a223c68d9aab17324b2c5a58f5b2a4e2f0cc25982b193e6e2cac69b3f211a56fc4a38cb32c3e60b4a43909b1976577ca4e95b5198e3324d2a87bf0f726ee4741561592864f1c96c893b12925854d558bc3378e5634cbe9497128965f659c997c9b9b5da46598dcd1ba64f04c249648b78f24ec9e390d125f25da496c9aab17324b2c4a496151786615cc25982b193e6cfc8468943189e6f1ca15959d30293c8e79192912b5e6c0aa77cf1725b224ec4a4894529de622cccc5aab92764a444a2901535560d4437c989b1d4a68bac4dd2d9374218f427c99baafd724ecbf5989a9f2b43449e392d912762e6459c8f95276e5634b918bc32c2a6f22b25dba12522592cc889c2b0d6612fcaf2888f34f2200437c95af22861cd481a914528d26e6ab25c93b25b24a449e399111592592c97592d138561acc25f961517862ae44a1888f299a69ccc25982b25224b649e392f91276223c6e18ab92c2a2f0cc888ac93856327c88f88012b5e50e46279bc7128e5224ac69b3f28564234bb4959d30295226a449add319969ce9e3929112766e84b2592eb2a4e66e4d398e69337564469489ba11e2e24ece158dc3128a200403b8351223e644437c9b5f2ca23f94b4b853735ed70ae78b893b25b2370c4a2893d311653bce158bc3344e2ce48e898db15725ccac6dc943278e3c5c49d931125224b646e18945127a622ca779c2b17862b2cb2592eb344e2ce4cbe9405193e66e4c259b3f211a636caf28351053a52b41349a8f36aa223ca5f8b4b1a566144b0f9aab0d5e512cdcc90dd27321e94c8c8f710dda13e4a1b5851a5f26e84bb48cb3305a521cace8cbb2bbe3d3cc2895b519921efc62799dab1b74b6478b8dc3128a24f4c4594ef38562f0cd138b3932fa636a741c93b2ed24be45cc8d1b128e474459c893d28e62b2c7418c4f157264e4a159bc12b95636e97c93c72522251c565964b25d666e4c25940523a22ce4c6d958d32025ff4c9c984eb44f4c4496c893b1b86251403b83510442689cda3817501f26cf4ba555e58b524a426e1d2911b86447caf25a2792764b6411080773116689ac4dcf171276626c1aa80771f7600c4ba14dc392864c4449d9291278e370c4a39b09321a2d2c7ad95272ba652b4dc995af0df24fd414e93a7193a0f9c68e8f5d223a2f0cdc58d2b30965634a029be2b21b4a4414e95d3223e6434da29662b61324ec94893c72ba634744a38dc316723e8497595271eba1be4ad78bc332fa612cac6940512860a741f294ad37264fd43d88d2b223a3d1464e919304d26c2475c511db74224ec94887ab0df2223c2d4911d1a6e620484c99c12d7e6e6c8cd839126a53a969489ba10d5e6aaccdd858d1d4a3ac2a1cd291374224f425f86af33761634a1c92b49b876e8494886af297266ea948d2911291575628095d4a5233c5c96c893b252225040b98dc32c62051c7de8942a5234b6449d8945128205cc10a9291295642e48fa893d0b5a460c44788013281434686892d8a78f4c445c152f998c66e8696c893b374252ac56492f912816e86dd08947278e3a7c4a253c79e2e24ec4a482a7278e4b6449d8f1723be6efcb6199e512920a9c72182f93672447cd7b835100ee3772b61cf1712765b0c5a599e512920a9c1a8973715926e74def982126222e0ccdc990925924b4c59c80771c8632cc8ef96ff29de))) (q (ReplayFast.packedGroup 5 0x251cca987af127a574c1f38e7728060e041c19373263624ec7619178a8074c4449d894704420414a0193d71c224fd4c8c88031e8d4be698892f92ed26e849489aab2c3e60b4a43909b2bbe608a868d769278e4344dd09291262224ecd5592d9321a493c3578b9936be24f4a398acb2c9656bc68e8f17193a2f0c5a58f5b371650147ca99b930966cfcb4395bf236a574c4a39ac5240a4aac8e88ab935d6613ca4397072426250c59c911136ce496a927d769278e6aacc86964b1e66493cdaf8d1d1e2e32745e18b4b1eb66e2ca028f953372612cd9f96872b7e5da49489aab23a22d2c64e93db30f2577cc11524fb5564a4492795af0df2574c80a8fed0b1a61fcc058fdd0fda16a4c3553dbb7424f1c5e1948735d6613a799d3c72ed26aacc868d1d1e2e32745e18b4b1eb63cccdc594051f2a66e4c259b3f2d0e56fcbb492f935564a444a18c4f27b650acc1498792bbe608adafd3c7374224ecd55976926224a4497c990d111e56bc37c8d1d1e2e32745e18b4b1eb63cccdc594051f2a66e4c259b3f2d0e56fcb2591b52ba6251c40084bf0d666d7ccd287353376250c62793db277e0d54a15935d305200ecb83961f2fe93cce9e393112ed224ec97c9291355664345a58f5b1f2a3c5c64e8bc31a3a3ccc91780cb01be24f4564961730ce2e64c2b940530966cfc55c96872b4656fcc16909b2bbe223c2d48c4f2daa5b4a917d3c72ed26aacdd0929112764c4496c922f1be21ec40388dd1321a2d2c7c5964b1f2a251cbfd8f17193a2f0c8da95d31a3a32cca93984b30566cfcdeb98912b7e577c69586f92b5e6e4c8639919100624f4c4d91cb048e6f8cc1195ff290e0d2c9d4961eaa4f4f1c5a58f5b2a4e66e4aea9b24a45f24ec96c9aab03c648bcad39011127a200495c522fa45e24eadf1daab309660acdf1590d9a564f1c97c9aab321a2ce47d092eb25a23e5478b8c9d1786574c68e8947189e50acc2c984b3056518c8ce8f4530523724aac519da5f26aaca158f17193a2f0c68e894728c646747a25463a78e4a44d559769193a46d4ae98cb330b2518cc2595bf1dfe54fac86daab25b24c4449d95af2ba6251c110810507ce04cc4a18355053a6434a4a803b2d5e3e1aaeadaab100257527cacf9515961be49489ba13556370c7f14f95a78e6aacdd0893b25224c445e195d3128e3e54ac69ba135564a44a5c86af33755636ac698670266592c37c95af1fc624f44a195bd053a5254d42815b29353e56d55929137423e54a5c86af33753c5e4a4893b1e2e6aac4a38943053a464cb258eb925226aac14e8f2936c24994ca44eb99d72691c3d888033556574cdc95b61a522) (q (ReplayFast.packedGroup 2 0x434489b93c735f2551c7698942a78f4f1cd5592912ed2643492786af1a3a3c5c64e8bc316963d6cdc594051f2a66e4c259b3f2d0e56fc97c50d1a78e6aacbb4929121a25d9cc86924f0d5e460c7999b5f2b5e1be468e8f17193a2f0c5a58f5b371650147ca99b930966cfcb4395bf25f24b6449d93113556) (ReplayFast.packedGroup 0 0xdc692911d3e6aaadc6d29135566e344a4893b35563c5cae98f330f5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480008090000000a0001000000004000040084000000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480008090000000a0001000000004000040084000000020000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480008090000000a0001000000004000040084000000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 86, 91, 102, 122, 156, 173, 175, 204, 207, 215, 231, 234] 0x480008090000000a0001000000004000040084000000020000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
