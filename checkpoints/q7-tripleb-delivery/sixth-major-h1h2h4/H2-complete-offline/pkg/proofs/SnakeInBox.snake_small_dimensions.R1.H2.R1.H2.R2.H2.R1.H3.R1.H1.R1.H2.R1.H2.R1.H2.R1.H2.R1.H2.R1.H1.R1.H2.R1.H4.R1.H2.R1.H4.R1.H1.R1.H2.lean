import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023f44087d)) (leaf 0x10e18d)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x111e1c436)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe0dba24c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14585a)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x11f88e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x12f65727a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xfbdf025c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x14f86e)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb5563234)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11fe38270)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12a8a4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14a864)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0xd4da2246)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1418d2)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x107607262)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1887092ac)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63cc5d8b3)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x117e2826c)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe65c5250)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x152e9e28e)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xcd593242)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13766727e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x101dfc260)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1528f4)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11d80a)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13b846)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xf45e1258)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14c8e8)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdbdb035e)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x144e82286)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x10d613266)) (leaf 0x1ce35c63847)) (.fork (leaf 0x19224444809) (leaf 0xee1cc1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 42 4 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee35c5b897)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xb613425843) (leaf 0x114e22442)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe35bf37c)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14685c)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x120890)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x133e6027c)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfedf63ea)) (leaf 0x3703e0600b91682a04c038)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1736df2a0)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xb956b236)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a844)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf05d9256)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14b866)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd85a9248)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14167b284)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10a60d418)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x2b5)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 22 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(start h 2 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xb155b2b4)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11be3026e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x129822)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1576a7290)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd159b244)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13a66d280)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x103e003fe)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1548f8)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x11e88c)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13c8c8)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf85e925a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x168eca29a)) (leaf 0x2023f470881)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x12689c)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1448d8)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10fe18268)) (leaf 0x1d236464889)) (.fork (leaf 0x1962ac45883) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 9 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d44e895)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x113e2043e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe25bd24e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x14ce9228a)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc758730c)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13165b27a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12f82e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1706d929e)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11b806)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xde14427847) (leaf 0x121e3c272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xee5d53a8)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x15e6b5294)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd65a5348)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13f677282)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10960b414)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x18bf102ae)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 14 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 40 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee39c6b8c7)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1378be)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe75c7250)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x148860)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xcf597242)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13866927e)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x102dfe3fa)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1538f6)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc05792f0)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12964b276)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12d82a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x165ec4298)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdcdb2362)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x145e84506)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x10e615266)) (leaf 0x1d232463889)) (.fork (leaf 0x11e23445883) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 15 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 8 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 34 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 51 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de39c578a7)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1368bc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe45c1380)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15069928c)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xcb58f240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x134e6227c)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xffdf83ee)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x176ee65ca)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbc5712e0)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x125643484)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xf25dd256)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x161ebc576)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12581a)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14267d4f8)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x1338b6)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x2bd)) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 56 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb355f2bc)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11de34270)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea5cd252)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x159eac292)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xd2d9e33a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13b66f4dc)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x105e04262)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x184f022aa)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xc3d802fe)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x12d653278)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x12e8ac)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x14e8ec)) (leaf 0x20238460881)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xdfdb824c)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14968b288)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x110e1a432)) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x19a2744888d) (leaf 0xde1ac33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 43 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 27 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3344e88d)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xb212422809) (leaf 0x11361f26a)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12781e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14c69128a)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc6d8623e)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13065927a)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xfc5f13e0)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x16f6d729e)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb6565234)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1398c2)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xed5d3254)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x15deb4294)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd5da4246)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13e675282)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x108e0a264)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x15787e)) (leaf 0x7e0dc0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 6 4 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da394668c5)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x118e2a26c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe6dc6250)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x153ea028e)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xce595242)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x137e6827e)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1025fd3f8)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x17aeee2a4)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xbf57723a)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x128649276)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf55e3258)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1656c3298)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xdc5b1360)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x145683504)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x10de14266)) (leaf 0x1a232463889)) (.fork (leaf 0x19226444809) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 15 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 42 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f636c5d89b)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x115623444)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe3dc037e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14f69728c)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x13466127c)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xff5f73ec)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1518f2)) (leaf 0x7506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xba56d236)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x124e42274)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf15db256)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1616bb296)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd95ab248)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x141e7c4f6)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10ae0e41a)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x2b9)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 45 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 2 7 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(start h 4 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb255d2b8)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x138840)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe95cb252)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x149862)) (leaf 0x1e638c59873)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd1d9c336)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13ae6e4da)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1318b2)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x181efc2a8)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc357f23c)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12c651278)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf95eb25a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1696cb594)) (leaf 0x2023e470881)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xdf5b724c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x148e8a288)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x110619430)) (leaf 0x1b6334658c3)) (.fork (leaf 0x19a2444688b) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 52 7 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 43 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3545a895)) (leaf 0x31c3384f09011e2284300e)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x114621440)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xe2dbe37a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14d69328a)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xc8589310)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13365f27c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xfe5f525e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1508f0)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb8569236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12b826)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x15eeb6294)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x124898)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x142854)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x109e0c416)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x18ff1862e)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c728e3)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11ae2e26e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe7dc8250)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1566a5290)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x122894)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x140850)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1035ff3fc)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x17e6f52a6)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc157b2f4)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12a64d276)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf75e725a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14d8ea)) (leaf 0x2023fc70881)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xdd5b3364)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x146685508)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x134838)) (leaf 0x1d232462889)) (.fork (leaf 0x19623445883) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 47 4 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a8b3)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11762726c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1288a0)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14785e)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x121812)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x13f8ce)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x130830)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1776e75cc)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbd5732e4)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x126645274)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12c8a8)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1626bd578)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xdb5af24a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x142e7e4fa)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10ce12266)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x63e)) (leaf 0x720dc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 56 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 50 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 12 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 41 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(finish h)⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xb4561234)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11ee36270)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xeb5cf252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x15aeae292)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x123896)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13be704de)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x106605262)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15687c)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc4d82302)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13d84a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xfb5ef25c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x16c6d129c)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xe05b924c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd619431823) (leaf 0x149e8c288)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11161b434)) (leaf 0x10f1cb)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 13 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023fc4087f)) (leaf 0x11718d)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13583a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xe0dba372)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x14be9028a)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc658523e)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe615429813) (leaf 0x12fe5827a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xfbdf03de)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x14f8ee)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xb5d64234)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x139842)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14a8e4)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd55a3246)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13de74282)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1328b4)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x188f0a2ac)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(bitC h 5 1 5 (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 44 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 6 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba354668c5)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11862926c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe65c5388)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15369f28e)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xcdd94242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1376674cc)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1025fd260)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x17a6ed2a4)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x11d88a)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13b8c6)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf4de2258)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x164ec2298)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xdc5b124a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x145683286)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10d613424)) (leaf 0x19231c62889)) (.fork (leaf 0x15226444809) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 57 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4e89b)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xd613425843) (leaf 0x11562326a)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe3dc024e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1468dc)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xc9d8c240)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x133e604be)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xff5f725e)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x173ee02a0)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xb9d6c236)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xf0dda256)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x14b8e6)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd8daa248)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x141e7c284)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x10ae0e264)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x2b7)) (leaf 0x7a0d416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 22 5 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb1d5c2b6)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11c63126e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1298a2)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x157ea8290)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd1d9c244)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13ae6e280)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x131832)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1816fb2a8)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xc2d7e23c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe214427811) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1696cb29a)) (leaf 0x2023f460881)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdedb624c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x148689288)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x110619268)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf61cc2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 43 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 27 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3544e895)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11462126a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xe2dbe24e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14ce92522)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc7d8830e)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13e8cc)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12f8ae)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x150870)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xb7d68236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12263d272)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xeedd63aa)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x15e6b5568)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x124818)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13f6774ec)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x109e0c264)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x18c7112ae)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 40 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c6a8d3)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11a62d26e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xe75c738c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1488e0)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x122814)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1386694d0)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1035ff260)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x17def42a6)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xc0d7a2f2)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x129e4c276)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12d8aa)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x165ec4586)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xdd5b324a)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x146685286)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x10e615428)) (leaf 0x1b232462889)) (.fork (leaf 0x13623445883) (leaf 0xa213c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 34 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 51 7 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec578ab)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x116e2626c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x128820)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x150e9a28c)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xcbd9031e)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x134e624c2)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1005f93f0)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x1776e72a2)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xbcd722e2)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x125e44274)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12c828)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1626bd296)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12589a)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x142e7e284)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x10c611266)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x2bf)) (leaf 0x1622bc1882f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 7 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 56 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 41 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(start h 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x11a804)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e635270)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xeadce252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x15a6ad292)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x123816)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13be70280)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x105e04406)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1857032aa)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc4581300)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12de54278)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xfadee25c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x16bed029c)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xdfdb836e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14968b514)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11161b268)) (leaf 0x10d1cb)) (.fork (leaf 0x19a2744680d) (leaf 0xf61cc35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 24 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 27 6 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2bc4f88f)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xd212422809) (leaf 0x113e2026a)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12789e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14c691520)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc758723e)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x130e5a27a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xfcdf225c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x16fed829e)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xb6d66234)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xeddd4254)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15deb4566)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xd5da4346)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13ee76282)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x10960b264)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1578fe)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 6 5 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 40 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3946a8c5)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13783e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xe6dc638a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1546a128e)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xced96242)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x137e684ce)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x102dfe260)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x153876)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbfd782ee)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x128e4a276)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xf5de4258)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1656c3584)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdcdb224a)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x145e84286)) (leaf 0x1ea39452865))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x10de14426)) (leaf 0x1b232463889)) (.fork (leaf 0x1922a444809) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 46 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 8 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 51 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 42 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3945a8a5)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13683c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe45c124e)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14fe9828c)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xcad8e240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea15422815) (leaf 0x1346614c0)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xffdf825e)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x176ee62a2)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xbbd702de)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x125643274)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf1ddc256)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x161ebc296)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd9dac248)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14267d284)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x133836)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x2bb)) (leaf 0xda1ac1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb2d5e2ba)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1388c0)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe9dcc252)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1498e2)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd259d338)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13b66f280)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x105603262)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x15587a)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc357f2fc)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12e82c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x14e86c)) (leaf 0x2023c470881)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdf5b736c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x148e8a512)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x110e1a268)) (leaf 0x1b63346588b)) (.fork (leaf 0x19a2744688b) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be35c4f897)) (leaf 0x11018f)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x114e2226a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe35bf24e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x14d693524)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x120810)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13365f4bc)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfedf625e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x172ede2a0)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12363f272)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12b8a6)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x15eeb656a)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd7da8248)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1428d4)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10a60d264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2b3)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 14 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb0d5a2b2)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xba14426845) (leaf 0x11b62f26e)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe7dc838e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x156ea6290)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd0d9a244)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1408d0)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x103e00260)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x154878)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x11e80c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13c848)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1686c929a)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12681c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x144858)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1348b8)) (leaf 0x1d234464889)) (.fork (leaf 0x19623c45883) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 47 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 9 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 52 5 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5b8b3)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11762744c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe5dc4250)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1478de)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x121892)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x136e6627e)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1308b0)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x152874)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbdd742e6)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x126e46274)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xf3de0258)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14c868)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xdbdb024a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x143856)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x10ce12422)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x15224444809) (leaf 0xea1cc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 12 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xb4d62234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11f637270)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12a824)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15b6af292)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xd45a1246)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x141852)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x106e06262)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1568fc)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x11f80e)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13d8ca)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xfb5ef3dc)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x16ced229c)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe05b9370)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x149e8c516)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x111e1c268)) (leaf 0x1181cb)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 27 7 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc3d143bf877e1d6c3c546a98cee2132352c6a90d4a1e8a428c285050e17b2427c5010c9a213633d86c68937126c3c1484b842617b2424c7890a522064292430f85f20c3c3c8874b1089211e06780d10be121162ea87090dd9210e31286290bdd14063c786490a021932420c78305b620fe03180ac907b0a0c14085ec9077097c13285f090732f345ee47738ee6293a41bc773149920d63b98a4a90671dcc52448318ee6291a251c4a312cd20be25189649007128c4b14801894625823ffc4a312bd13e627c89588ffb13e44ab47f589f225523f2c4f912a51f5627c895089f713ec49e47cf89f624ea3e6c4fb12711f2e27d89368f8f13ec49a47c1801624b23d9c7a511a91ec63d288d28f5f1e9446847ad8f4a233a3d3c77b11651e663cc88a28f371e6445047818f3622523bec79b11251dde44287a70eee21da2ecc7a710e510363c0840c87ff1df41ff43fd8efa0ff20fbc1f70bb21e423d5c20d068913163c4837109d6149a261c4c3098a1e8a3cec7910ba61c2437747938ba61c242f9477f8e2e10cc31784268ef3031c3c2477594c2178453147739486000452247718af215ec2be857f0d8e187430f87a2804b1e14061802501911dbe031805a887b22ac4568071887a01c43c744fb92621c9c49944f9929a253c082c4f90f1204143c584fa8947256c395895c88e311c43c640bd923a246c47787cf11e102ee48280bb120d002e0058917120a241c1e0800b0f3e1e9448b80bd118a2354473800b0f4a1dec48b80bd123223f447f88ef11e2238c46987ab11850f0646c87cd11b502f6483890511761f1c45e400b8f5a02f43d288d70f3e23243ce88b90f3222a41e084a30ee21dcc3ba876f00162f6c5ec88388017002c423476f8ede21523bac77f10bd1dce3bc886c8ee31dd443e44a38ee222321e0c793113502f63d2879f0ef61e643cd88eb11da236446d88d5118a231c45d88bd116a228c44a80bd0eee1dcc43a887710e221941e08862817b221443f8881017a128a3d6c7a50f3e1dec480890311de23c43d488e711aa231c3d5c8b311561f0445647a991e223bc46c87cb11b51e9e3d388610d92218a3d3c77310c9128e25187848f4b232c39488cc8f3f1dec3ce88b68ef71e7c3d2877b0eee1dcc4438889110221d443b887110ca0ee443147a58f36225a3cfc79911491e763ce879b0f2622623cec799114d1e6e447800311211e6644e8717113d1e4e3b8877b11151dc63ba877110f51dd63bc877510d51de63bf877910b91dfe3bf879317b22f5c41b4793801621123bfc76f10a51dee3b8877710f11dc63ba877110d11dd63bc877510b51de63bc877b17ae2f5441a477b8016210a3bcc76f10a11dde3b8877310cd1dc63ba877110b11dd63ba877717aa2f4c4194777801621023bac76f109d1dce3b888570ee61dd45e88bcf105d1dd6005883c8ee71dbc42547718ee21dcc5e98bd110611dce005883e8ee321343b7c77f1091002e3bd883a80130024401800a8edb0024400800a8ed700243ff800a8ea700243fe800a8e5b00243fa800a800f00243f2800a800b00143d980068e5700143d880068e5300143d78006800700143d68006800300043d580028e4f00043d480028e2f00043d380028d9300043d280028d8f1e043be879e8be31dfc3bd879c8bdf1df43c0879a8bdb1dec3bf87988bd7002c3bc80088bd3002c3bb80088bcf002c3ba80088bcb002c3b980088bc7002c3b880088b8b002c3b780088b87002c3b680088b831dac00545bf8e5a002a2dec72b00151516394800a8a1b1c9c005450b8d92002a284c6c70015141e2f880068a0b17bc00345038bda001a280c5eb000d13fe2f4800689fb179c00344f78bca001a26ec5e3000d136e2e2800289b3170c001445f8b82002a22ec5bf0015116e2de800a88b3143400344578a16001a22ac509000d114e2838006884b141400344238a06001a20fc501000d107627f8006883713f4003441989ba000a20bc4db0005105626c80028827117c003441188ba001a1f8c45b000d0fbe22c800687db115c00343eb88aa001a1f4c453000d0f9e212800287cb108c00143e3883e001a1f0c41d000d0f7e20d800687bb106400343db882e001a1ecc415000d0f5e209800687ab104400343d387e2000a1e2c3ef00050f0e1f6800287830fac00143b987d2000a1dac00707ce00121b9c00707ca00121b5c00707c60012195c00707c20012194c00707be0012192c00707ba0012191c00307b60002184c00307b20002178c00307ae0002177c00307aa0002103c00307a60002102c3c50011080e1e1800884030dcc00441ff85e200220f0c2ef0011077e103800483b7081400241d9840600120ebc2010009045e0f08000822b076c004411383b20022088c1d70011043e08b8004821b0454002410b82260012084c1110009041e08780048203043400240eb82160012043c0eb0001021604380048107021400240818106001203fc081000901f603f800480f701f4002405980f6001202bc0590001015602b800080a30154000404f80a20012012c04f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1e521a0c3410f290cfe19f879489bf1c9c26f418f831e1e2a0eec00703b906460c8878a868b0d143ca46ef8dde1e42378c6f10f211bce37987908dd31ba43c840c5818a1e12061c0c30f090e2e1c58796895712ac3c2459d8e2e109a257c4af0f09129e2538784895316743c643d189521e12004c00907a10f063e683c1124a249c48e891b017a1ee41e08925017a246c48e89270976241c48588f50f32236423888da8f731e0c06b8785120a242c47a87990f5f236423e88da878322ac3d78907120a0f043d78905117e22ac45e879911ee23743d68881087a1e6c3be887f0bb221bc3dc8870917f1ebc48288ab0f0623c447a88bd0f310f0647788f507821e6245ec8d90122236a45dcaef0d0e2bc209ac1350f0d22ce10e82230bd922c604c80970bd922be3c185a30876125a42fc85f0f210bf617e85ec819303243c248838d1e1a443d1487f90fe220a3d7c7af121d0eae1d58ba4915b0eac5d148ab8f5e244221ec43d115d22064a988be909b051429c8788900f00d4027823a8a47148c3c447ed955a099c557427f8e2e09fc4a747d193da16044f747c195de19f457847b780ee1b043c247b18472076411d47a98a6e054436387a7800a17c23d2ca2903aa289a3cfc9fb13fa27b44f789e10fc627622b6c56d0f151dee3c180ad0f9202aa3b3c2410f6e08f219dc3430fda0cea316c6790cea1e8a2dbc84d0f2d16d63c180b50f6e02c2200c767080107563c685b703aa16d43c445b78b6e1e1227dc44d094d13e6403879689471e2427a8520893f1e1c05d81c30269120e156867d0f1d0fce205825884ef1e4417c834f062d03f636483f2817703f43c340b98c5e18b42f7409b955a09dc557400b8fa2220425184f90f02252c27d87b10f4e002c3bd879f0f4a24b448d892f11b21ea405c88db11b2247448d88ab115a026c2418782817322cc46380bb11b6236448e891b117622f405c849f0f0902ee46a88c311a623a447e80bb12251e9e3d388e30f8202f447c47b18f8202f43d888fd122a002c4974881824625d23e8c979130d1f3e09189728f031f3c3e887af122a1e043d888fe8fa324ac3d7890f120a241c494891d0fa2246a3d7c78111f623e43d487998eee237a3c0c7770f4e23923bbc7af110222c43cc878110fe1dda458c43d116122064a988c090ff25744ad87851102102c43f495d8f122204026887e92b721fc025888092b328d40038a3692af29bc0028a708d8729f41128a7e87632c7c3618b1c86c71e1c5bb836316f10eae1d88ba107562e7a1d8c79107622e841d38b9e87630ec43cb48c5977a1db45df47b3978a00245e347b18f4e23a43d989530f3e23123d3c7b112ae10f43d3495792a6230a21ec8ab087a1e0c03788ac824725a43c3896b02461e520c6c18d0f1525563c584f50b5a15ca0ddc9ed037627ba4a9c8bb00f222f24a8c91b123a134c26686c6929f019402d46518baa19424a6c4350ad5209e3c886ef104e1bc2323c6470f1d054e0a987a0927b1e24290841d0a4924ee0a881328327064c3c547ab8f2a0d9c3d543a7874e24e61d58790871f0e3c3cb49378f0a11ec39dc5b1094d106e3c4841b0846148a1d5c73b07561e5a49ac7850952233c499c4b50d8d24c63ca8359023e0cf248cc2d10d5a126624c87828f871f0c0b849178f0e046c3c380f7028204ea481c19701ee05ca480c0370f0d23b60ab805a91d71e441a882fb062d239e186830b0bd9235e1a683570f41188612c825d0f7a1b143c2461b8c3618843634225844a1e52468c78f0c9a209c32748cf8f0a12a41f484a6919b20ec11d46498c921e3a375c6eb0f21232e0cc85f0919301b405648b9899e13443d148b78e161c1c38287090d8e132426587a2916b2d7c3868b609153205435148a788be142c3d148a58a621e8a3dfc16d0f7e05c21a9c3530f291486290878889af1e541a187ef067906ae4f681ab13dd135626a84d70f45228e2188492914315242a3873f8bea17ba346c4f10bdd0ec65cf8ba107621cfc3c746878d1a1a1c363489f934626e244ec9ed033a27ba44dc5cb0c9d2266338880f0cd5032e0658784912f1e541828367111d2256328878e91270f9420b85ee91230be43f443698f2a0c141b4888e9117185c44544c586de1312447c33b0f291c8e5c5875317191a1639185dd0f461a14338488d96be2d8438987150d8d222e25c86ca819b03343c248218d8e174432847378d8219ba063c7850f8a031a227c8210e6d01e603c844f0f0922265648ada910f2ca43968b2a90fb2eac43e47f18fe20e422bac5750f15221617c838a90cf219c5da487d90ce2eca43dc7070e0a1e8a43cc465092921a617b8868900f0e4c3ef8388895b12ac40384ac90ef0fbc363446188c2109a43ac36f04b121ce1d48159071d21b629f84de90d70ea41c748698f2e0ef43f448658eaa2192193cb5f064e2d821d8cb9f07622e82344c6890f45219e5d7876b1761219627a856c90c71e142d88463094d11a6234849290c3104c36347e98f2e05643f441a393da068c4f7485f8bae1ce4375484f909e1e3a3f4c3a50721114612d87e904ad01e603c84510f1521761c6879690b71e0c357846f0925083e10782090bd9212e10c884a90b319a427e866c90af1e24278852090ab177c334466f8cde20a43364497892e1e0a429c305109b0ef41c4475b8d76) (ReplayFast.packedGroup 6 0x1e821d3c7390f2e0e9c0ac838e844f05840ae822692bb1e1c1ac80fb12ba048409a495d8f0e0d6407d81eb129e04d24adc3f701f9256628985110bdd255e17e878912a7145419e494f823e17b22c1c5830add252e01588c882871e0c049814292931e3c219874b1285251e1f58411095525163c8874b0bae1bb24a1c78f0bae230249dc783086e12cc24b492f8d9e1b442f7492d8e121c2c363443f887e109a3ecc0710f050bf619e87d906890bee17d82fc91931e0c0e188c8925707a40f149298f2e0ea40b0838e924f169c2d1878301262102492c78f0752019414f487390e61e5a491c16502c617b20a1c78303860184056413d827a05060a081430be124860f9835f047124363c381c301e604d2485c4730b39089e11382290bd9057e0af80f302d5230e35682dd0f1d136e35686a70d561e0c1ac80370475136626c84db0ded23063c786a70c911eae1a7879505ea1eaa45cc34f041a0d02445cad115c922065688ae090ff2ac456146c38d862a7a438ca8d153d20c65468aa28eeb20c43ba486f93e6281a436c9f3141920e63d489dc8fff271c4ee47cb938e278a3b7c76f13711e964be89948247048c4c7477d92fa263a361c6c30efa1f2c3d28a588d871b0c547477d8ffa1df44618a1e8ffb1f544608a088fab1f1c45c89f48f8f1ea444089de8f531ea443f89c88f531dbc43889ba8edf1da43ff89a48ed3048c3ea8990841f1c5c009883d0edd048e1d5812312fd009e007800d0d92011410780268e5b1acc396888a8b7714bc0a487a889c71444368872709e2138c43644038b76100a2c9c7690b25103e3b4840e8eef1ddc3fe45d98eee242c2ec886f12450eae3bb87c7107224321b1c3630755231e1b188c6910f221c463491f96ba2daa48acb5b16d5244e5ae8b6892232d6c5b4490f967e2d3a484cb3f169923fe586883291fb2bb457f48fb95d62bfa47ccaed15f923de5758afc91eb2b2456e48f395962b6a476caa9157523a65558abc91cb200454c477394261dca471ca150ee523864f589fe91bf27a44ff48dd93d6280246ac9c113a5002e00589b0905f002c4d747fd92161f1a3bbc7fd0eee23823fec8dd11ed1c8e5db87228f9f2edc5dd43c1878226623c0c3c1132d002e1e0800b13351b4e3698980878323543e7882f0ffa0f043c0894891ab1b4c4c248d38da6260a391cbb90e45219e5d6886687572e741d548c797360eaa456cb99115923165cb88ac86c72dd41b1488796e60d8a41bcb71106d20d65b7883490672c6c41948039632200a1d8cb17110e0ec45914887910e2cba400ca5f10011fd652e87f48fcb296c3f2477594ae1f2a361c7a50d86231452a877514c923164ab8a728d871b0c5404773944a1dca3d6ca230f591e6e510879a906328743be47a5918620c44628a1b0f4a28aa462c9591471230e50288c193e222e64ed8881938a21fe4db887193421ffe4c687d5824625ea3e3c9210bb1048e43781230ffe1f544a1891f0f8d048e091896c90df242441cc8dd11e510f6438843c8f6721bc21e47238e461ecc4628bc28f671ecc5e5472390721c8c4628bc08e471ecc5e443638e462e241b18b7e8e471c8c5c94837906e2e1c1b18b7c906f1c8c5c84835906a2e141b18b7a906b1c8c5c7483390660ec45934833910e2cca401c80307622c92401c8871661200640088030eea29b2401c95714f520063618a888feb1fd4400877514d520064ab8a788feb1b0c54347e58fca1fd43ba8a688feb255c53b47e58d862a123e5c7cb0fca1dd453347e592ae29d23e5c6c315051dce3b987cb0f4a28ca3e5c95914811eb641b87ad0f4a28c23d6c959147d1e6e41a879b0f4a28ba3cdc95914791df6419877d0f4a28b23bec95914751b4e36988030782251c3fa46d3824625c22ecc5d910021f943e589448bb3048c4b7443d8f5a220421e879b0efa176443f42ff85fe1b4c3c848b797020dc45c146c596262c443628b1105ba2c4a362c6ad0f1d0bb636282ed0f091a1639086848843000c29b84c3080e1082097c12d025e043446648a58cf219d445286a8885b1c5c03b88ec884f1c5c216842680b71c5c030805a91471c5c045807700b5214e3b1878c8f87065c07b87c312051fce3c3803512751e4e38b88ec8d971c1438388b9116d1a3e396868f0d951dfe3c184671145118638b84608edb00143c9476b90a61e5a24ac52f0292247448d84c109761ea4071878286770cec3ca439188fe15043bf41398f061254405849a826f1e1c09b87d302710e363cb83910fe60e32063c0c70195022639480888a4b14943c445298a521e223a9c3910f2d0e261c4879687270e4c3cb45738ae61e2a2b8c5710f1515be2b7878a8a4f149c3c4429f853e1e3a2e3c0010b8d1cbe3a9872e8ddb1bb43c8475d8ed61d722f9c0050be50f3e3b683ce816302c43c1449389261e0a45fc4950f05193e327878e8c97192c3c741e38002078a326c64d0f1d22f6001842091571cb43654317862e1e42076c72701d90a86150878e85470a8c3c742f38e5a0bca152c2a50f1d143e395850e8f9b1c5c02d40ab81561e0a05ac0b50f0502b60568782815f02bc3c140b381661e0a3dcc6c9004d0c6e18d8790862b0c543c8431986321e421bac75306e904f609e87868f3304dc3c340538006014a099c1330f0d04ee09d878686870d0c3ca433d867a))) (q (q (ReplayFast.packedGroup 6 0x17ba536c021003e006446589b085632bbc1588af094d7008400f891d1236268406c8783145a1e12534cae7132f265c4014275955a09d45574271955e09c4556473f8bee1cfa533c7650f19133606b84cd0f0502c6058878294cb05ac03f817094c71e2c4eb87d114c327844fb49858f0623c44c2498f946e263a405c80b0f1d297e0d581a30f4126c642389b09197065c46540478f12011c2d8852292971e0c1668783012a252a432c8650f15297631986370bdd27f631b844b0b391e7e4fe879f13ae2782256c4ad0f09296e3bb83f10d8d16364f6858d13dd1f9e11e87e7047529661a788cc94af052c0a787a094ab022c04685ec8f8b0cbc2f887130f89294e16b87a0900f1ec440385f094a32c245ab8803149f28dc5a44a4d8f0e047c5144a4b8fce0a8a524c4370d8d291e240847f0bdd2916036806f11811f2606187c90189290e03c8668948316bc2b64a3f8e02206437d4a3d8082031a3ecc5a30876124a037c06f0fb128a63c38359145128ee12b825b06e2178437b4a29806e04d2466c20d1199226e3c786a711351f1600186c68323177c2e3418f8f1606443e2818e941b03cc4b7c1c302d5169e16d89648397072c0b5447d8bea171a23ac5a70f310246048847d0f09054623a896e829326744cf814902a217c2499c4b31265041e09a81070f3104260b5810902dd27d60f7824081a7034c06a87a0910b1e5c1d1888493e31e5c4fa830d13e2239a4fac79707521d4c1c9815d107927c641e8928930b02f41d58a1f12091ae61d4829e8d671acc35c87a28e3f1e3c38f864a91ff1d8c3c647b391fe1ecc4fa48ff8f221ecc5ac891f1452261245bc46309511dbe45b89890f0627c447889790edd1b4e45b898b0f121e1c4bc81450da6264c4d348d38f662612362c6c511fd20d63d9883487631b141d847e5916e234a3bac9950ee91f564ca87e4887b22dc21e87d514191fd64ca87f491cb26544724a07916e1b4a1e0c8b707811b0e21e88b7132a1b0a41cc8b7087a20e23e3c8b7087a1f1a091c43d116e048a3fec8b7087a1ff24f1c43d116e1f54503493f916e10f43b74769916e10f43b443ab916e10f41d540bd916e10f405e47a9916e10f43d489e291ab002c46a48878f66221a1b1c7b306c5231e3d988c6906f1ecc41b490f927e243a484c93f1211200e362880290671b145878832947324fc59d4a37927e2cf251ac46708d617ba081c10301d928ce44e89fa94631e141958407126916362c7858d0d8d1ed62a385490f1216b427a84d90bde25641e284a2816302cc3da80b09047192c411864c945f1e1404780c8824b1e541b78125111d202e355880a842f27b40dc89ee8423084410b85ec8cd711143354a2d923a12ec48d4a2b8f1216c42944a2996ca22d2513c8c305a21a8a0fbc26104c61e82038c1f7053601c43244a2580da01bc3244a238f2a0d6408d83409443019c0cc817291931e0c01b82db119127ce1d789f2905f1fb455b481d8fda2aca3c0c56f103a15b2005c8b7105e1e044c489411442002a3c0c781001525060a28976927f1e5459a82ff166d22de49f80bb12811ece45b8794887b1e1c3d9803b0879288636983c08ba317443c7403f807e00a43dc44798f0a11d422384ae81fb11e420480fc943f247406b891a897f12fc37f4a1d859a0b0250dc47508f217ba50ac045142700ac3dc4a0989560f5c25342a580e210ec15248098f0612d41fc897d101222fa25cc4b709721e8a4bec97d0f0528163c781f7101710ec324471f9016225235bc44708c10d4e38f83530f210b7616e86b70f1d13fe01787b8897f13fc37b44bd897e12f43d14a0186a20cf24ffc44d0aed09b613685f0872b0ef41ca49f596b2247c4c28b6516ce0c9c5a88b5493e701b44db477793da16144f745d995c62bd205ec777017a17624f8c7b3007210f24f5cab313d32a44550471996be1c645b04145933a05144cf48a5914a22ac3d149df8f1213ac37f84570a4d27765a28b5493b7161c36349d38bba1b1a4d2c789094613d44d249c9933a14dc4cf49c79386272a4e2c7890f1613a429384550ae926ee3c4878b09d215cc22a852693730fac36349b781f605aa1f8c9ed0b0e27ba18cc0fb0631088644a83f10c91086e110821b0bd926c603a8088935f2674297899e934b0f64293457f8af215fa4d1c5d709ca1c2c37449618f1615ec4b0445b88b617043d149a1923a246c07180e50be1266e26f85ee8aff15fc3d1499995ae0f8e5738af887b70f8c1ed852880bb01743e6499795f22c224caca5103ea294a4c8c367068907f60fe81e2931f2d244c6cb5716c9261e24185f0930b221c41b8867118a1f3c43e87228afb15f436349839396278217ec2fd0f2921863c2844d0cda216443084aa930310e432944538dd6114c37943f587ea03f222cc78b09d215ec2b9441f88b2107c2b9497f895e203c1e848218f1e213c3548439104125f61fc84b50931174635486c70ba2193a4bdc79506a2135a4bac7850966110c255497387520e2a4b8c78f0bae1d2c324496f889216724b6c4070a4a0f841e8434986ca0d241a249398f1613d422687550ad90ece1d9893892d71e3c21c894292d31e0c2598435092d259e04980950bd907d60fb81f50f1d25961ac80370471258e2f7895901f92586276857292bf0dc419f40e985fe255a073c0e901ce) (ReplayFast.packedGroup 6 0xbc04c8026967703ec1d28316967303fc07646eb85a2259220cc89d13ad0f963c787910bae105c2f780b907ca250a20bc41708321baa003c0070f412cde0fa8766966b27e44e187fe966706c43d0486d90da1e6a598c5d7161903be07780ec95db0d7c11b4ac181f62bb255fcba70eae2ea2402cabf0c722b022c0c9e70f3d126e24b8805093506e62c081a90f1506d60dc81b50be126d63c786230d5619324d9c9b302b626d2519c79506b20bf22a6c78b13b22794519415b8f1a15340ad878a965f0bfc26047f78f2e1fdc1c44b2d806a09943f34b29806a2332281ca4f16ad0c6e1b9832b0a06141c18d878f076a188c44a869313590c6e3ca8b290f2e0c6c2ee8a3e86370dcc195892d0e261e441a7831a96571a9444a494f8242253a594c7630f192c9e437877494b317c40198a58807700ec3c34b258d460f0c2494b238076124a590c20d03ee1e841b2825c8a0b07cc12044f789ee141451f431b874607cc17c831a963f23643c3814914d6102a58ec9ed034a27ba58dc9c3113a272c5304b19874a05c218cc2f9074a0c62283c4fd0a0e28fa58bc1c3144126162ee8a3f0a0e226246dc35b067d171e2f78a5d0b8d0eae46c83ab1309236646c809111b52c564e689e115c9140e26e8503147d2c4e559879b13d12c464018aa48c8f1e3c35a843b0c8d22161d182f9110a1f841c9447d8c6611f218cc79106a20c623fbc7f7071d2c3e29f85410bdd06be41d81af03ed0eae1d580bd145a241a586c78f0d4e2252585c359067d2c2606980e707a12c1e354865b0cc22822582c6fd10521bfa581c0bb01f61baa1f7c3ef11a124e6090811f10a1243e3c585b912710b16162890e92b711b44ad4aff8f3627dc50547ad8d561eb24cac0f5062d1eb621d86528f3726543cd4773932a1f8c4f3877313f6239450788ed0f5a222440188f7154a29d455b8911158e29dc4694775932a1dd24c7c9950f59238e4ca88e2923f26543b946c3932a1b0a3d9cb5110022d5c3d9891f168a234c5a188b516c90e7e1cf83ce914317dc45048f395222a9c57e88e9158e23cc56b88f715ce29d457c8911150a263c4694afd954e20ba579c7630f2d271e4fd879f0fa2271a576c3af02d50bfe17f879488d710242354aeb877e0ef437c4aaf8f1213ac2958526905b2b744168aae938b1e2c4e2881113752b9644e89f695771e5455d88b895c30e841e74add8c7e18ec3744aaf8c7e18ec37546f78dee20b437c431f96a20c7a556c6c114350cc62dc84f50aed09b65af8b610e2a0cc204dcaad155e026c1364adb8f2a26443eb88968a5314a4293804b06e2094a50dca1b0bde17dc3514ad186560dcc2e84acb91861a9c4b24a4994921e3a564c0050d8d2b0e03380b6814302840518238957b1aa44d684450cdd09de3c88277069e042a536c17102da071c03784928217042c18d4a499492213a51bc06714d9274e3c78677146d1c064e9870095770d643c34a19833606543d04a1780ea01ea3dec25d0f7a096230dcaad0c362aba4d5c2e114a513ce27984de899f132c34744c98992133c44649959432071c50b43c1932a0f043ed899287830f044d547db933a267c4c587db13110cc65af833116c111ae235895a92a71ba441686ea8983254c3c6430787c21b1a0aac4c1098e1b1a081c155060e040a558c06d038605ac3eec7dd02d12aae1b883670dfd2aa62268a0895470b0416982c70f4120fe3c185ed12ce20fa54dc5f707e92a663cb883d12e526461828990952f04844854a958f060b6c01b877a94ff295408c48258f221bb441286f0912322443cb447388e611dc2f7408988621672041c5f1119601ac02cc083010201640444a7795ae2d945738b5715f22a14527468992f21e943c389a7135205144c4877c8d031e3c356864c821b1a04344404d82e22994086883a809701340258784947701b40b54a378baa1c7a4d6c6a90d8e1774338490f859e1e82470c9ed036a27ba46ec7430eb91f8e47088dd13da27bc4f289d90fc6275a484c8bf07da124a3d7c785120a1ebc05e46c58d8a243a419c833121d1f5641989088f371e6c3ea4995878226b2487ca37121d200651b8b4a87630ec45798b068feb1fd44ca8801153528e63fa8a9690071fd454a43b1876228e2392cb0b1005071e0e3878688a3114451d46fb8dfe1bec39285e104a528c61948a7e936300844d840b38f06034452a80b2942b1ad454c48b78f1a16c445b4957865228c2485c08d142922e64ab8794908b1504219890a8f8b22e43ca420f908a1e4208cc00d041d010e021811882a318dc0a8433186621f12411c8230f1d1eae3d587948f4b1f943d2453d8a7a29da3c0c7810f152a7e3cb88e707152a6621d8a8f8bae1d2c3294a8d81f61e1a544c34f06792a1e36485ee950b2c244014a7f94fe1e42541c629089219ba540c361079d29fe49684e50dd929f638485dd0df529ee25f86c694f307dc120446188621182181c3e107ae14a2180c301060617b253bc43313f911c617482c081230244238878294eb1b14484418f9196063a08cc08d0232284a205c769127e227c0a2898885630d640fb87e6819b0ac43e0878e809b0134205878880f71e1406487bd0199016602c807b02dd29ce57a8a7194722c141d84a6f925e209a06cc0d909761e12040c081010a05ba041c07d010605ba2a3c5490a8e)) (q (ReplayFast.packedGroup 6 0x2fe202fc09700e6017a4e0c9c10ee930265528ab685bb0b743c14c078b52168443d470f8e1e2d825e4cadf179130162a388648f031e2c3aa85ad0f01300e35682c90d19300616c83a9052a0b545ffca190fa50b7616e823c932f2ba44cb4495892a2c525f3c6a9125a10dc329427984f2232a53bcadf15c51a363c187d9115e0f745ff402d91a200b4218868c91a71aa44968be70d8d06963f68a8b047a069454e89f711da2844444898f11ee200c53a8aa512222adc46983fb14ed2ffe3a58b7e97fb02ec0b549578f0a0cac4ab479b8e96274a21ec43d0f350c5635f86bb0b52168443d875b0f221c4418a47d98fb21e0a15fc3a3107a2d2a15ac2bf056924d63e183a9010500f62eb8b49007912be3c28933095e24d25d2cba515a126de1d289b697f723dc5738bf994ea2be45fbca8517eb2d443c88b41116a1b7a5f9cb4917e31aa450a4bef8cf6193a5f6c89f0f952fae35682db11a12e7e1b58b9e8f5b1d2c3d6486f888a199c4d648399072227443746dd88121482016c6dd00592fa622484ac97cf17742ea85f2958b1e2c3aa844d0b721e0627a878093330fec4cc8a848da71b4c4de46898d1226f255acab5158912565f389f6879f247406d891a873b227c24a899e848b247448d824513410d761d983a30c910b4e1ae839d05a607341e74bad923603745d64089811217ba1ebc3e107ae148a5f3c7d113b112564bc84950f0d2f465e8877497cb00140aa4be391de1e0c4bc87870f0a2414516840a95cb09241af41a995ca1e2a0d2c9ed13de06a40d2883a97c320045ab4bd9847200ec2494bd1978a21ba479c8ef12f22f6444f800511e52e865458a9d0fda2e825c5cb8b0925262e4bc87870f12262c0a28bd097bf2cd444e89f68f5f1ebc1d5890b11dd2e7639585f0892b227c20584951339050e3c1803705a2050c5ce4bdd941e263a108c06f1205050e0a18210859f0f241678ae0963303ec58c4b9d806e2e724d3c9a7137908de11b823897b7272452d4bd991de1e0c4bc8787113e102c4d7895097af097c4fa4bd58b76267a559cab315892f4e033883a848b1cac0aa4237848a08da261c4c3125909e613c8a1897a31df444f4bcf82ba05842f64bcd90061e6c4024a5383ee294c1af4bcb85ae0d7a07fc54901fd2f2656688048fa705b43e9816e978f227c4e64bc5913e1ffa456cb3513ee227c10b8148862b03ec1d2831490fb22b443e4bc395262a82589ca0b16262b125e0c7ff164d2efe5598ac515a51ade35b8ac497031ce45c04bbd880e148a5ddcb77000a296a5dcc99d133e05243948b78966b273459a49b98f1226e25dbc79b139a282c59ac9d714c6278459a4bb595c629ca5d9ca0b0f352ec644f89cd13c1017e02f87cc975f232c0ba4035806a099411e4bad81be1e8253cc20b14f12eae2f0825a95c3071457049eb84162c7c01782b5856a08e23ddc9eb15890d7e12087bb047d0c063c883a501f60d7c18083168ffb1ff43ba4a7b93be29ea4c6c79106be2cea36fc911149e2634469402d8dbe2252013c02d004d0286048847b018e02843c24ba9820e211a050c8470142041a0e4c1c905c22b8254dc40515351d263a487450f452e9e2f788458892211259dcb3b0f212e96406882097470edc1cd8752974321c443f44fd8b96064226ec4fd09ba22525cfc3250d52110c39b4b9d85a208e2380c92d0e011f263e487849737211c06348858f2e09f44424b9993da06e44f74b978bba1c4c37c48998bba2262335c67b0cd52e1e2a48b86972713ac38a8b0497230a2c1498b4a971f0ecc3a94b8d8d961bca5c5c3dd092d27ae54e8a8b0fda27aa5c4c6ab09252e1e2258088970b071c2544b838d5210dc4684b5388762d4a4ddc15d01d926e64dd8955097e26e42b6481d92f2102a35bca9d15262a8440e40ff88621ada077c0ff01dd2e062eb864896ff2d245bec9d314912dee20386c696f314bc29b86c6820703cc0814b7793da06d44f74b758f0a274c5a48a4912af24cc4ab8407095f203c25740ed81e603b21eacb7309320f541ef852496e70f5c1f0852492e71e5c13e8972807b1aa43294029805200f25b8c70f0e221e8a5b7c46d07ee124a37ec4fd0df92dae0fe85ec96d314dc3cc4b5d8e261b1a5adc9a50d8d2c7e01787b9049e08f204ec09d12c92316462887c958f1aac31188d8957f0db40fb49e38f2e0e5c1db875293ab0e5c1ce87a093670ecc3a5831691b3119436086a28d8726cc46c88ef0f061e144828a2d0d8523ce4d98b1e900b201455f88f28f672afc3d9440b936623642054773900a2afc3b9476f91b226cc3b748d3957e234a43fc80510fd10f646c89b3087923d640288f491132014444483991b226cc41c47c791b226cc3e3412391b2048a3fec8d913661ff24e0c8d91366278a49fc8d9136624fa3b4c8d90ed102f646c80bc913f26cc44f47a9936623643d448d593662352005c9b3001627044ea4867957e219a43ecabf10f92b164028ac4937f26cc4df49bd936626f21fdc805158d0b761fd82dd04810fee35a83fb09252d4e35a8970969f03ec1d2831c969b10ec2d18b3f07ba124a59fc5a3115e2cfc09c403d807a1ee25a5c79707261f841c54b23849e031a346c68d16090b7616e8b22969313ac3858b04968f2cf44284a79858a29e22bec57b0af92cfe01d82dd047103d607a80ec967b) (ReplayFast.packedGroup 6 0x100c2ff82d28bb30f1429244118e961c2c4968be70dca10444a642d38e960b4c2e7865307921aa226cc79509b20dbc3c444d9804e1e343ca81430ff2138c3c584f506e215243aa84d912b20dbc213430f939a227c24f830f147917160258a1282871e343b181428b2713ac37c4591972a2a743f68aa115662b4c5748af9150a20cc3d98a7115ea2b7c57144278f1216b427a8755094613641e28a4700a5103e3c6853b0b5a12a20a3c3590b4e2e445ec414394ce1e1c3ca822514062a2c207889d12f2281c1e0800b06e224c41ac833d024205643c688b91466109c60b89d911be219c45a8b510f822b7c54c8acd13622e544c489930f12009c5b68a9d06ca0db43f681430f822b345018a8b113a25e450383c10016276446f886711da222447b878d0e9608943c3846f0d56202c3cd8a49147a269c4e8854d17ba200c5528ab7137a2b9c57c814702b203ec1d286db0d1a25940e18b8715ae029c0ba414796821f545fa8a850d422c020a1c78311e2050c01b876703862e1c56b8a5307562c040a6877d134e227c4e88a0b168203ec1d2813302ea051c5e9442786ce1e52207c7950f0e299c01382250f1a28cc3c4878b0b5a14ec1ac88b906e227141b38781134a13d43aa84450d8e10362ee86f6804f1e343b1802688031c945fa43d787ae04e2096c9d7168226a44e589c713c2239445688ed131e222440188f7154a29d455b899917e9009e5338795044a0dc43c68c15025a0cdc1b2836f06da009c50183fd8f821fb454e8a8b12f2281c1e0800b1386273c3f1878b113a27644f289fb11ca23b43c38a670f2a08dc566888906de26241af8803154a2adc4de88f913262e5417c8b4116da0ff456f8ae687fb2be43ea8bf5150a1c945808af50dd623bc1d5877d13522c6c5d98a9115422acc5698adf15c50d7e3c5889d12f2281c1e089c3139e27644f289fb14062f7211bc15906b200d41b68365180208dc1af823915c206f455f802f076e27c211bc159126a097c60089f4804f0bfc3c484f5160a1c14383875509b229f43da85ad169208943c38359046e144c288895905a6291c38b8467089615242fe85fb084e239c3c185770b261004363802b004e1d9c0e18b8715ae16441fe81370f0a099c2e285e5084108de3c484f50eaa136453e85ad1692128c4d283c50d8e0b4c2fe840f173e1032096c78d0ec6299c3ca8787044a28cc4c48a0306b20cf409089310f1a22e460a8b6d06e21f0460b878b13b2056454c8adf159a2a2c44e8979140e0f044e189cf13ca27ec5ee880302b226c45ca899300161f8c433878706b22a741b2836d0fda2a944768ab7111226f447b8ae715f204b458086eb011a24e44778a7907160eac0a683a50efa269c44f8b4116361ffc3ea8bb3164e2fd4548883117421c945598ad50bb104b63f68a8b113a25e450383c11386273c4f289fb17ba200c54e8aa5156e26f45738af900161f8c43388ed111223dc0ac89930f0e2a1441987b317ea29c407d83a515ea2b8c5698ab315422a445d98b1b134e26a44ce877d025a04ac1d5823702d623c405388ee982f1e242d684a309ea1d544d283c509b2149c3da82d30bfa103c206844d066211543608abc982b0d9c3ca4bdf8f0a2d243608b0512ae25d44964a87950e214222cc575102211620aac91d02aa246a5eac52b0a5a1e8a557c7830d6a0fdc3ec40db964e1ddc10b8aaf123a246c4a880db000a2dda5e6c0bd0756241c4788bcb8b4622da5e4c0bd0ef92e8e5528b9b956e26f248fcadf110116de42885b690d709f443548ad97be22b44fb889f000a2f6a402c00d172a201448f892915992e1e1d082e115012e0601b82d101592dbe1cd80d296a72474073891a966b21441604b23849a2c8a37ac92f0de9014e3aa853d09b217ba020c04100a52cce4e189cb0f962f7a58acae915f105364ce814d133d2c364e187c7164e10644e04ad98d4e2c343e4c80d0c9d01d603a87c895af06bc5e58a1884f7073c13cc14703b906be50c827b04f106b60d781ad03ed29261b583251491119e2338b8695a327b44f781bb16652abe4bc8787164e27041f88a7f97aa2672386cb5f0e1a2d8251ec99d16f2267a508c4e50a1d247e41e8bc891c7004c00a8a7e8feb238c3fa48f5923e1fd2472c8e311c9219e48f88e48f9f219c3e743fb87f623d24dfc3fb15b126f61fd8ad687830f044df498f9422263a4d4c9a91379282e505878a857f0afc3cb4a3197021e3a507cb6f0f0526c65d1879693230ed4568482d905a1e42235c51308d517e64c8879487930dac5184361803e26c2169c2250bf10b3e1e482d2811b0d841674027811a009a4adcb530f1d1ac62fb895a86330c643c844cf8d62133a206c04b0819125624a8b3490732c5459a477590721dd22a4c78b0a92112c2d68864941727642a68b15141e282c4c78bcc84a31e140688a3c84371e242d58aae82c71e14174808f0f2e05940b187e110a2086c2f683930d4e078c1d9882104a207e43958b9a9827101c1e8440582c201840b543f5880a0fd25f2c0611145268648e891b17ca2682061c8b101852dc65b88b6094831e2c2268a408c3b18744554415960a1054413479d8f22304c363892d0f3a10545824c138e16139c5824c11874a0e2a607caf915be2b9a24dc7830d9624b421b849a981b07e40f14c0b80ca10b25fcc8f915d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1e243c58549114216b427a875512b208da04ec1c7081d009e3ca820d004d013e27586f6804f1e1c3ca80c50196013c1b3878d06de1e2445a83590ece097c127836d004e2b2c45482ed0402259401b837114ce1f0436087850ec60a2c04e830b061a0cdc52a80c701462ea204ec787153a25e450383c11312264c48380bd0efa26a44e8878514062e5450f878916da0d6445c810f12ca11bc2d1809d014a103c096410f8ede27343c385a7159a259417082d701962c041ac8ad115be1e1c0e187ed12f2281c1e0800b0fc62a2c43388ed1112279c3cf8bdd10062a9455b89bd11f22d443b380370ee62b9c5a08af901f62d3c1d28a85026620cc3d9810f14e220ec57a806715c62b4c5598aa115222ecc5318ad702b205d2187c1070be10b4e47c859085171e2c3c0875509ea199c37b4249890211fc523892f0407173c0c8412d818e1e2a065c2150dd5013e3ca820d0f2a0dbc4c480c50f0e1fb41b38acb0f1a009c37588a9009e299c3608785120e287c3b787c10f0e169c5668a9d151625e450383c10016270c4e787e311e20eac3d2877d1352272c4f3879f11ca23b44448b33131e200c5528ab7137a23e43758b0116da280c5d98a910ec61642027c795041a1e342378787018a009c3ca8b6d14ce25945138763172a0d9c096878706b21d9c01b8337026e013c0e185a7159a2594052809d0dd62a2c1b787ed049e097c54e80ca825b1e1c5338795004e1e3423780c50ec60d9c4b28a2716da28cc5ca87870b4e2b344b280a5013a1bac1ac876703862a2c3f68035049e097c54e80cb92f2281c4c489930f120bb458083c10016270c4e787e30f0e1f045638907018e1de406580bd0f16275c0ea80790efa1d5427a89e510ca15bc0ad81b515be2c6409641e18a7615f42b540d989c2137a062c7870f06080c21d879501b20cd43c6846f06b2168c16e86ab0fb200ec11c81e1169a2cfc3fc802706e2299c1b7836d0492093412782670f120b4c27182ff0f061aac237868d18062d24145829305b222a456388d30d521d8c3c284cd07d21eb41c885cf0bde1b2447387b702ca03141c781cf076e2c82169c79506de1e243c387830406036419a878d08de0d642d186ab169a2cfc3fc82ff06e21e2c29d84f508222c1215ac7d515ea1002101c78d0ec6080a11bc9a51371080e3e08b95138625e447783ab0f4a1e541b789890efa26a44e5878701b20cd41ac80350fda2a7450383c1139e1fe445a82f916822d4419b82ff0f061e345b68a8b14ce002c56f820315be1f045ca8a9d0fda2a2c4bc8a070782002c4e189cf0fc623bc1d587a50f2a0dbc4c4877d1352272c4f3879f11ca23b43c480d905f22d0419a87f905fe1e345b6878706b2299c38b8143046e2b3444488f7056a1b0448388f31666263c4018aa5156e26f45738af90faa2fd43928af515c6280c5898ad2856b1e5419a837105fe0dbc3c487f916921e340d28a0307f9080e473802f13d608f4580825f16ee280c1fe877308ce2b3411b8142834b1e243aa85ad09ea2af40a3c6f7134a177c4ac414386e20dbc3c48b490f061aac237878b0eaa16b427a8aab0dee1c142ef8959134a128c4dc8abd14f6151c18a84370772124a06cc795041a1e0c355878d08de25e447783ab0f4a1e545b6878706b22a2c1b88a67140e0f040058a331172280c3c489890efa26a44e887e310ce050c0d2874b0876168c59f87d9169a23fc16e840f00761e2c4ec854d0472051c5ee8681159a202c28088030826173c51e86c7113e1cac41c8bb315222a9c57e88e907f626f4187883b019a036447c8b230b220ad458041a58286299c3ca878714661e241ac878d11720dc40d2815b02b21e2c2d6875509ea26944e282d310c906963ca878714ce0d6419e812112622a745018a8b12f2281c1e0800b11de0eac3d28a3313121df44d489d10fc6219c3f688ed1386272c4f3879f17ba200c5528ab707f60db41b281430f121e340138b6d034a24e43b18202861f168c3c485b1116e24f42048b0e85a721bc37b4203811a1fb454e8a8b172a2a6427c838b159a080c1d289bd14f22d040a6889f16662ecc5488aa115662b4c57488fd05a62b7c57142d395f61f545fa87250f822bd20d2c76315322b345458979140e0f0447783ab0f4a1df44d489d11386272c4f3879f17ba200c54e8aa50fda2adc4de8b0100161f8c43388ed07f61e0c3e08ac711f2241c4798b3317662a442c8414386ce1e52054c3b30e720e2a013c0270ec61e32050c7cf0e45009e4bc8a070782002c05488f107561e943ca836f13121df44d489d10fc6050c3fc80270f1a1e24271822509b21e1c1ac87830ece093c1268337006e097c05085a7159a1bac5808965172a22d417c8b4116a22db4545837114ce1f040d2878909ea109c2898052834b2764169836f0f121fe43e08979140e0f0400589d10fc61e1c1ac85a7159a1bac5808037116a0be45a08b51066e2a2c21c830f13ce1e7c47289e115be0692169c54d17d6239433d830f13c22b7c0d240a989b21e343ca8143066e009c3a582250f0e0d6421d86ab05a600dc4b285a70ece027405280a9101614043cc81070b9e0cdc112835906e20dbc58f8b2310761e2447385b10e52138c38b8b790bde25642ec42d38d561e34237802708761e540a182f905fe08943c383590fb22d3401d83c307fe) (ReplayFast.packedGroup 6 0x43c2a48959025a1e2c3c484f50eaa1bdc2ee8527134a1b1c4e2845506b2056c2b784d7009e24e40548894862b24b449786fe846f1e242d68abb134904b621b8bee82071e543c6802706e20d9c051c5f7025a1e22016c7830f1a11bc01386a7005a22a40518a15155e1e24271810f0cba0e442f740db8f1213d44d2852717aa1b1a062c9d70f16270c4c4897911de0eac3be878301b61e22052c91d09aa246a051c0a312f2281c1e08989132623bc1d5877d135227444e189cb13ce1e7c3c68783004e00b43b18b950ebe1d8435388a9160211bc00587e30f2a2db43c4837114ce1e1c56f87c1158e2a7448387ef11e62ccc4c787f5014a227408780c505fe0be41998b4114062ecc51c8aa511d220bc1fd88f714ea2fd45428af915ce26fc1ff8b270ffe27642d684670eaa13d44ac8aab134a1c1418a849a818b043c44e81590f0611bc3c486a70f0e08dc1d98753077e02a44bc8a07078226244c988ef07561df44d489d11386272c4f3879f00161f8c3c488f31666263c3fa8a9d0f822e545b687830f0e040c3c186a70f0e10dc33d88d10bfa0312081c0c50242047c5018a9917662b3451c8aa511d220bc44489bd11ee2b9c57c8a8510661ecc5fa8a710db21b8c57a8b49160a28fc57184f50bba2b4c4ec8a3d12a2040a11bc23702421f5c08f84c115322cc44a1865b0cb210c437b84eb09e22df41fa85ee846f0d6426b4201886e19ec329410f8d9e13f2081c7fd07fd03163c3835909ad02963c187890f1615242d6875509ea1bdc2ee85df0cce2564432856f134a149c2a3859708aa0fdc48486c681470d9c3ca403d823e040a016c7830f1a11bc3c480270d4e1e541b885f70bea0d9c0168a1509c61f642f783f9009e0e42016c795004e0d9c3c6898912f223bc1d5877d0f062db41b88a67018a0bfc17c803d05f20bfc4bc898911de0eac3be836716021e0c1b88739172a00b40518641159a100a051c2f905fe2bc439c8b950e8e1d045a089c3153a2c044bc8a070782002c4c4899311de0eac3be89a913a21f8c3c187891692028c44e8adf014a280c4ec835f11ea2c6c5d98a39154a23a441783fb11ee29d45fa8a8515f22b9c4df83ff164e1ffc44f88f3133a267c4838533173e2de429c86c10e5a100201ec10f014600f44bc8a070782002c4c48993135227443f189c31396279c3cf8a0317ba23d444e82ff0f12190c566843714062d044e18a9d16021f043b1867716922e5451e861b15be029444f88ed13b22ccc3ff888917662c9c47b8a3915260ffc53a8afd137e179201eca070782002c4c4899311de0eac3be89a913a21f8c4e189cb13ce1e7c5018bdd11ea22745a08a9d16021e0c23787890d4e1f043b1867b0cee00f45a485d9172a28f44a8897d0c3613d456f889f120e23b44ec8b33087a1ff42b5410f92f2281c1e08989132626a44e889c31396279c3cf85f50bee002c3f187890d4e175c5788653086e10c42f784f10146280c5ee88f50bb103164bc8a07078226244c988ef07561df44d489d11386272c4f3879f0bee002c3f187830f12175c3c3810f077208044e189cb13ce1e7c2fb8b6d086e10c4321892f159a280c5ee88f51386272c4f3879f14062f7454e8b010f121f043b186771692028c51e861b014a227456f889f11da276459988890ffe2ecc47b8b2714722a4c062420191820ea43b183c30242047c4f88a99107a1f841fe8236821f17d42fb82250f061a9c2eb82010bee2db43c486a70bae1ce45018bdd11ea17fc090811f021e193c4f88a990fc204b22ffc22506b20cf2100cb310ca60ea4218892f0bde1c9c1008121107a08da027c6a90cbe198402745fd8242047c41e45fb8bf61e243c285b10bee11bc35384310c8624bc5ba45fb8f121e142d885f50bee11bc35385d70ca610c449785ef09e22f7a2f2ca6917e91766501889d1682270c54e8b010f121d8c5a48b05172a186c3848adf014a23b451e89d9113e2c6c3ff8bb3164e15ae51c8a9307fe2bf426cc9bf07f62fea249ca7517ed109e27084118dfa1b1a201cb4112f2281c1e08989132623bc1d5877d135227444e189cb13ce1e7c54e878308de002c3f187890d4e1f0433d8677169228f436389510c36227c4be8b33120e280c4c788f517662c344768a3915260ffc4448afd137e2b4c5fc40db91e61ffc06d44018ec21e8a1ffca9d15262a843f68ab2805b0bfc4bc8a07078226244c989a913a2270c4e589e70f3e002c3f187890bea17dc21885ef09e21914566863f15e2256421b8739172a2d044e18a9d0d4e00b45a480a30f3a2c1430d889d13921b8444f84df14062ccc4508bdd176623d44ec8a3911da1ffc5528889164e20bc54989bd154223e45598a7515a6265c5fa43fd8a9224ba1e1c2250f0e0d6419e43b9953a0894580878308de2db43c486a70e72190431f8b95159a0ee43eb84c114062f7456f88f50f8219ec33b8a3d113e2ccc5d98a39154a23a44178889137a23dc5738af9150a20cc5fa8b4f0db22e4c35483f907aa165424943b986b20cf211bc7631696028a100c359067904b62a4892f0145043e3c485f50bee1e0c21885ef09e21914566892f086e280c39c8af113862a745808b4901462c1430d889d0e1223b456f80a5147a22244ec889f11ee2c6c3ff8bb3164e28e454980c595fa26f42c840a588ce1a640d240a38bea)) (q (ReplayFast.packedGroup 6 0x26c41c8806702b2070c01b8b87035e034c3df80f7025220ec1cf82428673291459889030cfa28dc19c87d7066e0e444d883a1028600dc0d7883b02e6090c094839e86730ce43c3879514ce0e0c1bd835909ad0ce63ca87ef008e00b43c381590386083c3c480270bae0dc45338be5066a291459889030cfa28dc19c8121023e0cdc2f6838903c607f41df81f90dee17c42758362873f0b5c3d081cf03b90e460ac8787035e1f4a1c1c7950fde0db41b28047005a1e1c0ac8a6712160e0c19988e700c206bc3e943838f0e0d6426b41af838600dc5c381af04860b5c50c436380061aa219cc7871216239c1ac84d6866b1fbc1d9873901522a7c19b890a85170594451420f86ce1e520d2c1cd073d061e3c584e90af611620afc35909ad028e33d8980808f1e2c0168789004e1e541b88a67030e028c3c6815f05fe0c2c186833512ce011c13e8a1d05da15245a481a4808f0ccc19b833505fe0dc402385f509f9011e186830b12ce0be417f878b0f121e1c3c685ad09ea1a9c2eb8047061a0c2c4b382ff0f161e243c685ad09ea242c47388510a921d545a4816100b6256437b81a500f2269453d86590721011e3c2876106fa083c2a3878508f60bfc3c485ad0f0e070c1d987410e8e1d2c14588e700561ee424f87990096011c16285330a7211e422383b10f45083e5988221041d057e0c3878b0f0e1e5401680a30f1a1d8c3c485ad09ea009c35385d706e2299c0af81210fae047c19c8939098213e44d285270eb21bdc2f081e312ce17b40b0805b153202a403c822109ba0e0a0afc7870f2a299c0af420f841e0d8c015871711cd0ec628484a687230fbc2b743838ade08de22a86c68317012c584415f86b2135a051c795030e00b40138a670f1a057c19b83350d4e0dc43c3818b014622a43b0875f046e0bfc3c5878909ea0e0c3838b04846f1b043c2418b831608da1c1c30d06160bfc3c587630f1216b427a890b13e217b41c187590e2e238c582810f0d7612fc4ac807910f6160c06d43638a8e0d8a107c78703861e2424f8799104a083c5bc8bbd12590e1e43d87a30e361bba1bec7890b5a144c20484a286c71e242d684f512b217bc16289a507210b8e3c381c30c0e2c0c51442c592b2266a15ac6010c0e18244138705084224b2145c717080a25642f780bb09bd062e240818a82bf061c3c687950f0e00b40e1802706e2299c15a806d07521e2c3b187890b5a13d435380a30eaa062c45486f70d920a2c333886502b6057c54c42b58f2a061c3c6802706e208dc240818a846f1e2c3c485ad09ea1a9c0518755031622a437b851307ea199c2ee86590a4e15bc468845510ed062e3c587890b5a13d435380a30eaa22a408786f70cce30120c3c3670f29050e1d08b6e809f20442ba402d804e1e54533878d005a013c0a187830d4e11bc3ec83f912b609f43c4837106ce061c17f8bf2830f0ea43b18b4a82871e343c4878b009e1e0c01386a708de1f641fc8a15115e104c016895b0e961e542eb837114ce050c1b38794828724b427a8763028625cc1138763046d050e17f82f907921042027ca670f2a009c3c6802d009e0d9c1b8836506da1fbc1dc830d06160bfc0ac878308de1e243c38b49028609f41d4829505861e142d886c112ae0b2c4ba870082870bfc3c48b490f820be45a0830d06162a7445a8b51113a05644bc8a07078226244c988ef07561df44d489d11386272c4f3879f00161f8c5b687830d4e175c3c38acd025a186c0c589c9113e2ccc4c787f511da222456f8143056a23dc4ec8b95030e040c1be838714622a4c1ff8a3900de2bf456989bf0fa62ba4571819503362be457a87d50e4a24445278b5716ca20dc1b187cf0e4621f441a8b6316aa2d141d8888110fe02341628a1905c60b044588a030d850ad654e87891692186c4bc8a07078226244c988ef07561df44d489d11396279c3cf800b0fc6263c3fa88ed11121f045a08adf028623dc4ec818702062a4c1ff8a3905690ee60ac83b90ec625ca1dcc7630d4e1e0c4bc8a071312264c47783ab0efa26a44e18b6d0f0e030c4ec8b1b077224e41ac833c877325e450383c11312264c1d5877d135227444e589e70f3e002c3f1898f0fea2e5456687c115be2a7444e81590f12175c1c580a9074a08844e98b41147a227c3ff886d14722a94474882f111226f447b8ae715f21f545fa872515ea2b8c56983ff14062c9a1c8c92d09e2109a165c751077e21aa161c8b108e10a56165829505862ffa1afc959153617ba15acafd15a626fc5748ae315f20ad20c5c5d70d4e04b45a48b7f125a1b1c46985d1160a177427b8431077e13c423e8a87074d061e44e898912f20eac3be87891392227c3ff8a03164d050e3c48b490f0611bc2d684f508ce069458286bb0d7e24b460383f907ad040e5018bb281871e2435385ad09ea119c3aa86f70bbe256429089a50206012c1e2846b06b21e1426b82e9023e24e427c81fd030e062c0614103925e151c2f78b0516fe1b8426f404f8f1a00b43ca837114ce1e1c1b387ef0ec6013c11b82ff06661e241b385490285013e081878d0f2a0d9c0168783004e0dc45338787009e0bfc199878906ce15240a1423784fa1e2c3c484f50b5a25cc11b84f902b605840ae87590dee15b44aa81fd07d617b449686c90dfe1524497404f8f121e2c2d686a70bae) (ReplayFast.packedGroup 6 0x2c2a22cc15d02c222ca12cc5e104b1111e14c828d0715109e353873f0d450d564e58a61176507261aa81c8884316bc27d41d98f0a033c50b40f9832e03e20ebc1d703b21ef220fc70f16bd03e607c87be88230be41a2440393ee263a200c585159206d21ffc8031745078619484e503c10ff63c183f9096a22fa1f7c4bb016d02be01b82d1015d020604085f086e30dc43ca43d79056191a1e1cab707f50ee659387d116190ec62eb8b3a87430be44bd43398c460ce21cfc787038628a21cec161129d0cd63c4878b09ea26942b6857307d60cd21c8c3f10707085c53f409d902a02721bfc9c313ae1e2c4d4898311590d8e226866c86bf1aa429a862c86731e5415387970ec61e3219ac6ff097e107c36343338a6221ea18ec785120e0312171c35101f60ebc18e42b5842a2aea154c785120a0e72153c787004e1e4417c8351167509263c685a308de103a107cbcd0f1907fe1d9873d1695061e3c585ad0a76061a0c5cb9516960e945fa4163975a24720afc94f0679043e4ac85990efd030e1948956808f2bd439240278f2a0dbc013402d8b42125a013c0c314ce1e54016818b0f1a009c1b887ef008e0b3413e81dd0f121e142d8847b09c61d2c35385d70146211439f810f12b217bc54d80fd081224f430688d2808f1e54061820f0f0e299c01680470316009c353897100de1e243c684e312921cfc3a5896b0fde0dc4087824912b217bc3648a9b104224b45a484eb05fe1b340af811f127206bc3c281630712228c5b58aea83bb023c23841af8f1216c436e418b8f0e299c3ca80270f1200b4023820f0186062c0d787630f1906be3f781af061a0d8c3c6878509c607720d7c3a916960a04141894f075205643a9874b0bae29140e1878d09c607743c2836301e605d44dd418b8fde1d2c3538371129225c42b3818b05fe2d243c681af104105d60be817483bb1a9c42286c10e7e22a20d7c4e30e7e043c124835e83171a9c4b889490bae2b643a5818b0fae13043c684e30e7e043c45482490bde19641fa882109d6196c37b418b89ae25ec1ad882c826328e455240db806204da061c20f008e00b43c480270f2a299c3c380db01860b3413e806d07520a9c0e183a902b201b40b580bb0fa62b0416686a70bae0dc41b2836d02621ce4366885f104a2d241a98ae1143207fc15488cb000600c45f380aa82631fbc0ac83a900da28343c6837112e60d8c17f830b066e1e145a486c108f616c40ee40c38f1a1d8c3c487870f2a00b406d878d14ce009c023820f02621e142d8847b0d821fbc2eb837101860bfc185830d066e2d240c5878905fe2d243c285b108f61b0435385d700de018432788e70cf61aa43648a090892197c23e8382831707741d98b310d52101c50483d10892197c5b9847d12b1030e3c38795005a036c5338027008e05642eb80c3148a02a449c835909ad030e533804702b226c43c38795004e00b410780db02621e243c687850b6211ec36087ef06da0d9435385d706e2062c1d983a507422cc41108b530cee28f456f8979140e0f044e189cf1312264c48280bd0efa26a44e589e70f3e002c3f1889f1666263c3fa8b41172a2b343e08b6d14062ecc51c81af131225e405e877d113e22744e18787164e2c343ff88f1018627620d7ca93154e2bf447483fb137a23dc5738af90faa2fd43928af515c60ffc569418b82b226c40e18b4b035e24e415982bd0056135c3dc80b706ae062a0eec9670f0a05640e189030fa606640ee802b007e1ee42f8804b000a233c1e884af0d8e131c05a41dd92ce05642f6885100b605fc1c741318fde0db41b281590386175c0478a9705d20b4c15a8739148a0b8c1cd814306fe2a8c0ca81cf02e607740948130856b0ba43f78a97011e0db41b281590386175c4d8833312722f9419a8a9f154629140a18195039e0ad2199c35909ad04c609884d685c7056450687d310a206540cd8aa285a7056418688e710a22f9215ac173025207720d7c159141a21445a540db808e05643ca820f005a009c353837114ce1e1c3f780db00da0ea4506878d0ec60d8c3c286c1115217dc2fa87890f0a16c423d86c1173e06bc17f8b4907062a0c2248338835f1e1c0368a0d153204841ac84d681b706bc3c2820f173e25e450383c11386273c4c48993120a02f43be89a91396279c3cf86c1159a2c043e0800b0fc6011c44e81590f2a2db40168789004e1a9c2eb837114ce1e1c1b2836d0fde0ad43eb833709821e3450187630b6222a45ee89b10fea1d843af82d312f2281c1e089c3139e26244c989a91396279c3cf800b0fc62f743fa8763153a1e242608acd16021f0444e86a70bae0ecc3a0839100de193c4c88675147a036c44f89d916661ffc5d98b2714722a4c1ff8aa515fa26fc47483fb11f21642169ca451662250c1c886770cf219d42fd83a1147a036c4788b53113e27643e389c1166621b454983ff14722a9c57e89bf11d20fec16942b58f0a2e7c36086a70bae1e3445487610ebe0e7c17f82f906660b8c3a082b4873f1e1c1ac84d687071e242d885ef12b213c442b8b05080e24b21b1c3a902b22a5c41e8be5153d0ce650486a8856b1e1c01b8137093e0ad20d7c0270f0e299c3ca878d0ec61fbc1b68365008e00b40ac81c30bae0ce43c38a670f2a1e343b187ef06da0d94023802d02b20ecc1c187d7066e))) (q (q (ReplayFast.packedGroup 6 0x16dc3cb44e789ae0d643c340d989ce03624abcb490f1100261b68008902f17bc39f870280130eec004423f84be08fa3fec78f00da0ea43fe409b953a026c60446638cc628fa377c6f3102e1bba4a6c5b1018525264bf8784927f0bc4578492b84be0994041491f8eae1d443a9490d81c601a4055490b85b600dc4904901885e05420f3c1e7181923fe1b9832b076a1d542b8483595121e52078c0f116711fde1b887d68b77083455d458f933e26744f689ef1732163c2dd457386b20834596456d8f06071c48080ac847f07bc11f44b7896e1e1a0fdc0210046083441d81fb06ce1ef227fc5ef017603ec16286d10f210866090821909fd0fae2b983eb0ad915d62ba83bf0add1c563ab87510fed19fe0fa80ca88231e541a784108ce3177433f86708b271c542c9461f8c3e14d441a4673888a19ec339488f8f2a22cc44748eb82b21efa3cec44d0eaa1e72467c785089a1b042d7847b095522be45d80030e751c0e52e85cc866b1e2c3c48865088a1d5427a89c5134a1b1c49685dd0e0508a63c58755066900a61148028915b0c3442840f58bda0bec07a48a386b200dc3d847b98f2a087c56d471f8c961c7c03780ac89272d0457488fd0f72124a44cca71123e2bda440c3cd043e1bf243fc92f058921f626486d8860f1d5c3aa88910f1504e609c8909060d04963ca822302490ec60fa83b090f70b7c3c346fd84fa1bf243bc1c313e5102e20587868e5b30443cb46818d0207d411c415586e60dac50f81550f090fc644e83f10f1519ae2f7840912c50e1e1e08979140d06f60de878e852b0e1c3c84209841219aa0c5c18b0f2d0a4e14982948bff0bbc396424b841617fa03ac24b00e90bce179878e813b02743c64419927e10622c8c5910f2d07861da81e0805b00b43c1464782c2191a2e6c6cf0b990d2e106834a815f02bc3c1442188421e1223ccbcb0f190b7e23c8794834b0b7c0d2486b90d61e5a096c12d0f1d1fc6598878e8fdf1e5c3f88388889f113c3cb45d985061fba02ec08b00b901ce0398794809f1e2c02785728b0f17643c744018b0e10020abc15717c918a61118a9688cf18a423348458c52211239dc73b15dd21be00e8019029121b6011801f029112de01b890c805b12dc0164861807202b242fcad90f1d20e649686c70bba28fa335c1e915ca24aa214c4290cd51f5e3ca888f0fae0d12398c15b07661cc41c548378e4a2bd457b87c1159e220241ac7210e5d1ff63fe878e877f056c1df8733071120ae390862c903f1cac45d481d8e821d1c3d1429f853e1e3a408c81d0f0d202608d822506de223a387c797179e25ca1d7c78706b200dc16d88cd041a041c2d381e9129d0a7e1d481590f1e01b414f82a30212076c02c41ed8f220ebc3c881ed0e1d1cee57880cd130d11de3c2840908ee1cea3fec1e9053d1f9e1ac87e68123024423788c88ff31e541a782f905f91fbe031828a8a0b0d3c28247e18eca1e323eec3450f9f1d943c647c9907606b4035c06b0fa51ee653b8afa86b71e541ad833c8f6f14543c642f18d061a2c3d1420785e2081c1778aac8b9b17340c847b38f061abc40441d783ae097c3b347ad8f822b3a20cc41917651ea610b81488f3f07bc121479d8d82215216ec76705b91e6e355807080ff01ac03f87d28eff0d6400c801b16511de61348a1881b7036c2f84773838628ea3b8c83b09b506ce45981b280e70dbc1068a2280bb01cc02e4759932a1e420d3c063016106861b081a1034e1e8239ec5ab0b6618b20dec62d165505c60de81708e5b13c416247238386232c02c80f70f7d1c3e3c880fb11d5185e5338763169515fe0e385a3152a1e1a0dcc1b906c10a862bf86170ee102163c78a4b054101fe3c78085149601fa380c9cb0a9a279c4e3418d820a13d40c644958f0610ec355849680ff021403f82a088330eac3f28993134e27343d48495083113665a084d88dfb0b340ee46eb8a821672372c3a90eca1d8c3a946dd8a2a223a1a6c34d067d1b6e4ec89c08db32dc45af46c380c218fa34cc785120e287c091468d8f061ad43bf466b8882167212ac2550fde096a32cc78f0c5e252202dc78f00b61f343c1806f0d562342323c00d107a01943e643638d820d8a0a4c1490f0d18663c1806d03862a5221ec9c30f16276444e8bc088330eac3f28993134e1df444f8b3313861f1c21e841910d90d1e4a78359068d15fe2bf86190ee118fe07d896e8217042c18b45fb8d8217ea30dc78303862e02306c88911ed0d2e1a582630ecd07261e381c88bff0b4442881dc835b097c13281ac8bfb2f3c54c45fb94122182137c8cb04de28620d9ca970bd906b60d981ac8bcb188c36084268bb3188c3a0867916610bae1dd82eb0011080e36782028ba31aac5be44e9838e13a22c8cbcf1821160e3aa866a8ae31aa444c86c68ad71e2c2a38a408a7b11343c545098ec61e5a27ec3d1119e11f202cc8cb00b217c20c1c17d030605c2274c7dd039505b60cc816c837f1e8450c81bf02dd137e31180a289bb067c0fb44d592ce0b44160447f88fe14f2179c8210d521f22123c843174d06de29d85af095106ce0db81b30be101d63c2824700ea20ea06ac0d505e5130e5b68836897f15bc2b8881f0f1512ee0b0805a895f05841c5449b8e962812240c44d0d5217743aa867280b3019c02c447d8e0a1c1c26144798236) (ReplayFast.packedGroup 6 0x2e7c4698235096a101c5b488bc881b1e3c56787c3137a2b7c2498ae715a623f435b8a75087a2fd44c58a8515f20d6410688af067e0dc420684e681832db44178797172a1eec1ac84d705f21f0456f84d8817f030405f8256853f25fc3cb429594062764021878b0f1a168c58d8bb312f2281c1e089d10a9a2f7451c889d1386235446f87f5053e0a52097c12f02650a565808125153a2a9441783fb0b5216842d18491091a1e5c0e3879516da18a42358765090a0bfc18288e705f20c345a881570bb210143c88b410c720e043c78adf0176234445a87610f8219e433a84891516175c14a4489900a1e5a242cb010f2e05641c5875315be18e41de88d9044a1f5c242806d141a2a62242cb6d0f2a2e543cb878f159a1f0415389bd11f2045c5738af9150a20cc5fa80fb12f610144a7446b8f2a18a43cb8491091a0ecc1d4846b06f61212235c76508d512160ab88e688d71e3c3ca87970c460aac10687d6855711ac3c7429f8f161e342d18797092212340e3808f053e1e54314821f079a0b4c37e87d705560ecc311846b88d60a9a155c797079a05641c5875312720aac42842f181ee23aa14fc78f059a09f414f426b85b61ff2021c979008503f6135877880871a2402182f10f2e1214142828701fa1e52242c04305e21e5c24283cd0f290a7e3c7829f00da0344018c031016d12160218689017a24141d588ef0912121424782f1091a1e5c0478795043e1bf423889190f1d07463c78a310e720742235c1f50c910da62fb846a85e31d8c3c640fd8f0e0d641d588ef017a241407e81b2819f033c56141d18cfe19220c6c03706b20b4410a87b0821b253c19f40fd929e12da021c6d300861a241d588ef091a1dbc311878f0c661a241d588ef0d3a1e1c3c6848f090a168c2cc85970cd603f408683a90ec61e5a086c90f00da13a427884fe80871e543608689075623bc2428491091a02f44828a070d4608943f085c10f0e1b4c02183ab11de124424286c10b82122424680bd120a071c3c685a30b621d8c2cb87610f2e04344ce899f109a14cc4e489af10da21bc221844d0d8e29fc3c58005146e056402c893505e21dda086c4b1133a267c4268533094a243c39b810d05e228dc53f4043934e264c4c4811b10121e3402182ff0b421d8c2cb87610f2e0da417c88e70f22058448781d10bb201dc0ab878f11a20e0433a862d031a301c3908b048eef0ecc326476f82a2165c3c6459d8e022f7228fc78308de24ca28cc6230c721e3c1d483b0881b0bfc5a443b1871e1fec42e40738f2a0b7c3fd8072870b0be41d8408380320084041437f90221ffa1a0c5a10b521e8a17bc8db0f290aa62ef85c684d3207c39d41bb927e2bba0b3c78f0506249209ec3a505ee1d4a092c8e9153a2a9208ec9790f0e04743c28905017a1a243d2859d0f1a262c5f185b1027a04943ca413d938605644e58a030f16275c4f08bb306fe27dc3be877711c226244d0840b11e2118c3ca811b027a00740618166824b047448280bd0d1216744c587850f1a25e40dd8a670f0e046c1c28124837726244ff877d0552227c478899f08c606ec360842083771e140ad851908f104763c3811d0f2a0e14533811b0249047608e8907017a1a242ce898b13d60e144bc8787131227fc3be889f11e621bc4d789c9143e1dbc3c685ad0f2a11bc0b38a670b4613d40ad8629179e08743fb81bb0f2207e63aa840d0af906ee3ca83510982103a08ec11d11e20eac344859d1316056c0ac890e83631d5c4aa411d94161e2402486d30b3a262c1d588ef0a3e0e143c3811d138605640b089cb1406275c4f08bb313ee27b44f781bb03621e5408d88b303660dbc092813d03f20d0443a83cb04d2235a09ec78703862ddc018813c823b282c502878d0b5e118c3c483850f0e299c447811d0249223e2d1815b0951049628f8125111e00545e74a0b82b2056c4874a0582b21e2a447c79506de223a4ffc1590f1527ee1d5877c936726cc32749f583d2169a4f9c6230f1d27ae3c687870f2a1d9422c8ada93cf07d432741e18b4610ec3a581e0936707d44d9451f801e005c5e7451b92f2281c344851b041d0e1628f83850da616744c580bd120a0eac47787870c521e524f2c78f0172256a4e3c7910ba61c243774385870a056c0ac890e870b1e543c283850a3e18a43c341a983522eca1c2c907017a1a242ce8385017a25e4479877d13120b7c3c3451f979e0c2c3ca451b8a3e146c4c4899f1375059e4e181591396280c3c589d713c22ecc5dd89f6827b1e1c4f6821702ce04f24e0ca6b079e2e744a849bb9326269a377c6ef0f2116760ac8a03176d15a62ab85690b39078e10981e293730bfc1828a3e8e3f1e3c44a86ad0e3d24ce5c4878290f31e0c499887892a7254c3c8499b8f1e188c44a45db8bb617242e3499993ca27ea4cbc3cf177513ee3c285b909f518be4ce899f0a6614e43d1449d8876127207fc62f01fd0b7e3ca836f041a0b7a27ec4fd0f0926563c2892d08fa304a4c8c07908ed261e2fb80fc8a0f10c439f44f78bba141c27b876c93031f0c1ac877f17ae17c2155c0ed01e6060a003caef15e20aac00382f092ff1e54106889692fb0dc41b786f90f1217744ac8b5a8bf71e142d7844d0bf515f6363857d088a15da4b7c78909d606ba4b5c5af13fd258e3cb83bd0fdd0eb61d68a808b6f)) (q (ReplayFast.packedGroup 6 0x27923d8c79702b21e542ec88e712622a62381c5130e2e1cfc381895885bf1d9416f8786817b02f44d389a90fb62f223d7c647132626a44bc8bc887af0f5c3c747a792f217fa1ebc5d70e960f5c4ad459d91aa1672331c66b0d6e1f8c33f86628f4b19ac35b87e30a9a198a3c9c36712f911ae23587888efb2ae44de4777957226fa1fdcab907f5049651c81248edf28e455347259006049237ec803154d1b6e4fc898e8da727e45d94387870e273a361c38713a1002e1c3800a87830f044e746b787822742335c3c10015102e20587ca8c4b102c3ff45ff881627321d5c3ab0f49176e1d587e4817b02f43d2422f8bb617ba086c10d0f29042e117810a834f00540d342fb85f61e5228cc5190f2d11ce239866a86470c8c2ff427f84fe1e52170c20b05c103b608f80ec87430e843ca413d827a1e5a2b6c5a30ad9040e268810287630ec43cb430180220c0228dc51b0da5036636880d88407189410146b39202205a2e6c5f50c661732344c7630f1916763f1859c8cc72f7447a459d8b3a23d2323c0bd0fc9083e5018867070e002c32386630fc6273c4e1820f0ec61e32107c6b30f2e1e3429d85af0f2a08343c389790da61a2428d8073140e083c4c489930a2a1d944d388970742267c4e489af0f22145c0fc46b3920e02f434446a5920e02f4344469d8f16276444e89988cff1e2c4eb87d113310cc62268755066119960f887668cc727643c5800b113a237a323c00b13a21f8a30ec847016d0ee63e383b8821b0d6408642318026191a085c83b0462042a307c78910ae13c429383d914f5180e28a897b0f0d179e301860f1151170603683a90b53057450643b987721b6a2ccc36b064a2af22c2c015001a2f3c36140318ee6070c07b85f1108e00c22afc6a50eb622a227fca6b079e1e9c4a840f5929e03d2274c1f5054d072e05d806f0abe072a273c78d12b211e226cc7b7116d0bf617e834511720dc44d244a583ea175c06544938d8222a2187c78703de0d64187434d869a1e5a248c815095102b63c18037046602b20d3c78312ce069a247c785081216c44a444898846115c4134485956a2a7443842e185a207720e6c2e1039a2a021edc78909ea2af4316830307b622aa135c26b0f1d11ae3c289df12da1b1a180c791002a0c0221ec79102c22f3c180c1eb060110363c387af0d110f5604b8a430f9903b618680ec87a7070c48142fb85f625ea1e2cbe90f090e163c1846f0fb10a56332866285271d5c3a887ee846b01bc030849683170f4c1e28848820717a42f385c30bd61acc30e40c18b0a06743c540bf96da1e543cb8159172a1dac5fa82f9031500a656f8029052a23bc1d587e50782002c02189d10fc615344ec878b0f1a168c58d898f0fea1e5c0ac85a90b42204c5ca81c7153a020c3f6876514062ecc51c8aa5156e0fec1c2879516da083405f8795041a2b7c3c5879702b2040c11a827d059225cc08f830b058502fe06082930242047c106879702b20ea43e1892b153220f405f88e685271e3c56687c10c4626f447b8ae715f22a144198bf505f20e9407d84110526185a1c2c7650f2e0cde3ca820d15b50a7e3cb876502b2258c1828794817f0cdc05f8c0a8207263c3fa8083159a222456f878b0f2e1e540818a39140608d449c829e869b0c144b1429382d60a9c0288117129d026e1a8838481072a743f688ec805300a40418acd16020a5447783ab0fca0f04005804313a21f8c2a689d90f161e342d18b1b131e1fd42d485a11026040c51c81251112026c3dc879681370a7c0148acd052a23bc1d587e50782002c02189d10fc615344ec878b0f1a168c58d898f0fea2c043ca810314720494444878f0f82020c3cb8939153a026c149429f95be1e3c3e088f70f161e545018b6d0c462e7c3558acd0f2e05644bc88ef07562e5454e8aa5105e26f414f8ae70236047c0908af90f1226242d887610f6e1df41a6872d07161e445a083b30faa274c5fa8a3d0e4a227c57a843d15c61adc569434d8f121e3c311815905fe0c2c17c88e711621e4403b879300b601bc316872107aa2d24354409b954a20ba041cb010f2e0f343ca402980522c043cb83cd0f2900a63c5878d0b46071c14a88ef07561f941e0800b008627443f1854d13b22c6c4c787f50f2a040c51c812516021e5c13e878b02b21f0c4b9830d061622c4605894f11ce00a439d83a90106026c1fd82938f2e087c3c58159069a087c13f878b0f2e056414f827d12e621ac185830d07760a4c161434d8f1e09f44b9830b061a0b24161429f8f2e1ee41d08b4116da2e5456689bd11f20a7c10f834d0f2e0c342068b3d10a110363cb830d0616087c161862306b208cc153833e869b0d6419e429f8f762b4c5748af90faa2fd43928af515be2b8a13fc365069908d64c787f5176628e40928a9d154a20bc1fd879707422d043dc821f16da05645ca82350f2e05641ac8b3d09ae239c04b807704fe1f043c7423591ee29d45fa8a8515f22b9c4de8acd04fa25cc185830d05920b0a060c29511de0eac3f283c10016010c4e887e30a9a27643c5878d0b462c6c4c787f5038e280c5d98a39024a1e5c0ac8b9516020a7c54e8aa5105e0fec5b683a10f222d04206898f0fea2ecc51c8125153a2a9458080c10f2e0d64039820d09ae1e2419f82ff05f20dc43c88ac70c462d243008609054e) (ReplayFast.packedGroup 6 0x10f4355875315be18c4028812d0eae1f0456387d302d604ac5c2899d0f6a1a243f0878b024a2a4c0cc88890e1209b436f40258f2a1e4447e87970f0e0c640128adb08b204f4190407d929e1d92012c8fd0f2e1e543c882f90f0e0bec0fa87830f1e1aac311812d0f1a1e243018319074a083418087f7004a16b427a8755134a149c5cb85930d8e11540d8807d0f2e0be41d28159112206043e9805102a901f64e284bf0f6a199c45489390ec900963c388fd0f2e0c043ca820d0f220be417d81f50f061e3c3558623025a1f0456688ef0bb6270c1e0877d0e02280c5ee859d0f12272c4c4897913f61334092888916a20c640ef80fb120e0e945a1878b11e605644488b4b15262b7c384802516022db40aa86df00a205b4136402582b21e1417c83a505d224e414382bd167a214407a80f102fa06240c287d300f6009403e46db8db61e1a47ec7630f1921a6434879691eb23bc47e8782872726243c488ef0f0e25e44fd83928a3723bc28d878291bf2e0c363439392f20e4a36dc9c311de1df44e589d713c226243c488df0f050dfe4e188ef0efa272c4f085db07821c043c184030db623d41bf48fd8f0a2414516837e895f1e5c3c882f9069e085419e83a50602055449c84ae856b1e541e682b48cc7100c33186da899b241c3c2868911c2247448d8a6b099a29fa47dc4310555237e46f812315fe23d62698996872723bc3c18393178923ce3c5889d13b2270c47787830fc22c9c1c9c9af0c4a0e4c1b9895091c323844bc840a91d7231445a48e992a218920b3c167109523863e588df93ae27843c58aff07221a22158c0370561236e361854c91b31e144838a1f0815235e3608aa889031b0431184808f3b102c57f42f38c460bca319c6330f39090e13082d704851d3e31187a30c5a1d3c1b142518f0a023c12847658eca25ea46acb0114a1231e3db80a08dbf23dc1f18a750dbd1f364b387cc864f2454462832716a123065a288c09003200448948c5949e244a460ca4f16b122f65748afa8fc72b9c47d466b8cd61f8a005c00b0fc522de46a87e2910f2e54443489f972a231a3dbcb95118918d63b1879685530aa42f7443d887a1e5a2fec5fd0f2d0d7e33a835e85f71edc3c8426f85f61e3a07ec0fd04dd069e00981a68a3318d428c41a5878e06922a8c5510f2d1246248878c88170eac20540ed82ba03b22ffc12712bd0eae1d585fe911f05243e8488580ce184e0ac83a5175d032644488f8813f027c06445e78bce184c377479f84be1e7a43dc6a709251a3e34780730f0d1a3e3b18796870b1e0c3558384899321f426584c8897b12f434741a586ae069243ac9d717a1137626e883a89a72474269891a90bb27842ff885d178d1bae4f780c113d910ae220842b0dd51b7e5428b950dbd21c648687828fff1e5410687fe90bb21b44d047eb806e0b6c0f9890b0fd62bb2249c6230925215e3118bf090632fb43e5482f890a2b4a26cc99309b1207e3c5875512c1204e2ec81b28fa327643e8878a8fff1ffc3ca4811817a0eac48285d911dd16de3cb8305079a16da3ecc6150fb120265678b9a8d6f2acc3bb42c38d6e21ca105c2c904160b0a3edc1310fb50abe57782af15e120165488708887b1e4421e872c8fa32f1c3e84803978e2fb2156c2ad029102b64e580ac8fff0dbc43d47098ede1c22191c6b506450ffe3f683fe8ffb1e5417c8a008a3f00dc01d851e8fcb04843c347e18f16276444e8bd08aa30f3444244d18a9e154446044c98992223426886d88fb71fb45cd4355913a0d523e8c9e10f97227457f47c793861a2235cc62310410bee03686b8801f1e54009800f023e0bea3e1c2bd16011bf633f89c30e01127654886fc8647168c24e404980960122184c30905de24bc191423180f208c23ddca9310611ede1a88b3a8f5f230c16486a28b5f1e14360847b0b5e2aa21c9c625178a29ac53f4127824e1edc3c441b196960e2c1c9815b03611df64bc83aa80d70664035477993121eba384c77d153a2a82128c78505d20942332c25f0cc91c0e16b8a56847b07dc11e46f98d5e23622c9c6f90b262d721d5c3ab134e26a43ed89fa8d6f0edc1dd81f68d132fb457f86d30cc722740af451b8f0a2414516812289b3269c4a080bc80930124290435f8cf22f541af41af8f12144c0d742df85be0bfc3c384d914ce1f5a26cc20d0f2909ce33c8bd484df09bc13988ca84df1de413744c18d6e153216fc3670f29057e4eb8bc482ab1e541ac815e80fb01f42f840ad93c2100a04dc689041e1d943cb8a8b0f2a083416f878913121e1c4bc8a07132602b43d789a71352241c48289af139227ec31488f10d5e0da404d80430b621e541068adb0a7613d428d84d9074207e43c8409b8f161ec43c787bb0f22026c31182f2815b25e450387650d121e5c3ca820d05be1e244c4878715b60d640058815041e2a2c50187a50cc61b0c29d85ad09ea1f8c47a8bdd0b0202b427184c105fe0c2c17c830d02aa14544af8703036624145e48bc7135e27240fc4155881e09242b085650aba23c441289fb0e122f1c51e81550bfe0cc448344c18f2e05643ca835909820cf4498840f024215942b18a9913e6250a056c2df0f121e1c50181c312f2281c33186890f2e05643d28795041e2a2c3b2879106020e8417c8515129e1cb44c6824900c2015c05647bb89c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d443b086c108f61fac3c888b5168206943f68acf01362a2c501849108f2071c47888d717ba1c9423a806302ca2104055839900aa2a745888b9b01d60eec1d8828f15de032453a89110f6a02843db87c70a062a1456f83e282272e6c5df83fb08b220da073c78d0f0a11ec347878904c60b6c350869f09aa064415482e7049a11cc247810d01ce121c0d340cd95be044446d8bdd16220ab45cd8a7512221ed405087b70f8e140c54283e30902033444789e882231d5426340eb8f0e083401b87e704c60d6416d80e70562233c070811502260444466813301d6064a23ac1c70f1a1a3c3c487850b621e1c10680370fce099c2d381e903ea1fac3c8835905b6253c08683af08ea0dc439488710a4a265425685dd0be619844dc483586b200dc106878d09aa0934086833f124e049c2484347841a1e3c2d381e902aa24c400685fc861f14ec27681f8852f1e3c10687870b4e00dc3f3878d05b61d8c3bf87cf03d21e5c3c3862912460e642ec88e7129e098c13081a5006e08341a38a9f06da2afc1478297061d1d661ac88cd09ba09e236fc8e702a90c3e0d081c1061d17ee5e187ed177d0a2e3c2840701860a2c4a444c78f0a11ec2fd428b898e02ba04fc28b00ee027a245c795042a20d21ccc3990f2d0cd64448794853b01bc24586de83571e440f9835900c60a743ac884a830b0db41b281ab03090b7e16f83348a4b1e245bc8525098a2dea42ec04511cd07e63c484f503f120862ad86268d73188c5cf4445888a15ba2e8c8f1135e27242e841a38d721e3a020c8f1133a26bc4e486ab087604a43f1403381a200cc1328040830b068c58e8b9913560612403c84b100d0bce179878e8e8b1e3c4e4862f0e8a20820d4c85d0351235e3bb83ab10da26bc4d048c7920e22f64bc857a90bb21744d78bb084db1c1413641198f0a1b0438b81191322205a2f2c8450bc91ace27183690d6507e64d281f8913f297421588168d731a9c35c44df8e961a9c2eb84de8df31df437c8778913327245d28a3c8df323c437c890691231f0458a485d920a02f442e878491130be441a48318f8e130c41889dc826b02ec09a488787c620da430c7830d561e542f780b911f5213e25c82349087140c3e34135970a04d241bca75150a17aa418c8b51685002e3fc800a905f0e1c00548238d86002a3fcc77d0d85136626c86c28f9720cc2f5c503118a17aa369c80302bf1f2c0af86d289030f8c22c87c109011ce639c845915c620da196c32d03ed162e2c588dc8f4f080c12344c191de176c3be84c117ba1e9409289790965192e3c7874b1692213a27dc9d7130509d627d878484e31e9c3d589e904e209d452f8afe8967262447789fb0efa1e243e889af131223bc4fd877d13b21e0c0d487d10c9615ea156c7ad0c1a20145778af1019a0ab43e840f58f0a12cc07a47e58f7620ba2c0c7c10b011f8e3c7884f0d5226ca348c62f0d2228f22f5c7c70fb2231a2f4c6a90a620d7a240cacf177d0fee56f83fa87071da420586630706100a1c8c4030722198a1edc9c3099a1e1a1d6c5e90bc6170c2f583da85b30cac1da8480838b0b640e283ac89b31de432384d889872d9c26147d996ca227a3e3cb6509851dbe549876e8f6b2db444343c387861f8a1fdc3fb0fc51eb644487e28f570f0c47b47a787f623da3cec3c311f116061fd88f887570eac2c04777978e1602242c4850eed1d262428ad48e732acc56a46df90c21e0a277c6df09dd133636f88e0855f14ec2664007855e001a0a2c6df0289189e41186268e131efc5364185830a2962276c75509d90bd617a8794836306c43cb41ed86ce07b2183c751060d1bae46b87848dbf1df43d346db85320a9a366c7950f2220d43f282be8d132f54287437582520dd2340c78f0f061aac311846f17162df2333c9d31479193646f878e8c9721b427f433b804e253c19d4089908628d404446318f061ad43ec4153933a267c0a6815288db1e0c2368b2489f7102427d46278d02192a312c11b0f12049c12441458f8e05143c3461f8f161d541f5837106de26944e2892d0f25164e08187a288bb11741af42f586ce0bd43eb444f8f2e1d4436687390c4e113a1dbc9d911de24141d583b68af70eac4f044af94e61eb425744ed8a7615ec276896a80fb01f43ca458f881e1e2a2bec3e11091103e301840e88d31e3c316846889df20c42c789790f3913363aa84f50b5a15f2234c7490c990ede4f081a887330e641db83b0885f1e0c2178468895f222c44c445994ee22f221ec18113ad0c8606089da84db1c6c30f42418f0a1b044ba41ed86e20dbc4ab41b1879a0be45a541998f1617bc2a384ef009d05c60ca81708313270c48380bd139627843c288ef03622bfc369800516ee0f3c31240258f2200940cc879714ce06220d8c0bd139623bc3c189e115fe1b4c37588e883331d8c3c641898f2a08343fc402594ce00920c2c34f041a07c412f82408277071c09d416d8bbe28fa09ec6db0f1503d622184ac804b1e5401280f50f0e1e440f6879705f20e8400781210bf903d63b1878c804b1e443d5802481e3056c0ac8a40804b1e5410688ef0bb6270c1e0877d0e02280c5ee859d0f1200943c685b10f06118c3c888fd0f2e0be43018b51074a2b343c78b43139626243c3897901f60bec18087f713f607d45b68835095e05540908b0102c2) (q (ReplayFast.packedGroup 6 0x27a43e387d116be2d843898bb8814f1e543c387850c52014c1068063107a1e3c3e08a8b0f1a026c501868f120e1de446d8bdd0e4a2b3456f860d04962c0419b8b510c72287c1ac89d90f161fb445a876302a62d043328411030a2a7402a8aff118e23c435581c301f6126c01a878f00a618e43c28a1f118e23c435586130936029c4b241538f1a1a3c3c287950f0e18a4029820d00c620f43c783371406241c3bc88db17ba2a2c3f68acd15be1f041258b0116a222d43b1809b0e4a183453a89110f6a02843db87c70a062a141f18b9b153a2c4202ac80513d20f8c5df8a8515c60152075c7870f2a0a341418281067501a63ca82f91272122a02aca7301d5011e488804702a5014e3c685090f1a1a3c3c4805500a62b143c240638f2a0c34498405380aa1e2c3c6868f0f1213d43ca820d0f0e0d6401b85ad0a7601a43e7881503261e34347878900aa1e2c3c387cf066e20543ca820d00d218a427a835909c6018c28a8513157603a42ff833f11ce0ce438b81f500a60aa2031c78d0d1e1e2402a878b0f0e16b43ca820d00d20d6401b853b0922018c2cf81a483271e440c982f9081e0bf40d041a58b4a1e2c3c484f50b5a14ec3118761009e06842ad8559134a20ac31340698f1a1a3c3c480550f0e1e3c3f58791116a1e5410685a703d22d0456780a3160218a43f6809b151626245018ac50ec61e04483807909b219fc5ee87250f9e0cdc5a88a9d1622044c4f4811d11c61b7a031c78d0d1e1e2402a878b0b5a14ec248809d0afe01a403183ae8343207c311804f0d52156441041938f221e5417c878d0d1e1e243c58787006e0d3c2d6853b05b624840f981ab067215fc248851514ce0d0a075c83317c22004075416594ea2a1448881538a0603ae3da80ea829b27a4089405580aa1e5208ac78d0d1e2624482897917921d843af87790f12280c3e8814d133a267c47885330a7210ec35586270a02220c51e40eb8f8e1edc050c7cf014102e63b1878c80ab064c53380550f2e0be41d28b4a80ab1f3c08a805502a61e1c08a878d0f22113c31480b902ae239a05cc1150f1a1e4422780a316021e1c50f820d15b61d2c5a086230fda0154566809b15161a3c50187d70fee16ec01381f5101623c43c4877d01ce2d443b188b50f822b7c05c89070b62183453a89110f6a02843db87c70a062a141f18b9b061e03aa0a9c20d0f221e1c3c28a9d14061e3434789891516026c3f6844f15b624143bc80e712f22f2426c86c108f62d443b188b51682188c3e08acd15be2e7c0a9860d02ca0bfc185830d17ba06843c6868f0f121e142d88359006e1e443a5820d05a2129426a823b0792099c12688d3067e101c093857d07a106865888b011736221a0a9ca030f1a1a3c3c489891516026c3f68787089e083456d89050ef2039c3e08acd15be18343c28623173e25e45e484d916a20d6401b8763116a1d2c3eb87f70b76009c0fa880b11e2235c5ee8153160229d448887b501421edc3e38503150a0f8c5cd8a9d162105363c6868f131225e44828bc90ef21e24501814c82cb1e243bb88db05b228f20a9c7850f1a1a3c3c4884508f6138c16886a10476080c3d3847304ce123c4b783dd11a503ae46d8bdd153a2c42073ca9d11d902e63fc89790f820eac05c89790ff20eac5ee8b9b153a2c4205ccbdd07c61c94542860d0f9502ae46083270f6a02843db87c709862d7c18f89dc81470f3417040558f2a1fb408a878d01362a2c34789890f12280c10687870fd600dc2d387e70f222d040fa81e905320a4413084e3116a2bbc0d089050ef2069c3cb81a500aa056c29d854107320ec446d83bd07762f7456f8b5102a61c9454e8b110f5625e45e487d113d21adc24087d512221ed43e7861701420bfc18687b701ce02e202ac787006e06843c2878d0d1e1e24051847905b6045410685a7053616c424881c7015615b414c81a70f2e185c3b0875f0f9e11ec0d286c108ea059402a8399071e0eec07540b991aa1f1a051c787041a169c0f481150fd60b6c01b87e70342069c3cb87cf0f1a1a3c3c487850b620a6430b830d106a2c040fa87910e960bfc1e48adb16a22624482847b12f22f240d284d90ef20a4457788b509c6099c5a088a306b21fb404d8a8b14061454289833f01720db454e88ed0f4e1a5405188d3065627242d780c3048a1f443bb89d911e227a45ee857b0eea2b7c5888485174209c439c8a750bd5069e3b1878c834308343c380370fce098c13081150b4e0a6c148829903d20b6c31481930f2e17640d28923153e0e641e582b101a606840e781c10eb1064e3b1878c8323212c2d34115822a1e520a6c9d9035104563e7878d0d1e26244bc8297120a2f243bc87890f0e08343c780370fce1fac3c884e3116a169c0f481f516821d8c3cb81a50fda2b3c04d8a8b14062b6c5a8834705fe0c3408a815b0a7615041cc88db17ba2a743928b1101ce2c0408989e90fa2053416141158f1a1e3c16d820d0ec61e5c3c382970f0a1a3c3c489050ef226244bc8bc9068e0c3417f8adb16a216c401b87e70fd61e4427188b50b4e07a45a088a306b21fb4567809b1516280c41a8b01022a144c2ff8a5d16922a7447680cc822b1e3c3c3820d006e1f9c2d381e90f1a1a3c3c482970f0a16c416d87630f2e24143bc898909b225e45e48347061a20d4580875f15b6) (ReplayFast.packedGroup 6 0x1e3c05a8a9d16021e243b083511686188c3e086a7159a280c37c88a910f60bb435d89070382191c56f81cd0a761e94041860d14ea02ac478843b018e1e1c0d587910f9e083417a40c796a2031c501878d0d1e262446d8bdd120e1f04020867b03aa24443da80a10f6e1f1c2818a8507c61f6c3e889791791031e42f889b03ea2c3c35883f700960c8c15380d70fba031c04588b283ab223426483f9064502ae0d58b43016a2c040d2878f0f8201043c387910f1a1a3c3b187cf0d4e188c4548adf159a1be443d89070c8e280c0e6853b0f4a262446d8bdd0106183453a89d90f121d843af86bb03822a7450f86990fa21f6c1f18a850155073602081a503561e443c6868f013e1d8c3e7878f0d4e02d431188a915be1e243b0875f0d76070443d890713121be441186c3153a2c045a187c1159a287c50184910b46167c4bc88f10db20eac20c8bdd0fea04c43ed8083022a0f8c53a8a85118a1ed405087b70f8e140c4348b5083731e3c31187890fee1f5c29381b9054d07064d78744816b1e340208787034a06ac3c882f90f1e188c35383cd011e087c17482cf03521f5c238800903fe0d941638617072e275406981c1055601bc21d8037016906e60fa835f10bd06ae3c6868f0f12069402086590356144c288881683570694020809f0f1e188c35389710aaa158c24841a98576026a0d3c6db054e0a345a540b98fde070c03683a9017100260e98008834b1e343c387cf0ec618a42ec88e7034a1e1c3e786290bb2239c08f835909ad069641e83a91695068622382a6832705d4066418589c6205a0bacbc30309027e56f809e82532244059c88b008d027e05987910f0e0d4417c81750f1e188c02086a70f1a1a3c3c485b1120e1de42d681d51312280c3e787630ebe1d9404f89791792064c3e8899d135e2724094889908721f8a0c9cb0101662d0c0ba878f0f822b34501878d0d1e1e242d685b1120e1de446d8bdd0c8e1e9402080830c1a29d43c881a103262d420d0c78f153a2c043e08acd0fb629a43c786230b6616ac28183270f6a02843db87c716be2d8420f87110e7a157c302885e8327083417a409f8f9e0be404e821f05d2023c12882cf01361f5c0ec81dd0c2e0d94163809f072e275403e80d30382079c0c985f0815725e41d080ab10d22d42055c503064e1ed405087b70f8e130c5af8b6113ba0cbc53980ab033f17ec5714193833e09e2023c7d5008d02ce0ba878f0c460104353878d0d1e1e242d985ab1036138c2e6875f0b0e0f5c32c85d70e9625c452388170e7e266c0de806f0f0e0fd433e835f0d521c1438d80370e5613ac272850f0dd206e43e7820d0822003c153823303e207ac05985f0830b1fb435b41758f1a1f3c3b185d90f0e18a447381c302b201b41d480b913e104ae3a6858a81d71f3c1ac820d01d60d1436d8616822b1fb43d540cd87c62a1428187c70f6e02843ec891114ea1fb41e140b9953203cc0ba80ec814f003c15f409d87960db4175409b879a24e43fe40578f0a1e242038b731291014e3ca8155022e2592020c0410f1a1d8c3cb40418f9e1e1c04d87eb0f1e1e5417c878d0d1e1e2402080530c7200dc2d6853b041a018c3018411092202741248371054e13d43b080570b3e169429381f5022e29541af81550e3e0144406877b1186193a04dc7cf16821e4456f80530f0e18e43c6868f0f1201042d6853b0f2a08343f6809b1516280c19b806316a21d543b18761116a2a744768057143e18a441e88510f1e2b34580847f0f82183453a89110f6a02843db87c70a062a141f18b9b16222f7405383310c6613b41b1857912b207e433a875f0e421d3a053c78f0e961e34347878912f2262448386a509b22f241d585d10eed015e3aa878509da131a020c7cf00a61e1c4bc8a070f1a029c06687eb0f1e1f043158acd0f2a0d64106866505f22b7c3c587ed01362a2c34789890f120cdc1d0806908222d440908b0106ca0db41538b9f0172045c491807d13c6015c028804103ea1e3434787eb0f1e02e45a88979140e1f04029862b159a1e541ac8037041a1fb404d8a8b1312280c45a874b062606144058a9d039a236c07388f117ba18344fd8055022a1f44069899d025616d2020cb43153a23b43068a7503261df402089ba83271e2c50188db17ba2c445cd83e3150a140c19387b501421edc3e38b5f111a0c4400181c30c2503363e78b410f222b7c05387950f0e0d6401b820d0fda014c3c6809b15161a3c501833700c62d4445a86390ec625e450380cd173e1f043a58153153a2b34476860d030a236c5ee8b1117360f8c3ea89110f6a02843db87c70a062a1458087c305a20a1c1428851043208ec127810c819b014c3c38979066e1e443c687630c7222d45a88795041a018c5a080370f161fb404d8a8b0d1e2624501878f159e09f414182db050220f4580823f10260554086894f081a241417f80e7153a2f240f680cc830b26243c4877d1376199c4784153851a169a055c78d0d1e26245018775133a21bc0a4812b02522212053c7cf15161e3404d8a030d1e2624483877911b62f7439280530f0a1e543c3862906b208343f68789066e018c5a8824b107a2c043c78acd15be1f0430680a70f222d0c332841114ea25e45e480ab0ec61e32055ca9d16222e6c1f18a850a0602ac1938a730f6a2b8c0508bbf0f6e))) (q (q (ReplayFast.packedGroup 6 0x185a0d0c787016a01cc3c489af09ca1e543e7814d168222d419b8b511312083403187ed11de1e0c0f68b490fae1c841858a9d023204c4580811313d22f0c5458775104a1d0c05241658f2a02d43e7878700e61e243c182490f160834031835902ca0bfc19e8121107a0ea430b41658d8e17743ca80b50f9e1e1c3b180730f121e0c124878b029a280c27188150b4602cc19b820d00c620e40b286af138e1854303860b10b610bc117876d0d921954343865b107a1ebc45482a503d204620b2c8ef0f0e02d4039877d0bb61e943fc854d17ba241c4bc84b3024a1e543e787630f1605345a088b5066e2d443f68a8b018612745808113153a27a2095c8ef00e626243fc877d02461ddc0058bdd0fea106409288b5066e2d443f68a8b093a044c54e89e881d70fe42178184813f0cdc5a887ed1516030c580809e81871e54106806304fa0b2408c830b04121f5a059c78d0f0e02d403987890f0a2b14360878308ca1f3c19b8795041a168c3b1875f0ec216c404380c3132a053405987830f0a11943c380b500e61e24360875f0ec216c44ca80c30f9e0cdc3ca8359041a049c2cd8b2f0bfe0cfc48084e703da2f7c2ef86c7107214742e4874d126e25243778661034a12e2059c0b30876147c311849501d621143a582ff03461f9c13388d316920f24390863d025612e2059c787016a01cc3c48785158a1e0c5678a2d120a23bc4c487f912f20eac3ca87cf0ec605345a0820d010e22d423285b10186168c19b8b510efa0d642ed8a03036e11e43d28bdd076e27642a0812503462a2c596880504d203240b289af153a1dd42fd8ba1016505963c387830b461e1423281b7016a01cc3c48979145a280c1db890511de1fe41d58bdd0f2a08343e78ac50ec6021c23c854103462a2c24e877d0bb61e940928acf02ca069c0a68b4109c622d42d880c30ec21d7c19b8b510fda1b1c41c874d034208bc54e86a101ad069e3c380b500e61e243c28ac50f061e543e78763041a021c23286c10ebe1d842d8899508f205942a98787016a01cc3ca87cf0f122b140a685570de106962a285f281af27a406b41a38f060da40c241a18f0a1e242d88783091e102425c85bd109105963c380b500e61e0c3c2878908f2150456281590f2a1f3c3b1820d010e018c17f892f0d922a620a6c2f9014d037e54e849d029903763ca879105f21e3c47787830f0a241c3ba891b14d60f3c4e080dd01be17c433b89d513ce09da08cc27d0415035e5808112818f1e541068345052607b441c40878f2a1e4417c834f066a07cc1d18317010e1b3205ac78d0ec61e5a055c787038600dc4ae400f8f2a1e343478789001e1e1c02080ab0f220be405a85150ec902d6007878b0f1a1a3c3c485ad0a7613d4027855d092102ae3c587890b5a14ec27a804f0af215243c087550ec2061c3af84e30b9a0614150873f12b2291c1fa82af0bba1db432b865d015619c434240ab85be07e204fc76f17361eec3f2803987f611640b2400f8f2a1f3c0558039016a1e34020853f013e1e1423d85e5041a003c04d8786801f1e3434780410f12027c3c280390a8614fc2a0873f016a11ec2f280ab0aa20be4311820d0c0616c40d88731018e056c38a80410f1a11ec29f85e50d821a9c00085cb10aa0d7403c878700de003c3e6807c818f2c3c1fa840903461e1c3fb893c816b02ac17c878d0072150c3c787cf014e1e1a055c78d0d1e010404f803901561e443a585d70d4e1d7c29f85410f0a11ec3c485b10c4608343b0859b016a14fc2a0878508f61a9c2cd87610d82299c3c884df0c461d2c2eb875f0a86056c3c485b1102e265424784091092117c1af8a8f0a9e254c4a2835305fe06841a240b58b0e266c268881712a6123c204871b114e2122055c7cf013e1e14360878f0f1a01043c8875f007214fc2a0873f0a86056c23d868f0f120d343c38761102e1b24289848f08ee261c1f4847d016a01043c680390a7e1e442a0878f02b6205c364809f0d1e1e24055830b061a239c4b38118816b02d417f82950bce1a8a05ac78d0072150c3c7815b017100e63c6868f013e010405a80390f121e14429878d0b6211ec3c3835105f21a9c311820d14ce1f5c45c80a706e20a9c24880570ebe1d840fa859f05e613ac0dc4039818e010405a87910bae1e343af868f0f12027c3c285b108f61e1c422862314ce08343b086b309c617340c285e512b2102424888490b3e0d7c42f8039034e1f5a063c7630f1902d63c3878f016a0be442987cf014f25ec09080a68167116405940b58f1a01043c8875f0d1e027c3c487850b6211ec36080c705fe1d842e680b50c6e10ac0a884490ad226542b38824818f1e343c387630f1e1f3c0ac80b9001a00441118154816b1e343c884e30ebe1e1423d85b112b217bc24884090ac2159427e882480730c3418587850d821e3434787890f0e1a8410f896700721c5c22488e7129e171449b4039859a1e3434787890b6225642f7847309221b2401c81c7107d02ae3c6878f04fa0ea430b409f8f1a1a3c3c4809f0a2a06ac3c882f90eca1e1a04fc78d0d1e010404f8787034a06ac3c887890ec20d4417c878f0c461a9c3e7875f001e02ac11285f70bea1f745878491054e167c0dc84f10e7e1c5c21981b30556045c0ff40ab8f1a1a3c0208787034a06ac3c887cf001e0be43af88150ec6) (ReplayFast.packedGroup 6 0x2cc00580250d82030c13a892d125e05b42a3410b8016227450188ef0bb6270c1e0877d0e022f743c18785145a1e2448289890a360f6c54e8acd0fb6167404187c101921e342318b51018603ac59388f513b20b6451e8979077103ae5a08acd0f822a740058025116a17ec448804715be2b8a06ec7870f1a021c06e878881bf1e1c3c680870f121e3c06ec7830f0a118c059800b004a1b04061892d01ba02cc00580250f061e1423180c3125a1b041d4808d0f2a08540ac887316960b2c1dd82ff061626e441c85e10e5607b43e4810d04ba0fcc15c823110c503763c585490eaa13d413a856b125e05b206bc79505f21cb2063c79512722d1a05ac795013f0e940d8408780e61e1a034ca8b00a900e65cd8bbf0071002e3c687830b46002c21a87290f2a1e1c1ac80b5041a205406b867b0d56188c1c2851f013e002c19283730b1a0dac3c380b500e61e24157878b0f9e20540618a030f0625444ec88ef0b46035c3558969120e22f457f84c10ec21254265875f10fa10d428f877d1312236c5ee8763066e2d443ca820d1176053404380691682031c5808a8b0fce127412f8bb912f21dd454e8adf0325027e04f89b50c9e1e441d981f50c220be411c810b05b9035e4778787016a01cc3be800b064a0dcc1b58789055e236c3c587cf102a280c5ee85db0f4a1d8c19b8b510f2a1e0c2d188bb086a1fb43c78acf029a021c5a088b509c601a458080d71516039c56f860d14ea24443da80a10f6e1f1c2818a8507c62e6c54e8b1081af1e0c2d184350d5e283c44f40c38f061e142d8824080d31a5c34d869f092e104c1f4866e80171e0c005878f08761e342d180690f0620543558b8a80d322340058787016a01cc50188ef0efa26243c687830f9e1e5410680c30f221ff431288db17ba27643c5841106da0d943c482f90fee180c5a185a3066e2d443c7843b0f822b343f68763102a1aac311849501be035c4d7806916022b7c06e87890b62128449e40dd920e13043068a7512221ed405087b70f8e140c54283e3173625e415384b303e203743b740df80161e1c05a80730f1a1e0c3c786230d5610ec3e78795041a030c3c8878905f2180c208878508f2155c15540698f2a1f3c03483a50361035e3c786230f061aac21d87950d5213a432740c38016027a059c7830f0a118c4a6409f8f1e1d2c3c183d70f0e02d4039878d0b461e243e7833708761e541ac820d102a1aac3118495136a1d7c3b0868109362e2c40586cb0a1619e427582dd17aa099c508858908d21c8432586d50e5d002e3c688150f06021c005843b0b461aac5c58787016a01cc3c487cf066e1e541ac820d01ae20543c18087001610ec2d186ab17161e1c28f87630f9e02d43ca820d029a031c3f3809f04ce0784469409f940623bc3c380b500e626243fc877d0a9a2f740598815010e002c04f8907098227643ca87cf0ec605345a087830876168c3558b8b0a3e1f0445a833716a21e2410687ed1516030c3f38b0104be099c46983b5135e270409187d1093a25e43ba87bb0d6e2b7c06640d78f16061c3aa8249165e20e2063c7830876168c3558b8b0e9618c44d18856813f20543c18087001610ec2d186ab17161d2c31187870a3e02d4039878909c61d8c05987cf0f2a08343608ac5108a05340d180c30fce11b41338247125e234c2e783c8810f20543b187830b461e1c05a80730f121f3c3ca820d0f22021c17c858e80172b3c3b187830b4602cc3c380b500e61e243ca820d0f9e018c501809f14061e1c05a80730f1222d456788150ec61e0c2d180b311de262400587f90f9e0cdc5a8877d0f2a083403187ed0d822b142d8814d1682031c4e484070f6612d454584b110ce1134073854d17ba035c2dd8979061627ec08c87d1160212740898a9d13d1035e47789890ff21df42a68bdd0f12101c4e4832b06521f3c424897907be27ec43c87d10d2e2a7424e80d6818f1e5405a87cf0f0e1d8c0398789158a05345a08a03116a2b3c05988ef1312002c3fc833716a21df4106806306b21fb43c1892d018e166c2dd8b2f0bfe25e4359830b160a27ec545811909ea145c4338b010a9a267c0738bdd0fa2037a063c795016a1f3c3c3876300e61e24562814d1682280c45a8acf102a1e0c2d180b311de26243fc833716a21df4106806306b21fb42ed8159036e11e42a687a50a822f740d18a8b0e4a031c0ac8795041a018c17f892f0d922a62063c0c701d60c2c4d78119153a2c04588811313d21f444bc89fa81d71b1c3c380b500e61e245628795125a1f3c3b1814d066e20e43ab80eb0f2a172458786c913e103ae2ab85530dd9027e48381651392134c4bc809f024e16ec28983a106162d0408c8b0102561abc075409f91de1e1c05a807313121fe43c489c90efa1e0c26981230eee002c5018bdd0fea106409288b5102a1d8c2d187cf0f2a09243c589d9029a1dd45a0809f0d5e2a6c07541658f06168c0598787016a01cc3c487cf066e1e541ac820d125a05940938513165e17fc1d08b49160a1b1c41c810509ea00143ab818f0d5e271c0c28615085d063e3c380b50f161e541ac820d165a05640c74165925a241c50187610ebe1d8c05988ef0f0e02d403987f90f9e1df43c48795041a018c1ac85db0f0609243c589d90a9a1e945ee816512f212cc09281a105fe0cf4090883d0752)) (q (ReplayFast.packedGroup 6 0xecc05481bf022e044a05fc6c700ae092c5808027022e07ac0548b4114ea02fc54283e30fb62e6c57f8b1113062a2c3be86f91286141c478412d804a0d6451988b90f120d9c0968a33004a1f5c3cb80170022056454c878f0c46009c3c18011002e002c3cb815915321e3c35587c10c462b7c5668a03138623bc2ed83c10efa1c045ee859d13121e240148b01004a07d408b81eb01522d044cd89d30cea1a4454e80830c1a29d405f8a8507c61f6c369897913f504b63c585490b5a13d43aa861f0dee056c2ee8a99018e04b209ec3710dee17740964133802e004400a879711ce056456f80b9159a1e3c44e87d714661e2418085b10f0a241c12587791602260c57f87db07c62a1441980bf022e009a096c78f0c461e241b88011002a239c290852707b204b2097c7cf02321e34501875f0ec2004400a879711ce1f5c1b8800f14660c041ac88b906ce04a40ac80b90f1e188c3c481c30b5a13d43aa84a3134a149c37b804b0bc2177409687550f1e188c394867b0b320bb4349825b11a2084441d412d925a1b1c153821b08aa14b40fa811706be02a43ae81bc82571e2427a8b9f06fa0c52094c011002a1e5c47387d706e2003c4e18a3306020d6445c8367116a2d441c38789002e00043c589d70a9216b427a87550c3e269454e86f702b6151c2ee8a9906fa296c3c78acd0f0a241c4cc86230f82092c3bc8bdd160216744c1808315fe1f6c0648129150a20cc48887b501421edc3e38503168207ac01341298f822b7c1f141198ec61e32089c359006e090a085c6750d7a19ba075c7e1033d03a63c2878b089a11dc2b540df927a1fdc3c340dd833a0c843c540c7864a0372056c78b113a27644e1864707821a7405640c595161fb410788ec816b0f0438089990f5226ea056c0bd015902ce28a839e81331e1c1ac80370265025e0fa85d3019502363c381c3006e0d6425b8107100e04da043c4fb15fd01c61d2858480bf1e1c11d883b01ee041c0978172804b002c012405b8632077c17d402980521ee43c3402980521d8c3c64029805202cc3c38795042a018c0634029810e1e243c680290f1616b404b8acd0f1e1e0c3ca821508de02cc477877d13122d4402d878706b20bf417c8b4101be241c00587ed140623bc2ed89c307821df43808bdd0b3a020c54e813d02621f043ed879d004a22d406285fb1122011c56f8ae280b71e3c3c186ab0f121e2c2d684f50eaa15240058795042a009406e892d0f0e0d6402d82ff0d9e03a43fb87d70c3e1bdc29387930e62115419c857503ea197c4cd405b8016009449682e90f2a085404c86ff0df6058442e87f68053025c3c787c1159a1e0c00580870f1a11bc0598a0311de176c4e183c10efa1c045ee859d01062a743f689890f122d4405a8b410052134c3c389c901be241c09184cd02621f6c3ce805f0f2a08543c48783001600943c3806306b205643c7846f0eaa119c27a85ad05fa0c2c45881470f2a1e243c1800b004a1e1c1ac878f0c461aac3b083710e4217fc086830300ee10b402d82350cf219d41a0405f91de048c5a0800b0f822a745018025116a270c3f085fb1122011c56f8ae2805302d45a0800b010e02cc17487950012056404b878f0f822b3450188ef0bb6270c1e0877d0e022f742ce8083153a26243c48b51042a1e3401288b50f06188c03880970f1e188c3c186ab001605640438795042a1e34012878706b200a417f86cf0da203a405487f70fae2df44b7886080531e5404387890016025c3c383590f1e188c3c186ab02b202cc10a802500521d5416c864d0e561c2c5a481ed147e1fdc19f85e10616253c3de805f107500a63ca821516a2021c3c488ef0efa002c04b80b50f0e018c3c6878f0c461e0c3558761113a1f04566846f0166280c2ed89c307821c045ee859d01062a743f6802513b200a44c1893b15fe04c43ed879d01d602343ab874d09f20e9c1858b7d11622d240f68721021a10b43af884e811b002c01289890f12270c4778839135e1f844bc89fa80e3241c3c3808d01ba01c417f80a913621f5c4e98adf06ca28f4306816302460f6c3ed83e3008e2b8c2fd8979077101c606e815901321e5410a806306b21e3c31187830d561d84005815908de00943ab874d09f20e9c1858b7d11621cac5a481ed0e42043402f8077085a20ec02d806f00e219d44a1834105b9037e4e487830f1a002c01287870d561f0450188ef0bb6270c1e0870117ba16740418a9d0fda22d42d884b50d82101c4bc84b113f6113436980290fc204c43ed83fd0bf61e745d0812881bb1e3c31187830d56002c01280c386d60dcc3264099801600944968795042a20e451f872b169207b42f087f70f7a0c2c41d805f0219025e00580870f2a08540598789004a0b241d484710132025c47389f10e1e2d2c3ab81e903fa1e2c27a86f70fee1e1a059ca0311de176c00589c30782021c3be870117ba16740418a9d13121e243c687830f0a2414059851b145a0f6c3c380c304fa1e3c5668adf0f821f6c06483e30225030e04387890f1a030c04380dd01be02d4085411384fa1e3c3e08adf159a0a1c14282890fda2d443ca82150016009445a878300c6026c0aa810d10a22d0417f837103da1b2402386a915c62efc4f48a8b0bae1ad4096864f125a10c458284f1102d030e3c587550a921e14487878308c6) (ReplayFast.packedGroup 6 0x6341ac82d1006e0a2c0fa8107093e1dfc49686ed0766016204bc08f0f0a002422480af079a1ee408c8789011e1e142d8847b0d421d843af869b0d2e12a4429830b00520c344b382ff001e1a7c004821f0886243c4ca80971032033c0148159079a1a7c00482cb0cc202c446840cf947e177c32f80cf02b20c3417f81c3079a1e142d883770702044c0158a9f11a21b240e582c4819f00a40ac83cd0d3e21ac05888d0812f00a40ac808f0f0a002422183cd02321e242d8847b0d3e015c5a48b050d8e13c404b8985045e1d5c16586610d921e3c44a8851074d02c6037848d0c3502be1e681190f12023c3c280290b6211ec34f8009043e1f5c3fb82b510a61a5c34d84490886243c02b815912e61e3c25280af12de24bc0f640af935a1aa43ab8b8f1129028e17c806900f9023e014821f0ec61e5c1e68063079a18a4125405b8052032c01b805b015d00ae0e18797079a1e141d489730056044c18583d1153e253c4b385c4811b01ac4c0400980121d8c3cb405b8f3602da004c21f023200a41e6800900b6049c090811f12721a7c34d875f0ec201a4094894f12ce0184046875502ae0f5433685e10f1216b417484f5143a14a425f845d0f1d023602d821f00d2253c38b869b0d3e02343c88127001204643c4878508ee18cc08885ef0a8e0362046c05b0052003c10f807100d2253a02dc3cd043e023401483cd043e016c04782d105d20b043148285050e22b40aa408d8ffa1e4202dc00902321e243c286c108ee016c2a3863280b700a410f80090f0a1b0423d84210096027c08c878908ee16bc46787630b5a003c1e687fd0c6621943aa83310056251c3c7892d0c462af439b8425061217bc38b815111ce0d6c56e4009823200a43c58159079a087c3c4808d0eae146402d847b0b621b0400484a708ee012c04f80b11272028c17f82f911ce1e4438b875105961cdc414838f0f1e2c1c1d984a50e161bb435084e10b8d02c608c87890012016c2d8847b00521e2c0ac808d0eae14641e6821f016200a410f805b0d8204643c485b108f60024253804b013e003c3c5889d1406270c4ec89050ef2260c57f8989070e1a744178bdd0fea020c54e8a0902b202343ab851915be070c1e6827d10a222b43c78acd01e600f43e0860d0fb628843a88b5107c61fa45cf888d168229fc4bc8bc901d6011a058c0a305fe0be43c8875105961cdc1c7878f160e0ecc252845303da0bda051c75709f21d4204fc121012a284a004c029011e016c3c58159011a1d5c28c83cd043e046444082e90c52002404f80cf0f1e0b4c159893910a206a413f835b0fae1c9c076879106e2247c08284a50b9a0ecc0a181af148a02c42f783e508c1016e046878b043e00a43c28629013e033c49c885100521e14007862905a60ba41e6800904a222040ac87570a32070c10f80f301da03bc510891f0be20ecc02d894300de09fc0b9814302ee028a067c029079a087c09781dc814705ec517409f80521e2c31482d3011e05640e183cd06b20b4401b824b013e08ec06780ef1075027e3ab83cd127213e43a8408d813e00a40468785050e0a141e6821f03660c340aa408d813e09f43c78029050e0a1449c82b70c721e2c0ac81190f1211ec2d886c10cd219b42f0867d01461d8c04f863904fa0464143828512720adc1598029079a087c36087890b6211ec0468a09080e0f840d980ed061a04143fb8522811b1e3c360866d0cea19f433c86690bc221643c485b1159a003c096878b03861aa404689c3070e1a744178a0317ba1fd43c581590096128412a8905153a020c129836d06ce03f458c8132811b24dc0d98a3701da0c3408287f70ec2037c291841b011a180c36e8bd50d4e0d6c3c88747105a0aaa051c4ad096206cc51b804b061a03bc41d8254813f0464014800f13860e1c34e882f14062f743fa878b02b20f343c480a30f0a241423d85b10d822a740418a0909561d8c3b5802b159a1e3c04f86230cda2164099c7890826223451e8adf0f16227450189d90ef2260c57f8989070e1a745ee87db0f820f8c3d68b511682011c57185fb0fc225e45e4402b82b2070c1e682cd12e60ea4015811311cd04be16880288147028c014412d86ae2b8206dc1c30236245c06d402b812a00ac0e1806d07de252a094c22700d22f3a08cc76300e61e5a08bc019003e008402c41138f2e01841438093097605bc0bf83b080531e3457983cd005102fe3c7883d04d502e60ed826e81531b04203844d096101a600b8011000200543e781190f2e239c3c6875f0ec21f5c1b8812d0f9e04643c68a03002200543cb88e70fae003c4e183010252056405c878f0f82188c56f8acd070e20bc54e812f13b21a745ee87f50106183405f8797001e0564008801511ce02e43c787c10c46005c56f8acd113a0c043eb8367116a2d443f68a33138619ec5cf8785120e092c01387791602045c4c180a915fe1fc403440bf817e1d5c1c48117004d02fe3e781190f1a280c3cb800f13861d7c3b088150252004400a88e70fae0dc4519830106b222e41b3815901721e3c31187c1153a04bc4ec83870d3a2f7400b8adf159a20bc3fa80830c1a04cc44e87ed0f1204f427584f1017e1f3c08c878d1406004400a879711ce1f5c007830106da04a40ac80b90f1e188c4d8836503920cac33b85d5135a1a4c468899b00de)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc0338a25128607d41a58767047a034c41d84dd04f5006e0078159004a0e6c0cd80230fa601bc5128943166d006604e8359041a188c0078159004a00641cd819b0fa601bc512894300690066019814f0296099400e801b00320724311802514ae04044d582e50fe219f406a41af8c52003c0e18037013a0d64106815911ce01840ab837b00461c8c202816f04761d9c0cd81951356077c1b2837504fd06ae3ca800f05f201c403e41a9801e170440941a7860a02820d2c36b09d61e143608905004a265453f850f12f214b429581bb031103960da80e483470d8433e87f083431e1450f890712f21da204fc8c1116a23ac04f419f8fda1202097c749025d06665f089151062017a0c9c795041a299c56d407d8f2a01a403e418f8b42301c58286f30e4220720c6ca9d0fb500d60fa803483132a74000800f1386281c1e080bd0e022d045808bdd01ae183453a80a1150a0f8c3ed86d3179201cc4c441059386260c08286d313da27bc43789c9080101a610e806882832a2c1ff40bf841a1f3c31480be81b71e1c0a080da814f25e405e4025801e1e44012878700e21e5417c80a6830f1ff4034894e830b05d40574183887a27620bfc6330a8d0006000879482fb014c58685fa82f70534542417792f2281a083ca071376280c3c68119020e1b4a000c0010f0d05b654e805482cb275c3c589890f121bf44cc8bdb137502ce54680b282a305a43ef8172829b1f046074147900a0322094cadf0251051635b85808217188c35c88ff0eaa11343638363021609ca09ec3a90ee504263e080c881cb04243c540d181a203944674057959a015a056c9c3072202b205bc06d05b602da099c8c30d561dea050cb510f222d0445a80a0825f2b8c257412d8d6e1202094c7ab07861f044044123959e2b7c3d641198f1627641aa411393060412088c9c316ee232c43a41098b5a066201ec78f0b8220f401e85ec820f27ec23388f0820b280c57f4101806e0d6446687030be103f63c381c301e6293207bc2db00da070c01b85c101ee08fc01f40bf91ce02ae0348154814f1e1c05582fa807b058402e808b00ca0ea401e803080732b3c01c40a19222210c02f409f8f8e017a015c5e30b8612f200bc79505f200ac05340118022005c05f409b8136028202fc09f01410106020805e81db13bc07640a98b7202a206dc0db0f0d03e641c802480ff01fc3c740ef86921e52061c325018503b60a280b88017002c1bf40eb80160c72067c2ff019d038e1e3812c813b074c04e40e18016062206fc283005624a206bc59d010502e64c4878902460f6a050c0b90141033e1b883448083010400540cd8016270c47785db0781032e45a8024817300ac3db40b18056035a057c02b019901560158054807300ac01c409f80561ed204dc02b0fb1025e01585fc812b00ac1a6409380561ec2047c02b053d02360158590810300ac54c4079805627c202dc02b0ea50166015838a80af2efc029cadf0f822ed2023c109010100fe52a861c807b02e4151402b8ec61e32014c2db03860232011c15904ca097c02c400f801e002a009cac70f0500263c786770ca100063c680010ec61e5a000c029001e087c000879100e2028a000c029001e070c1e6821f00020e9417c80af02b626dc00480fb0052070c0ad8a6510ee152c01180f90f15002604d838a80030f3404787850012087c08c809707ce000439380ed061a0414009854b0e661e2c01e87f7035e1bdc2ef85ee802700ac1d98029001e00042e0878f094a0c34079811f012e056c0e1808f0f0a1a7c004821f089a00fc014802b00020c3407680130012025c1f383cd011e1e1434f821f02321e242268443101e1e2c0be84f905660af404f8052807f1e2c0b980ef162e1dc4512402b80020c34014800f0b8203b4079809702b6070c0478785001216a453287bf0202008c1c681830a79008e037878f0d3e087c014877103a10006004809707ce056c1e681190f12023c3c285b108f6087c01480230126025415e896711ce000439883bf12b21134221880f0f1600ac04787850012025c01480230126025415e8967089a1e2c22183e702321e240008959079a239c1df815b0b6211ec34f821f07521e3c3b185b70fee015c2b884eb12de0c52015ca9f072a1cd418d87f708d5008e004809707ce056c08c808f00521e1434f87890886203c02d802305a2027a011c09702b6002401483cd00f2087c011803f10a212ec3b18a9e8047025c0ad808f0f0a0024226878b101e110c014800f02321e242d8847b043e016401180210e761c3453f804704fa1d8c015403f824200fa023ca030232023c482877913121364014800f13861c045ee859d0f0a0024226878b113a27644c18aff024a2b7c5a083cd159a1d8c30687b916a22a743ed83e3008e2b8c2fd87e112f22f2204fc1c30f0a16c423d83b307521fc44a1878f0c760a743b085cd12b2261c1f2892f11261c744ca86ec80b7023c3c28009089a1e2c4078029001e070c1e681190f1216c423d869f043e032c0c6835905a200dc0e4828b03ea1dfc11d893504c2098c3c7805907660e6c38f805b0d521cac2f880e301c20f443d0804b05ce027c59a40599196070c1788058812f00a400781c302321e2404787850b6211ec00480af05fe0c2c1868967012e049c22489590886243c2e681590196) (ReplayFast.packedGroup 6 0x234c29a85310b25006e3c381930f0e25e402880fb004e280c02d899d000200743c38acd004a1f04298852b005600742988a03001e270c3c3807313120e1c503805b133a26ec3808bdd01ae2b341b9801a8057234c300887b120e00d2013c75f0f0e016c501800f138601cc4c4838712f2281c4ce89bb0e022f7406b805101f600745668025004e16fc296853511a60dcc00d402780021d8400e835f0f2a1e1c1ac80370386016c3cc805101f602ec4bc899d004a188c2c38acd0d4e1e8c3ad855f00d2181c30085f7004e253c455802b0e2e11f4537401b8036000400789c31406046401285cd0d4e188c3698107179227ec4ac890711e2124c360820714361934450892f09c213ca02dc0010ec200743c380250b0e1a9c311852f0a6e14cc42686a90fe223443a3875b0abe180446983ed114901463c3800f0386007401286230f2a02641cf852f0a6e1aa43f883b3080a01a44a7401d801e270c4bc8a07078200743608907014e1c044cf8787159a01cc4c48bc91006198c028818d1406057a028c00f138625e450383c10cd61e5400e86c1120e029c380878700e626245e4899f1006198c3fa808306b22b3410680510f9e06ac2fc801880a3003c4e18979140e0f043358795003a1b0448380a70e021e1c03989891792267c40186630fea020c1ac8acd041a01443ca878706b2083417c805b16a20d9c3ee405b8c461e1c007899f00e60074360806111de270c4bc8a07078219ac48380a70e0226245e488030cc61fd40418acd02121e1454e800c80a3006418283670fb9003650180010f2a0be400783a500e626244bc8359041a2c043e7806900fa1f74077800d02c20db4153808d00b608cc028814d01c61f4c5428833040a06640b1817c803b000400789c312f2281c1e0866b133e1e1c56686a70c461e5445480730c1217d44c489bb0e0201dc00086230d4e22a42fa860712f2267c3ca878706b22b341068025006e007409380b30a22256424f8a470e2e064c53380bf0ebe1d842cd8027165e0f1421f847d104d007640a878712f2267c5668193004e000431186a703561e540348a6711521804303807306b2083401285b11092101c35c88d3125a13ac2628527003a043203bc78311de031c237875f13f6064c40186630fea020c0878061031a006417c807d0e2e01d63c380010c461e543538a67041a0be43fb83070822064c3b088a90bee01cc01285870bae109c49784f11556183c38286e30b5606f2030c979140e26244dd800f138623bc4fd88031406057a019c0010c461e543538a6711521804303807306b2083401285b11092101c469892d09d61314293810d08220072013c1ab0f82241c56f8a03031100760678717104e1384213401b831a0066084800116022d0453a80a1029a2a12004c00903561e32004c7950f0a007406a820d0002003c4e189070c8e0f04053870114062f742ce80830f8218a40e1815916022d043e780bf01260cdc56f801b011601dc0048acd0c1a0f4c0b78a7501422a140a6818d023205e403d8847000a000400789c3120e191c1e080a71406035c5668b410f822c0456f860d14ea0284542800f1386241c32383c1014e1c043c28a0317ba01cc0128acd143e188c3e08adf029a063405c88f1018628f44bc818880131e140ab85d90f2a1e3400e80d507660de400c833700110076039878880371e543c28061017d00264838a03004a175c56686230f8200241108a3d15be25e40c440198f2a1e1406a801b06b208343118025001e03b403a81c300320074465803302a206bc05d834512a607d4013407580ea1e1431180250f2a035400480ed1382241c5018acd11de034a076c0010f2a1e1400789c3120e191c1e080a7140616743808bdd01062b345a08b01153a07ec0a0810914ea02840a68a8480eb2a2c00087950f0a035400d8623001e270c48386470782029c501859d0e022f74041809d159a2d041ac820d0f820564580878311e2072401b81c3143e00740d0877b01da0b5c0c6814714ea01d412f876703ea266c32480f302e628641b281d680eb00043ca878501aa006458088cb00660cdc03a40f3817620b206ac09d041a003c35686a70d56136c071877f0f06097c1318023035a00dc0e1839b028604cc0fb8067039e09e42f8401b9406241c56686230f820094004801b018e28f44bc87cf066e00d2069cb4100022c0454e87ed001e270c32383c10cd6029c3808a8b11ca23b45ee8141021229d403980b913d22efc22c8a850142299c19b407582f6028200dc6230f2a1e1404e8359041a072401b8a0300ea006400d8033035a065446580d30c46009400489070f0a2b343e087950bae08840fd8979147a00d2069c23b13560d940eb40758002003c4e189070c8e0f040538a030b3a1c045ee8083159a2d043e08b01066e01d43038adf0c1a29d40508a8507c62a740a0407580021d8400789c3120e191c1e080a7140616743808bdd01062b345a086230f82009458088a90d762a7456f860d14ea028454283e30282161c38e862f12f2062201acadf031100ce00781590c461e1400e83d3041a0d6400d80190ff6070c01b81c9013a00943e9815106f203cc0ab81b3006607d40f2899b0be219f41b04033981a00cc0d185f080671e141068767047a078c0e78074803b08341ac801b038600dc0e4809d004a)) (q (ReplayFast.packedGroup 6 0x3c3e780df004a003417f8009153a270c2e68073070e20bc3f683a900ca2b7c3ca830b061a00643e982f916822b3c5808b4900660bbc01385ad0a8e060400d40278f161a740cb88af14062f743fa88ed0c1a29d40508a8507c61f6c01a8118800f0094001878f001200043b0875f001e1f3c0e2800d05fe1e54185810d06e22d244a7827f06da001c186836f0056239c364802f004e2b7c4e183870d3a20bc17c8b41159e2c045018bdd0fea0464092860d14ea028454283e3153a1f6a022c0730fda003c1d487d301221d843ca82ef008a16b42a384f3170a2ff2022c001001e270c1c3882f004a22d4580878b0d3a065c0ce8bdd0fea23b401a811902621f6c0578af1115e1a2c341870b09c21a2201ac7790efa24140d488ee8067003c4e180250012173438b80030f1e1f3c06f8757070e1e54006830b061a00641d480650fa6060c17f84f712b2024440b873f07ea22ec36380dd07e2266401985ad09ea0604222403380061e3c000800f001a002454e89c3105e1fb456f879505f22d045678b010f16280c5ee87f511da183453a80a1150a0f8c3ed811912f22042003c8bb04da001a015c7790efa24140d988ee804f002401285cd0f9e1e54006830b061a006417f80030f1e02441ac83a90b5a13d43aa8547003600744ac81350589007600789fd089601bc2bb819d0fa5006e2a48959045100663ca8359004a056c0ac81610f1615244a7884b0b5a13d44ac861f067d00363e78795001a05840ae884b015500363ca80030f1e0ea402c8281050608340aa40098f0e1f3c19b40038f0e003c00683a90f2a083401287cf00d21734004878b0a9216b427a895900060a6c03283390219000e00e8025001a000c36087850f9e0cdc2e680090a9225643c5875509ea16b44eb81c50f2a1d7c48380a705da083400c820d004a0dc41b680490dee06b45d5401992f22a743f68001001e270c36089070c8e0f04335870100e626245e48983015a1fd447683370eaa13d401288b516a21aec35f86230f822c043eb841114060bfc5a0810514fa04c400c825f04ca2ee4088801a803b1f4c0ad81610c3e043200dcadf030900663aa82ed0c42095c2f0804b0b0628fc424833312590026311800f001a000c36087850f9e07143ca806905da0ea41068159001213d400c87550f2a02740ac87cf041a06040d686e500f20bfc022845080331f4c14d8065054e0432004c001001e270c00186c1120e191c1e080a70e02280c5ee80d7001a1f3c00b8b4115be002444e8025066e22d45a88073153a1f0458089d9023204c4057817507262c9a001c75f0002188c35388a90bea18242fb8607001a1e5410680250bae000c3b080190f0611bc533810f0ffe1e1c0c9801b004e000400686230d4e22a43038609000600643c18a670bea043c3c3801b153a1fb400789c3019a22dc477877d0e021ffc4c4897913f6267c40186630fea23b40c98b510ec2009445a85f70bae1f04580801715be2d0400e859514061b4c09880af02ea1f8427a875508ce1cfc49780d9075a063a013c78b0a9216b427a87550e7e24bc30f852707d6036425484110e4203e42d0818f0c5a040a00ec78308de00942eb86a70d1a24cc45f892f0c8a2e3200dc78308de00942eb88a10b2e1e2c3468933002e1cfc322841680330004353800d0c4622a400783a90f2a00643c380910ee6006c05d859b00d2009c0048b9f0065006e00c800d0002003c03686230d4e22a42fb8607075200942eb863f0ee602ec013830912a6002440b8641150500663ca815b02b205844878785017e1e1a001c01b0032007400086230d4e22a4300800d0f2a009c3c3800f02b20b6c1068623004a0d640e180370f3e002449a8b9f0006234a013c5f50bee00943c5854909ea228443f401d801a0b6c000800f00da188c35388a90bea17dc1d48795041a02ec3c38359038600dc55887f30f3e05a42a480e48033006c00086230d4e22a430486010c0e003c00683a9004a175c3ca878308de1d842f48019017600742eb87070dc20804013401d803a00043c1846f0c4600942eb86a7121210dc10084cf0b2e12643a086d70dce116c3c384290a1a064c20a8426803b009c469874106561e1c29b865302720d64034806f038e04ec1ce816a803300043b087830036188c35388a90bee1804303800d004a175c00e8019086e1c1c013401d8f0611bc2fa86090bee1804353802510b612642cb83e1061202244698441102d006e00086230d4e22a430485f70c0e00343ca820d004a175c1b58719135e115c20e84550a5a14bc29584230f0e0244533876100c618b400d87870f2a01a41ac8037035604dc244812105fe025a00dc7830032126432987410002003c4e18979140e0f04311878700e626244dd87010d4e00343b0819316a219ac53388a90c1217dc3038a9d004a175c3e08b010f0623bc05284b9120e01841c187f5010604c400c885b0b2e1654501804f161a005c0ba8adf168202ba00cc64508621bd2006c0010d4e188c0128587003a205400d8783018e1d7c3b085cd005600340c98786801b2d4400d805b133a003c4e187870c4601cc4c4838711de1df4380882f159a2a743608785120e01844bc8bc9100602b43fa8083031a04240068018805722a430386010bee1824087802717aa19d4468843100ea24bc24440278bd2) (ReplayFast.packedGroup 6 0x8c00389070002003c4e1882f00062a2c1c388ef0efa1c0447287ed000a2c04016800d0f2a008c1b38001001e270c417800315160e1c477877d0e02239410687ed019600145808a9d13d223b4015802100021e54182800500062a2c5808a0317ba127409486c51002017c3e388c116820d3c3ee402d8f16275c0058725093a04a43628adf019600140018a8b00022c0450180eb0f7600b45a088c500be1f1c4608ba1025d00b63ca8367060a08341a787dc805705643ca8a670129009e3c6808f004700140018a8b153a27a400687ed0002003c4e1882f070e23bc3be870111ca280c0738bdd093a1adc00d87950f0e047c0908b5116020074542883303320284010883d0f9e1e343ca820d01620584051402180ae1e3a00ecadf033d001e0068a03000e1f3c3c3801780062a2c0028001001e270c1c388ef0efa1c045ee849d105e239439287ed01962c0419b8b51003a005c3c78acd15be04a400c401d80060cdc54580050002003c4e1838711de1df43808bdd093a20bc47287250fda2c045a0801d153a27a435b814514ea02840a68a84803b2d04001833716a22a2c0028001001e270c1c388ef0efa1c045ee849d105e239439287ed01962c0401c8a9d13d100663e0816c80230cb43e440078f9e00140018a8b001a003c4e1882f070e23bc3be870111ca280c5ee8725093a1e343c3800500062a2c54e89e90f161d5422685b109ea15bc000878308ca007448786c10fda032c0128b01066e001c5a88b410072188c56386ab05b200642cb893b046e062a006c78d001a1e1c3ca8629002100363ca800d060a1e1c10683670f9e1f5a00cc78b121e15243aa8547125e177c51f8673125900560ad8159121d003601288b516a2005423d800f13860e1c3ca80030f0e0d640e18037041a2a74006890f02b60084566806d05b60064020402180061fb454e80c5000a2a2c4f48a030002003c4e18387002a11ec5a88025116a1e1c0068979140e1e2c16c816517ba12740a287c116022b7c02a400d800603143f68a0300021f040028a8b160205640068acd15be183402a8bdd00661a7200aca030029007e01b800f03861e54038895c802b003c4e18387120e1de43808bdd002a1e1a00dc581024500560018a8b000a127410787250f2a0094000800f1602007c54e87ed0c5227a435b8011028a006c00a816100e22d040a68a75150a0084007802680432b343868bbf118a014c46087c70135006e05f87948023003c3c780110035007e106879480370b6c01e4019801e019c010801f000600dc0e1879505b6170401f821313e90016012800f138600143c289070f0e25e408e80bd00321e3c311801b113a280c57f802300e61e1a011c98917921b4c43689c9135e008c0e188d911e21aac0618b7d14fe0ecc08b40238f0623bc27f80b8803700144838979017a003c3ca87850f0e000c1ac89c30f16275c4c18a03020a2bfc0708bc9042e00dc4c480db023604dc09f820d03ad0066002890712f202f4007801913122f2400d8023000a241c4bc801913122f243c38785001e000c30c83a9017a04743ca89c300d6280c369886d135e052427f81ef017223bc2e085d90321008e4eb8a030209006e4e1878b13b22274089401980e61e1a002c023003200140018a8b00561c9400d8b510f0e1f3c19b402b80062a2c1074023959a2b3c3c38023001e0ea43ca8003041a1df405388ef120a01b416d81530c5202fc045806911462f3c02e80308047280c3c3800f159a0ea43ca8003138608342b9802b05b600dc45187e716ee008c043402b8d8200ac5678623001e270c50181190f0e01cc566844d0f1a00943c186ab003a03fc3b087550ebe064c336812b0c861c84016862c80331e1c00c88ef0f061f043c787950056000c00789c30ae609a400e8a030efa046200cc78d0f0e16c43e08003001e00443c787950056170401787c10f1e003c00183a915e22bbc241879502b20062017c78b005e2954375857304d100be01b81c30f821e3c46480b7003a03441344005801e270c0028a0317ba0e1c34e4005800a00bc5018bdd0f0e00ac019c001001e1e340ac85b913860034039878f070e1c043be88f1003a010c56380ff0ebe1d84319810b12b2062c2a384a8800b003c4e189d714062f743c3817700e60f044c48165000a02d2017c00f138623bc066877d0e02280c5ee401b806a00bc5a08033003500d6065801b16821e1c501800f0f1a23bc01589c30efa04643e780078eaa13d40788783003a01cc3ca820d069e0be41d280250fee0cdc19e893101620df409080810c7218cc3c78007025500ce01288b4805f299c007802f006601c43c340338f2a061c3c3402f841a1e52015c47b0f19009e07b813c8037000c0008b01153a05040648a751222006a00ec4b50151006e0008b0100be1f1c2818a8515be0f8a00cc06d038615cc023400d8f2a000c106800f075200a2001c78d00061e1a004c7850d8203d2003c5490b5a13d43aa85470039000e0018795001a0c34003822b045a059a003c009004a17343e78795001a0c2c186801905f22d0417f875f001e000c3c780910ec22d441d48acf000e1c5c14180df00ca256403f87570fa6021456f8073153a006c1b8881914060114019872b0e16030441d89b90bc209643de804b0f0a28ac2d884230349006e001878f0002))) (q (q (ReplayFast.packedGroup 4 0x22744e18007120a191c1e0866b00062a2c47787850f0628b43be870111ca2b3c0028b0112ee102c2018725100a048c53a800b150a007454e89e880331f3c3c780070f0a00541d4805905020a0c0aa87868023001c3c286c10f1618cc27a875501d21e32006c0730f0d001e00380730f0d002e17c81a6800f00140018a8b0002003c4e18b01105e0e1c00688ef0efa1fb438088e5000e241c011802700221e2c4eb800b153a1c9424e89e90d6e006c00e8a85106602843ca820d14ce0cd2008c00d0002003c4e1838711de1df4380802f004e2d444178003151623943f680cb000a2c0456f802b0032000c5458005001a1fb4000800f138620bc1c388ef0efa1c04472802f00562b7c24e8027160200c40118795001a083419a809d0f061e3423787870f2a1fec1e3800f07520564001820d03e61f141b280fb05c605c400887e70a0a00ec46182d514321c22018cb4114ea0284542812d153a27a200cc78f159a0062017ca0317b900ae392849d0251009e0118795041a1f3c44b4023800e00340138023140603aa011c003151600140068001001e270c1c388ef0efa1c04015849d1602008c54287bb090a0072013c00d0002003c4e1838711de1df4380802b1602008c542800500062a2c013802d8f1e2b34402814c8057280c5ee4023801a) (ReplayFast.packedGroup 3 0x2e007800700061e1c0e1879501fa0d643c2800b16820e9400f80fb00e2005404c884b009a1d9a005c0110f822b7c000800f1386001c4828647078219ac0018a8b0ef21c044728a0317ba1c94002849d022a2c040168a85106627a401287ed0042027a004c78311de032c0098a2d00120e0c11287ed14ce127401586b7066e05345a88a851066015400580a1159a1f740f982a6802f001c3c2847b0f1900460038785002211ec3c640118f1a001c3c28015002e0044007878f07521b043ca80030f0e00a43c5890f04ea05fa00bc20d0f2900463ca820d003200443e78a03002d00663ca801905f22d040088001001e)) (q (ReplayFast.packedGroup 2 0x2a74006800500062a2c4f480170002004431187c115be003c4e18007120a191c1e0866b0f0a1e5458087790e0223943c3897906b2002400789c3000e241432383c10cd6000c54587790e02239400289e900221f0456f8a0317ba1c9424e81150016000c000878715be2c043f687eb025a2a1441981930141) (ReplayFast.packedGroup 0 0x3c6863500021e2403987868003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000480088040000000100000000000000000000040a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000480088040000000100000000000000000000040a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000480088040000000100000000000000000000040a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 172, 206, 215, 219, 231, 234, 251] 0x8000480088040000000100000000000000000000040a0000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
