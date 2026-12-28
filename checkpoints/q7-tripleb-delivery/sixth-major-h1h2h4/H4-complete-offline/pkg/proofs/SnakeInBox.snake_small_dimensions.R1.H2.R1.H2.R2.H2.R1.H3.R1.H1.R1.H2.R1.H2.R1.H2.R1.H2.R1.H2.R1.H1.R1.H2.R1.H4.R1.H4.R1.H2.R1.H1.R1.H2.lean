import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xc214426811) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2744688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x72064)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1742681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f636c4d85b)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c456891) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21642a819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da394668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0xd619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021842f859) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b616c2581b) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c4688b1)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d8d3)) (.fork (leaf 0xe618c29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2b45582d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1a61cc2d853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d234464889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x202304588a1)) (.fork (leaf 0x102159) (leaf 0x122814))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1131ef)) (.fork (leaf 0x16a2744a893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x1ca19431825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10f1fb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f861) (leaf 0x118629450))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c54869)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x10216d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19a3144684d)) (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43b859) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0xba16c2681d) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109147) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb7d68236)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe615429843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a232462889)) (.fork (leaf 0x10915d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1b1) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1141bf)) (.fork (leaf 0xf21642a819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234466851)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x11318f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842c851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x106a0b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca334648c5)) (.fork (leaf 0xba16c2a84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2644b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5d64234)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xb215429815) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b63346588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0x1b617c2d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b859)) (.fork (leaf 0xea1cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16224446889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe619431843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x102a03) (leaf 0x114621440))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae324638c3)) (.fork (leaf 0xba1542681d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb9d6c236)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe616c2a853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235462895)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c456831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf21642a849) (leaf 0x121892))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3945686d)) (.fork (leaf 0x1a625449883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233464851)) (.fork (leaf 0xe619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1aa1742c855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x10d18f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a23346588d)) (.fork (leaf 0x1021842f821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742d855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x10e195) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2c45682d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13e26c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea394718a5)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x101153) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631461883)) (.fork (leaf 0x1b61742d81b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1161ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c64859)) (.fork (leaf 0xee1d439863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1141fb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10c16d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xc21742a81d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f636c6989b)) (.fork (leaf 0xf21d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19623c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb8d6a236)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe616c29843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce38c53867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3544a855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2d81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b21642a819) (leaf 0xced96242))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10d1ef)) (.fork (leaf 0x16a2644a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c43786d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xea1941a825)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234466851)) (.fork (leaf 0xea19431845) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f879) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63cc6d8d3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822f45689d)) (.fork (leaf 0x1aa1d42e855) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a473869)) (.fork (leaf 0x11718f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19a32c4684d)) (.fork (leaf 0xe619c32863) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x10a177) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c5b8a7)) (leaf 0x1ea2f45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca354668c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1dc33847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea39452865)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6d66234)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1742a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10d1cb)) (.fork (leaf 0x10815f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b616c2984b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0x107145) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1da394668c5)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c6585b)) (.fork (leaf 0xea1cc32835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238440861)) (.fork (leaf 0x1822c456891) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3184b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2444688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbbd702de)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb615429843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2744688b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd618c2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19231c62889)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b21842c855) (leaf 0x121812))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3946686d)) (.fork (leaf 0x16625449883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ba36c668cb)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1aa15429815) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba1340e80d)) (.fork (leaf 0x16629451883) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da344668cb)) (.fork (leaf 0x1021842f851) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762744d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b45288d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea394718c5)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d236464889)) (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d84b) (leaf 0x122894))) (.fork (.fork (leaf 0x720d419825) (leaf 0x114a27)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c436831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10e1d1)) (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043f841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc738e3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc8589310))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239464869)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be35c63897)) (.fork (leaf 0x10616d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca35462845)) (.fork (leaf 0xc21742a84d) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda19426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1d21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb8569236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe615429813) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2d84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xea1942a835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x118a2f)) (.fork (leaf 0x1b21e42c855) (leaf 0xce595242))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x13a2644a893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e234466891)) (.fork (leaf 0x1c61cc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x2022043f87d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1aa1742a845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x11518f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0xd619c32863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546689d)) (.fork (leaf 0x108177) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3945a8a5)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742d855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262))) (.fork (.fork (leaf 0x101147) (leaf 0x17a2ec1e83b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6565234)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa1642a853) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e23c4580f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62d459893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a632c61883)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xde1ac1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2844f897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639471863)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xca58d240))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619431823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ba354668c5)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1cc32855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b454831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba56d236)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xb615429813) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee39c71867)) (.fork (leaf 0x15a2744888d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x10815d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c234466891)) (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x116a2b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1aa1642a845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11018f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c23746a8cd)) (.fork (leaf 0x104177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e62dc59833) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63746d89b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2b45282d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5563234)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f62ec5583b)) (.fork (leaf 0xb215429845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x10f18d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xbe16c2981b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1181ef)) (.fork (leaf 0x16a2744c895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b899)) (.fork (leaf 0xea1cc31853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8f5)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120890))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1c61ac32863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10e1c5)) (.fork (leaf 0xc21742681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb956b236)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0xe616c29813) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2744680d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b234464889)) (.fork (leaf 0xc217c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ea1d432835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2d459893) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1101ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c437851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233448851)) (.fork (leaf 0xca18c22825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043f871) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c64869)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee35c69897)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3346288d)) (.fork (leaf 0xce19431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10c177) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17a2ec568ab)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1742d84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1328b4))) (.fork (.fork (leaf 0x107147) (leaf 0x20230440841)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca31452865)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11b806)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa15429845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1da1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10f1cb)) (.fork (leaf 0x10aa13) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2744a815) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21642a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c31843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1021f42e83d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c456831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ea35469895)) (.fork (leaf 0xda1ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbc5712e0)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33fa2a8c3f919f9153e1fc8cfa8a9b0fe467c44018802338a29ac40119c114062008cde89ff100466e44e98802336a26ac00b19a513462278c7a8953113c63c44a7889e31da252c44f18e9128e1ff8c588833106462444a18832311a20ec41d1875114620e8c3887eb30ac22883f5183912762288c1889372bbc30f448d95de18721b4caed06d10d5e574835686ab2ba41aa418395d2060a1a7c34f10e62c02240c38b0a1d11de3878711161d11ce5808869144a27da237c3830caa238432444679c26220470a44619be600046fa445d8fba1f7c3f087e306fe231c4658b0e88b7082457b419f95da06740cf445995f60f1c02283ce88432bd43b88b8d0edd10466288c53014f197c0538afe8803335c1c28cd887f333d467b819d95ee06743a28af887e333945a58ce687df344468983d583aa2bda1e9cd03072a3412092ccc3198232545a28c9682430484656400b801632f465681bd0016108c2278cbd024a31ac63d8c8d0016113c1ff8cbd024a32fc6518ca5192a325c6448c7908b231a20decc7f16863202092ccad18c22ce4631400b88b604942278c7d084631bc2108c5f0832313c0de83d507de0fc41fc83d300163e9c7d28bde8017002c5f643d387a62fea1fcc40118090fc61fc8c1287df0fc461143d587aa30ca0dec41118810496227842307fe106420e8c91192631fc6408c7b18d631b46308c5b189230ec09283f507de306c60e8c17181606f4604412598563094092445b889e108c1ff8ca71952325464b8455191a31ec636845998b231445998c5288ab325c64a8c7f167e3202228c451180e0e04604445187de302a227cc71071e31ca211c3ff084231721ffc423089e0ffc1fa83ef185a30bc6138c1b183a305c60581bb1811113e20e8c3c884710646254421884210742088c3e88431064626441d986a000c61b441998860e0c622441187aa0ffc61843d587e20f5461043f187f20fc460843f988020fe46014401880210447d28fa317b910460058bea88030f4c5fc43ff87aa0fd460f43d587e20f5460743f187f20fc460043f987f20ffc7d18fa117b50ffe0058be887f30f4c5fb43f587aa0fbc60643d587e20f545ff43f187e20fd47d08f9f17b10fd60058be687e30f4c5fa43ef87aa2ff41f783f11f3a3e6c5ea43f180162f8a1f7c3d317e10f561ea83ef1f3e3e745eb43ef80162f921eacbf307a72bb45f7400b95d22f82004c0091716002a1e2c0091712002a1e0c009170e002a1d9c009170a002a1d7c00916fa002a003c00916de002a002c005163e001a1cac005163a001a1c7c0051636001a001c0051632001a000c001162e000a1c2c001162a000a1c1c0011626000a1c0c0011622000a1bfcaef15d62c2a1becaed15d22c221bdcaeb15de2c1a1bccae915da2c121bbcae500150dd6571800a86e72afc005436794c2002a1aeca5900150cfe4e5800a8677224c00343399122001a19bc88f000d0cd644680068667222c00343319112001a197c887000d0cb644280068657220c003432990b6000a193c85900050c9642b800286472154001431f90a2002a188c84f00150c1e426800a86031d6400342f78eae001a176c755000d0b363a98006858f1d4400342c58e9e001a15cc74d000d0ade3a58006856b1d2400342b18e8e001a153c72700050a863928002853b1c84001429b8d22001a14cc68b000d0a5e344800685071a1c003427f8d0a001a139c683000d09ae340800684d319fc00342678c8a000a12ac641000d094e31f8006848f18f400342458c76001a11bc639000d081631b8006840718d400342018c66001a0ffc631000d07de317800683d717dc00141e98bea000a0efc5f3000507662f88002837b17bc00141bb8bda000a0dcc0070bd600120dbc0070bd200120dac0070bce00120d9c0070bca00120d8c0070bc600120d7c0070bc200120d6c0030bbe00020d5c0030bba00020d4c0030bb600020d3c0030bb200020d1c0030bae00020d0c0030baa00020ccc0090b9e002a0c7c5c30011062e2df8008830b16f4004416d8b6600220b5c5b1001105a62a9800882cf15440044165895200220b1c4a1001105861c2800482bf0e0c002415d870200120adc37f000905661be800482af0dec002413386f20012096c3770009043e1ba8004821b0dcc002410b86760002084c3370001041e19a800082070ccc00041018662000207ec32f000103de1968000819f0ca400440cd864e0022065c1bb000903260dc8004818f06d400240c583660012061c1af000903060d68004817f06ac00240bd82da000205dc16b000102e60b48000816f059c00040b582ca0002059c161000102ae0678004811b0334002408b81960012044c0c90009021e0638004810b0314002408381860012040c0c1000901f605f800480f702f40024079811a000203bc08b000101d6044800080e7021c0004071810a0002037c083000101b603e800480d701ec002405b80f20012022c077000900ce03a8004806301cc002402f80e20012016c02f000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2efc4fc474b921e2bfa3a4cb0314f62f24541428b85162be23a3c07b010209723a2c0ab01120972240c53b090115fe2bf873f8b062c022b5c56b16051cf63b68af48b072a4c2c18b028e5b1c041bf4727846208cc1bc445995f60f3c22c8b0109c213640af87268e572a3c4e78a848e4f031c1be472590560be457a4723951e2c02390c5150a422c32368c6d115e11c4e59a82608e232bd40e18af502f2085c0fa470f851e05e4131470d8466023a385c28f046205c413140e19602147425984d881bb037407083788e13132426383788a2f145c2918b0c8e0b2bf41ee83e116551c0e46288cf06fd1bee57f886d132e237c54786f287470e8c57e46f995fe24545df89168def16bc1e446f585aa0b7c5b6881a8de7244457f46f193e62c0219dc93f067624d2374c28f05110306140828701821b8e148837c8dc31c6c38e8b0e8dbb289c5118a21144a0dfc38a8717161d1b6e7918a291e49193e57f837f0c9e174448b464193162e9c4c6463784ba2cbc13046238a1a2de428345c38b86141a310c6530d95187e3c0877d161d132e3bf8785161d0f6e57b8afd0d12150c32183d70412043c192c0bf06f90c5e3cf879d053b225c1bd404591ea0112098cafb062e011644b8984807b3d9c7b48641152e2bfa015c95b12aa0dfa013cb4f041d009657b802b004a009c022868880770f6c57e40399a9a358a01bcd99052a366a014c93f173624e2013c027005200dc01c829d005600ec0988045006200f400180250c6e0c9457d8af51606187c57886210cca0ac457c8af715fa19842a18505099612f455b86228db312f429d85048da7246457f42678cea099c2f1462391022862194c4bd0a7a1412192caf115ea2c0c57d89a1064a197c57d8af51606187c4e28af915ee19e430d8af9156e24dc4408660864b1b5c57b431795f60c9419488b4854324fc5ce893c853b00e457a803b15f600a40158af7053a2924284854315f90a7631b8033007200a40188027004a00dc01e813115ee00ec00183810da61b5c4e28af915ea2bec5788ab10cf20a7441b82d505ae08fc42287d50f9e0adc3a1862d05410a7657c867915622bdc14e82b10cd2188c3e983170f4e0b4a14ecaf715fa0a7418b86428cd319a457a429d95f219e455889c515e21b6457c8ab115ea23bc3168635053a1f3a36cc32f12760dfc14c89a10c390a8657c8ab1065e24ec49a837f05361f5443f8634853b0a8414e46d78626050a369c63715f21e840198029004a2ac4369883f0cf21f3c0ce8213026d1b4e57b813100620094013831302851b3e57c8af5056219a43eb46c98e621ca2363c50516fe14221d9cf5107663d4a362c3c116191b0e5b282d48d831cc41bd4639861a050a19dc27f067518de57e8af7006600a40128637169e18e235fc30b0c5d1ad67918f25145e28c41bf4621904e1882357c37f10ce246234ec9bd0bc51a5e59b813c8d2b29fc5dc8a848d273a2c74f46919dda0ebc77746879ee61a1a347c313027904c657b8131008a00ac01286888d1b2dec2b6468b8fb22be22a5c4b10ad10dbe2a5836e8d132bf42a183da856b0ad47be4687856a3dea342ca2314422c3a341c69b0d991a062b78b630acd19fe16b8b6105a519f657888270d321b3233dcafb06560cb4459435186a221c458042c595ea1db4162876a8ccb199457a461b8532186a334c2ed058e1da230dc61b06fd0ac61588af48cbf197c57846678d2a1922332c2f7059a1da2331c73706fd198657e854307b9197e4d086330c421872098c131006600a4012864315f919362c082350ad5186e57d861b066e22ca323c5810ad519163538acb1311186e14c861a8c872bdc2a185e089e73c8c2798f248c833d9c2c68f688c7f255c58742b59eee0f047bc42b185620ad43b4463d8f561ea41bd463b8bb229ea316c8f10c5918e657b8543041d18de57b85430bc117ae57c88e90bd62ac419787d5056e0dfa31ac7a50f460dea30ec61d15e118ce57888270d321b2a318c6a10d9518be12482d2853b0a743b5462d91de0dea109c21315ed188e57c87d9176e1f42310c837047a0b5230fca4114922c0425885068c3b1b2c5cf86c886d322041b4461b86660dfa19dc33b06fd185e57888270be118564368a8f13e516fe2df8afe8bf723dc3d286a10c9117de57c87a1155e1f3a1efc3df15f917d63d08b028b6f0f042db418183021cf458040b1816219f457c45f386260b722f8caf113421a9c36545ef8956142a1c6c38d070e0de22f6caf7033614f422d45cd872e1732197c935065e24ea2f5caf915621f3a2f4ca9514f9179e57c81910515179643f89348bc724f45e0893a8bc3083457b45df95862a345238adc8bbb2c0c5418bcd14fd176e57880a305d2044a2ecc9dd13be0dea2ebcaad160517563678af08ba726d44dd8b0e8b37166c55e8af88ba325142e8440d881a103c1bc45bf8b7e24542e8c94906fd173e3698af08b9b0e441bc45cb828e05241be45c791ae236c1bd45c595f20a2c5a882868b8712dc4ed8b008b7f2bfc4888333122916f6203840306f116d6205840906f116ce24984990b6323544c445af87ca0fac1be45ad9f323ea2230c4611bfd16962308dfc8b4311846fd459f88c237e22cec4611bed0f4e1e98d0e8b0b0f4c686457987a6342a2acc3d31a11155e1e98d0687f30fe4680455387f2) (ReplayFast.packedGroup 6 0x15e62bc859f08ce387a2cfc76d1c5915e63b38e3a8ab315642bc84671c3915e63b68e2a8ab31d9c71c45518aa215642338e1a8ab31db471445518ece38da2a7c54f0aa2119c70c45518eda389a2a7c7671c691186230854f0f6e378a2a7c0071be113fe2d284ff0f6e378227fc0071bdd12962d084a50f6e377a252c0071bd912862cf84a10f6e3772250c0071bd5127624e857901b633b42a8449d87de3462228c4510ab2153c27f8cea88a30fbc68b4411894a1d8420884a108a212743b7460f8c1e013c57844b7896e2754580472b9e8e15147a447139dae3b543898ed508f63b5a389c99d15fd126624c8afc8d0315f42c7858b0d0103060608af88e1b0e0c057870c82df0e140e7819502dd128e0e484a2811f0e0c06980af011d1c3e14781790e261c3a364c3850d911ba63958b028dc32be40c886e88dbb288451186e10db921e61c281cd032e05ba310caf10d3e1882333c3830ccd17ee1c185fa90ef0e2c57e48478636211a237c6b90f2a11ba017c05b005e050a366caf10d9a2e542e74697930a2e944c641f385aa2d6416c41f195ea07c45a481f282831a5c0a040d1871e03422b6c56d1605159e2b38b028adf15bc58147d78fae2be23e9c7d315f11f563ea8af88fa31f4457c47738ee62bd2219c43315fd2176000885c90eb27d45804873800a22522e0c3c50b81044e0898af08d971b2c57848718d9a2bc242dc91715fd21664898afe867b000419e4857922a2bfa1d7c3af1399215645e8afa90a722ec57d44d989b22c02428c38502dd10c62188afe886b10d457f4437886e2bfa21dc43b15fd10e621c8afe8eb70e543ad484f8706023a088c11115e1045608a8af0878f0f1c57d484d870200d2107c20f15ed13862708b0089af135c58044dd89ba2c0226dc4db1601137e26f8b008417082c57b407f800601fa0f6c1ed15e907d60fa8af48e530e143944285850a2be2143c28715f10a261448af887b30f6457e43cf879e2bea1e6c3cd15f50f261e48afa909727dc580484593f22c023b4c76915e91dc63b88af4908322cc57d476b8ed62bd241cc9fb160120ce45a8afa905b0f1456e47db91722bea1f0c3e115f90f5e1eb8afc8c9329fc581461395062c0a2e4ca7b160515a64f88b008a032a1458144a795022c0a20eca7d160506f62b48b0280a30e0c324400980121722027c051009e2bec3098af481b7140406d8ccb198633040de80db199604946608cc3199a1c1c6568cb11936107463f80f3190106f6578814c81b71f6c2538cad037a20b43ed80db083a327464184a50ec2104425084510ede127460a8b25182d20b63ed8af1192e326c06d841c837b325464d81bd0839036e63f80db190120ae117830d05bd2096759802b1d6907be0f78af4903b0e6c1d0837890332c0c55787a10e911fee07780eb06f11fe657888230cba17523fbcaf7039e065422d467d95e2183433e47f593062f0c4c446158c2a2c023f9c4b506f11fae00485c880d701ac1be476f8ede30a2253c4a7196900f601e8f6c8fcf00f47b547db894e32da208c41118a91d863b08c648fb322dc57d426384be2d3413147cf9cce0fb473447cb9b321f946cd47c99d66252c75a47c7934201144c2889906f51f1657d83c702ae0f223e1c3a3073a26123dfc00506f91ede6ec831b1bad1ece6d38da91b32366c6c68b691b091eb63e78af887970f2c57d47a7933a265c57d838b078d15162a28afc8f4b2bec1e78b2307951e8e26087818a7a1af23bec0f105bd08461088af68ef30c6c57b854700ce116a3bbc19715ed1af62868b770a09045e57881171646044a340ca8111b22bfa2fcc1c905ce0b6a26ac54303861442254c6051169128e17782d488ab09441278378889f1a04581442383920b52200c17f0c6d0ffe57d820504a622ca1fcc44712962bfa1eec3dd15f90fc658084b10a3613620c0c3810bf105fe0bf818115e90f4e57c87410fbe1f4a090c8e111ba0dea07dce6707fa39a2005c3f10eee0f4c1fc841919e6100425484a300160ffc211844f19a6330466a8c7f08aa04846408c7f198633046288c5301f61af4578412198b231b40908c7f1982318408d412198f631a463c8c8f1946048465c44a38946322426a8125193d12a626a81250952328c65d800b19a91dde1f78d1c87e334c469787771a3e0fc46904777883233bc2a985850a6b0fbc68d44198a6a1ddc2538cbb083212a4652477799a2129c65a8cad199e330c5a38cc0894f10646508c9f08aa10761fa8c8488330fd42518c8a87eb129c3bb8779083210743b783f48ef3104462b47778ec2319a3b7cafd15ee309c0348c24800f37940038de68edb38840028e228ecf38bc1d18e308ecb3b8c4df8ee08a5b14b43b28b011e7e290c79e452d95f614b43b28b011e7a291479f452d95ea3cf42968f3e8ecb3cf428f8f3e807b00f47b485831ecd00f6580803d1ed215fc7b3403d807a2c0a3b1cf89078a3e2a268cf9100123e4a254c4a3191e13443b0842318d5128e25487630822128a3b1c76118d11046628841115e20294629428185022be23b0cc610162318a3acccc119861c7c38c837e8eaf1804365420d93422c0c53d8985113218d2104cafb1132268430188b4817f2bdc10480bf04191d5657d89a115f6183444b88b48ea72c0c46f872a8ea3181c3b9474f8cae1f023a6cb0113ee))) (q (q (ReplayFast.packedGroup 6 0x366a228cd3509410fd629485870b8104961fa812508a1013e296804f082129267238e5a948f351c3bd8d48947b044c01881109477351c10f8d4893f727ec57c4a398ba200a42f1887d0cde0dfa176c2ed0ee128de57a87350ef61dc251acf0b1e3128ce05887ac943f35bc6bb47ef9b321fbc6cd4a1382fa137a508c7d5056e1eb2507c6d305321bca506c36512690e661cf839906f1282e11c823b06f1281e05680d0940b3a4474b4a019c020d4470149ff9daa11fc76b49fd9c020d3c70149fb8ce224ec14d87d48fc724fc13f89348fbb1f743f149f98e72289c2b449f795f21f7c4a649f5862604e23f1c7e3161d27ce74d89f19d563af2048c091109d279675e8ecc93c70e744af49e19c020d3470149db8626275e0e982d293ab14ec287490180ca24021b2c365067918be186862e846f1dac11b8770939b3c3c4e5cf1b1e5127261fc837c938f23bc3b082b5111614d43438584938b1cec3b449c38fc20dfa4e0c315161926fe6bb8d8c93731e0c3b449b78a7a25824dac7e10ce21f52129caf115f618243ec895904a62e4c36842cd8de20b3441c49ad85a62d5416c49a986020ae43eb49a790da0916419824510a91abe57f85bf0ba2196c35749a38c121c04368499f8392267628e862293272c0c11e89918b0206f24c0c51d09a925e657f886d15421bca4bacafb0c1a290441949738cea01424b3caf1135618344b2caf10cba20bc365496183a614124afc1d30e7f150c282458f8b1e1cfa4acc253048a21c2336cb0112222472138cb010a4a2bd439d8a45108909be3368af881c709bc138845a81bf037c0718378869b0d3c1a68afe92af26544d2868492ab091c3b4495395f6149402683c692a30a145a78286929b1d043eb45838af6160a2bfca8f160615fc11a856a9297180c0c04941838a0de2497caf10dba244430386cc925b0c2c16f492b86522bda494c75f0eba0dea493c19710a11b263ae86c892432bc432c86ff0ba9247e3598af11336196437f88270ba924765808839108a21a439c837e866b211419a86f0923327444e9837a922f218c42e49158a36240a336c66d0fc2244e3458bad0fa924465128a2706fd029e0538af0804f2bdc01385e08b07160c20e490f8726038c46949038a0e2d6c28747f389661fca480c03f01c6070442648ff96061604121856a91fb2bfc2c0809b086519363268b0291f7206c124852b907e2be20f6caf50a5605f40f68b5303dd23e610b821b06f9163605184328b07160c2c68b0091eb273c2e1851b1601234e02081d710991aae355805088ff11fc4d68afe918b0e941d383789123275c4ec837a90df21bc4ce847b15fd21be4d18afa869f0d3c4378afa90632bfc4cb86f28903146c25584808bbf23141f68afa878b267c1e288310bbd222628d838b0a15221e7498ea8910b3a4c75248839cda3a0a003c0071cad21ee7218e568ecf390c72e459d8b3a1d9a3dbcd9f1b651e266cf8db88edf16ec6c4476d9ae636223b1cd731b1d155e2ab8d6287df0fbc69f462b9a4a34fa2a7c3ef1a7112866928d3888cf119c3db8e6e88cf001c3b68e58800f119c250854f000e3822233c4671c89128631584a11112372a315c629110e36d2314c627110a3682313c5bb1106362a2ddc5bb10f635d22ddc5570ede35922abc54d0aae353a2a6c3ef0a9a34ea1f7c3b307de349a01ac00f001a0e04031838d006916e64e3862a8b5b294c31445a995a6189a2d3cacf0f11127e56788d28913127c2444371893e0dc20c4c5a9031114c62dd85a686db16ec1b644e98b7214c21acc5b906b10fd61fa889088a30fd465884510ec633221d9c3f509d216b4659403d876600f23b2c765007922361d9888c91df1d9444648e59e3e3cba470cf211e59237678f8f2c91af3c0c78a48cd9e063c4a465ced10b4123267588ec2917f3abc76148bd9d623b0245dceaf1d8122e67458ea0916f3a3474f48b59cc639e2459ce651cf522be2bc8e4e88c336fc23048ad9b821182451cd971b5522866ca8daa913b365c6d648959ad635fa005c00b1ab5224e0058d58912332c427443f591220fd4643489199063272268cf8109a116167bf84d08aa73e047c245359efe3e1206dc0db1a85127606d8d408017036c0058d448833127469440db912214d42c2855301b610646784891893a34b2447c49d1a5513467c184d0856b3dd415a403d9eca00f2446cf6300791f9e7b087e691173d7c3f343b39e760eca3b2cf3907651d8679a87608b4b3ccc2d245a19dbe16822cfcedd0b3d1a4676d86910eca3b9a348c6911de51ede72a876d88ce39022bcce0f0af1156670685588aa3382c2a847679c0e153a233c0070ece1db470284671c2d1db63b68e248ecf1d9c71944619ba6118227fcdcf09fd12966e684a48b3b37242504007911216740038dc70f6e376a003c0071bd122266d888879b3a22166c388839ae221ee6b0876f9a96155e69b854d87de348a274ccc708a10fbe3b183ef0aae15346748cc509d10fbe1f78d148ec732bc2d6cc831931104660b84108a5b305420844d18a5a13443b18f8e89a313447cb452d8b5a14b43b18f8c8a5b13447ca43b387663d3c2968f4487670ecc7ac47618ec23d342968f428ec30ecc7ab45a58b4a3d2c2968f408b4b0ecc7aa45a18b421d9477545a18d223bda2cfc59f0eca3ba22cfc6911de9) (ReplayFast.packedGroup 6 0x214045825e97af2bc42ea8b8d0da129b624c8a6d137a1a3a5eac44902cd2f263cf879d06f52f1e17b837e940f008400f80190dc6281a5e1ceb3089a3ad25ddccc31982053a5d0c08517412ede54e882c93cb27942cf43fb9cce0fec7344bb184060dfa1fbce691cce0fdc57e43fb87f62bf25d7c8ed13052eb658f829d91320a725d4c06702752e960338af69743022c12e471995ee074c5b5414d829a1c645784b9f861a04fa5cdc6a10ca21e3c3bb4b9982ba0df2043c25b010e09825cacaf91b061f2c5c9cd8d1b452aa657a860d1551232e5788c971195273635189cc963b1aa458e4b91932e2bea5c5c98d1742260a503c5cb140d1b8e14786e28bb72bc406b85da97132c0439b86f08ef3239c475837a8eef23ac33b8050870f1ddc3bc436388120d041c38362970f1acc5c24a538a32294a3d9cda90f66360c6c64b8591d226f43fa4b8195e220bc59246e9955a1ba25bec49911d21fd22fec8df0bf92dc629487ef06fd2c9657889a10c1a21c21e5c8df133626121e4cafb07962dc41e44a2f81a603541bc44f589ea0df45178b2496eb21bc4c44b6f8d463c3a5b6caf5038a07ba5b5c54308b501160228985113218f237dc0a30df52d965b8843696c719641bf4b618a8622225adc6bb0d720dea418c0a3014a20c259dc139167604ea5acc0b11269249e0e7892696ab21bc4cb843696a302c449c4b4f82fe15a25a5c7a1069f2ac4543434d869a0d3c57d4b3195fe10ec598843482e31e5c3d08170968f20fc3d64b4580ce1a22597cb2f16012c6e57b8b1b16872bf457b805f0a8600ec0368642967f2c0454789cf165d05c60b88af8967316bc1e54b37904e05d457a40a79046197436540a5814a029a0f7caf50a4a07ba599c797152a2a1a597c875175220e2594c7a1155e2a1a0f7c04d03dd1bde57d838b0ded05c60b8828f0c6d2c96001837e88b32bec580834b08b10a2643f885c850b2be41448b3705092c8e1b78368841f2bdc1078b2904212c860ba82f504b52c7e3538b1d9342261258dc06707b5245e44b8916963311e4583416782ca059c5864b1790de265c2194b15863a116a30bcaf10c1a185a589c9cf155a2a1a316c9cf0c592c4609e807d027118b6556862d150d2c2e42a8245066e0dfa356c6ad12e52c2655785c88e5b1bfc3964b0795f60d2c28d83c6960b096c062825e94e32bec1a283ce94bf2bd428d8b010e7629143b549c7948a2904284838b15f5152e581857b0a9501a60348afc8c772c0c557863a91ff2c0c4e384c911fe1c224e3cb030b0215b42b782410b6923fe2da88fe91970ecc538488f8b0210ca42cc891122d106657f8a5f10b110462088d3515ee2bd46908a3b083234f46a8472b8e56271a3b2c72b0ec91c4e38988ca8b4b1cac2d246918e261a42314c411111d16764f0859c8aa327842a8404f8822013c3148db88ab327842ac48af93c222ba24ec41109392bce208841887df013c20883ee81b7104406d4007809e10444f080068edf1044027876e8c4f1044027862688cf013c20889e108ce3a0a2a7c04f0822153a477c04f082218a46d945578822013c2ab454d8822013c2a643b38822013c1d941258822013c09245bb8822013c2dd8d8e912b002c44a48d78e5623ba01ec72b00792236395888c8ec31cac3b0452d8a5a235a466c52d1199167e389859e8b431c4c76985a095df14b477f46a38a5a3c021a8c69f0d460dea1a7c34f06a22bfa019c1ef006607d2576c1cd03a20de2575c19b05112b9e0ed81dd06f12b9601b8da695c721645dd885695c314f40cb845a94b32a3c52c4adf82b20df23b9caf50ee62ea439e4add84162d6c10941ed95ea013417a81ec95b7150c0eb8504822301040884ad99b320abc6cd4ad795f60fac02483cc95ab2bfc051858b08612b4e58187a115621722568c67112712b3e17481f2959b330c3838cc09583273c4888844957f074c55ec30b05b52ad6435837e95572bd43008aa9905e1daa551c30d01ae0b6254fc04f082234d42ab4a978a4a07242838b810a112a4e54283c8951b0bd40884a8587ce0fa45864a83913217f64cb8984830318642fe81809503394c57e8e751cee29fe3e78e5b14f738f47234a019a8e28ec3bf8af493ff1f445d887ac9127209c0518af08017104444989ff1a6627f453d800a93ff127400549fd9476347a296cef9096e3bea208cce502fe339a027c04f0822183c296404f95ea27f4208804f15e2184429649fd95f614b4029841093c327f457f89e114022bea389ced71daa29fc38989ff15f529fe23d8af094f7106406d4a7395ea00fc28e817d03dd016602c8025109929c6661814d198129b60328afc936b11b423146b18d5a1ac41bd4333936a2be2031c06314c90cae199832b127d29a65588abd0add0cb619b832d127d299601f884c94c721bc236898a923b2c0457d837f123a21a419c885493472bc43808609134629865c988709347268c5784a5f972a1b4a02bc02500ae2132333c6730ccd290e0e983130cfd26ce521851f8a3e2c024d8c34306c50cc63ec83311065071e308860d109a071c57a436386c60cf223dc9b1136611ec57d49b193622bfa52ec0431099296e064837c94b3273c3244a5787e60df2529c5131619275e18589d694a32ac433c8934949f3ca479584f31e2e3c62526cd4704563522294cd990fda)) (q (ReplayFast.packedGroup 6 0x5dc43c471395f61c8454946a396021a145878a9b10e914b6389852c8b43168429645518b422332252c4a50aa1127624e8d5481b7036c6ab452d8d4614b22bcc6a31e2115662ac89e10af2394241bc5591c99167e2ac8e4a85fb3b3c2cf40f581ea2fda17cc2f915ea0bf441b8af08e4b24a4392881a87b72d0c1ed46b783622fc2022cbb900891ab60d588588c732c0c11f8b088c572b0458045fb85d203940e9892c856726ac159458d898e302225dc8d90975145e57f858b0b1913de2928a5e80c7035403144f5839e2b82261c3d5125510a65818a8f139e29f2213c39711a510961c98914838301840e0436389860d8a20dc8eb0d590d9627b84f486ab1304493435395c62bfa19ecadd15ed0c663c9872f0eba1ca2182c23f07aa203c16942e5869a0d5216cc34d15d20d4a165ca011a910aee314862a850f194c33b85fa84e3266c34d898884cb27fc57c424f955a140209fc313175102ce059808d027e02cc24c8083011a26f457e8b410276019c57b413f89322bf44de8bdb15ed04565658b1e81f32a5425340b38a2e235409f8429022a022c2138425089a0224041808d083602cc150888101f22f9c07882d905be1e2c0ed81dd15ce23141fa833d152a0c1207cc32b063203e406b80f30746093a07cc31917f603b41fa8a950f222b2c16d8ae7060a0cf2059c13f085204540458427089a0224055808308360a1c57e8ab9127e09c415d839d17ce0a2c07c83f5152a0b9416d879701660d9426384b70c9102ce1bc80b304c90aee17282de84e304fc0418089083609c40098015109e2f8a138c41b011a020c2148427027e04540458af9015611341438ab9127e109404482cb15fa09c41d1881d0716076c57d899701cd09c615d888115fa09c45658abf15ed09c654a8ab90c721adc3fa8afb14a612dc13888f494a72ccc28082db0abe09c215dc2d902262b2c15d42cb87ea0b2c1fa80ec8e472ac425346e5897e13041bc45378f2e107228bcaf706250cae074884e8633044c4cd82df03ba0b6432283f4860b1c2460442e583a62bda165c1dd05bd0aee35385b084e30cf45734115827e109404480830836145c15d811501e22fa457e411595fa235420d808d010602ac0448449088211342148425084e04fc28b82bb071e045415e8b3d17f603b407980e90e46258c1fa8aad15862b1c1658af108520b9432e8a9512360cac13842e595e220dc12e817f0a6e141436384b71602271c17242cb85ce2bd208ac31901021b940408115109e235433c867515f20a2c143819d15720b2c4c48af713ae150c0e9895f15961b1c25b83f516020e041828c02822b213c46a811507ea2ab449d86e513062b2c4ed8af68a6f14dc29f8bfc85cb24bc3a6427195e2109c212896512ce2a54307860717ea2bec583837f11ea2c0451382708597265c4cd8af105ca0b2c24b814500ce2bda15dcafd07160e741cd8afb0576265c46a83a30c821c8c169411583ba045432082d28e472cf4079824f849e2bc228bc31315ed0fd6581870903790c6646a85e285c70b8c28b4305902e204c5f2872885972bec39083cf07d22ff2161c7210a110aee57382bd109d0ace32e8c14849f266c4c5413f889a08bc57c82c3049e0acc15d822f15f2020c0468679027e050c5958afc8587235460d42c18c12214a127c22f15f208fc213844d0836093c03b80ed05821fcc60c8b0085832354150888101da0b2c16180f101ae2bc44cd80e707460cf4505424f889a08bc57c8427084a10a422084490112020c046841b0582235411f824f03ba0e5c11e8b0315622fe433b8723096e17742e48a8f15962c041fa82d70d8e0c641828c0f16191c8e58181dd001e0e04006823f0e462a3c6038b008e472c0c32488911819093e46a824f11aa2ac449f88810e45093e5818251049e1c2422a85cd14d10b0660e823d15f22fe433c8677156208fc6088a530582050c09f8b2b15f9294e0898c1f15f6235418c8305182626cc5298b01151e21b432482091121307e0a1813f16562bf260ec23d1605306e55b893a983303b43848c09182f2a3c5814c1590da2a8448d4c138c462bf2608c8d5047e12dc2e48acb14862bda607c53715f91c8e11f823d047608e450585cd067a30243f98722822b265c4cd811515f530366038b00981721b457d4a59960623645568a5898132c0c25b86a9955a1772073c98b0c820b5c35480e715e1301e2e6851b0a0d3016766859e9807171c1bd8327127d2fc65f88b009803236c33a85e283a307445ffc06510992ff617582e1161918e631c8bfb81e22fea08acaf1008204525fdc0d701e616c45784bf991b22ac449d4bf781f20de25fac60d0c1e0f1a5f9c33106fd2fc6488873910e92fbe399872897db289443e8a1897d708f45f544bb952a12ea5f5c2e904bd12ee3c8834e897312e425d837897d3124c2314be781ea213a5f2c73302fe0972534c33d14d2220449f45b1933616c25f1c0e901da0de25f0c86d12e9299638988cc838303540e08a6497bf0fdc1fd8b0c97872f0c3e48afe80d301a457b4b9f9336262231ccb9f165618e2040c13f1656050a03dc07b0102097a08bcaf1013a045a1abc34d06ad2bbe75c869195de3b2434849518042006457c86e3015a25425eec38b17221f0a116cd47045a35225edc0670d1d2f664a88af881170224055825e810b) (ReplayFast.packedGroup 6 0x1563668053055e0f1c2ea4025804a01520e3c1c70d9528ae5158a2d161d2d36304837e9117222c3434b459336235445bc69b137a262a138c8d5137a09c23f2c7e5168a22da230c7e5168a118254fcb4d18a62a7a395cb450e55220e3f28882809f314c5a6804e91731f9445c46938fca1a4a1f7cc5307dd001e6298b4d000d1dbe6298b4d0edd189e6298b4d0c4d153e629854e91df314c5a688ee8aaf314c5a685568a9b314c2a6412598a6049201ccb4d007116ee5a68c530b7522565a6889480172d340058d6b1b010ad65a282b48d0f2d143434c8f8fca3a1a646cb4d1ad1322e5a68d6699131f947444c878b1e15f420e4b67935625e202ac055109915be581856f16ce06f24e1c7df13853216056813a878f11ec1e34c8382fa15f426c4c8195f611c44a94467969a1f946298e5308cd31fe01b8d8298fb36946b7876c979f2f3c63dca8f01462bfa63ccb4d18a6153c01c89fd0aad1e263c484a498ef05dc61344d38b1e134c436883898eb163c2184b8f82fa309a5a2cf6f15723dc23f2ce7d11da39fa3d9cd930f65173e5a28afc8b0715ec581858f0b062f4c25342af8baa2e3c2e7429f8fca0a7c57c42ab855e0aac1be485795fe23544cd8856969b357411f8d5e95cb2be46c28d9115c9138658184050a9513762708b4d09b931ce371826289ff3ae427f404b80960fac1e44c7196de3c6a637cb01144a20e2633c47918cd0fc6580834b07e125060e5894098db21ec635c7b70b39014e307805315e907664c581d90d9531a61a583ce98cf01241e84c65960228945974c6387160e8c4a58afa972735bc01b8d771725318618680f11359317e18681c905de035c16f4a13896215f45094c5d92722f2c49b4c5b8a4e142262cc4b1084921761bd877910b904a657e854307160f5a08dcc530252046c6568cc10a9905be0bb816e98af2bf42a1839d07ad31561d1895f15f9232e371828a8767314c1d988ca98a731fc64080f2984735e46c68c2298a3167c72f474b95fe26ac32e874a989f15ec258854b16ce15ba509cb010a3a284a626c8131b5d312e3c9879506f52b3606e84a2854b16bc1528a8487670ecc0928acd1959312657d8603113226844294c478fe6143a622c4b1133d310e0e48c418a4a1422454c1d31259229e45388a90d952f0650d8bc1143930fe0e781d7081930f60e581c508192f9639b874c88470b9c11e84228d8712946d18db689ff1a4478540898866022421d44a597ca1292230cbe5113a364c2308da7115e36ec45a84ff0d26167c45d8e5f14ca39d446e8e890d861caa2cecbe50b3930ee5f284fe915b2f944564c3997ca1182003cbe5000d119e5f28466931f1a6c4d0898e8aef163c28040ef81de0184426450b8aee170218bc899062d0d3e474834e84f723a454342758a3a142a03bc27b04ea116a038c07100ee0a0261bc2e7125930d657d85270a3a30ce1988c318c1a2bd2617caf1135618343654a81873a27362a186c6916f391c7308a8111663a2445b8e9b11763aac5328ebd11ba30144e6872a9503398454045e99606237c2f44c2d80ce27d2615c17d05ce282c04d825a98532c0c56588e90b91287e6d387b30f96287a613c58b04b52f3e2c78a9104b52cf655b867715b9285e55f8b3d13ad24164828bcf142d30966a387831a91308e01b8da2978f149c28d8568846f08dc5e38770920b241c4828568942f241c48286f08a4f149c4d98afa942b28545e78a16983326f460c4c219cce39a407d8a56983f2a3c5894c1d93aa2d5c36c4c1b808a1ea45ad4c198d620dec44c898a905319ec49f481f903e20a45874bf197e210025b1cb6315fd304e002837e822f021408b4c11813a0462607c5d114be19c42f14c0d96020fc428d80c69813098412e82f9014a1b2a063c0c709c12fee565863d16252fe657f85bf0cb2297a5b1cb630b7d281e04e8a0694d32bfc4a28a6889033c5c2408f0697ef2bf42d7866096532b2c5944b8795962e1a5f8c293051a2c32595c1d50d7d0a16056808083272be4147819305090f8657e83e116560f725f3ce670e0639a25c6cafd0a8e019c1eb47298e861ca2490c6e308011bfe57886ff171a248238ac7150e361ad25f2cdc505f2370a06dc0db1a6a34f25d4cb010e7621b45b4c56916bf2f3c3784b55944e2bfc48886590b7d2d0e17380f1039220aa59ac24706fd2cce2c78a8f086d2c1e2a2850484b32d7c12c452b86360b7c33f822f0a552ba64cb886f16aa05642194ae3960616d44c849d5897a2752031c1cb00c521d65808875177a211210ecafd00ce124c1eb4219843a08645864ae18ca6014256ec935178a24da560c37d0dc6028455ac085011601ec0684a9b83a60b7a25cc45509722142361ce9b1e523aac78d8ebd180a2dba16bc0e505de1b0c16b4a9390c2048442e492d845e24b2529c7c91d71253e57a860714a518fe4a7863e94fb028c12d4a6990d6106252fc5d106fe21f449f4a5384021dca16ac2e901ca0b52500cafb10c625d237fcaf10cb21bfc36849ff96022a3c488862b167e1cdc55a49e181e2290a388caf505ce1c42495c6010b9d249e6cc82ab1b3510e657f8439166a10ea451c2d516820b6a44ec8a3113a36646cd8d911b0a2da46c1491596022a4437848d3932e237c4c7428390e20a0c36548cd85d221e611e82de86e71bc41b9884a90b3)))) (q (q (ReplayFast.packedGroup 6 0x1944874d6191b217ec57c8d6109620e744af4d6180fe2c0269cc1d306262332252ca41151e265c5658b130f561ea414e88331a7218142524bd3894e2f4c20e4d5f9b4630ea68dc59f1a3534be0d887391a5d1c0657886090e0221c20a8c15106f9244e4898af89abb19e43ea4d5b81ba23326acc9d30e8628726abcaf70a862bf26aac60910e12f165058a9a8e972f143a54d53980a14b26a8ce751171353e63587cb10b51dbe42d876f0f9631aa182c0f106260c126a6c86d1905302e60588329a9712c44ce41ef95ea0bd40f74d4584a226b607489ac9a5b34b475e4d438cf224ea670cafd1ca61f3c67044d196e2000c15542b5856a1342585c45505dd196e0728a9a86a72a8432d83528da7283c58586d285fb3ae417e42ef81ae0bba35fc0f50d7d14a6294875899cf03645f442d783920b5a5cec8371cbd1ab66738be68a17265c56586ac811f093404742ff85fe142a345cb9d0d15350648c8d3f922e0dea69dc7fb17d133ce32c8cf280ff2a3c03f491b8cb2252448d4d3993a2218267cca6519f133ee3818840972f394c57e8e49172e396c71e87cf19a52d06578860907fe1b420e3c1c706f1108e0e48423168233ea69bc6bb0d722d6c48c8d3190ca0a22640cafb07263202697c78b13861f022c2c58f151e06f229ac5350b0934b668c8eaa9a5708f41738ce997c633a24f9c6930b3e22ec72f8a651cea27cc67b4d2995fa150c57b434f95962a3c1a74b95972a2c9a693c9ab15c220cc301837a970726445c186469a4b2e0c0de4d2387122fa2177c2ef037e33a268ec1250941346e72f8d199cea323268bcea31109191e2028646957b06fc55e4d158b02028c12f45758b2215d23bec1bf0ef91ab660f8c1b112e21fc3564d139c7a2e5a66fc653175901fe4e78b2880bb017403f4c899ade35dc3b18cde972f1d9c6478e5310f5216e6b7862718d631fc2ce42a5972e216a151c2a505462a12615c021015a0302570c69f15c12a4e39c875a8973005c00984b8915b00540068c2a90b3225c0d68a92895f12bc11c88588ab322b42ac4c3998721562457c8ad115d154e61c88ae856b0ad42a94535856a14d245ccc89117134466448e9c991b322474d449d893a323206dc0db191930ee6de8c3a9917354c645405580aa2bc25fdc8e917f521264248b0298c71a9463148fb847e23ea379c6f315fd32a66548af0993f03cc64f404b80962bea62fc24918bd134e4d984d298fb2bf424c8067007524164828b00986b146c61a46b7836a1ada5bec49316f91ab60d386ac82e308fc0b845fb845e17ea44dc3a311351e364e9878c96cf2d9c57f42af855e2bc2509ca13160113d627a8af68d931e744e987430d91060e0bf8182893701a424d448d80d21232611cc2318f9333e6dd8db71876333a687c0af06f1343604b808e945728ac7924b4795f219e45a34d0b8dba0ebc3424d098afa06f2683caf10dba244432c82ae9a0b02bc09c470d81361c3261bc0eb012702a404949af935e2eda477c1bf186d1676477859c990b053c6424ce59b461e224f2cead13c9308e6728c229a0717444888659123534067518ea690e71744488887306fd129631e8c1e809f013c25240a7814e2bc267fcb110b5d21262bd85b50add16b62d6884899fb2bf42d7837d06be0f7a67dc2e7047a0b6a67ccc0519ef3c5c5808f070db61caa67ac5d1056533ce4a4885a99e300e43b14cb3836a32ca677c30d049226b2630c24918c121ce43e886b10e527ce64489f3180910462088c8a991f39cc6474ce599ca368a676ccc302a23302675c5af0f4933a618982de82ab054c0aa426f84de27dc1bf4ce7872a3082672c7cb1b091ede3db859c800f1d640034ce3863a04e265cc31d167528c62bc8f1a8f6f1f9c3db478d8f1a32e2102c2050d950d96518836499c3396c6694cdf98fa00dc6d14cdd872a0df266dcdbb1875336611e88a299af3c8c5148f24973301b45cc4cd59aa2322a538c3e514e1334e7388c8e88ef11dc4884cd18482090c1bc4ccf8b3e12943f246678f3e199a666c741144e1ce43efc7df0eb52d2612e8b4904bd31b601c8d788fcf00e43b646878fce1a1a441cc6d1105332e7248e5a999339c46478e96998f399c1f98e688de72a3c3794a1b9222286a662c2ab000a2dc263ecd7918f932fe002875898fb360c5ca8d8d18f92c9e6db84a48127024c427415582aa2c324e5cafb079e2c9c1e6472b91ba2dbc4e5872a8efb0b9c11e877c997b18243ec4cbb9e4628a47924cb98e862fba06ac06101aa109a415c0d705d220aa003c00708ce220c65bc7cf1c79320e6418b008aeb15d42b64cb590f6220a430c86105111e3e3c6878f06f532ce0d785d10cde1a721a9c94906a514de5818a950a6d32c62e58140989f2c0c2028c4e853f366414f8d9a995f02b41be4639847a08bc31c8af8995705dc4284ca98c0e1c043664ca797fa0b7a26ec4dd1601329632c8c2e98a70a446294ca390fa00a2650c0f113b52b464a48ad095c31e7c5704c9f8d4e18ba102c2050ba92b8633b8ae08efb0c4c3be4c9d8ba2196437c4b678cba2d9a64dc19d02fe214264cc22f157d324e1208a2c983f236460f46678ca6199a379c86d0de531be580886b18dd32465348b6280ab01541578afa855736641558d9a98a702b41454a2d82ea21424c8cb03080a26421e3c38f06fd) (q (ReplayFast.packedGroup 6 0x24a4398876b0386141425b881e88e734e45784153884e27f466a40cd82a603343fc825e885f3cc43b0432d8d921ae414e832c867b088c19e43ab96020d342a1842f096e13241d583a307163624281881d15f6271c1c188d5132e25144198af10c0a343457c82890d920dea1d5cd390a86019c2178101097a132423983ab11aa187c3538827096e2c040a0834d1ad61a742a184731ad634e4033842f020212f426483ab0c3e12dc32783ad03a61422327cab711aa1a9c4138b01069a31f46c086610b620a845688369158a2b24497836b165e0d64327469d95f21a7463e8d810cc216c41b48ac515920dac1ac82e50c9a166c56e893f04fe242455a4ca58b3615fa5dac6c915c20dea55ac92f165d1a762a183ad03a61422215c6070d9a091c3b943e3925e1b7432c8bd68757124c69d8d7108560eac1728ab507c5187e69c8af089ab11c469d4473885e12dc580834d15f6290462b8d3915e2209c4d5860d10821884353897305062564398847306fd10be580834d09aa10bc1c58b91128910be2a184d5104e05040338ca508a2266c35388d5176a141428783d5075a31f44c48ac51592150c63e88d51336113c2cd8b011ada0d34330869d1102090c49f842f0b0a251c4a1861f0ccd32962a18b011ada1354413834d15f626ac3068d390c421d544b989290a0a1cc40e1876a8c3f181c30f873c976b019c2a184930a0a143c0e783ad07720f8c07b8d3a968b1f443e98bb515f120ee2c987208d3b198407b8d0289ab34e4578432d91aa1b2469b41d98d761ae46a04137828204dc57881d909aa238c07e8699104e32a419680fd09620e742078d02865b247c4cd857d09620d342a189bd168a0e8c4c086c71a06143c1ea82430a4e2dcc2b68afb0b36183442082c5065a0dfa26ac57d096208f40de41d9828204dc41d84d503b22be411a834d15e22c044cd89450d32209c654891f083e238c07e8543137a329425b84bd0aba074c4e38c570ba20dfc439869d000a177c05882e517b20d6c371836d00be361a652cb01128a150c6b68d030a0a0e0c0e183d50cce163c2b6859b1472315c16286011231199e5808a691ace2d8a0ecc8e315e2199c34c88271602266c1a689bd0cf2329425b8d690d922adc34e85e5165e0dec48381d8994b0d344cd894512bd135641d841f11c603f4580813715e21a644138ca9069a150c1ce840f187e271c65285431076103c1ce841f01fa135441d8c3f073a1b6226acd5b0e12055c032849909a9356e1ce8d02994b2be411a8ca5096e12f42ae870900ca115c24c84d4994b0e74681445798ae17440328af9073a2c042f180b10cde2f641bf8873051e0a4400285df06fa016422b868898af2c0439b8a271095135626a8bf918ad2ad655a836897f30da41728ab586b20daa41dcb01026e2bc41a6899b107625161d1838b12e920ee41d813715f208d45808543028235a45788699104e32a448f899b069a23544de8945096e2cbc2bf859b14be1cdc42581d3138d20ee09b8543107525ce57d829d12e92516580834d1ada113c21785850b3632945fc483b937a2354578899b16021a644138ca9069a19e43338d690bc61b2455b85d10bca1cdc1bd86010c66241c4828b2f096e35b20abcab70cf22b74440821c821b04340ab83dc8dfb027455a4137826e26f41ce85430dfa17ec09b46fd95f219e455b8add11020872237c88107ad06060c0837a880319d449a413791aa11bc20089bd0dfa2adc33c806715ba220409481368dfb11bc1858af88c9f242417244779d56336c68d42078a1e1af41d682070d11100657d899708020e8c4de8640880311dc2a1840088ef2bec4cb895f074626f4320446f91aa362c08084c91ab510064de8cb309622c0425b86b3069a2bec4cb87f5158a2b2440f8383180219d4237870903ae14244008477165e241c4b9823f0f3e100457c447795f62904488847709a7182c37e8203108110064a28b0114820d3459784d31096242420087370c9e0a3c14880031ad60df2400c94315922b14580883b10021a1420d88c7920e2cba40fcafb132e190444b87f515922c04520870512521cc43a6837314422444305884104aa231c40f877488ef288451184769883070c6204d8b8d66257c1d1838b15f6265c4de898a9b130904121881c9b0f0da43304d8191020f72217c42f083e06f26bac88117ed329639b856895d72be42cc8aea8e0b265c14e898a89ab04340ab870488a3149426a4427857611446454141869a150c0a08acb11be35d408084b10aca157c5808b3f00fe2be40338951063a1b8465288df09622c0403f8af900ce15942648563145e343438484270a162bea652caf1104e266c35389890f8612646b5803b06fa16bc0018afb194a24426adc1d31ab535d646f8acb1ae935fe2ec82889aeb34e457886a70a862f744b04d3981ae34e2658cd71196135ce0e78241032e32aa6b8c10d02ae0f8a142c147050935b6522850e8977176425d84010e51358e1478d629ad704340ab83e09ac30f542824d038a862b6c6b28504828335846b58af10d4e266c46f8827069a040425884c916022cfc03f8a8f144e2be46b4849300ce1fec68181410c0e1c7c3664d6b873a257a6b4caf10d4e209c48f8ca9122134160eb81cf06f21fec6824d67960206d40dc8737046e15a26b2c1cf06f1358e0bd8636921f) (ReplayFast.packedGroup 6 0x2b2c581863b13362bc469c463b8a8601945658b030c1e12c458088d5096e34c4320849900ce0f5c4408d390c1e2b2c58184b1160223540a086970e120e0c494854318822e9c57888270c751a5e1c080d5176a2bc231dc42b0ae905060328acb1606183c55b88d509622c0436484b70a862bec4cb886d18ae05044b5829d181e2cf430580671102210446783dc82830504033460f8a86183c29381d30a19183e40b87ff00ca2b2c58186970c1e1a7446a84d512ba0e2c1d18ba71a7218ea07dccd3172e331c07d82ab18d51a760e1899c8d2f150c4b0467d863a1fda333c77b0eb5198e2cb84970011183e307838b07462c042f48af1159634e4581460f8a86258229bc3830cea283468144d587460e2c5c8864088330b143b585d113ce106222fcf170fc901960328acb160501961ce8543158a2b245d3897d12d225dc4f184b70962132458084d5187e117c20689c7070201944268d310c1e302c4878af1104e0f8c31086c10e9913564f184b1160225dc4b4896f12fa2e9c5648ac50a86198c4f184b116021324263839d0a6e290457d84d48a6f278c26484c701be12c458084b712ee25a44b7897d073a150c24984d50a6e26d457d864f10da315c2e886d3054224fc6528af88cc72bc441383e30cc6074c4e3466389622c0425b874d0e6e150c1ce84b116022bc42f48c410992131c25b8d310cc62bc44138ca90dfe055c2618af88cc7019c24987fb1a7614dc3318af9063a341409c8509015e0efc01a87088cc72bc44138ae1156e15fc494842b14bd193e4d38afa8c772bc457d8c2f0c1a2c9432c82c50e7a18561988b34820b04140a245e995f626ac5f08afa8aff2adc5684575904e2adc5da8ad10c020b14439837f0bbe173a2b4c5270a1d14de440821c899f105434444cd920e24e2261cb0112220f3c3a6857f0e6e166c2e88ca306fd11ce550847289731d0c18c43cf960224444228c6f0cc50ef6555837a80f32a1439083ce80df01bc03c839d07460e2c57d834d077a2c0c56585fd0d721aec4cb88df096e2ab46bf8c1b0e910ef61a6806f00f20e8c1ce838b15f62c0c56588df132e19042fe86bb0d720ef458f869715e212642548af90f4218ea254c067063a05bc59d80af10390ef658188df16020ef4547889110ba24c428044a596061e5c56585e888e72c045208ba888df2c0c3cb8a9517a5107e37186fd06f905466428150882b2bec1628cfa88272ab43a4416f846205ba207c3790e4e05ba1decb0114821cc44ec861486b72c0c3d0872280f30d6c03c8b730a86074c28443b981ee0de403285ec86b70d6c03782e516010eae111837c86b701bc5658b028673017c01d42f78932124c3224137826e2c0207ccb030f2e03e2110c22116190b9658188d90dd104de39b856905ee1dd203ccafb05ca01bc58188d9069a150c03c8af1104e26ac306862115961a9c19c84b7020204dc033831d16fa0d6c5818acb15f626ac54789730f5210721adcb01155a30a43638d0500890ce60e98504826f12dc57d8af113562c0c33e813703a61b1a09bcafb0c1a26ac5808a8f14822cbc5c4884106721cb203ccafb05ca01bc58188d9069a150c565899706b6019c03c84b7020214dc1d584b5099a133c5178aad185208fc3d487ab0c6e0a7414782891962124c60d407995f6265c0378b0311b20d342a1813706da2ab41dc806715f6265c56589dd13be17645ad83830b6601e21dccc290f521eac31e829d05110eae0378b0311b22bec1a684a516010db657d889909510d6e5818acb0d6626f44698899112e18f44af84b7155a30a2184c8af199d0b960378b0315f22ac43d08c29096e150c4b042d996062be455887a1185223644de8b47141229420b9c173031a12e2154cb5f178d09d60e18274854b26f435987f4840f0f54363414b95e2197430b414195f6265c46a88550c82126463e846f15a21c0a09bc5270a1d03f635785d1054903de0eb8d6480f3150c68180f707ad01be03784b1069a150c03c83a307162bec4cb80fd0c1a20cc29381d30a1903f669c8af0819f067422d40cd855a0aa41be407980de12c42a1807916e6143a03cc06f096226042be8141069a150c57d88d5132e0334413860d00f203f420f8cf30d8e340c28783d50486149c162873d0ada210412a859b0e0617441bf8c7d105101e657d860d104e265c46a806f096226042be806702820d342a181bd0486143c29386c71a0621041ea80f706860b1403c83dc819b34e4578407999e61c0a037cb01069a01bc1c58afb132e251469c8af080df0eac07e841f0a86019c0378d7105ca0d6420a835b06da0b64066841f11c603f409b80670a8612f403c84bd01fa103c6814079882601e403a8207027103361b4812880df193c16c83ab083e03f403780670a8615d41d681d30a1101be2a1813713361a9c1d588e31882123c24b8827083e03f45808141069a12f426189d5077a35b468183b907761484121806f00f201d42398713061202040a580cf085603342c786668c9f34e4578461f8e621daa2bacd6b17f219821dec3bd13a911ce25e857485b30eac20f88e301fa2c04033834d0a862bec16c8a4106b60d641b6841508e6209c30689ab108233cc6b5861f0d120f5c38183690e6e3074261876a8c3f238c57d89ab19e62c04520860d104e150c24c849308261a9c3aa83830e0a))) (q (q (ReplayFast.packedGroup 6 0x2bec57c83eb0dc60f9c581831300ce237c2a182e5155a0d9c3a4858f047e015457c817b0bce030c26b40558b5e0154591848680ab163c578899b190a02b4366805502762fd448680850316121216cc54300ca130c2ba828d099e2bc4581812900ce237c4cd82f705b22bec28d85430a1d030e05780f70185133e094854300ca130c2ba826300ce0a3418984cd15f6146c28744cd96062ab446f8a83132e2df402283d716762f4c20988810162133402842d995e2266c4138617024218345928659099e143a146c26309862c0c46f812900ca01bc07986a70d721aec578828d096e2dfc40c8af9063a0a142098aad047e18f4280887f0b1e21646b18ceb15f50a36094828d0a36150c287428d8d761ae42618b0300ca2bec2ec84130c7a21fc42c426380ca15d4146827100de2bc435984c31606237c4de898915f604a428d87a507d60f943d3804105b21b8c2bf84b30fe61c9c04b82e904c515fe2ba8065051a04a457d851b0a86143a267c5270a361474162873d048e0dfc43384ce8aeb04a44f18b7f0a8615560e985088a6f0a744c744139606176420941218ebe1d74090841c89b304f406485ca87fb0ff452b44d3858a0dfa261c1290962257a040c5cb06fa02a404040c7818e1362227c4c306f1032622785ce818703240618214898733445178092892312442cb87ea88af00ec227c10f07ad10765788cdf0c2d106644083d6819f0c6c067433d83220cf21b3cb03155a1402184cb0110d63192094cb0102520194172428b8c7a107203fc8df00fd055e34988ba826f3224184412982ae2be411a8d3915e2209c09b8b0100ca150c353899b0832019c2d9831d0b9e04a41f583ed07ca22043718aeb0d3a113c25b84c706ce271c62083d501ee10ac057891117b20a2c2cd860e86cf12dc57c831d00ce08d4371869d11aa2bc44cd8b010c6e21cc30386cd12ca1b2c38f8c85014a04ec1be80b10dc20d9c2aa84571209113e0ab8af908320c7409b80651a722bc4353899b0b66173c1f283eb00ce04a444083ed11aa209c58085431ac235b4228842b0aea0e5431b82c50b5e1804642844f1231115e0bf825c889f194c5eb441991aa34e457886a702ae209c58080650a8632a413889bd123e106425b84c908ae074c4e344199a722bc4032827102ae2be411a8827026e2c0403785431ac235b422884d313fe26441618adb081a161422784190b36180429b891888af18dc2e88af9046a2c0451c85e30b3619bc1bf84c310d630fc22b840c8aeb2be411a86e30ba221cc1c7837d0dc2179c2cd8b5089a718dc2e88a390bc6166c556866f09a5055e580895f096e04dc69c84bd098e132446a8af113362adc353882700ca150c2ba8af100ca09c44de81568aeb019c2d9868902520fb4440857f0bbe0194578899b0b66019c46a8ae1156e209c2a187fb0c4225b46988bb51252180443881d31a561a3c38f89c70ae918862d9806715ba02c44fa45df8b6226ec62085df07aa271c4d783e314320674189845a8c1f067450c45df95e22c042a1842b03a6244443989c717c9055e2a1815689a715b42c783ce86cf2be411a854309a50b0e009801705850cfe238840d19cd03361f283eb01990c7e6688ae285871324681413785862c0457d8a4110da2bc44d5860d1082209c032854311aa04dc249831f0b9e177c25b8c570e050c7e57d8af113562c04520886d0c1a209c2a184930b9e35842ef84150386141209bcaf11356209c3068621160229044d7886d175a185c3538b250eba1cc432c85b1067e1dd44dd8c7d06ce0c7c3818b0f153204da2efcaf10d4e0a0a214c19106f90ffe0e188f904290c0e031837886030c0434589a8858734e458188d900ca2bec5808a41132e21b41b68140851b2354152414196062c04436875308522cfc4e78a0310b218f2032c28d074601945658b030c1e12c4580838b0bd22bc40a08af90992207425b88d509aa126405783ff00ce32e2149ca47184a0dfa146cacb1606183c2588b010a860a340e989c6851b150c33a8c4106062bc45d38acb1606183c2588b01104e0a3440b842a851b2b2c581860f09622c041818ba7096e18dc33a88d502822be418e8067046a150c2e8869706fe21cc2ef8c7d0bc6297c058859b0b9e2f640e9848f092e0a4c14682c28d3b252434bcaf11336235457c82350a860e3c32c8bd704d6134e2f1849918fa04a42d7888109a50c0e0a08af915962c0c30784c9098e0c0a33ac06511aa050457c8acb1606183c25884c9098e12dc1818b0115f621b45d38af10c2e17a4329865912d6207a269cc5d0b361b821ffcb0115f629044368c57132e23545d389bd1966207c6008675100217441ff84d28c3f24a430f463b90421cec3b8463796021cdc513874c8607074c18145038b1e18da181c0dd06162332151c303138105060328acb1606183c2588b010d92132425b854311aa05041d1838b0a06207426a8d3115f6271c1c1895d05460dea0a0cacb1606183c2588b010a8605040e989c6854721b41b64141958a2b245d3860f096e2b2c58184b111aa150c0a08c410c7625ac4b182a30e120e0c69c8ab716021b24578882707c61d3439b8c0f0c0e10ac365875f1252300c19188c685472adc58086c90702035434b8af103560c8c19388271806315c56883e314be2cbc30389070d95033606682a28c77) (ReplayFast.packedGroup 6 0x10dc5828159083d0386580858b16020d0c07043f387e60d7c1ee45ad82ba1982246c8470b5a12322e2c2f9193113d63c1873c89cf11ac232821889770d34219425982fa162c12c8b8e892b3ad45e189c888bf02c449b443d85ce012c560443b83862bd2214c7971522184a019c03314b5109e57a882717ea1daa210c3410865087657e839d0a8608721b3caf50e5e2aa2105c49300ce2c420fdc38509ea0dec1a880691295059e57f846d013210ca09bc37d11f208ac210412785d22f1205eca0b0bf102ee57b81d30a860c2c013821100be10a205ac0cf16a6082a059c82310e217543048657122102ae0ce845a811b02245cc843a810332b40928c4115ea347c2138d471a92291c61282271a6a1c8c1c7837f03a6142435e86c70a3e0eb41d883b5076e14845808e3f024e059c0fd808d17aa0c8404080610276125c57e40819a8e35241138cad0e46074c284852118822bd40928d1f084e309469a8a47071e0dfc35e86c70a3e0eb41d883b5076e38fc580812702ce07ec5ea8321011a020424a813b00ce2bf2040ccad024a310457a8d1f084e34d439181d30d7a1b1c7838509076e38fc6128a4d160232ec5238d471a92089c0b38f5b071e0dfc28f84b716060cd41d683b1076a049c0fd80b30a422f541908ea3015618a406d800b1afa22746b784c3115e00841558bc31e623b144748acb15a60d9c57c8d850b1e2a3c5c98089026e351c6a48227097630945238a4d1882347c656828d071e2eec1bf8a9f192a11e406a85cb013e02ec218844902ca074c28486bd0d8e147c39084b702162c041908081017a02d426487451606289437e4081945e0de40408afc826f3a4461d810b0eda167c39387890b8a117a059cea3024a18a406d8d7d1ade130c5dd8bc3001622747988daf1486278406b80ed016603a47628c951d221c4c63c8f17026d07ee092862901b6002c6be889d096e2c0c19a8d6f098622bc7ad8b0119763c1c5dd8bc3071e3cc427380a1160612dc56581fb155a1d4c21e44e79b5e290c4f080d701da336c0748ec5192a167c3898c791e2e32244ff8b271d223a8c3f2443d98ea140219acb010e762a4419a41678d8e142435e831316020e3c1bf8a25075a0ec42908167097a12dc43e8ab71432067422d806715f9059e57c843d089205940b3870f0012125c57e443d887a15842ae8950824f12dc05880a9015a2be42738709097a01844268127144a21f455b860f08b5139e5818ab1062612dc474832f09322bf4033845b07ae06742738bec8e63232c57c472996062b2c1adc8e906b62f44569443d8b02028421e47239a8e352425d85af15f91c4e3d184bf06f11c3e2cb883a8e0b115437fcbe313b5073e0e784c90d7907f628d84b1120507ee47988df0871050e04c808e81770d041d68509120602ec0fe81fb01ee28bc05481428dfb1cec54888448dd722041eb46e995f6146c63446e181422d22369cd011d7d1b060e185088d5f08bc173870e8a3f291428f469d903a1b6234bc2e90b0208f453e468f834e06840d18c188513218c14445298ede14a4635467596061e4455785dc8cdf1f247484487890e2c9a335c0a50146185a32ccb590285188675d86908bcb222458045df88961c82060c019010603022d9c9bd0bc90c9658f83a304ea2bf2036c06d064916766b58b3102ba04b41f0459b85ea29f22c2c73b12290c0e40e830287ff06441ff4091815202422bfc64f06fd09d62a182748aeb2a444748b128a071a9c0798a8d15e112a62a184a889af150c57b40e1960205f407040c38d0a28fc061445d95ee150c033867c80cb0194460845c89ab0de41c684cf95da2ffa266caff16ca10d20a9c62915ee34d469e8152898735dc5728d93143d12ee1118af68953015413a8af4890f0ecc3148d3d19aa35e42dd8c23009d12163068a410ee911ce2368ce688df26ac48d441d8a721422135c26b1225104e6c2859c881f28ac79143df815e338a077c379118a03ba1d5c7f3081d01463358050865b2bf41ec8b7907bd0bde00685b50136213a16cc9bd1a850a366a38d4915ee29341d5426381621bac09c421b96061e8458441a98f4217220c5c06706262df409e417b96062ab4614415f847e2b3a0a0caf505ea29ca094cb1915f5032e10d805f004d0326174822f1545030e4cc8bb6809f0ecc3148d3d19aa128401c8c891ade189c0278c7f0f1101be2398b0080cb1f74461845c80ab0154032806f11aa2f7203fcafb1482302a037c05507162bec1ce83a100ca1acc35386bb15e2019c03784b700fe12c458088d5025101fe581881911be2be426a8141063a126406487f280df01541cd83a100ca0e7435c86bb0186176435988df09aa12643538af102f612a457c881919a21e84643807f00ce03cc1c58afb074601bc2a1886112522d6c39484bb02fe136c5ed80cb0b96057c09983d882f72354580812980aa0e7426a84990d66019c3538af107162bec1d1832d1a6e2be41c2831d103a03260578b3a81871a9c5788d39160501562618b0300aa019446c846e80ab130c581812900ca01bc2a1857511be098c033828d06260b6425b84b3095612d45bf881900aa206457c8b0311be28bc2668285155a2bec3d285af0e9214040bd828f047e140a02acaf1104e266c17b80c907ae173c02a8af113362c0c46f8a83083a01140d4841280ab)) (q (ReplayFast.packedGroup 6 0x100647584008f132c0c2cc85668da72bf401c86d307361e22416c6bd0a862bda3c4c45d17c51b4e4af8af68a93268456588e90f850d6e4f18af6849f087c3bd8af482a70dec14e882c827f3acc2218eb4823701a40ce8718810b21a41bf40399e622bdc4698d6f112a12dc0908b01059e0b2415f80d701e203b40748af1192a3b1438486e507662c0c7ad862915960d6c47482e5120605ec12780db15f2361457f8e910f56163c6bd80371b222eb444e8da715f638fc57e8e53115e21dc3e785431886054c45a8d1f17261a4c61d859f1cbe39d464686d31d2e338472387890eda021457c81f5119e046c01c40859196173c097811f195a330454f407b80f6021409f40098a9200221e6c3e50799108657f80a30b021082483cafd1ca6308445a4905897e2f8a481cb030f5205ea41cc8391756212a480c98717962612429c9a110a5234e4698797160613242638be291c7150c4e348db8e122342469c8d10992131c5f148d1896e05ea055c0ab17dd233e14785e691970f941f58ac0824303a409080ed0fe518ce306863291830294266412182422bec460838b15f904864608121073a2bf2157c657055d232657a8929118f290439d8aa88243230416882cf01e60afc06b80e915fa0e8c1c5881d15e22684311899f136630d457a8131104e183430b82830fb202940bb8959184e0dfc57f82c5102e0482408cbbb148e32fc1464225844a2c32213c9ed084d144628d85430a211cbe57c87a1168d0d9e57a875d06cd18562ec88108837194420d413195f6268457a860d10422c9430b82830ca2185444b81310662094c40b84d28c2b2bec4d08af50c1a208438389290e6a1cbc39e829d0c29230657b895f15f92246306876a90f32ae4558856c810f2be43f6894c8067021c019486b87162bdc2a18d6090cf0f54282404b95f614941c5804a90c30e2c4e643cd868a0f322f7c51b0bdd21663588853853a261a3ebc02100462bf41c585af06c214ec1f041cb83960e5c52e42738fae09cc3d6451f89e23c5a248c1d315010aa628f82a8861f0c3c29f8490909f20744af47df8e6a1f7a426cb1b15f9211e5818ab9156e15b41248af884272074282421195ee084459682128b6719e455b85b2878f291c1e3828c8b8323a440842f185e2170241dc82500061252360c839165e149c3608af483df2bd40e181ee906b149c311483195722ac42b3482d8ef20c02054c5d902f5025604a80a9109d07061d381c08b0b29042c24829977a214a2a0c5390a822c32206c4c908190546661815119810d261a483f90861114602a845115e9207e2348b748da73c1c75688c90da633e23f5c23f0fd52066275845a8b0b16145804811955a093c5d985c89003067438c47f98d221fbe68b8eba8fd715942e442dd81e6204416e47e5960634942b547d18e2a103a383caf512521daa379c2e710f11bc61d08ada8d5f14f425e850c8d030d346a6450b9882130602a8af489471304282447f880a11ca10ac31d00ce0852029c05315f5015e02b83788497092c126881c85373424581427f853609fc3e840df806e1fbc57c40978afa1a04581407f896e12c42b2855b16022a3c43688df012e13242b284c7159a12c4580807f0a15025e57a806f14821bc4418817f05d2096a03fc07f073a2bf203fc8d909622c044368a8f0ab6159425b847f11b201fc44b80970992131c06f84b116022a3c2b28bfb094511fe57a806f14821bc4418817f05d2096a04bc8d915fa0e7444c807f8ac6159426484c701be01fc2588b01096e156c04b8af509461f9423f846d0de602944278a8f16522be40574097960221b4547806f14821bc404b817f05d2096a03fc4c9098e037c2b188d90fca1324263837908e211fc2588b0100fe11b423f84b1160221b45478a0f0992131c3838af50d5e2bda03fc07f15ea2bdc1cf8afc8fcb118c2498afc8e0f2c04520860b13fd1abe1bc839f15f910f6357843c893b12746a380db15e6348468f8b5d1a91168e57e8afb07da2342241caf91576168a23dcaf108f6120a297cafb136614ba2abcd2715f501e61c58078824f0394093433f87120cfa0a8c70702a10ee61dc8af6885710ac57a40fd81fa2bfa285c8df0a15133e00884ce81df03dc07744878aae121a07dc0fb15f91f760dc8d2e8f4f2d0457d434f8f420d3a1f9c3f315f9171641385c48183008406040cb81962bda17bc24305ed0c064e8828885730ae4180467d8cfa2bda19ec33d15ed05ce0078172898b13146b944518716114217fc47d05fd191e3238b028f072e0c581477593f22c02375ccf315fd0d4e1a98afe8d1b1514525456796061a342b346958d2a2c0a0a1c40b02851a2e1d186ea8123034c04844b595f21a2c3eb42638636098a0b7c4b502dd106624c8418873f0e7c480423384663432031c3a100c5192e46d8ae0892b1254759424f849e2c0a26fc01d00320a320fac023003e0a32019c4df006607d2028c64b00a11dc62828b570a1d1dbe58089cf152219b23afc51b0a1d1d4e4228c9b1439184e51f8a8b0c251d164af8af68e4f2f4c581442188422bfa391c9cf049d177e22185de8e4303dc19441a983522c0a389c39510491c3e488884a8dfb041c05c837887c70f8c578428b85162c0a330cae70a09184e41a882c896712cc603460f95fa070c1d185430a090d0e57f80a30866) (ReplayFast.packedGroup 6 0x221c3f749b581ae290a3b7cb011522273c3b7837f177a1ada4d7caf10c1a0a0a4d4ca3b15ed086657b82190386083a479c8f31605269e07986a705a526662c08571897a15c243dcc8f1ca621ea210c42115fd263e26f8c25198920660ee86d88a8f2bdc033854710311cfe0e9873e9303015457b404386f2010c26a42b995ee0c4c15c867e92df070c4e6411195e2028c23c82e9022125b61c581d30a2125ae033864292cb1fcc4ce40a795e21a9c0534635956218d42e4496394c21b424aeca410c6d25360a187089297150c02a81cf0b6a2bfa4a2caf5034e068452086050e0d24e6074870c9263124c078840508c51fb6293851b0a4a2c0457a882f13890a563f6829515f1247e57b80670e3103e658188d901f1246e26387fa922b2c0c11a84bd0f110a062758280921312f43c446818a3a1a02267ce5315fa214c45a8cb70b3d108623c8420807f0de440e803f099d011e023811891fb2ac46ae45c38386170c28e89cf1601230e0df85f28d13051c608410f95fa08741ce849300ce043c34447c595f60134292847107261f1210ac1e1042922ce2618cda912323544768aff0b0215aa43cc1c316d51a06258868080cb019457b42b995ee0ae45f1486b90fe2172389c7130929180657a86010ee5215657f840b11f9214e4598e531cbd0e661cc847e9073019c2a183d69063150c10944a1876612823eec8230cba2a843ee481995ee066c58a47fd960221a4512879c81671b7405947f1977633b466e87588fd334f466a479d90722c022bbc0a304be34542bb476b939e05ea3a2c58b1ac516de5868a290b6d1bee05286fa8d072bc439686828d3b2da4580464f847e1e8416d464b9b22369a2f6cced1989138e58182490f110f1e71f83b71c7908461088b0086b71c244af42ed984a0f1a168c20912310b3e32e86d4805b1b9401685ec85931cb407342bf8b1e31ec21942af89c62062139c38b188509862a1838b1881096e25b819d09d62862108c17f169e2f4442540658322085c10840398072019457c8af701d21dac57e408791aa021c57f40e790460aba043c8e911da264a032cafd00ca2bfc06b8af113362354043803902422c0416886230a4e0b2457e803905a2019457f80d715e2266c0908b01177e039c13986230a4e091462a8af681cf019457f812116022a8416780390b1e21e454e80f304c2039c57e80d715e2266c16889bb0c9603a446a8087057e174437c80a504b60bb440b87fd10d6240457d8d0712350bb60bf86230a4e0bb45bb881d15f62cdc0ba854485db257c57b42c9992209cc3278c5515ed09ce2288af681cf019457f826101ae2bc44cd88d500720b4416482bf01ce0e8c57e895f15ed098601c835b15f907ee4848af680cb2bf4139879d059e00e441882ed02422c0416882c901e60afc03280d701e203a45788c290c461b6434e852707462ddc1c38afb1342240440b87ff04c206840fd426195f626841c2877901ce09843d6819d10a205fc516854484c31de433b89331a7d0196074827300720b4429d8065070e084a032c2730a76035c57880e901da03c43ce82cf007220c4176808702422c0416882c901e60afc31186bd0a0a084c3a286770ce214ec31186bd0a0a084c2938afb07460e144e789a11606240440b8ac5159207ec1bd877910c62804073824510aa2bd41bf88c310a6019413087f10fd2174a429c4b5033a324a3a2c52715f60e8c3d689cf13420674581890110a2205c3ff817f192615164488af483f70e8c57d81a703f509ce0908b010e8a0b3c01c879d10620bb404382d1059203cc06b80f115e209cc49b8afc84e72bf43118273122a2bdc4d0895f16ee2bea139c9d30f5a09cc33b891912621af457d89a110a6188c2938bcb126628542a286bd0a0a2bec10483a3123e1f0a498c54315ed214e31185270d7a141457d82090746214c48fc60310d2205c3ec837f0406318a3a2c79d059e00e441882ed05a20b24079891f01ae03c4578893115fa188c3a28b7715f6268448a8937143224cc3d64937974a2002498c0d701e200e416882c901e60afc498854515e21af42828afb0746268448080e7159623b44c94931859e00e4418891f0592287457b8afd00ce200248fc121160228943ce82cf007220c4176808705a203cc06b80f101da2bc4614891f00720b4457b86bd0a862bf248fcafb13422bdc62a890110161ffc5628ac9123e1b740ce887104e62d3248fcaf10ffe2b2c5628ac90dba2c9457a8c9315c5244e57b845d109d2436136825e865f19e44de832e8f3b00e40748afd15ee1dae22e884e8aaf09b468a42ed85da155c57f46d382fe05d43b5455795fa2354409803901e62f744af8af685db00e416882cf01ae1e7c3d08993132223b4409879d15e22eb457d8afd0d7a150c57b408795fa1b4c01c812116020b4416780f3057e035c07880ed01d2021a163caf70573019c486408795e220b457d89a1058e2be448989150572188c2938831142219dc48d8901102e1ffc5658086858f2bfc578882d15f621b446a86230a4e2be448f83a3103a0e141808556810f2be44188741010e27dc25a8261058e0bb248fc95f15ed246e1d1829d0a0a151429d8d58922b202c4808af70746257a489c813062e2402130cb0315c616040ba8260921b2bdc0cb89098a8e116a469caf50c1a1da2467c7c91409))))) (q (q (q (ReplayFast.packedGroup 6 0x15ea040cb35019e2bec040826115f9033e5818acb1522273c556827a810307a45658f5d100e2b145648afb166a0c1c748878104e21b6c78b86ef1a6a0c6c411806915ea347c4a7873b1a3a2bf443086430a86238c78386bd019e18ec5558081096e0c443c2849b0c4a16e424f8a550d1a2f04512891112ae1b7434285a30c7e0eba0f4cafb03d2098457e41e983d22cd418d806915fa239c4758af512521cec2a188e301562aac3bc41e995f607a41308afc83d312344c28f07096e2cd457d87810aea3d741838e9104e21b6c78b86a70dde34d418d882300d22bd468f873b1a3a2bf432188e306ba02044c48983134a26540f4849b0b52227c44d887f0646315c425837306760dd426588090c75020657e854315f60e2c3e78e531d8a3cc471f8ea31a6a1bbc4ff8d3d149625ac005831b00d212643768c7d07b602045e1829f162231b458b84608b632a9c265448d95f61af42a18afc86bb08040fb8768860f0c1c57a826115f90c1e02a8afc856f150c28542718d4e208c57f865d13362a8446a82cf0b7e2d5437c87dd0e72251c4a187c1060e0adc1388ac9158a2c3c24684b7130a1d341ae8bc0891b20b457e42718d4e09c42d8837786ee123259ac1d315f62c044c28b6115f91bbe65686ee8c5b2a443164b2f97762a8a596c05305052a3650a8a8c8ea3194436a470f83a621322bdc20115ea24a43a843a995ea183457f882307e20ea45808a41128a23243b4891910c6080438743a983fa0ea42bd41f183e22bd2594c7cf1a351e0625e878083e31cec0f842cf83fe07dc1674b27829a039a242c73b09092c8e0ff8d54964312dc41a46878836245a214cb03139e10a22d2c6871e6216924e9c9d317dd2c7e0e186428af72bfc1a5857b08652c6e13a8afc963306c40da81b90edd2c5e01c8dae931b21bc236898c962b2be400c8c2a82832bd41bc894102810d460d181a706a1286e46c8a868f6f12c425e8a1b16011c5620284691a451ad657c8d85006e1eda207c7150d6a1c742074a1d9a3229fc50e4b139b1a2c2601b86c28fdf35bc52946918fde1a42576cce11a2505ee25b817a911f028c44741c58026003c0e28964930b12c44684453874621bc229898495d71e946b784c295cb150c3b84ae195fa0e744264add873a0b0a56dc03917b50b3e41182ce922f0dec3bc887f122d1446258851095a71a6c5c24ad182860de2164c2c915e12b36724876695770c6c41f82d29393147464147ef93921fba0cbc19b032e2be42da8728879b0f3457d439f80aa0e7c57a498787460e744c3409381d208ec049473195f232bc3984ab597ce2bec3e78afc9547308457e4a9f94fa214a54ec1d315ed1b8614886e095330bb43f34a8d943a29f67298e5a94e71db463548838eda220a1a3cafb07ca0d1a538c1c905ce0b7a02cc1dd00b11f564d088b68ef7336c628475f895614ec1c5875e8c2324441bf877b0fbd15163ea80cf16890fc60bf873b160215ec1f841f195ea29042a2403191f20df401881f080a7184402942bb8576322c69a84a094c3163c548856a94bf164c2cb8a8494bb182c27a4a5b960221a46324a5789262bf457b820b1099230e64a88c294a733c43618a0f14a300dc5164a4d95ee019c18980be9187128468f82e71185292e66a89fd024929163f389fd0ed9247e29e81ce90272bdc189891e8eaf0a74386435186a2209c3ab47ad9016204c3d64a3f80720b7a31dc63b15e928e666d84ce9333258c57245998b3208d44cc4a2d9b061f9a515cafb0c1a26843ec4a2995f2361401b8d8d1abd04960928c8b1a6a34723a5c74b15fd287e1d98c6d135326a468f474b90da2a843a58b66916722544594a039122258c44e8ae5140502ae4e980aa87df27fc1f74a1d9cee323245cce771a21214e73b88b8906f20dc4294a15906e39822cfc59f10a528466d28c3a941f3694593449d893a35ea4b5c49d1af9002e24e800a81b7036c6bd496381b635f2448c0db00151d8e54f87628edb2a7c3b643b3953e35e215dc3b3057518a61d98628824b049415d407980f22bea098c13115e10aa61548b008c6b18d458146158c2a2c0a43cc891160502a60548b028a230e2c288434986922bfa215c42b15e1211e43c8af68fd725ac57b47238e462c0a3b5c76b160510a62148b02857f2a3c15f40e781ce2bc23cfca7115f5170655688468b0b161458042dd847e0b72203c5c1160503ae0758406804b03b41cb81dd00491aae4b18af08ce719cc3cf86aa880326f420041cd896e1faa0b9c1cd02e528361748039115128263bc82a4940b225c180c8e7060119d64e78674927719c449d48b3913a22ca501ccdb187122ce4598c3893ff049431449f995f2361401b864a8f4b2be46c187cb0c950d1e1a387a4846708cc1bc41198b9604624fac49d1ade002c6bd889c8c4f1bc4424443b80aa10ea209c62708251c364d086a71201101e203870c85ef004c17b40b595ee0c6c0ce80b493cf279c3538af093db146c6068b3893cf34e457b483990722bf232cc5cb0cb12776051858113b1196609e84990cb100261908497001127661208b208827353c20949d18e861eb22cdc06707bd011e2cd82f502f20df42e580468f7f2eec67687bf0eb12736030845a8fb72bec3ed87d9069a2c5a4e4c88714a5271602a8afe93830d344368c809213242458147ef9d22) (q (ReplayFast.packedGroup 6 0x69c0d683a30632087c1918d2115e6224451d8b01038e2c0c57e8af904960e8471e85431ca6074c7ae8f071e623b147518e9115fe0c740328af91602071c5818afd04960e842a181d315fe13f410a8ae280cb143426488db0b6a09cc0a189631332325444e88af1a6a032c03284a1092a07dc628859f0d2622ec5328cf7180a3af47558d19143a2a8c14f8b17012906b605f82cf1602074c57e81a70a862be40e38b0300d2142462d81ad004e078c11e81de842b065410a88508647208c50089290909087e034821f004d0c6657a88e303590c460a18302849309240ef41e780d2079c01341ad93422bd4464836710c625ca0d3c54304c21af446484b7035a069c431889710d50b3e05f8aff007e0b3c57e81d310c10b3e1678af90f162adc0e98985066627dc57e89a10a86188c4ce86c713662bd41d18a2b186a2ec2167cafd056608fc3cb87930a962c0c3ab840b081212c440680f70c46267431389b3032a21440bf8aa885672bf42a186a703a6261436386f10a92212422e42a98f2e2c0a14fcd85053e2be205ac9c3016909ce15d8143192902fe1398b03017e2bec57e83890a86142c57f8469126109ce35380bf15f600fc41187971596206c0ea8273080e0e4c47a4273817e2bec0e38c59160102fe05f8afb03a62bf42a18b030f2e1dac46885e4817f02fc57e8afb0a860e2c285427181aa2532115c87103d31b7412d41df861600e416f41c78f2e2b2c2ba413783ee1f2c6af411b956616c205fcafb15fa0e2c2a18aff007e208c0e9851112c209cc62d84b715ea0fc41ae81e915fa2bec2a1827315ea0e2c4b084b70616046c18c882303a6316c57f83f106ba131c28481cf0a222c0401c8069004e02fc40b8ac9158a18ec27b8aab0f0a1dfc029849b09aa18942dc8383093e29541bd868d10fe0c4205fc30b15fa01a438c854303a6009c57d827315ea0e2c4b084b702360c64124882318b62bfc1f8835d1a3e131c28481cf1e62144458080390d4e00fc05f81df101e18b43bc849b0b52227c09b840b09aa014c1da87ed1b0231f43c2877f049e2ebc4c4889b134a265419186a3059e212a09bcf5d15fa00e40e9830b05be2bec28a852116021f3c1c58aff0d4e3b1471f82b3026e26f420d8b8b0e4a0c8c19382a918ae212c1388a60826f34d4751830b15e6224478381d31ca63a4457f8cad026e2bf45e182250e1e063c00441379a3a04941de896b133222744578a29116a27ca05fcafd0a860c2c03481d3017e009c57a811b063209244118afb07e20d742888b0100721a9c01f881b0c7613dc555877f0456014c625877909361354312840b0b4e0cec4de8b8b103e0c8c0e3813686772bec1ef809509320df440f81c683d32bd457c84b90f162c0455b8b9b13ee0ccc0f4837f1222217c3ce431197821edc5128a2312ae18fc2d185d31a150b3e559833a856709f4326422387fe0df20fbcc6d145100fe401803e838f2bec1c5879f079a014c27b4137826e28843ce4137838e1cec62b879d0f0e24441c78136838f0e54111878683770e7457241678fc219c45a240b58e9e0dfa040ccd3117100fe0348afd0a8600fc36f8ba308522c0c04081f7073a0acc13080b5038625bc5728c5b16020b3c40389d3096e2c04411841b1342081c48b8aff070206ec30c8209080a236c35586d5069a195c0e38166859f2bf42148b03056600fc034831b163e07dc1ce8543038614244118ba303c6202401c88fb15350ace57e81f7073a150c01f883f15f210a4040882315ea015457f8c4f160207c40ef88670eba12dc34341f7863601a457e8543007e20fc57c87f70dda10a4581808108360acc05a81c31a96202c0fb42b3907e2be45d185431606208c57a805515fe0acc40381f1160212c431342b39342106c54e89870eae316c1b341f796021d5c40489d2807f07dc0e18afd0a8610a4581831b007e2b741ce84611236141201fc80901022bf40fb81c308522c0c6a58b0100d2150c05a89d3101600fa103c9a10d4e2c04167886d1542235415985d10d6e2c843ba41c78b1e19b201fc9a10d4e208c38684bb00721d5c1d184c709920e0c328803f038d07de57e8af500aa2bfc040860d08522c0c41186a706220e74202847f13421b2c4d780a50ca20ea41bb8afd073a150c25882070ad207da1bbcb01101207c2188caf50d4e020430688230d0a07c4520873b100e077c3ae835d0ed21de43ab83110fea2e6c1bb468588522c0458184b10102202c25d45bf87461c322bdc9b30c4507de4d08af50c1a208c0fb8367058a0a745f944bb98aa1c32246c79d0b1e12ea230cafd073a295a214cacb01020c6c0348429107e1a9c246442995fa150c0408af9085220142a483d50d8e15d45804429863601a457e80810a86208c23081c3163e2ab4353854900721b1c2848b0103c610a412486f4891b2bf42a48b7d00722c4438744618a86208c0f88b010d4e074c2a486c6877b08044158c94875f2e7450e43759d66112c75a4373948e1d62183ce47151908066368811076507de10081f70e7908967598eb50e26112c2218224853f31b4589408183a6020213dcc6d19e109c655c833a81032cd40408b031522273c55685dc81032bec040826115f9020657d808107262bd457e8add00aa150c57f86bd08d210142638d3a83d32bd449483bc819f208c0ff81f70ea2) (ReplayFast.packedGroup 6 0x3ca41c4c53506ef1d84188435d8af223821adc5791e390d4e5b788e086a32dbc78e433f9d5a3afa19dceab117d0cae44888a0864f224444e400b80162272191c89511390c7e7ad88d686333d6c44643119eb6222a180cf5d11ad0bc67ae888c85df3d7444542cd95962c0a055c793015500c60188af4850b0c7c5814201824a0802138c9c9160105ee258817a842b223c57f41f194ba2bd20f3c8e910f106c606585ba820b0d4457840598742016207cc0cb0ec503be1d78afc81970aec1d940af95f22adc065409987de3352047c2cd123901c60d88cd280c70264077806301f20704038831d01b2079c26384c9081a1c24057808f03e22bf42498067020a34ea0f8c39d15f9079e07c81e715ca2bf20f3c063073a2bf207cc09915ea015457e40ef960623643cb8aa115961c9a04cc06315fe02640e38b02813310140778afc80e307c40318afd00aa2bd44e082f10876150c1ce8af9013203e4550849300ce079c55b81ad042a2bec4cb80710b9e316c34e87750e661c0c43988410bfe171c4bc8655053908561cf845109920cfa07ccb03156203e20f8caf900c62bfc57e81e7873a11fc394409980c62be4394896912ee25f404c8afd073a150c23f8aff06a610ec10180bf00e102660318af90e522bec57e890f15ba0cfa031c09900c6071c62f8b02834f1acc079828480c7026457e8af90e52018c58582ef0736085204cc099141a2be204cc09915ea208439d8945140a2bf42a181a70d92019c504877916b61fd40e9849903e20c740f341f181322bd4410873b128a1b24502837b16b6312c0e986770eee2bf40338ab70a861eec2a241a7902e2b2c5818af5013220840f881a6846f2bd4305895481332bec57e826103a62bd457e8301156e1e2c0338afb01aa015457f84790e7620841c58543038e2c0c35e8c5b10c2252c25b84c704e21c240d680990622289411b8313126e11544048a3306550c4624688448603071c581854315ea015457f8afb15f209c41c5850485ff06c438942f1873a25ba168c1c31339029e578899b014d00262cb8008859f1f4438b840e84d72bc4304826a8593149c42541cb80c2072a160c5130a72143215bc5190b0e11f417842b38a36149c28e8aa915f50a7e668835506f10a5654c8c6a8513148c17f407196022bec4368aa118b6092c3ba857e805b01c4016421f948e309410f406995e21a640da806884ef29f445c427399861c7c660426b8e3e1aaa131cd9b052a3662126c02300422a8a0d8c1af03622ad20dcc1b703722ad200dc01900362a8a125c50518b61b1c25b87fc843f304c14642179c7a344c3b388b8842b09441ad40cb8196098c1e94207980a3d74395420387160ada0ffc4771d79079e03b8b3a83cb143410a8212835b2be43c586710fc215120d5c9b30d5d069e69c8af081df0e7423940e791aa33d201fc6a7007d02fe05f84c0807f00fc57e40bf9a96267425b84a4807f00fc02a8af5087602fc103896f1a96152458140e395f21e2c3f0826b01cd033e1ea81c303e1019643d8e9680a334f4525403f807e0194071805115fe00fc06740e396062a4455688f1139e1a52067cafd0d3e19441c180bf10462b740e9821d073220c44d081070d96014c077406595fa01440328b0081972be455b89f680d306dc164406583a62a0201fc0bf007e1e4c14e8065060223240e180510f2e2bfc581878b15f201a457e8add0a860e740dd8509098e009c0f280ce80cb014457f803f0f2e1e2c57c8c4f160100fe01f8823017e01940e9876b13421a9c0288aff15fa150c1ce8a8118b6141425b87fd01c602fc03281d315fa150c028839d0a12141425b80cb11921dac034802703c60922071caf9156e0ccc4fb837f164611fa067c4050ff6043c07788f9049a0252065c89711ce0a22032cb0100a22bf40e98a8080a302fc79889a10d4e3b1457f882300d201941c181ab0f2a19445cd88eb03a62be402882b3063a2bf45808543038e1dac7ae80cb0a86098435e8af511b6035430b40cb9c7a069c25b84c70992236c40e8c5b0a121ff406781e706061b2c0298bff162e032a067c82300d22bd4306873b0c86033c0718768834f150c33e821281c7093c1bf4065807e02fc032878b03a62adc1678b0113422bf40d3831903fe02fc1678b0100ca074c57e81a70632071c07183a115fe01a40d688fe81c702fc58081d3034e0c642a180690a12038c01381e303bd07fe19989f703fe0e8c10b8bbd106a080c55b806912220dfc43e825b108e0c4a101c2030581085e58089a1042e0dfc43482d10ff9085e1018cbc83ff2adc3c5803f13ee0ccc05f8b011046074c57e81a70632150c4d086a715ca316c25b87fd06fe07fc10186090daa1f6414e87430f7612d20d6c27704fa211a032c24b1c7a02fc41182cf160201943c98757101a07c40e18c4d053a2be40e38f5d16063cc44d08ec500d22bf42a1821f064606b41cd80ca835b2bf405f82cf160201943c988230eae20340f88543038606b2065cd2115e62bf42a18e53038628ec57c8f071d463a4457f8d350196009c20882171332280c24a8cdb099e314434988bb14ca33dc6028ebd1d56287414f84a1192a1174188424b817e208c1678b0100ca1e4c3ab880d03e2098457e41ad95f2071c5818069004e14240f1824880cb02fc0e98af9059e2c044d08afd0a86))) (q (q (ReplayFast.packedGroup 6 0x74c0de813902120e842e08ae306a2102c05883ab195606743d6407b96022bf403d8af7006207f45814133824a35dc64a8af11b1a1b0c507826306b501ee0188b0315fa2c046228031160608f457b8313160215f457e806702662c440c6807b057a05dc1ec413382662bd20b9c54309622582099c03116062bec578860d134208f457b8313160215f457e80670a8612c40e98c550ada06f428282c1134e33641ec850d02120be40b9817713660a0c6048833145605b41a683fd09b60cb41b2813309f20da41b884fa80ef360449a403195ee00c45808afd03a62182018caf7087a070c21e8b010a3a2bf457b841d15962bec03b8af915e21a9c5be825902de2bf42a1831d00ce04841ef8adb0e222c4422b803084b32c0457b80550c2e2bfc05282e704b110f621e81d315ed10f603b841d15f62bdc57c843d15ee2bf42488b00887b2bf457a8af1104e0c740338acb0d4e2df45928c850e1a0e8c1ed441d95ee074c03b8af915fa2bdc580816f07b10f7e033839b103a2f8c1ef43d98a86290c363839b17c50d462a186c7150216fa0a6ca4303a612c40b780e9106101de03b8af7029a1e8457e8b0102f60b4216dc12d07b106363a38ba10275062e42d8cb4829b2bdc03b81bf062619fc57e80ed01d22bdc0df8965160101de57e807715ee2c041c5851b0a86074c284407795fa01dc0a68af515ee2b2c578882715f6019c3538b2503a6062c1898b7d08c2053c1ed83a30e19053603b8121160101de57b8077148501ae63e845700d501de58080e901da1fcc57b81d306262bf42a180f115e22bec4d08ec501e636bc57a80771ade32b468f81251aee31542868831120226cc61a816f047232ac0c68ac3158e28ac6c182db1b1a0be459289af12b20b3c1498b710d862bf464a86291ade036c65681250986085c71e88af1b5e336c2cf8e5318a211447988d350366104c0a6835080ef2c0457b8afd03fa01da1dec4b112d907f61c581fc80ef01dc5808af715fa0ef457b849116010ef61898a7514f229dc57a8af115f61834557806713422b2c5218543096220040e980e901e6084c2868c5519b205bc4d98c3513160be43ec89af12b20dfc33486650fa624cc50c407795ee2bf4580849115ee0c4c57a8af115f6183457e80671602268420e89e7104e04840e98b7d03162c944d78139162221342a184b110021c7c286807707460ef44d98c3509a510765788b0115ee23a411e82738962276c62a8b1c809f32b464a8af119ca09cc02743958f3e08bc21e421781b60c9a0a6ccad1ade38f47238e5b042e09dc42d841319a6330c6608395029a2ad20d9ccad0365104e71e8e471cb6104a0d0c1a303421a943e343519e123a8c19d8a651d323a9c1a8833f1d223014442841c88ab20743634399869a02944858434852f1a9422a427195e21cb41bf82970da105f6245846508c5056e13b833b0732106c46789f080672c042588af504e2284c0ad851d02fa15f411e81c905ce00ca239c9411339104e2098d12836706cc003441399a62cbc20944558d421762003cd6f192a2bc465a845503720e54493800688cf08bc18685f888bf0bac542445981e21c5222acd6f196a093400d8aa305562eec23344519aa22a7c3e78a7a836735bc64a84a10fce06cc578444b993a0dfa221cd5f14a228420edc1db094509ce13985ec883b188401e43519e122c0475187c9117627c47538a65180a2bbc1a841b38a5206cc20e443f939e086a213c34b084d10ee67682730e250d6e3ac876c807b3c245808f0b06b6293c3b08311007a14d21fbc22f07ee006c5fe8ac088530cec748841b07323a5c4f88cd300361c4a1d9cea7076510766b78c6b0bda104a20dcea306763a9c19f839886ef30142d0835d14620c7c79483770a69103e4e783fe84170c4c10543ff952a1e445578a1a8503139414043ef87d6319a1e6c3110a690b1e18982c6876b351c6a4822d051a089c04143478a2a1072154c0d70be5089612785e083e3089415d41ad91ce16ca0c0c83d10862c3a063caef1d66177c75a40bf8d62060204fc1d30f01020e21f84451619018e041806316022bf421d80be8107018c580808302f612c4154408381062bd40318b0115fa070c4ce408380c62c041da879702f6020c1da88e91596018c58081d315fa150c04f89e315f9027e152888915f5020e1da879711d22b2c57f8063160206b42c18afd160205ec5808afb0716146c1a3806715fe0d2c23c80c708b2172c04f8039010506b61da879715fe018c5808afd035a04840f888e915960e0c0a1859b0c2a1aec5be41f182f6019c2a1867d109d06b61da88e91596018c5808aad15fa019c2a181d302420c4c40081ad149a0ef41e6806703a60c4c321879702f620844cf86230a4e07c21e6c00510fa19621dec81510122df42fb80b1185907c651b81f0876b34e4581402b8056117a112c9fd0fd1088619d8a6511ba0c0429a82ef0ec23ca46388c0513e208940018220871327c43498c05117a31c4296835307110ebe1cd89b08107020c2184099824a27f404c408381061b5a103c8bb13e22994103438986023ca41d7853486a33c2c1ae8351149e0c7c1c443b389fe0d421d7c76105dd0ea61888534807b00f4472835309e63c5a1cfcf0b06a107c60f8837e84433acc75a84950896110c110439994ca301446e8c71063e) (ReplayFast.packedGroup 6 0x131c264864715ea209c57d8b25021e164c2cb8af70a860e74249806701d61fec5f4831d01ee11ac321845b0a1205a413c81550289043e5788aff0d4e2bd457d8827134226bc0188b250cd6191c270860d15ee150c1ce8aff09261fec5f4810f043a11ac1b4836b06de0d6427485ab06ae10d40b5848303320c8429780850a1230dc07b407b95e22bd40608827005200c457d8a410c1a268435389af044a2bfc03d8581097a1e243f2856711da10242058ab915fa2bdc39086f101ee0e8c40e87c3053e28ac19883870da625641bf880d0d9d01ee57e8af501820884014826715fe03047488af715e200c457d89a115ea209c35389af1a3e325469a84a10012160401b86db1e2e2c9430b8ec51c7a18a46b7821701b60aec26188af1aee29043068e531026064403d8e53116a053c483407b8d26082c03d814f0d5901ee68c8c51145201ec0e28ab704fa291c6128cad03ce09c2105c45d00ce0c7400485431d46074c12482eb0c86082c1d0881d0b6a24e2133c0c100622bdc5788afb13422bd441386a7135e2c94520860d04ce2bd457c86c91342290430683a311320c5c14e8779070619dc033854315f22adc3538af5104e00e40e9831312c220042a284b70e121eb45f6866913120dfc38f8a6c84cf1c345158331102e2564269422595ea260457e422180aa2bda0a7c3ab015a053c068420b9e621b1c2848f0702d20882060cafd018107a671e80fb04ed03061128af68177131c26483f680532bd41d7802915fe2bf402a8af680532bf40f4802904160ebc4f38031080a16045788af5104e0e3457d860d134218744d788710e02244457b830b13c6157c05d8af5104e2bec3068af703a62bec57a8a41055a019c30d864310021cdc334866681772bdc1858aad139e2bd44138afb148218344de88e9140a09c462b8737056219a43ad83990e0e093c060826707f202ea138c72d0c36328a105cafd075e07a401489e700622bc457a882715f618341ce8493134226bc4388af7063a019c642808595ee2bec57a8a410b9e2b841ea8773058a1054123808480db2bdc01c830d03a61182014c3af00da0e340188af9107e2bc434c87a115ea209c57d8a410c1a273c55786cf06a22bdc0e9803915f62bc430689a10cbe1c04138861b14b619ec535802880db0ebc0f48afd09260e7401c8af71026043c2e781d30626082c03687ea875f07a44f08af683d32bec57a8af1075e2b2c57e81e915a62bf457886a715ea209c5928acb16fa1c341d18af7063a019c0e98c8507b507a65788afb00621a9c4138b2515f22bdc2a186a71596074c4d086130626019c5be845b0e1a23a455883a30d16191428289bb03d10fde57383df97c618ba1d7cafd15ee08965788afb134200c457a8a410c1a074c2a180670626290c1b989a701da03a44d7870918aa28ac198895906fe1cdc33282b10cd208943ad43ab87f609341fb438d95ee00c45788afb134212c457a8a410c1a074c1898c5507120dcc4d387d9066227bc4ac89af11a60dfc12787eb15f90e2657d89a118aa20ca1b9c2f9104e228a143cafb0bd20a1c14e4371860e0e221b2cbe314850d6e3d588f10b910cb664a832c86a323f457c432d857a2eec6b78c951a3e0aec6bb8af514a60cb40db821e865b35bc64a8d1f057635dc57a8af1057a0dcc52941c58c5235bc06d8d1f0576130c6bb8af500f6357c10f8bbb01f1013e64a84a11ade0aec6bb8d8d009d04560e28108806300c408a8afd0ebe2c0217fc2e108bd045608a803115ee0bfc5818b0106a22bd40e98b01095e2bf41964351988a2bf2196c05507b1045657b8afd1602124457d82ff00622bf457b8b0115e204540e9803116022bdc2578afd07b1045646f8115074612ac2544057871a015a156c8e915620b62068c0a1055a112406842ff95fa0bfc018875f16010bfe19682ff16062bec5658afd15e22bdc58081d306a10cb6580803115ee12bc57e81d307b10bfe57b803115fe0bfc5808afd15e2131425681fd0de22bec2da83af0e0a074c1a842ff80622c0457b84ad15fa131416086f1095a0a142da83ae85832b2c0e983d880632bdc0188b0115fa074c43042bd9ade347c15d8d7715ea03e42a6817684b3074c43041218d3604845c241778d862b646b78a530d86037e06f821e8267006c17f4087955a30a448187ab02ed00c657d803115fa2bdc5808af10266021a0c6c63315e101c60ad8071085105de4de88e90a6d04ce578803115f604cc5698afd15ee1244580413999a62bb412681b905da216a099caf116022bdc57e803115f604cc043cb03092205cc25883a3010e1f52099cafb15e200c457e8af702422c0207dce53141e292407d41218922150c0e986c7179a0e8c3ea41098a86074c22a404f8fce013a002cd6f195a04946bb8d8d192a04cc3618a0f000a0aac676876c80632bf40188b0109222bda03dcd6f024100c60188b0316022bdc57e810915fa01ec24c803116062bdc5808af115f626840c684b105a22bd402a8aff02720e8c6c481770c8106365788afb134201ec24c803116062bdc58084b1148631540798087131505de476854a82732bf45808173160501ee57e807b16022bdc018810916050486678844282130e2c0b9407b95e201ec0188b0315ee2bf45808afb09620b4457a805515fe2c0c258857d00ce0c4c090823d02e6)) (q (ReplayFast.packedGroup 6 0xa405784e115fe12c40a680b50d4e2bc20a6c96715ea147414d8c3d0c4502be05a806d15962bf405a8afb16022bc4014874b080a01b41ce86a7015e03c44118af708ba033c18e85430012038c3f58c5b029a00542638212829b2bec57889a11a7625f42738c3102f9038e58080cf0a86092a059c0b315e102be57e80b500522c040368af7073a2bec57886a7029a124c4d08823019e150c56e80670a0a092c26387fb015e25f418d818d01c60dfa0a6caf9156e0e743c58af1104620fc57b80cf0a86092c4d0870104dd02d6036802915f62bc40aa8a6714ea02d40e3814d03922c646a58afc829b2bd4417860d0e6a05cc57e8af70299071e57e81c7016a078c0e98af683c712c431780e91225071e0148af1038e2bd441780b500da055453a8afb16021614520873b10d22bdc4eb80f313422e044d7823706fd071e05a8af703922bf44eb830b1a8a03b4384808e816b01b40aa802915f62bc405a8afd14de29d453c8a6708462bd4417860d0e6a05cc258807b03a62bda03dc6230a4e1b3c3b4831b00f62bda0b9caf5160221d45208664816b2bf405a8173074612c44af8af682e72bf40b981d315ed05ce0148af115f626840b98af50c1a20bc05a84b10c46149c61a817d01e6276c57b417d8506094c1bf4173816a311457e40b595f201b40aa8a7514f2299c0148afb15e22c040b9842315ea20bc3068a410e760cd43b480b512f6091c5c0417396022be4036815514ea29e4533802915f62bc42118af5105e1834520873b066a1da405a8255145505560aa817302fa152c205840915ce2bf422e83de82fb2bec0aa842315ea00a457f896701e6275c57b417380522bc457d89a108462bd4306882f02aa2c0409e8a410e762bdc1ea8b2b0ed20c2c64f8b81135e08dc07680e90e120e24434837f049e1fac57e415595ee00a42118af902aa12c40b9854b081610245738af115f6268457a860d105e31544ed831301e626bc57e86230a4e30d4129837f0cca0ac403d87de82e7108c0148afb15ea2bfc4b380f313b62bda0aac42300522bec5788af50c1a20bc580813d14821cec57b83d50ed226844ed831301e603b407489af17021c2411b8c5506620dfc12787eb15f9023e2a181e480db01b457e406f8ae616442b8406d80522bec036806f02aa3114047802900de071c580415582962bd2047cafb00da00a4037808f02962bd2047cc4515f601b4014806f15e2208c4d5865d16022a84436808f15f601b4580886d00522a840378af1104626ac32e874b0d4e081446a8c150ba21adc25b8990811f1a9c2f882050e1a235445588a508de1dd4439406f95e22bec0368029011e01bc0aa88d504e62bda0aac08f15f601b4014806f09222bda037c06f15e9023e047806d15f60554578830d11aa33bc6a280ed163a1c241d18d290ee10556630808f95f200a4047806d15e22bec0aa8af512ce0a5c1ff415595f200a4047806d081e3114580408f80522bc4036865d15f6023c58081550c2e311457a4155811e2c0457d806d005205544b38c4515e9055607989db15ed023e014806d15e22bec4d5865d11aa30544368af9173605cc03688d515f621b45788029154211bc3a5817d09c210141ce8afb10da2a844d5897f12ea24c42168155037a091425b808e82fb259c1108af482e705cc07986a713b62bda0b9c90115062e7c5ee8897053a248c492878f07a61e3426b85d107aa316c3d3415595ea07241ce8d5718b501b60be8af115f601b44d0802915ee150c0f183a3112e05cc58082c304ca01b457d8af102fa2bdc0f183a30586070c30784c707be055457b426595ea04f4417860d0e7629041ea8867043a1c1c26383de844b1b6c58041e393421c3448080f313ad063657d826515e105f60be8af715e22bec03689a1031a0e8c4ed80f31201063657b854302fa258416184c70dfd05f657c802915e201b457d8af70a86074c5cd870d0eae0e8c1c285090e7e316c2638367062633a40f187ea81eb071460240f18ae6164c2b5406d81e22bdc03680f515ee150c078839d00522bec578822515ba074c0b9895f18b612dc26386bf0ffa01a44d089a30edd01b60368ca081eb2bdc2a180f1073a2bfc0148afb15e21384580826715fe138458080f1080a2bdc2a1839d00522bec578822515ba0c3c0e9895f0aaa316c25b84c70d7e03d403481df1342268c336891114c21e742c98863031a05f41714267863a11746508823019e141426387fb08c106365788af5119219440c6422581e61a644eb40f1844a03c2132c60904a6256441440f195ee074c57b80f106261182112c02915f62bdc0e98543073a2a0456e896118b6088425b87fd15f22adc2638af115ea1834417867901ea268455d82650e821a0a110c39d15e22bdc0e1854303762b7412584c704422bdc0e18af9156e19e407a8abb04ca067440942218926328403387fb13421a9c18980ae843b2bc43288630827b231c57a40af95f21e2c09e80af164e09ac1bf420b910e1fe20e2cd01067d0556173815483332c5c477416984da360a0aac039115100a60148155039200e43798af7062505560148422821f1b6457e40c18a862bda03dc067049e190a014c029021e01ec3c18aff044a0302087c0c1044a043a0a7c4b7079d043e0878afc81bf2b6406f410f95e2030457f86a7005201ec2c084051322) (ReplayFast.packedGroup 6 0x41c0cf858f151e20e41f081a5091e0234244818508f5011642784bf06c900a621f8b02804f009c581802915962bc457d89a115ee01b40428afb15e2268401380290d4e01b40224085960200c4411879711d22344059832518620872022cb0311d201143b5406d95fa2bdc014802716060e74036879711a21cfa036c029004e00c43948031073a2bdc57880290d4e009c5818acb15f62be403681c316fa0c74474803d0e462bfc426858f0dc101b657c8031073a2bdc57880290d4e009c5818acb15f6268457a8827164a26bc5be806715ee0c7457a882715f6183458189cf159626840438c85010900f65818aad139e2a3c46c86948053009c6d7802900da032c0478d6f192a347c15d8d771b06363457c8b03155a00c44e78f171ca62bf44748af115ea02d457d89a11c7a2bdc69a881313c2074c03d84a1033a3b14106837317da26bc14987e701f63a8c71e8c950c5235bc10b855301b60aec2618cdb0b3e31446bb8d8d094205dc2288af100622bec72387e703d20cec79886db1606056c78380ab058206cc1c28e99050e0714748803c811f0c340138b0301962ab40148031139e1b6c78b8e3d1b5e32543148d6f01b601b468f82bb0986336c7298c5115fa2bc457d89a1042e154c2cf8d7715ea2bdc69a881308ba27840e98a430b8a12840ce819106ca3b1403d89af17da0e6c14987ef1c8e11440478c551e620f640838f07107204bc7518cad0826056a047cafd07363b1403385431c7a32543148d6f01b60aec2618cdb1ca6314458188e915e22bec4d08031148228ac45b890113160fcc65682c109320544798808e819f076c16989050a09032e57b81d315fa0ae41cd84bf12bd02d657d8a4110c61d52057cbd1094d023e72d8e3d192a18a46b782170aa6036c15d84c319b6167c54f813904ee3c1c01886db011e3c1c5818031139e1b6c71e8afb192a2bc4748841b11b22a3c436846f0612257474c8ab50526062a047ce97083501b60e482e7114500a657e802900da2bdc22e89db01d20422014c02915f900f6105803c8053009c03680af195a36bc71e8d83192a18a457c87cb0656154c5788b9b160623a457d8af71a6a07c44b187a519b6167c0478af51a3e0f142508201172a391c50a8a9f00522bdc07989da8053259c5c08f3109223b14729802915ee150c0e98313058e12ac16980e9042500a678b80711e1202cc56382cf1d4600a2059cb0303421852047caf70626023a057cb0315e22bec57b80ab89220482047c9ad022900f660285a106ee1b6c01e402998a23a447238307005101ee18989a680db009c5818af115f62c0457b806d13422a4403d8af5105e1cec520808f0616269c4d78b81046e18aa047cb01004e01c457c407b804e2c0457b807115f20b9c55e407196062a4433a406d83aa06fc09e406994762bd201fcaef0cde082a014ce5b00e1009e57d802900da02d401f8027159612c4578882315ee01a457f854b0ace102c2048afd1a0611cc07b881d15ea188c306873515720acc406845d00f501a60a58afd05a22bd2013cafd15e22bec01480b5007e2c043a5802700d22bdc378808f0b6a1172047c02916022bec57880b500da009c3a58acb0b0206f2034caf71046033c0348afc804f2bf4014803f16021ce457d84b7016a289c43a8af115ee208c067854300d2289c57b8067063a009c22d824f033a1ef4549406995ee2be43c58ab7199a27dc127831b0fd500fe57e8afb005202d4057806d174e00fc0348acb0a96102420584b108e62bec0988ae70af501a657889a110462bfc32e896711aa081457a868101f900fe57e8afb00522bc458080b5104601b457b80cf029a00fc5d389a10a86023c64a862915ee34d40f88963064e00a403680b5015e3b140a6803f16022bec36d8f1715e23c1c7988ba7159626844118e3d035e06dc03489af104a039c3ac8cad15ea3484748854f1476032c0d887b3026e0664457859f1d46121c1b8408f811e12dc57b80b500da150c57d802915e22c0441180cf029a00fc4d08ba715922b1405980e30746316c3ce88a70ca20c74033829d102e02aa071cab5016a01b405784c915ee32543148d3503e2258c1938af10052053457d8b01104600fc4d08ba7159638f40c6882501ce0dfc748886901c625d440e8af51a4228ec2508c6d0f6622bc0aa838310fa2bec43484b715e22adc5f687cd0e86054c624833718b905560fb859f0d262c0436d8f171d8a38f47838f311ca6314468c8ea3040d023e41a8505074606341bf88690ffa08244ba891915ea0e0c047403f95fa2bec5788b0110462bdc0678a0515f22e6c4648ba7134200fc25b89190c1e20d4301817c807f2bec57c8ab715ee2bc45808823019e150c0b9815515f22bdc5788b0115f62e6c01f8ab710460dfc43480e317da21f41d1874310ba205c631417d866205f20b9caf90f161f8433880670a8905565788af917361e2c57d89a116022e9c5648ac50166208c0c68205053a1ccc3c6874310ea201c3dc84b4829b2bec5808af100521d2c03680b5159612f42b38ab912122e9c4d0882315ee033c19481ab0746094c0a68afd15ee2bec41180cf06520e8c0d586af0a7a2be43c584bd0e96268437885b5032e0e1c1aa820f06660784619837e829b00a405a806d15962bec5808af10e9616043f240af816a01b45658afd15f6)))) (q (q (q (ReplayFast.packedGroup 6 0x2b1c57a808315e22bfc46a8b03151e29a414980091ade347c5798c950576258c261803d1b5e336c4598a59047e273c36d80270f9e266c00b8011002a2bdc69a81d310c2150c47181f7029e12840db807b1e0e1d640c58f17106e081c654842b07c632b4182808510b63b1471f810b029a067a103c1d306e5080e00b8011002a1c244278af683c30524008801516061c2400b81c915fa20c457b41498292009c57b826115f9052656589b515ed03d60408f170db603d209fcaf911d219e40f040f1847a16042b581af1d8a22a4078859705d60b8409f8ea317be0522100c1d303be2afa0fec437147a022c56f40699ade01a20fdc87307da2bf200dccc900360192060cb010c6e03044e341f78c6e12dc4af405f80be0df20d7c1af13c22bda0d7cafd15ee06bc3be84c0835f06bc0138aff08b22bf20d7cd3915ed05ae13d80de810706bc0414163831e058c0b582a3194d06a65818ab1035107c658188f70f5617220f1cafb071614941ca41d196061e8455888df159601b20e3c16715ed06fe013838b11e906de37281d0836b018c00441678a86074c526411789861dea034c0df00d2110a088c111147a282c08b837c828f2b2c4da4113847231da06fcd6f1abe037c22140af86560c9c3e58d6f01b5027604e8147022500c60048030814f028c17d858904bd020e57f88d515e2266c0048031036a06dc05740718d4e2bc2004c00915f9015e2638af70e1203dc4e6400995ee150c038800903a6009c1c58313148605cc076870912c100260048af1037e195c1c78071004e0e2c57f89491336235405388570dd61be4029858f069a22c458084b113d9002601c81bf071e01c4013838b15ee150c10182c312be074c2638509068e204c526819d02ce009c29081d300e2160445482e104ae02cc00484d500ae020a0b3caf9156e059a0dfc1bf004e098457b40f99a32332407c41bf95ea071c57a81bf00aa2bda0e3caff00aa2bda0dfc07115ea009c1f8838b15ee07f41618543038e2c0426381e300e212f425b8af700ce2bd45788823156e074c4718313126e190c5f681be83c72be400481e308162dec2ae85610072074c1248a4d09aa015c0f28951068e0b8412b82eb0105078e0388af7038e131c2a1802707160b0c01c893903a609242c084d503ca095c1dd83bf0865020e1dd83bf01060df20e3c02707161cfa0aac3bd004d02ae283862f01da1c22038cb0303c62c044e7840703c62c040388af903e202ac3d887af0f6a2c0c3cc823f15862b1c55689cf1522071c57881b3061a2bd457b845d03a6238c1b289a7108a000436e815483c7078c57b41f196061e5c0fb8b030f2e2ab461481f115ed07de0558b0083e3009c25b81d316c1078e12c802681f303e40e281e281f727c46028c71022a0bbc29a812111ba299407c8a7f01f507a629f866283cb1af428483970e11078e5328c0511ba31c408481e281fb28c408a8a3501fa3c9c2d2853483c70454177853480cb332c0328cb7199107864fd85ea81e303c458141d598a229240e5cea30102052c07c81ca833f3a3c68c8aff01c633240cf87c913c9018e0318af68293055c696813c80bb052402483eb00b9043e1d1810e827b3c5c36d813c83a314ec10941cb980a067e532819e80c7018c4da40ab96062a44055419b85ce072451f85f881eb03e407a402d95f2066c272802c81eb299466480f5033d071e581879b11e219220dfc61103732bd430389b883670b9c0e488a2833f31c41a9819e8363219459f401b849a06e400d82948357332400d8c6a83330e7c0cc41a586ba067e08a8131079906660cf81991e2e13cc112418d94622394080818d056906860138017096506661ae8198833f28c447281010a6a06361888137822a04dc0c68a348333040408a83a8832f1b0c4c7818a829f2c040e988e3029e257a0c8cc710229063636d8f0880171274005413f827e0dd45fe403b99fe00ea0c5c27b161228b4507418595ee019c5c684f103f5006e126801b055505f627683e0829727c40e287c9029505de0e885b482e7094407482d282b7325469a813915e202d4408827a82ab24ac1bd4065959a0192071c7c901c505464cd8af0829b394c524414b9d22332209ecc050b422374084813d0a6903e675180f8827b31c408a82ee80d7126403541398c5207c457b405195ee27fc02841379e5610ba098cf290631048679482f0822b3ca4217410b9c922852084cf3106010406798831e81fb3cc43b240fb9aa20cea07cc8530675039e349833a81c7214c45e408d90f63a62042c0851601021e046808681970d6c58140b7948a2bda046c08d143d02d60468d350a9e287c57b8cf113fa03e2059c40b127102be2258afe81332c0c5448aa50a01020e0418430811f2bd430384f480bf017c5fb408d81322bda022c0ed0395009e57e8045047a009a022c045045e009a022c04515f202340478af115ee009c40980b717362c0c4748afb058202ca055cb03139e1aa2047cb03008a2c045488027047e273c55685dc811b0234580849115ed023658180451522009c11f89cf155a1772043c7ef14760af2042c86d151e1b02022c027047a011401880270e5208bc57c406d960602bc2e4404595fa009c11f8031047a08bc57b8b0303a608ec11c881d0a86278440983130fd6293442783650a1201142c6810b0202) (ReplayFast.packedGroup 6 0x2c0a03ec07d15ed01fe11f87a1032501f603e81af160501f60708af90f4201fc06e81c102222b2c47480e115f206d439486fb00fa046a03fcb0102f62bf41ce827480fb036425b85650ab601fc206870916962bfc04a846d00fa011a08dc1bb15f9044657d852501ba11c402687c505ea070c06c868911f207e40bc86f715f903862fd80dc81bf2c0c565809f813e2c0a00fc019003e008420f40dd95fa2bdc130802681172bec1c58ad680f72bfc2da8420806b150c57e400b95ee00d40058d39028e2c0a01ac0270062022c57a8af701ba2bf42a1838b006a2ab403d8067102625840ce84eb01c1026657f8a8f14d101ee01a802715fa022c57a8af71a8e35243bf8785184a00c400581f512220e3c2d78aad004e0e2c2a188e915862b1c63e863f127e22041f040359606022c57a8af70016009c57e838b0a86258426382c303a61e0411e8af100f600c406e831300ce204c1b28be3033a2b1402a8aff006a2bf40458af515ee002c58180270716150c4b084c705860d9402a8ac9158a074c578823d06e6019c3c0807b1a8e35243bf8785184a00c40fa89111446255c36e838f0c7e174c2ea85af04d2360404c893c806b03845788373004e2ae406f8ab711fe2c544ca8035165a087a070c25b17da36041f282ec81bb074c25b86bd0a862bf2045ca3b15ed002e0058af680fb2ccc0ac82be808308f40208b0280db028c0318af505ce2c04070858b022622b40a04041847e08bc020806c80d7056410a404195622be2005c00b01160104035807c813b23a4581407d9a720c4c58188e9155a2c0c25b81cd02361722035c2e903a62f2c69c831301ae2c0c55681cd05bd010600582e903a607d40208499137a2bf418980d70a8630b45ed806700fa01ac1cd83a114160b7a020c00b1a722c0c556800b05d2048c51d8af5184a062c57f800b1a720ba40e9831302220b7458188e9094e163c0368b010116010406e80d7131a028c0fa84611716176c04e85cb043e0d2449d412395f208bc100411194762bd4612800b008234e458180dd01ae0c4c47481d308c21fd206ec0d7062623a417481d3155a037417486b30dce0b74064813e81bb1fd42fd8a9b0a5608fc09f4041801634e40fa800b15f604d40c58aff08f2022c0da80a305d22c0c47480410116002c09140419602044c2c5851b0696010421284dd15aa0e445c5816101ba044209ac499137a2bf418980d700ce150c1c5803a82472c0c47489cf0c722ab42e4831302370ba40e982dd0cb6260a045c00b1a72022c0c5800b0746046c0208b0103a62c0c474812315621ca40e6818682470ba457c822f0401022e045854315f9022e08d8afb03a61af2020caff15f611e40da82e91a92351c11381f50252162c15b851b06961ba40208ad517320594045844904761504623411b8746074c57e85430d8e2bf444b88990746002c0c58aff09be046c09188ed05d2057c25b8563026a18d41008af882472c0c69c411b8246046c0af8479029d046e57e8543112e22641d1800b03162bfc51d822d03ea137c091816d160223a44e7847d15fa150c44b8899074631540da82e903a6142429785330312046c31a8af9045e077c50b416d829e25820afc54312c1053e69c81b511d212dc09a82e903a618d457c83430b1e0a2c0c34135847a08bc31a8af882472bfc0e98b03132608f42c083290992131c0b6856a82371a5c2648182813f23a4391400b801623a4581818b004e027c0188af115fa026657f88ed11d2264c58184c9098e2f8c1b281d314762bd411e837303ce2ae425b88e711d62f2c6128d491a8e093c2a1838b11c6019c409819d17da0bb41f28d8101321c2426a83810ef2014c30f409995fe160404d82f700561332005c031001606bc5818aad139e278410d8af915fa00c40a780268017009c578818b15fe074c0d4800b0d3626f44c48995134a2bf42a1895f0a1212dc2908a3b15ea037c57e85430062074c6a48d47044e08b41898067102606740af8497091e1b1404c40df9a92046c6a3409995fa150c018802703a6351c6a48a3b15ea1e14113822d0626019c409819d02be04d4091848f029e2c3457c80d103020b6413f821e801706a41898031004e074c6a38d4914762bd43c282cb03ea2bf4033881312be0abc0ce84b701322bc418981d3036a2bf44af84b70c72269c51d8af5102602e40ce8067055e009c4308f070f9e150c6b78d35093a325409c84c30016347c2508cad02b6037c2ac84cf1ca63b1426f81f5092a00c40c58e9115fe08b46a48d47098e3a8c6748be302ae00ec24c8497091e26243fa881f17fa26544d28e3f0782132c6288ab31a322fb44f882ed027a11141a2856308710266581872301322ab454585d317da067c149418d83a606340d28f17073e14f42f78f068353009c1c58afc833f0e3c6ba87e28317074c51d8af5184a35246a3824f03162bc4013803105ca08f40d7899b11aa01ec4c48901062612641d1884d0b9e0e3c0fd418b94762bd44da805515f9061e17482a882db2bfc0da823d147607d4174869701ba34540c1892d119a05b40c383150a62120a0a6cb03156205320c2c2e905be0c4a0afcafd08ae06145f682ec829f0e2c2a181d314762bd403388130a8e06745f6829305da0f9463e8d810fc505362e481a902bd006e6b7801a810b07841018b031586)) (q (ReplayFast.packedGroup 6 0xcc66b85811d4627c460280e513ba0a242da806b0b3a11d46c4814d00de0242072c19d1e0e0d4c71e8d831a6a014402781a51d2206bc0708ec515ea347c68e801b1d4e2bbc1cf8115021102de0d28aff028602dc78b85990812039457e40b79ca606940d780e11d4635bc0b08d35195a01442618cdb1166008c00e84950066335c1268e91033a3c1c76288b502ae299446e8101022a31c460289f11a32314471e808f15f9013e57b81d3009e068457c8af700720c2c466404f806605f436d8f1715ee06bc57e85431ca6069457f80e115f23a8c01b816113f23614748819d1e0e059469a8d6f1d8a3254013813907161f3c4df8d5f0ab2133c1308af51a3e12840988b9d01de02dc07c80fb1c7e332c7598eb51786256c10f86b502a6074c0e783470a12013c1e18176809f013c078417d834a2bfc0be8af8811f069457f8011011d06ae0d28aff0b0216d407941a595fa068457b805515ea098457b8d39004d00fe65a803e83432bdc11e81a1004e2b3c06b41a195ee074c57e8543148603a407687090d79067657b819d004e0ef457e419d9a722bda0cdc6e10445052e258814a82673a8c0994197813603ca071c0e301cd011e0708aff002211e402341319ade2be46c28037026105b61898a7081fb2bf472980fc82a700e46d7414b897a0262046c08d006504ce0a5813313e102363648152807f023401f41379462239409b810081fb2bec71f8b28806700cc0cb803101fa08f457b81f301ad03f607e8aff15fa015457b416982d2361207ecb01096215f40b6823d08162c04258803101c2028c0cb8c7701fa077457e8b01096220c457b419785d200c200dcd6f137e065c00d40b7835e3b145248a1d01f204cc07d40879ade02dc0438a49035601920c9c9d90605064626181fe83172bf42d78c7c83132be41bd8bc913a105d6051834b07de31ca0aecf07180a154404c4159846a23540f3855715fd026678b8b011e0e1b6c04c403f9d4e00fa073ce911d46039a098c9bf00e9034e57e83eb0671011e57f89dd0b6a011c1bc407599ca002c3f3407382ba0b6a02fcaff0146034c03a807300bd048657a82f502ea2db2048c53d09de165410c404784860244069809b0b0201ac023409991ba0644080407b848203ca02fc0990865005e57e838b00bd0046008801700f504260ac8121026104060ac81090201001e0048006807700ec57e406380c6078a016c02d15ed061e1178200810f021c57b406d80da00c20c1c2cd03e1044e0318112802b00540d04005801200120c0c009065905f625e804f09c502be057890282e7013c4c9417180c62faa0b6c23d009e06f2034c1b500d101960328afc8067018c019416b9ade05aa0b3c4c3116628e20acc1590a69059669a81b513e9058669a81b51ade1272031c0630011036e0048d6f192a18a406d415f8db600c20acc311009e0bba03fc07f160505565588b0281f7013c07d40f9809e03e209ec04f0279042602781088243013c090415195a62c0a0a7c04f05090536027856a8293013c48a41478df62c0a0a0c211160504fe3278b02826b0afc581412398f62c0a08dcbcf16050466027856e82232e1c58140fd809e2b8a079c04f07e903665be8b02819b17f458140c7809e23fa061c17116050306027864c8177273c58140b397722c0a058c04f037902be4ef8b0281571ea4581403d807a00c2041ca2f0231013e57b8afd0a8602c4013838b009e290c07480ed0e122582027caf70162009c57e81af15e2020c57c81d30a223c1c7628ea3036a35bc64a862901b602cc68f82bb15d6360c05789bf1a6a12840348559159600c426789cf069e3a447298ab10a86019c353831308b60674397804f01de039c5328aff02ce23a436d87cf071608f401c82df00760b8424c849716fa207c71f8a49029633246028ea706a602ac76286db1e2e142406380fc809f347c005804e81672bdc57e80b104c2009a058cd3915ed01ae0358436815714ec57f8363097a08f42c0838b103227540ed86610b6a21542b883ad02f9026658281fc80ef019c05880ad0b5e31f403b408f95ee117406a8ad0810b04b4218408395fa02cc04180b315e208f407986a713ae2bda041c08302aa2bda041c08f15fe02cc0188a8f01b2273c57e802707162364578809902a206bc041823d061a066c57a8aad010a074c57b408586e603045b186070856081436686530e3a1c6c0618acb15862b1c0428173125e0f7c05580bb0a4e2c1c3a940c38796307c4c481eb054e26ec1bd80c3036102ce69c8af6811f2bf457b8d39004e0e2c0e981bf047a080406c8aad061a066c57a80b3011e204c0ce8d39004e0e2c17082eb0062019c2a181d3061a07a42c08499083231f44268a1907ce0fa452f82ff019a11242db408f811e015405d895e811f204c0ce854303a6293418687eb1a72009c1c58031047a066c57a88e315e20dcc0df806701b22ab447480b3033e023c0338d39004e0e2c2a181d3149a1174186823d040207a40598581110236045fb82ff0142112426685631061023e50c8911011e06e443389e901762b2c4078a8681cb2bdc22e831d07710386031800881bb0e8c44083e081b32bdc0e98d390f02009a04ac63d1605006e524801a80fb2bdc04a807d01ba072416a8239047623140d78b0305ae2be407285c3029a052204ac1af11d2) (ReplayFast.packedGroup 6 0x31c3f48ab9051a0bb400988ed065d014e013806a8087005c07081a515fe16046b78af5082226fc6c18235029a05a45a4402b809e06841c1808c8037005c02780e1034a2bfc2c081a11a6a35bc17c8827192e04e44df8d83046a24340604017834a2bfc00d8017098e05ca00bc017034a2bfc050801b0b02010c266844d00b600cc0d0802b009e1b2402c8033034200ac02786c90ef20e04668805280b3178c150867710fe0dec1c08cd100a7069457f8581012603ca021caf71a72009a009c01300b1006e57b801b1a72009a00dc1a515fe102c57b840901ee23b400e80e1002e028402d804f156e006c2c0816502c234d46b78043192a04e42618d5f0ab2014c35e81cf03ca1c242e6838100c201a433b89350bc6360422683ad076210c2034c1a5035e005c5e18ea3034200ac0278e91033a3c1c762808d1c7e167c0ab8a650132301407e89f080872bdc06a81cf00b1004e0d28aff0b02004c03d401d803a2bda00bcea3002d009607081a515fe160466883790136097200bcaf715fa06bc0d085431ca600cc02786db0036003c0d28e9115fe0674783816502c234d40708d6f1d8a08f40e98a4d007234e4409831300860df464a802705be1fac68f80250272005c1c582eb0452128406384c30a3e034c034827d02c615642678d831d6601d40778b9d01f5016e00781a115ee12644de8afd0a8601bc0e98a4d06262b6c1be805b0fd501be57b8afd00ce26f424c81a100720c4c588406b9a722bda02cc1a515fe16d42274053897a069457f8af7123e1e040eb814e805700ac57b8afd04c22bd2015c0270055010e0d08af7047a00e40b6402b95ee34e200dc01b15ee34e200ec54315f9006e0d08af7001e0aac013823d00722bf42a18059003a2bdc0d08afd0a86009c1c58ad9124e16bc63e8039001e013c268887d156e0aac0018263034a2bfc2c0801a803b073c0d5401b8816026c17b802b0999003e57b8d39034a2bfc75181af15fa008c00e8495001e21bc005802101c23a440ce8f0702ca058469a80331ade3b145788c95004e268409c83450b5e0e2c71f84c3139601bc4578af51a3e0d8448384a102ae05ac07e89f10279003e57b8d3900d60e8c0078afd162e006c57b81af0342150c0108023009e069457f803315e2009c0c58ab700de2204096804306be23b420589891a062b1456487ff0586135440980530455010e0138af10036069457f858103422bdc0b984c709921334052809b0086135457a805311261b2a037c02315ee2bf42a18021004e16bc1f0406b95fa2bdc0d781a10a860084011804f034a2bfc2c0803300d62bdc69c406b804e09842d7838b15ea31f436486410ef223b41f08105025a230200dcaf70342074c11e818500e1003e0198021003a335c1268023009e06947488aff033a3c1c0b281611a6a2bdc0d780e11ade3b1424a808501222bd468f8afd1ca6019c0378afb1c7a154c4838ea302ae299400789a1192e04e425084c319b6314468c89f1180a02641a981490202360c08a801b0765003e0ce8f07035e3b14011801d092a00840b28085009e003c33c81a115ee2bf4033806f1c7a154c48381a51d222bfc0358ea302ae299457d88ed0816102407b89bd01c2394c0488d1f15e62bd412681611a6a35bc320868f021e023404c85e30ce6301414c89f1043e34643f4811680d7068400786b3137a069457f80850146013c33c8af715fa019c2a1858100d602dc0d7800f03421acc042804f15ee2bf4033806f15f6069457f80e101461604574803301222bd450286c9017e01ac23e80230042059471e8553120e29042a18e531a3e2bcc00e8495049a3a440ce8f0702c234d46b78ec50ef225c41c0836d0c0a031c1a687db16620ff4751812d00e60f740ab818f1b1229941da80b102961fa40c88c04817f26f43fa88eb10b102de53183a3021a2cc422385e28123021457e80e1034a2bfc05185810122102c204819281232bdc57e80670a8602140d28aff0b0202441d1810d166204b42d64091810a013c0078679035e068441f8af70d662bf4033806f15f6069457f80e1014616045748033140a2adc4de80230042059471e8553120e394c17a89dd003a12541268e91033a3c1c0b08d6f1d8a190448088eb02b207840c48d8303460e040a78ea302ae29940a58c0513e234646288cdb0986192c2088cc5125202fa042c00f15ee009c0428af504c22bf2042c1a10066013c3648ab7004e19e44de80210046069457f858115ee2bf42a185af0716019c6c083dd035a24d4200812d06f623b411e8381032e1332007c023003a12540198cd7034a3a440d7819d1e0e058469a80e11ade3b146568051098622cc66d800f004e021468f8d1d030220dc57e8e530fae2e740778f171d4603ea042c00f004e2bdc1308afc801f008c00e8495001e0212023c1a515ee03540234085835e2bdc0708d6f02c234d465680510986336c0198cd7049a0694748819d1e0e3b1457e8e5302ce019c0378e3d18a234640738a6511ba3a8c4f88c0518e20454084406f95fa069457f80a30042008c2c08af708f20d141c5808517ed003e05b8023003a125457b8f17097a14f457e806f001a003c0eb821280df067478381af1d8a069469a8cad00a205840708d6f02ce093474884c319b6394c3eb8e3d18a234640738a6515fa2bdc29e8aff0146))) (q (q (ReplayFast.packedGroup 6 0x2bc400d809300c2005c5d64007800e36bc57b8afd0a7600c40388af9061a009c43b802b001a01840e98505006201c457c802715fa08fc29e8043001a1394140807f00ed001e0048d6f01b600742618ec50646009c2a980a5000e394c5248afd0f9e22d466d8c51013a002c6a9401d802632b457b8125003a347a005c08101c5001e729800715ee00246b7803101b6325400e8d1f0576130c66d809900de3a440028a49060e04ca003cec5002632b4018802b0012009c64a8af1180a001c748803d004a016457e87d7047e002c1c587cf0ebe2a5c04a8af51a3e3a8c18487f1057a292401f885b1a660c4c03240079d8a3014018802715e2001c1318927006e20ec3df8af900e200b429e81d314861af43d18904805b360c7628013195a00240af8027192a34cc57e854f0ebe021c7838353020204541cf8aef1d463a9a003c0071b0a360c117830d15ee00c40388064800f3b146028027000e34cc29e802d035234cc00e8d1f001e1b0c5248ec5002632b40048d6f02be009c64a8af115fa1f3c7518cc91d4e02843488aef196a10ec539400795fa3b1460280071352003c3618a49001235bc0098cad004e325457887cf199202c43488cb518d61f9c2a7843b15de3a8c75340b1804e057c1ae8101022a0e7c3af8f06814b001468f801d15ed027601387cf010204ca002c013001e1b0c63f8004813314f4016802680cb074c29e802715fa0e2c067402d80362bf4521838b01da03a40e981db036d0076013826115f9001e0af8027000e0d740808115073e3c1c3af8afc800f003c3618a491d8a004c65680091ade009c64a800709be07d457e87d70f9e0df46648bbb11061a42003cc950942003c3618013195a00246b787e718d60194348800715f9004e57e8031003a01bc7488af700262be4013838b0f9e00b457b81d3013100b611781d313ae21840168f07014a3b144f0409995ee009c018801d00de00240098c951a6a04e41308d1f094204c47488e53005600340498af10f9e010c4de807b0a6e38fc5248cc90062007403780091ade036c191801313f2003c57c80371abe156464a8d350272009c57b82611a3e128409888371d22394c07780e710c23c1c0e28551063a151c0ae80991d463b14753849305fa2f0c570401d95fa02cc00480db002627e40078af9006e357c0588c4d0d8635bc00e800b192a34d457b823f157e0b9c68f84a10d6a042c1918559106e074c4eb8027071621840168f07013a3b144f0409d9e2e009c3e7815f013902ce0588c4d001235bc009801d0016325469a8af7047e2be455f82e71a3e128435a8037001e1b0c7298cca8163006c57b8afd004e1f3c1c5801315f208bc0e9803100b23a444eb8861005a3c1c0528ec513c1029600480db002627e40078af9006e357c64a8d3502722bdc0c382e71a3e12840988d6f001636bc35a810b0646156441b8031014a394c665402d80262be457b830b03a600b44db4095804e02542408136801b00342eb403d801a00f203fc00d00fd02be00681828157003406f40a9801a0742052c00d01e90286006818c813f00340aa409d801a072a04dc00d03a902560068198805300340144093801a032a048c00d028d023e0068140811b00343914085801a1daa03dc00d015d01d6006813480e700340544071801a1ca2037c00d05c901ae006812280d3003408d4061801a30a202dc00d022101660068a5880af003406c4053801a0332028c00d0185013e00688f2809700343a44047801a0252021c00d013900ce00685f48057003405d4025801a305a00ec00d0165006e00682cc802f00340554013804e004c1c58afc8027003457e8af70a8600c43948013047608e44278a4306ca041c008401395fa2bdc4098afd0a86276c4af801101da03a437e4011825604bc1eb400f801235bc64a800b001e347c15d827b1a6a1282007c00d001e0b340048d6f192a119c6c189bf1a6a04e2007c0091ade3254008800f00262d0c6c14013937e34d409c400f8022003c57b800d0062027404f858f05ca2bfc0138cad15e21a6c4de881f02a2004c00682e70626070c01880bb0bae027409f85c880272be40318afc802300246b78c951a3e0aec005827b1a6a1282007c00d001235bc0188c9515ee34d405a813919822eec4df8d851b061ca418e800b045e074c13d88c3023a047c0d483da801b2bdc00b80e11a6a35bc0088af715fa019c2a1800d00a6003c07081a515fe160411a831d011e3254009804b0335004e69a8139002e03846b78d1f0942002c13d40119b0626fc09c8d391929003657e800d195a005c0708d6f002626fc6c180531a6a2bdc0478261192a2bd468f84a102b500360d28aff035e014c0278af7137a19e40088af113422adc00688ed0816102400e8935116e03dc06e83b703c9003600b80e11ade004c4df8d83034a2bfc2c08119098e005c0708d6f002626fc6c1804f034a2bfc2c08235029a09f457b831d0232003402b854315f900360d0801701c235bc00989bf1b06069457f85810232132411a814d02d200cc006809b004a010c5a4801b02fe25140154011834a2bfc07080171ade004c4df8d83046a1604051804700a606940088aff15ee102c00e80f70d7a1c2406a4047829a05a40b8401380a6003c02781a515fe34d457b84110272014464a8cad002203540238d1f15e6) (ReplayFast.packedGroup 5 0xe2c03381b500d215dc00f8b050dc6002c0c588cb000601240cf89110792149c047400980020324580822f008602342c7806f15fe01ec006802b15fa150c1c58067036a0df42d7800b0316000c02e804901a608a40cf89110792123c24b8bf10591001e0008007009e2bf403380d50192002402a8aff0026003c1748000801f000457e80070012003c045802b0192015457f80a3009e019c0da8005001a023411785770b1e1b8c008843080272c0456a816f002216f411780010716146c1f786e30a86032418e8067036a00140ba8745014e0bcc00985cb06fa03440d38441002a0a9400b4015800204a403c80ff00290086000831d051e179c0288d0e803b00041a589c503d9005e02b8b3a802b125c0a24013801a01da008cafd0716008c010812d17ed003e000802b01922bf402a8aff0a860e2c0278067036a001400782f905ea0034046807b140a0184117858f16b6011c02b894508ae034c490400f8002032402780050052028c06a831d036a003c1c2819504621c2c629800a801f00040158afd0a860e2c02781b50b7a0034046807b140a08bc2bb806916b60314148818b0fe9002e57e85430716019c2d785cf1b02076402b400980022bf42a1838b01920c74033800515ea07b40f781210a4a013417a895302f22c041e8809107ca16bc28185cb010602b434480570206004409d40078002001457e8007001201540f6806f16010026000851701922c0403a80aa800f032400040058002006c0644001800a2bdc4f0800b000e00c4015800d00e202bc57c89290002002457e400b800a01f457a4007800a2bdc4f08af1104e2bf4013800515ee278401e8aff08d20e4c018802b001a2bc4249854300ce001c57c831d00fa0184055858f001200042018341008e022430080d3067a33f2004caf700260c7400289e1007a2bfc075845d0ff603dc2304007800a2bdc4f080710061001657b8027000a0e2c57e4005801600141b28afd12be02e4409400583a600547838afd0a86257c2848107000a0f1c1f04005804e1f3c0048d6f01b6002c6d78c95001e347c15d88b3000a130c66d8837000e3c5c762815f1ca6026a007c00b0626009c022800f017a0782007c00b0062010c02081b28017004c57b801b15fa00c40388af900723a8c0e9802b001a0184407831d00ce150c01e8e53004e1f3c0048d6f01b60c8c0058e3f13f222bc45a8e91001e00dc6af80fd01ce02ac2c78af10d4e21dc57f800700863b1452687eb007601dc0178499092a207c4f8806302ba146c4f58426800f2bf40038e3f0016010c0188027071614ec57b809903a60c4c02080ce8017010c018802b001a)) (q (ReplayFast.packedGroup 3 0x260198071160205ec4f18afc800f00040388b0100062bec0e9805b006a1b1c18983a7074a049a002c0050d721aec0198072800b2bd403e8033013e000c57d801b000a02a40258053160212dc1d18b1a800b01c40368afe8007000c57c800500e22c02002c87700062be4019817b0a362bf42a1850e800700040028aff08f2000a002c00100362bf402a81ed00de2c02001c00700022bf4064801d16020e2c2a18d6b01aa0d340028043005201bc046808515fe163c1a0822f0042000c000831d0032281c3988417032a08ca001c00905f600040648b01045e0014021808d00d6163c0378aff00f600340158afd0a86) (ReplayFast.packedGroup 2 0x1000626d457b400395ee00040018af905d2074c06b892c8007000c35d80330d7201ca001c001013e01c45808033036a006c04b8043000e00140018afb062600243fa849915fa150c02a806715fe2cec05181c705d2035c08984d90746114c40e870d00bd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000000040000000000004000800004000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000000040000000000004000800004000000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000000040000000000004000800004000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 86, 107, 122, 174, 206, 215, 219, 231, 234] 0x48008804000000040000000000004000800004000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
