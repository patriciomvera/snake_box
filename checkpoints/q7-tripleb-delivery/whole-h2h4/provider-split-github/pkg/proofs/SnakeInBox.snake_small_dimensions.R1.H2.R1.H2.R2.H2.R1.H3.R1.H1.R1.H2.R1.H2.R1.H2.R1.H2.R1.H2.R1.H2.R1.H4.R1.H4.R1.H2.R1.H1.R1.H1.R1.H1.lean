import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb956b236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2744688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3ac5686d)) (.fork (leaf 0xf21d432855) (leaf 0x142854))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd8daa248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba15426845)) (.fork (leaf 0x1c629451883) (leaf 0x15787e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x130830)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43d875) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe5dc4250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c678c7)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11762726c)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61b43584b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x114a27)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdf5b736c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11161b434)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106605262)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x18628c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x12a8a4)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11ee36270)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea394628a5)) (.fork (leaf 0x1d21c434865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x11d80a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x85)) (.fork (leaf 0x15a2744680d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf7de825a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ea1d432835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x134838)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcd593242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1035ff3fc)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2022043f861) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x129822)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11ae2e26e)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x16625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfe5f525e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe25bd24e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac568ab)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x114621440)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1bc2782f) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd55a3246)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844e899) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f63cc758db)) (.fork (leaf 0x15623445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12b8a6)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd219c32829) (leaf 0x128649276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbc5712e0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023e470881)) (.fork (leaf 0x15a2744888d) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf5de4258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3946686d)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1da1b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1025fd3f8)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe6dc638a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de3ac678cb)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x118e2a26c)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfcdf225c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0x102145) (leaf 0xe05b9370)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3544e895)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11361f26a)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123816)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee5d5254)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb355f2bc)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x1398c2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21a432849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc05792f0)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5602c)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x104177) (leaf 0x145683286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12681c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x110619430)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d638c6586b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcf597242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1318b2)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x138840)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758730c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xff5f73ec)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe3dc037e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x115623444)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021c437851) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124818)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822844e821) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15626c45883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11b806)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x124e42274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21a433865) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba56d236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x19a2b44688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf4de2258)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1942a845)) (.fork (leaf 0x16629c51883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x101dfc260)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021f43685d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe65c5388)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1a233c668cb)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x117e2826c)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1d61bc35863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x6b056)) (.fork (leaf 0x16224446889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdfdb836e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e88d)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x111e1c436)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd259d338)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x107607262)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xed5d3254)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb255d2b8)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11fe38270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea39452865)) (.fork (leaf 0xf21a432829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xbf57723a)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x87)) (.fork (leaf 0x19a2b44680d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf8dea25a)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc33837) (leaf 0x143856))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdcdb2362)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10fe18268)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xce595242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x103e003fe)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x20220438861) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe95cb252)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63cc6d8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11be3026e)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc6d8623e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a62cc49883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe2dbe37a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1722dc5a8b3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x114e22442)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x108a0f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x13623c45883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf0dda256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13a844)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d21c434867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbd5732e4)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x20238460881)) (.fork (leaf 0x19a2b44888d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12d8aa)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xea1942a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb035e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615266)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63b47586b)) (.fork (leaf 0xe21b42682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x121812)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22644b889) (leaf 0x151872))) (.fork (.fork (leaf 0xb215422815) (leaf 0x102dfe3fa)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe7dc8250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b235c6a8d3)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1378be)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d61ec35863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc4d82302)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12f82e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394568a5)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x113e2043e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd45a1246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1922a444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xeedd63aa)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4561234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5b036)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdedb624c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x110e1a432)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10716d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x122894)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x105e04262)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeb5cf252)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11de34270)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xe21b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744c895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xffdf83ee)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x102a03) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb214424809) (leaf 0x128820)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba354668c5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1368bc)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021c428831) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd7da8248)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x14e29451883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb8569236)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x125643484)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd95ab248)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19426845)) (.fork (leaf 0x15629c51883) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10ce12422)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23a473869)) (.fork (leaf 0xda1ac3282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x1aa2744a815) (leaf 0x150870))) (.fork (.fork (leaf 0x101153) (leaf 0x1308b0)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11762744c)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61b43582b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdfdb824c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2b44e88d)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x111e1c268)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x106e06262)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xecdd2254)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f637270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea39462865)) (.fork (leaf 0xf21a432849) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11d88a)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7)) (.fork (leaf 0x19a2744680d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf85e925a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc33837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1348b8)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac658ab)) (.fork (leaf 0xda1942682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22844c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e00260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2022043f841) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11b62f26e)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d61ec3584b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc658523e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16626c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfedf625e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3583b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe2dbe24e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63ac5d8ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x114e2226a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19623445883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf05d9256)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb5d64234)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12363f272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3a472865)) (.fork (leaf 0x1d21a433865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbcd722e2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c470881)) (.fork (leaf 0x19a2744888d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12d82a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdbdb024a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xba16c2684b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xcbd9031e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe75c738c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac6d8cb)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13783e)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d61bc3582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc4581300)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfcdf23e2)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe0dba24c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c5b897)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x10815d) (leaf 0x113e2026a)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x123896)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19226444809) (leaf 0x149862))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xee5d53a8)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11a804)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5702e)) (.fork (leaf 0x11318f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43b869) (leaf 0x145683504))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12689c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110e1a268)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d638c5586b)) (.fork (leaf 0x10316d) (leaf 0x140850))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x122814)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105603262)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x18622c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc738e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1388c0)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c72869)) (.fork (leaf 0xe21b435865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc7d8830e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb615429843) (leaf 0xffdf825e)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63cc5d8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13683c)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021c436869) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x124898)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e821) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10ea1b)) (.fork (leaf 0x19626c45883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x125643274)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xd219c32849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbbd702de)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023f470881)) (.fork (leaf 0x19a2344580d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf55e3258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde19c27847)) (.fork (leaf 0x1662ac51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c54869)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1025fd260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe6dc6250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11862926c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x72064)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfc5f13e0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xe05b924c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3345688d)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1358ba)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd2d9e33a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1328b4)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19224444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xeddd4254)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x139842)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21e434865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbfd782ee)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4e01c)) (.fork (leaf 0x19e2444788b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf95eb25a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x144e82286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdd5b324a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x110619268)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xea1541a815)) (.fork (leaf 0x1b62744d893) (leaf 0x152874))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x131832)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x12622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xea19431845) (leaf 0x11c63126e)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc758723e)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f725e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1458da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe35bf24e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021c437869) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd65a5348)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227448821) (leaf 0x185703604))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10ae0e264)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15623c45883) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf15db256)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13a8c4)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 10 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d21e434867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf75e725a)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10e1ed)) (.fork (leaf 0x1ea1d432855) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b124a)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10e615428)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x121892)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff260)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc838e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11a62d26e)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x16625449883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12f8ae)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12789e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b8a7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11462126a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd4da2246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x11e23445883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12b826)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61b435863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b839) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdf5b724c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11161b268)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63ac5586b)) (.fork (leaf 0xe21bc3582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d893) (leaf 0x153876))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04406)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x18624c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a824)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb0d5a2b2)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e635270)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1b435865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744c895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1005f93f0)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x104a07) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1288a0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3946a8c5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x116e2626c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x20230440841)) (.fork (leaf 0x16629451883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10c611266)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2444688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb8d6a236)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x125e44274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cac49a4179923e05e4197822903ea1be21d8c3e1130a0f8a1d6c1f504510eae492878313a61df2108c21104510ea619882be874b247430188db0c350e763ac8224871f12ec49487f510d10e263018928870f09942544121824216744934097812e24742a4892486f709c41234377879e0afc49443759232198c2e3836d9232143c43e85d286cb249c1ee83e5010a101c11341f18ef607c43c04363923a237430d43538bbe1794193434b846e16442e18588869306fc1234345924a23643a0877a8337066c48d43438c720cba1a0c8c711960d42198c7fd0ffe0892197c72d0e4e08a2196c925067e1dec195c8d912510ca62b58916864f1e2c3c78228864b15bc48b40e5812a07da071c0e301ca089a191c8d912490c8639f874304490c7e48e820112d207f218ec095123a2374492431b876e24943c5878486331c7c4904317867a0cec1104315859a0ae2189cd891b310ace1598bf286230acc5f8430f85662fba186c2b317d90c2e1598bea84eb09d4584430984ea2c1a183c27516090c1613a8b02860709d45804287850e2bea180c28715f10bb61438af685d70a1c57a42e9850e2bca146c28d15b90b961468ada85b70a3456c42d9851a2b5a16bc28d15a90b560058acc854f0a9c54142c9854e2a02163c2a714fd0b161538a7c85070a0c53142898512294a161c28914a10a2e1458a4484ff0a2c521427b946a09ec13f8a26858309ec51142a385461a7c49342bf91b20af6357882885771d0449242b987220dfa15bc695106e1b0215acc05180e1ac449242b397ce00045f44197832e246a158c0d5008e036a157c80110060892156c8f110c1013e48f82f5009e0bf2155c9190bb2268c2eb42a994b62974046c543011a248a146cad1046e2b4a143caef15e204d648d81350b4e2472142cadf12c22b82140cb0b161a09f60b4891a84eb2bf41268afe84d72afc55e8a9912b62a6a005c00b155e2aea005c2a905560a9c542829114ee0a34533828914b20a1c13a827d05020a14135800b1b2e36544f4400b801627da135c26b14090a161428a0e85030a0450e427d84fa28b213ac27514790a1e1438a4a85572a1c54b42a9854e0a441418aab155a2a6454d8a8715262a0c53a8a6314b6255452e427b84f628441188a1284f709ec50a42a794f2091453d429185060a34532428385220a9c141827f04f628dc51c8a31144a289c5108a150212284a153c28b148d0a461448a54851b0a34145828714910a361448a56851728fc0018a40851329341198a4e850f09d41418a3a84eb09f413a8a2a84fb0a0413e8a1a85030a141408a0c850b0a141438d951b26279a143c00b13e90a161358a02850709d413f8a2884eb09f413a8a1884fb0a0413e8a0a85030a041418d931b222792141c00b13e50a061358a0084ff09d413d8a1684eb09f413a8a0884fb09f413f8d911b1e278a13fc00b13e109f613589fe84f709d4503827b04fa36346c589de84fb002c4f6427b84d627ea13ac27504f6363c6c689e084f7002c4f7427593fa09ae48989f88017243c4f540098012268400542698012267c005426580122674005425d8012266c0054259801226540054007801225fc0054005800a2514003424d800a250c0034245800a25040034003800a24fc0034001800224f40014237800224ec0014233800224e40014231800224dc0014229922a244449842279226243c4974225922224544964221921e244c49542139146002a108c6bf000d083e35e800684171aec00342058d72001a0fac6b7000d07ce35a800683e31acc00341ef8d0e000a0e9c6850005073e2dd8006837316e400341b58b6a001a0d8c5b3000d06be2d78006834716b400341958b0a000a0c9c5830005063e2c0800282f715f400141798aa6001a0bbc551000d05c62a7800682bf153400341598a96001a0a4c5350005051e2998002828b14c400141438a5a001a0a0c52b000d04fe2938006827b1494003413b8a46001a09cc521000d04de28f8006824b1474003412389f2000a087c4f7000504362788002821313bc0014107800e13b40024105800e13ac0024103800e139c0024101800e139400240f1800e138c00240ef8006138400040e98006137c00040e18006137400040d78006136c00040cf8006136400040cd8006135c00040cb8012135400540c58012134c00540c38012134400540c18992002205dc4c5001102e62608008816f129c00440b589460022059c47d001102c623c8008815f0f0c00440ab85820012054c2bf0009029e15e8004814b0aec00240a385660012050c28d0001027e1458000813b0a24000409b8506000204cc27d0011023e0a48004810b050c0024079827e001203ac13b000901ce084800080e302ac002406f81520012036c0a7000901ae052800480d3028c002406781420012032c09f0009018e04e800480c3026c002405f8132001202ec0750001016e039800080b301bc000405780d20012029c067000901460328004809f018c002404b80c20012024c05f0009011e02c80048087015c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd3c491435586aa248a1acc35912450d5e1ab89228b5b09342df45ab846601da05ec0bd122d0bd617a891e805308c4014419d833a246a179c2f3123d0f961f2892687b70f6c49343e187c2249a1efc3df124d0f8e1f1892688ff09340a5425d84ba11fa0ccc1991235061e0c389188b53060448c417d82fa24622d3c183123106160c289188b1308dc2c441fb83f624720fcc1f9123907fe0ff891c8b3b0bf448f42fb85f6247a17bc2f7123d166640e89268b2b176448c458d8ba624622c3c6fb123d161613488fe8b071bfc48f45818f0224922bfc77b124915f645589288adf22bc494456d8012240a29bc8a7125114564588928899f22b449442db915224a2163c2330a6d00ee00484ce807300ec01c891f0a2a2462145c2db058e2b1c1358ac9155e2acc54f8a8705150b1e55782c68ad706fc13782488ac7329424b8ca682ff05fc48c45539252236c30184d88aa317ac1934345924a1abc1a2454f879a08822a6c869138e2182290c52114650b1e1638ab687eb0fd46ae454b87ea356a154c2a914bd13ee27d8a6c8a931bf448f4543838e13da2a0c1e912c607b229ecd39113234ea047c11b011e07aa27bc233067a13da29acb910c522e4a299cca50f22329a298cbcd04ee2f2a297cb9f17422e445c98b8512fa2df2296cc5b0e5e317217cc2f9123d14ae14f89228a5321dc277419f833e246a293c8bf117224d2292c927118e232c491829f07b9148e1c1898b06f913f6493829f091a0f721b0c78d0f1224d216ac9270536101c1f04291915a1d04491428d8b861724112428784aa08fa142c3610f22248a141c5cb0b9a0892090c23109f9047e08f8121123109d649384050761027e039809f0441002e142852304ea0a1c1448aed051a002c5438283151e0b541358aa280170b541358291154e2ae40058ace8a470a0458b428596562ca42918b19050a2c6a291c28915d20c0418482e585022c52144c2e50a460b1c55c828905222aa2291cacb058e2abc55b42c785122a94543828b84f62a2a144c27b05062a4213dc2c70a461494144828b0a4209ea292c2a914c1148e27d8a6e8a4328bc02a8a308a3f2f640038bda8a3b304c0028c148a37308428d8c2105a2308a28dc91f12421b2c61143b799a60edc66a44cd8a3613344938d31111234ba28dc91f0a3613344938d2f111634c228dc9191a5e115c69844cd9a5e115469843f587ea35642668d5687eb249c1fa8928859335e41348d7a854f36040048d8285230a0c54a82a709f60a4453942838592146c15482828a3713ec53842a994b60aa448b808b14b907de0fb891c8a33249c1e283648337246c0d480450335087e5c8821f172514261ce88a689f729a404b8a6a89f32af455f85770ae608a227bc08100ed13d649488af11621d641de44f38452091411344f19252230c2fa88ae89df21a44e4886289db211441944119a2e104468c44eb8fd613a643b886689cf1b1c43a8866866f0cdc397891e89cb1b74371837e89c3248c27089cf0ee1138e26f863b03e913863b4892289bf18f431f832e89bb0ce4199822689b7247c22b804e89b324a445389cf115d0806100891c89af133449344d5925223643fa88a689a71fb43f7822489a3175448c44cd918a24a205fc1c103860882042c91f05fa013c49383e507ba02a4042403381c600cc05f44cb91821f9c4584085810a089a051c0a3044d13262b68916898b038c1138033018d130e0e1807689831b6c370822480ab015448d44bf924e110c1e583dc897b249c1e383df0973101c204822689671dac49142119032249a0fec9250f0a08443bd407583ee07f403a84ad8412089a254c87d10ee2204493829f05e9129e04480bc894b345c41d8d188947079c4a981ea88ab115443f891e8943249c204811907c5127e06f849d84520014071449b8af215ec49a44998bce17b449a439d8eb60e721facd571ab20fd44648922892f1e743cc8228891f1b3c4008862890312341a843d3912e0f4a23ec83d108224d223dc3b3114d11e63bf892488ef1fe43fb822488eb0cbc37e4473968e2d72236cb91041a2e4a013c0270092009423644718ee6248a236c461123505e63c289ab0f05034648b80d102f21592234c4171265119e48d81a112ce066a230c27101bd11762c9858888b7350c12e8d4488b325ec11f421182be084221fcd171a3221144238228887b256406c443b915626ec45844358702264c1be443398fe324212cccdf04b23382210cd630841009e48d80270092009413880d884cb09946b6442184ca35aa207c40f12450fee46a88cf12690f9e120897904790a9648c866307cd06e615281b887cf171c0da41b98d3a249a0dac9190baa06d42e9417783722462068c17701a208a20d1c1a31231073e46c83e68373073c0dc85d0875b1f4c3e0837e81a3247c1d6820b0df1009e4948921124a03440258027004a0fea207c355130a0d5a1d6c1770759103643389dd10c90fee48d81a1033604d44b3889d07710fe668b840b1a310fd66ab848f1ab10f9e357877a87ab247c37d89c50df109966b382651ad106be3aa82ae8347068c0d785d087a721f436383ba879f182c304822487870cc445343b38eaa0eca1e0c8ed12050efe48f872b11061bf21dec6070c0a08921ddc8f50fea21aa1dcc7f5057d0ece3a982248343068448d41f58e52)) (q (ReplayFast.packedGroup 6 0x11ac01d470184e2035237fcc9d195d1bf65fa82a117ed1bee13886f982ce08f2105c921124a1a8c2df820b0b691bae35e83270b011af649289ab0a8a1af22cac39506fd04f62c6813d0b291ba6438887b12691b8e14688628daf34046878d1c8da71abc44b85b48d9b0a1411346c1880624ca35fcb6f1709143648f850d0c4f21f42a489bd0b05176631385450bb11af6492832704521a8c2df46bb8a720b1a35cc39507051ade11e896d0485050e28685490286134226bc27101b5124624884d68cbf197c34e865685430a8c15089228bb7168c2ed46b590020abc14181208d6724642d4895f030d1ac628181208d3f09b4124469d8b8a1704112469b8a0a048234ac3c9078e0882253c02b094d1a3e17b898305f511762e0845c8b3308a419786a50b6908162cc820504211a2632f85c70cad023604689168d0f24640d4803503011a162e3887710d9153e1e5854e894f245c12f84a68d07249c08e8453053e13f44cb83da8b770a4c2dd46818232061233fc91f005e19da33ec91908a604740bec17d12d605fa33dc1a50352089a33cc08906a119de48f829f08a60bd2332c87d09dd19761368255029e092232dc919006a06a42d345298b8e14a21d3c3a70f96248a329c2dd05be088230bc7f10fe60892309c7f10c1f1aa42ea460d8c1a1efc1d189228c1b1f0c48f42a385461a6c48f430d99de332c18645f7995232e22f6cc85192d17a66308c768bcb30d4625451f986a314228dc51f0a3514c65cb8baa8a432e5c5d8451d86062e02288cb6b170113ce5b58b8685d30ba45ae428185022ce2266cb1f16710c2e1408b3285d72c7c59942c38586183c64342c38586183463c42c3858614c463142c3856a147462642b5856a0b0c175830b17f90ad615a8c368587133416185f71785133622d85ed1759116e19985e917310cce18185e517050c0e181852116d90c0e174851116bd0ba616b830316910b5e14082e916690a0616b8281164100ce00e801b0066245a03bc23300fe073403b431386721cc4399833309e509ee13d8616855309ec55982a9099a2b1216bc27b05ae0c4c55a43f588b60fd227dc4fb0c25193e6898d228c93345469046419a26348231fccf51a0d18f667a8d048c77330c1884639994232d231bcca3196518ce6508cb28c5f31fc649462d98ae31b2315cc5918dd18a61838c4085672edc159462397720aca310cb8f1745187e5c68ba28c3b2e3c5d2461b96ca2dda005c00b16a918660058b528c2f2acc16b427b8c2e09ec546461795122a82153cd71054d0c266b782a6860335c46ba42e59ade35d2144c28916790b061448b3a80170a240058b3e85170b0459142898c2e0b94184830105160a24575461785822c9a30ac2c116490a9e6b982a684cb359413243f59aaa0fd2309cd5307e9152e6a8854a8c23353c2a5445b9a5a116a27dcd2b08b5130e69484fa876f349c261431199a20c42187cccf061d09666668259076e336212cc25919c9183e63a860d98be14c6624851d856a30ca183cc03060d0c16600830485db2ffc176451b97f60baa15ac30b0a3614745fc82b51811147628e8c168a37146c61242b397920aca16ccbc705b10b165e282c48a3f2f04161430b8bee0c2c28f8bbf0a622f3a28fc51f17b917de5d485ed972a17a65bf85e596d214865ad8511968a0c0e59882e985022c7216bcac305510a06266828106060ba45718ac105ad0a061408b0e899b2ac4189ca89153909fe510827e8593287c13f42a786260a9c1648d7e854f0a9c6c34313862613341648d7c899b0a9c6c2445b88b635042668d3688b7116c6a544fb89f634fc2668d3489f7116c6a444c3898634f42668d328987116c6a3431186220edc66e431184b233a2187c30f076e336a187c25919cd0c3618683b719ad0c3612c8ce2860f0c1c18682b518210c3628e8c1e860f146c6164305860a0c1c15a8c0e860f147460e43058a3630aa176c2ed060a0ad460643058a3a306a176c51b18510bae17582ed056a302a176c51d18310bae28d8c2685670acc175853117ad0bae28f8be485b30c4416c853117a90b6628f8be2858b0c3c162853117a50b1628f8be085870c34161853117a10b0e28f8bde85830b04183828b15ce0bb2160c28116250aa6154830505d60b6457242a985022c4213fc2c509f60aa4161827f058214821cdc5110072245a17eccc90736331a147c9210fbe2492051c001123e0bf402780a3051d127e04b8545093d0a46248848d052101d603a891c825b08cc04a84c2821708dc0b1812d0215177e127811d03d513b635284ec8bbb08cc04a80768a4b230c292445d846e1172265c4cb125115a60008295078e0a3a1e0c7d90fbe0e12097c23702c204bc085400980120f021bbc3c506ed0e3e25b838e869309441a442b7800a0ada21ec9170ad226a41924183847e25bc121414b849a102409481a50232052a0c0c919030225740c140dd887a03720f8c1f112490ec61d88926815b091405645db8c4624722ecc6211239001e00386808baf176c48c435186a2248a2eac0010d11131e38c892084d309a426345678ace245a2b2c565122d174e2b489168ba31e0c49245cf8efa24922dfc785124916f63b689228b77000414745b98ede248a2dbc701123d16d639189208b671c6c49045b18e3a24821eec3dd124d16be11b810a869f) (ReplayFast.packedGroup 6 0x21262608920908b088c1bf484184a6092c499483b907624a241ec7eb1182145241dc741118e17d43b54839924a1d0446e85809063143c1cd82f4905f1d0449447d3923214043e947138e2620b63fa892890571fd444b82be904f1894494463d84de0c7a27fc4ff024117c602684608697038406785f106950bf617e863c8edb05443b647f9866a1fe4499436786ce2494299892280bf017c03181e8904b1f9444b86848f9732ac12cc7cb19760962411cb4109322d0a0decb41037a2d0a410c06b00e207a240fc06700da07a203ac0210032247413780748993245c19489a3099115465a08b430e5e15421b3cca506ce329a076cabf01da2af23fccc5b066e317219acc5d18b60cd42fbc9210a5a247a19bc33712410b262fb82c88ea312946858cf919f91aee2e587f910c117ce363875910d5061e48c8187129606122b9c7b90eb503ae0758573122d155e2f985470d750af644b82bc8a73155c29c85f30ea11b2e0ab815b04410b4616889210d96247a40ec0a7044d01a60f2806903d5206e48e8b7b0a6a2e145cd47979232143c3cb46d789861f1436b48198352062240bc8dd123912b610384ac8ea31d442a382c6901700b44054815805a0bd2297cba10a5e2dec5c2481391b2132a405c029044111a6280812085530aa431a82288823345c68c841108d11fbe48c82550b510bde48f82f913020bda1c3c7ef070d1fa620c8227108a1fa2404c7c51a011ffe04b857e8fe718343dd83548543180c46e88b283730a840dc891e811b248c1d0808906a9022e045808c8fe317ec46388b28fdf1e4449247e9800608a2356c91f124e0a7c04241fb8d5a17520cfc91d03fe25640fd419d923606744a6819e8223044412f81e48fc721f443645a78fce2364459405180a201242d340d981b2018406a47e1988a24846328c670a5a30c42f247df91b614da3edc8c306820a7c49347d5923e0a642ce47d39232166c43b858c8fa30a6c1ed463b80da019c0f1461582b605fa1e1c92911b60f0a2dec3170b2914f6126822888e30a8448f430d83721dc42ea428b924611c42de427f84fe2cbc48d891916361cb41458b3716950bf617e863a85930b2417e830c876f14f41db425985fa096228dc27f0c290ad61d3851a807309fc1d38039056a3142176c3a705d9116e13f803908b62ec2182c3a7060918a61d386288f9f09fc1454281807209fc140428984fe0a22161c039074e09fc1618c968a3b09fc01c851c866709fc01c8332861700e413f830a8f9b00e413f845b17550ba613f803905d10b5e13f803905ad09ae13f803904d50c0e13f803906062e1a30dc00b0c3513ee29e84fa87eb14f41fa44c38a7a130a31fc2c90c7d18f6164863c861f0bf4187431185fa331418847cb859233c23e2c2c919e516162aa855904490a8e3e8858483730a8c0dc89228b5f15542ac82ae826304c42d747c384de0d22211c42308aa10323dfc17f009606123dcc16102ca08823d9c927044e12e414d83de82db05b40b782208f5f11b45cf47198d561c6239dc8c10e751eb60cc8971034119f648c803704be19f2189cc5b0626317205ec917073200b405e468f923e00b434747ab972208745c947a7897623cc0c147a585960b3c11047a392460224246834e8f4324a430188dd0a6d1e7e2a284788f3709440c1428782ae0a1a3ccc923072a103a350c4b7062907f649282290d4207f23cbc66b0b191e5613782428f0b00e413f8b2f05d11e0e3f588f10a291e0612f80bc8eff1b7c3bec7d90f6d1dee041820903d91de608e8778890f12342434779806e114c0c44775850621823b8c6c30d920892371c87d0dc51c4e25d84d88e1f1b1c433461990ea21aa160c28f0fb210d2005c27f0c320b0459686fd0ee2002a160c2c100151bf63968b18859333ac3fd8cec84ff2b7c08f8ae0807300e413f839b059100e648c86fd04fe00e448b851305911bf648f82c9007a09fa1d3c70f12461bf4389891e85fb3324663877305fa0e9c48f47738746245a3b8c28b05111c5613887148d03069434044a7922e129c38b476f91b61fd4459446f88de118c435434b844a11dc2d2834a8bb3176448e476d805600a23b5c92911ba1892238c9a908e10106013804100511da623184388177249c1ef83dd01761b023b1c6af10691d860b3875b84e20f9a3acc8890e9b115449341f38a9207cc2c343a38e9a1f4c1d1891e8e9b1f3c4914141805e00a209fc141027e15922edc5db12391cee3f3857c8bb7236c2ed4077812a01da37cc26d0df1002646b800882bf15fc10585bf02be08a239ccd1d1a3e0fe46848d0a8e430b3c16581ca86730ce4179448781121c820ddcb4103762d0a154cb910c622e4a13dc48704d109ae13d826b05511cde16782cb0e2d00e6164803904fd1cd661c8c4e8e5f2d042f18b428e5b2d040d68b428da71b4c490472b99fa342a391cb6716dd1c8608e81e48a1b1cb4286471f84e2090238ec8010e3118d65c88635172503f607e82268e3704741f140099136002238cc68b0ba9072e0e581cd04411c5e0e281c7044116c649085b113820c6238ac255029e0902389cbf503722fda375c6eb12491c4614b8220874f331c1d38cc88e1f2fd41518bf68e1b09cc360c4050d811c2e2df815f0afd162e2c585888c4b133c4ee857c8bb7247431285da8e071624112427384e6))) (q (q (ReplayFast.packedGroup 6 0x20cc37d88f30b8e0ca4138892707c2105c42f8785023e0db448f838d1082092242fc8d90a290f861f089268d5b0e44356432991e60ca446086db0dc2217a3cfc8f10dba1df2300c9250f1e1e7a163c601058d0ca63f28684807f24a401f8741124904ee09d8328807f00fc493892911de109c215893d11821dac492493d8392180c127823e871b0ebc1c6838091df23bc48e42c78a8e0b1a348c3a30f7a0e02307c6910c1d24ee43a86c710d924ae39e892a84332e4410c8b9289ff145c14184ff0449096e47182bc807f096c20e84251252240c15d803e920f0914114412b825611fa01fc1c9037e00fc48e4903823a1e1212dc25b0856109c127823e8ccf19b43338934908717d446d8826807f1dac4924027804e00fa41fc83f108624d22d9c5b30449142e2858228815b1f6405647318e6208a2024cabd01da012411346118c221082441c4c10c251e1624888c107b9096e494825b0e8224923a2c903150e1e122f4c7450bd100e64818a87110600e222dca871206116a317c7450c5d10ce3a2843285032a1c14042c38e8a2a1c48188830585147654389030a390cce543890306650c2e543830a8f9b2a1c48187cc85d32a1c48182e885af2a1c16b426b950e09aa239c90308e50c0e4818a870605186e481861a8017240c0058b6516f1099648382648843241c21049398e8a31ea49bc90316c524c64818b6089971d1463e425b899624920d3c25b034e0612265c92911e60474212841d0fea236428a84cb09220f72497c8f30c12182c260892d850621b2495c6dd125516ce23b85a5105104fe09f85b289c71abc419434389c60d0c0fa403f807e00a2017c02f114d24ae3de88f90aba1df248ac46d16f5244e5ce8b670a21244646080891245085610a89328a431484162490f8fea154a486c60910062212485c45302fd242608a889c80a701bc029881c85e7247c22982f2920f24946af88e51ac11d16638890718e224943a28c72920f248c19f8c72843b24a447987f50add086610e8219044d24160aa891a92072d5c0e48b588f5f24745be8b890f5d24061cc837e87c30f944b183e091ff12ec28a46d7995e1b5a47ec8091a1d1b6636c86df044920561d08814873714c415a403d873600f448c48fb853e167247ac29f07b523be25b856a87070e144c78382909321242d8410b822a042a474c4ad0401233654388cc91332dc45c2889891cf099c62946d7861e1b5a38dc92708861c6a470c395070505260a4814508f1235e36786d50449235608d81e6919b2abc13542f9823e047410840498092014c17c463f924e0a6c16a896307c918561c6863e80572464015861489bb316c26e8c5c91970b145cd8bae8a7b316c29e8c5c916322c429b48c984de23160df82468c47249c08c840907b501ae1a8806b06b10b1644182c4856b220c15a42d991060b621d8c8830c450ace44182b28227249c246811d07b6265c1ee4051924e24641d8822102260142458c9b70a290ec6493822102260ec2457c4910a29115e3ac8457123d0ec6493869509720ec2456c3a1124522ae3fa889710d522a6136823c914f013401448a3849e1a7a450c929118e1d042be41e5823a093c38b808103c9227e49488f70e9e14da391c927023610241f1452f973e14bc29a8722913b12340f245cf924a238c2a385ce8bd72d042f58b428f172494351878b02f11cce62d873318b922662368b9a889311243ac891e9123345c68c88471101169e46085a6911f001411441eb840e07aa446c1eb03ce098c04585668ce3248c3c5867080eb024c03a4889849e24620cfc91d040e04ac0cf45ff8bfa17fc112408f80d2023c11348878b4a16223b7c5f50edd221649486970a6d15d6248856e88af115422b892710ee246221fc5710aea10fa441cbbd04c62eea144c289165e2cda440cd170fd2346243fc897124121ee2ac86b08e07185c381456b849e05742b54873892223041aa486f853a0f6a3f9c7bb0c1a1fcc0528350835706ac0d3893290bf1fac1e788b2858f14ec16345cf924a15fc4e685ce815b0a3c1be405f903e208402f80ac90bb21ac4d888608f8b12dc0b3824888b3247c1c8829f009d090622c82408d3f06fc34f47578112079234bc757124919c634b828a8c7f0e5c499462184a208fa0f6c1eb12ae07b230ecb9104322e4a2eac92306ae255c1ac43a78c4218745c88b9317122df44be8b7a82e3174c0b88566862324a416d89b90a2904be08a812e85db0c441d342c5858a0bb2144c28916a10e9e3e2863e860f1f146814305860a0e9c1838c428b330c1461f4267860a30f2131c2631232099c338891688e31664490430d81de2004260830d08e2175242dc92903921f7a3c1c2510e2e090a3c0c4b704a2059c34f46799246123433c408d89220232340c68112311de63c189288a0f097c3bc45058a06245c28285070f02246238cc6c30e311c76367871c90b3110422984551232171c27746138ea6184a1a5c0ef06951db6026876c8a7b1cc426e87330a791fa620d87e88f5b1eb448d40098fba002242bc1c904fa192c11e44cd8a361332312c625125118f631e891c90ab09bc48e46e78bfe17f4372c6e70dca0892429c8d90a2907ce43e81f290a30a3c3ec8382889f113c2258932909f2374267484d918224a20bcc17912491cee494874111b21cea187ccbf061d) (ReplayFast.packedGroup 6 0x1f7e49486030fbd2606301853686eb047c1ba4915925223c43a784d4913f24a446c889e8f2b071c3cd46b783921e6a345c1cb11511146229868b123d09ee228827a8d5312bc25a89328d171b1c22a84431155148613781cb0d6d11ce12881bf0f290b16466851b166e253c17584730d522d9c19982c5122a14822b2c9170f92143c2b2458d823610241ef442b855e10aa2c3c6c50bb9155637484c1112e21b20f7c4a300bd063e48f87c90a1e063c34581ee831f1554331869d0b0a063c2c641ef83de161a3ddc92906622602190c3210f75262e198888693132364492445d84ee117218ec31d03ed261e2198632930b1cbc2f582288287050c48f45ad8bc616b22f3c5e70339017e256805f044d24be44b892e9303236426c410b844202fc085484f9252180c427496782ce12dc21c492d8366089a072c27901c920f61a985d68423249c07fc8770fd6084207dc0fb01fe089a409c9290e82204a2c4c83d125105ae438886c82c705ac0b1445d826a065a10dc58908ba047c1f142178436085c11345e18bc20d82412c6fd129d1ff647c87fc80bf020c02f47fd8dba20922d0c33103f5128e10384a28b1716842c5416382c60882251c11b09450a863f582a08e331b1c43a87e512591c0e479892885b31ff438c40f597360b62079cabf157a03cc07a44138ff6218207ac0ed082603d22cfc26712cd163e2cf858f0e0525fe38b87c492fb24a430188db04390fd636383f492f70e6c29a862e92f3115c10849778a5a30c242bc27110ad1fbe3f7891892eb247c3e4850307a91c4e46d871292730c5c49c432991820ca2153c2a900060862132c265054d25c62c089c108f103d607a8abe92c714844b182c4918b09b4462481b8b32314a271cabf09362af2184c8d909c50b961728308896714ec25947ed90361ef2300c9c10c01183e3f6860e92db09ac175496798a62556634893092730e441bf49378736147a354cb6716de13cc4aa451d8d5214721dbcd1b076d18be5b38333073624540a844ff89220a2a163c555058d087e3c8835a842b2e445c9821f04290ec62ac80cd09fd079600a800d03c904be1e481c5025d0c161d8830485670acc1824629876218a2180c2b30c510996132830085cb099417244cb899618ba498c4cb19190a26144893685b32ed416c490d969a24c2336c66d125121e643c8928816317ec05840fd912e03f2421c8431251183e39f860e90ab24344944815902a247a0d3c1a7123115ae25b856a861b03a41864781878a054c22187688e3b06fc3c0451d8e921c7205cc0b910a90ad628e82b48daf327436b47bb88ee24e22eec7bb0ef901f603e85dc907f20fc68c4965995e325464e48a38b621b4c02a828f01a900be167802e825b020409647cd8b4a096a19cc035067110560a788a282a31f3415a402f82a200ba209c4150826089a4a3c9471a2d22665cd8520817302e444c445b992a3262162c45b0589231612788c492bf043c112493991ae0db4112453188e613ca28ec51d08da14c243cc8eb117a1452336c5ff114118663f2892684ff09fc498454b98ce24e205cc963173502d605c80b512650a8e47588790cda0a8a0a0c7a50281108655f80f315790fd63f58618876f0fd41db82650a960c0421082a68d27249c1f2895f07bd16de138824881ef1a4c39385b681eb2af407a80f680732cbc01c49638a6a2df241bc8370d4a20ca4b0c27901a925766228c4e92b710641f24733860e343a398cc5b18ba1ccc398413b8276159a3f4c8470fd11f8649c87e092b3313c4a649578e2e0922202c927090610141ef495590aa11b45cd490b923200dc485495397660b62269c28309a621a24a8c0571039253e5a58930929b319449c47ef806e1fba4a5c92911b60ef426c494999123262435c867136621aa2f4c6c70bd107e64bb81f8928f1a1468c494583ce25740f4494388e62dc22efc1bf0bbd25062398510921f243c49442f198ca24e4644417f9232114c178817e92272464127814f030d21565b888549207001427c485596f6206c5c289128fe332643e547bd975e0b1207bc0f712651dbe3b7891e8f3f1f9430c476f8b3a252c17d46858832106c11344e78fca139a2f4c7e50bd2225c4d986188bd3225c27345a791e61fac34244df859233fa07ec7f511e610aa07cc0f901f910ae2e387e28687137c1a14427918e1dba014c02d005110763fa88f311b21fc21d1c5e50bd10db634581fa8653240c493403f807e24a2058c1c90bea215411e403f807e118c48d403f8fea109c48d803f039206fc48e88db09b223cc3b0403f92362484232845f0fea02c401f8919084a1074214842710fe0aec3b0827111e615742e3864d0f8a1f8c48f838d1082249446c86af0b4e2502058c0b1084e1d8448d40b192521fd40588463123502c648d892108ca00fc48c892906da1f2420e84290746167405887bd123e1094215842710fe09c43cf892505760e3412488d90d5e0ca442089419066249c20b83e0927f024c11348cf919e1452477c1bf10b6247242fc8b7104d1e7e3cf88db037e24723f1c6c70fc50db648d836d1252249421387f511b21e7e0e4876111e613621b6c03f123210ac213836d04c6198c11f47859232143c43e81b486db24a44928741007e2464212841d085210ac213887f12361fd43b4845f08ca248446c879f0d5e)) (q (ReplayFast.packedGroup 6 0x249c14a84be82fb2464127817c8ddf1c5c31046a78d4e1e4c2df46b98fee0db2352c6c712411a8e2a2878f0f0d185e39789070375176e2e3827d1152246a2b1c27d0b8e246c13682468ac3225c2608866874b1fac1d2455f9232053c3f7450b912e20da255c9711249129e2b180030d9905e649283270d461cf40bc43ad875a24a21eac2b712350eb630b83a591860b6a1c5c2df0ed90e0e166896686c7093c4ab42bf875e0e2c1c142b792521fd425b8415049e193432a8929123a236c442855f0aa61f7c490827112460adc49384b70c8e057412483630ab226fc38b82df0f02225c49283b30b4a0afa1b1c92112461a8448f891d11b6245c1ca85950d720b4416e828f124a0d8c2ec85db065e1b4a1b1c917094e121a15bc24f096e05741b182b712450d8e49487e70caa154c48e826d037e092215bc9290fce12dc32a815d04e2092447789290abe12dc32686470d2e1a8448f89210ac215640df891d074a1a9439382b7124a0ecc3bb8362874b156449486971242247c3f3864d0c8e194432a891d11b615bc0e381c50ca60eb449283b30956169444383a5101e20442a283d486c716941b143d58a160f522b0c9170b2a0e5416e84a68abf19342af89290ac20cc444f89248dbf069408c81888d3712b44c74619892215ba2eec29d050a0d3a28bc4570a5e21b422086188a0b225c184420b924a23642bf410991e21b7c10584970d5e1f6444b84c70211125e3fa889710c1082e3fa88d90e9e172448c891b0242082a0fcc1f903ed112606b80cd04c71fd444b87748417241406b80cd05060a34444837a8243072429b41098fb2048448f82cd0fea12dc36f88d90e9e015408781090a2e246c0b3827111f6125c224844711de092413181b5045221fc105449791b2225c24b820b06120afc0d88228892f246c231876906e70ff40cb432d91b2214c4db8536855b094438b8246824323c4090874f0fb20cb415686df0f6e156c0918917112e1fd425b87e312321c5448d42ad8dbe1fd447888970f6e048c156432d8dbe1abc3ec87a9065a1f0448b8121123612dc35b8914865b22ac3fa88970dde0ab4087872482431b7c47b85610bba173434d89230d5e1f6448d812106e60cb404b870082431b7c47b874f0ac21dfc3e089170bba17344c5892712461234044869b0c1a1abc3ec88d90f321fcc04485050242145c48d82711326038c12684970b7d262e47b80d7019a1c624b9c29702151bc60e485fb090d1a6e36f856100aa23dc3a7877f0d5e1f6409086f1112e1c922e2c5c50d35258623989730f85180649285450f1e23743a086011071183e36d860e8d27249c11384b90d2520fe44b8920887f10fc41f40ab814a02ac1ed492f923e0b3422c403d807a247a243c25f090d2396020822090f724a41d984d490df054c3b4477b837e09443bd47d5891a2692391c9270e46260c2c346c991ca2492358c6c90d6118d6236863512390a4614889288437170410d477390de249a162c961058910ae479842a85d31f5448f40b985d202e23a4c0cf1315058e0b187728287050c48c47438fea24ba0c7c18f1231168607485a08763035c1d8458f81de163a39fc7d913691636066887a8b0f1634493443b8e7a161a1b6c73f06d910763a0841c85b724a42b789d305b50b6621d892883871d2416c407d838601f2151c8bf05450b1e3a182c68d9b1b34652467f923e0e4433f485390a624a223dc0d701de24a446c847a9393007400c81ba91eb008c00f81ba8a4b124446385251246265c47a493b912e24ea088c491118624440884719912e1c622eec73d0bb9023e08e824f11de023a4e3c927023a114c27e417d82fa24623cbc797124527163f388529303260449449c3849a158a4a2c0bf12890c8e19185be9383098c3318242937f249c2468927052e12fa4dec06b044d26ee49180890cf20d444dcc9270fd60e7a152c91910fa143c152458f92320a3443e858e92bf064c4af49b5851e0e0a349c29d0d251bce379832f0dde05c24d7c207034a11fa437c68510de089a4d6c41907b5052e103814a8d9b329c1b386cc935712dc2ca47d592460a643ea80a7814e17524d4c923053e19e23cbc29306a1066e48d82710335164648c858f8b221e5a255c7550ea6163c1d94269895609a24d3c6a1123d269604381e690f71b54141887a934709bc0e5823c92ff09444bf49a1912e1f9442e4025804a065a2e9c7f50ba514be297886488bb11744b5c96b0331266e4cd8928817b02f4110499f80d625441ac48e991d224724cec92911ee1d3c4cdc84f13ae1e824ccc8c30af925163ef891c91f724943ec88d90d5e1d3c385488b923e110447d474d810e25122e9c8f1112e1b7442e439f892215ba192c88b0e99022e21e83250ba6022c1cf8350932b249c113829b06c905e649287d902f1264e3ff80de84b332b412c475784be1d5a4c8c91b0cf6089c094819c931f04cc13c8202810b01ac04244bf924e047425f452f93b2218a22acb6f0f5e2e2c297412b844e12b4095437d80b60df20c2c45510fa06124bac1b912e90c0e5a081bb031a036205cc8cd0a362cdc4a78b71060602e4162498d90ee218a4b1c0970b012586199896282a32df40a8483f907e345a496c09512c11dce1108653114d042e2a7810a8acb245c29f8564873f0e7c3b941bb96822d0c48d81bb1259) (q (ReplayFast.packedGroup 6 0x249c14f84d511b21fd420e847b043a1a5c3aa88590b820a0c162806b125e0d9428c83f30d8606642ce8079133d0d0648f8929072223cc1d28927053e225c26a88d90fea107423d821d06121a5c3aa88590b820a0c1a0806b125e1a140f083da925f24bc3618458921b24a447984d50fea11ec34b875505060dfc459c2cd0d8505ae2e3816a903b116440e876e90c31cbc27c462b98722182268c91d1862239c3158835187104de44b890c824b04dc09284d0908f250c4234531928614c244fc15502a6125a430c5990c55103e21c822480cf019c207483f912621c443246bb912e1aea361c2d1107e2182309c6c30c2522563a786c488631fec482843110c1107e3fd841f08ae13ba3cfc79f1165211e5c2883588da232a17fc29f05fd1f063fd889e8d572484355813881cb039448e467981da06ea0f9c97b16ce11520a1c91903e6050a2b6c89511be15b223ac679124505c648f817108e9168e2d1884710691b163e086c48d1b30ec28f46138d1a184a46ac91d127e23a2398c91902a6111c34345f78e62248226ec4dd0bed1ace49487530f41132e35984ca902b0a7c16788148e9b25b44a04347994a1b341a3820711a91d2e104874c8c5718ac359cc45189d082e47480970415092648c824f0d6505760ae824f049112ce491874b096526d64938443023a0f841ed87fb0922214a0bac67b02ea0a7405483da921b130442e451391e6243a01ec51300791336266890d165e0baa4cac27104791286250899492cf259c48d45db8bb613a233ec5c70cfa246a4d1c4b7126114f646d853c931f14c446587bd08da217a33cc3950cf124ee1d9885287f7149c1fd856e92630f4c49048cd92821bf428848b1829e23123d7c7450f5d217e5bd894087c70f8c4c183de81eb24745be846d170a03d2135c26b121a2cbc4b646258c361892140c98f050118ae6358930899731ac26545998b323152133c2670c551ef65ce87bc85130a245b9474585122dd2005c289001513ce3a284f28a231d1428848178e8a2dc2266c8cd0999146e466851a84d709ac266448b829e122a284c8f10a110dde3fd83768bbb205c4944331866224a2021c043123114962ee8922858b149449340b981720b12213c747084d211642f8928902312dc40845e3938a24a20e0c8c10bc504c60e081308d4f1a9c4924179820e05e23efc7e512751d2630287488763033c1d845a18fbe24a206bc0d70b411df6458892885a70b4c0b7802682431fec090458d81ae16322c7c0e10b1d1b16362877c839f073c49247218b8e09f42ed824113461c8419d88448aaf1d542ab45818a8a1602312c3a70c4926a613882ac8c4b189415949a590fa23c43688862932700b40b28991859e229a4c7c26b0a35262e491831712e51a7e19d87b90d3d14a647987eb0a5125fe48e8b7d08da1fda4bdc91d16f614d43fb46df88a61b7a456c3b30f411f7e47987f50fbd0c8e49286af06451fbe24882d88dcb1b94436479f8e8224923abc8970f3d054619981508a830cf40964377878a15041bb45ab88161d8a2a0c1b1061112e625c86850a09117648d8277026a11720afc13902bd14ae493891f0d2e1d042958084839b244408888ad044105464bd815081231b1c49040318eae097c08b822701c600c203dc07b01220cf40e685aa8107008400c8251095a020c0df8540800f19a400345a181de0ecc2d046598bde19643f741398272131a0b8c9170a1e05c244ec1c9037e1dac48e418b8112227206ac18d031603522f2c69712510ae6009800d062e0ae22a5c54b188a17924b9c923074226a2456c8ad0f2d25c614a83dc89d31f9427447ff8ffe16aa240c92301021202245c27106c509a61af835d035509862458261072609a2213c8f1084d25ae25b8620902f237429ec3bd0a6d0d5e40b84d8816b2afc55e80ed01d614f2057c35106ae02bc05a46318c62083448e41f3923e1f240f9496792d6065a0fbc3fd03ed256e0a7875a806300c406346c984e225fa2dcc4b70e290c7636488dd0639138649184e10b7206e419448d3829e0dea42fc8d310bd25663f584ee921712dc3b049078fea23ba312c45512a506be2488619035e189233bc8c10cee249a284c8db0bea1fd41a58508915f270c36648a988a6171c48c477f872a0dfa315c62b188a314a35cc6c70d5e1ae43bf4321858e0c82175c8cd05d503de07b891e91132cdc4a74867811222bc0f44837891a128a40cc92312e619e2408c15d127a15ac48e4243837e094412141f3923e143c0f947f797122e7a2b8c57104511fce4908c450a5a25620cdc19b13211fbe33986568f5323cc3d446178bd6185a3d4c2830e4d1e4e479864b0c16182439347878c0615ba2f1c49112220d421b9c3f306e50cb6196892880eb01d448e45b591e624a209cc1390b690a8647982a0835b06b42f189188eff238c16385b28eef008c00f8919022e19ec4894775922606a448c476d91ae218a3b4c9290c12227a39ec2990edd0e961d289288e4f130424b46b3823a1efa0f5c11b03d5046608c83da8cef246408e890a8287050c1144043923606a4359804308cd178622b844110d1012e02582fa8b83124416d4591923e0e8401b8676887324642e0859086630cc4196403f888200fc21c435386a6178201ac03510311c9649487f510a504c608a81308e03249c14e895a897f) (ReplayFast.packedGroup 6 0x59c48c89290a5e23c40de89270fd60e94373898c8b8324a43a788f10fea0cb20dec1bd02ca05842e0453d98720c6462785490a7a0bf46448641129a13ec23880f104ca22bc36b45c19316247a297c92100fa05840b28923062e06f448f896f02d2059c48c89290a5e05840b281bd1316247a297c9270fd621dc27784bb12020b2c3c144a189de170425041bd923221f40b481bd0da2059c49488f10a5d130e27d863886bb13cc13241bd837a1b3c49486d50bfe24941ae88c70e822364413435d92520b4448c816502c2248c4d185bc837b248448c887d02d2059c4948897081906de5a08b43037a06ec0db835c876f23f468e84c30c6e1f2c17e8cfd060e342c1db46798f4a202a324c6490999143669284c2894f250433c88cc86bf247c363850c86bb0d741af8932894321dc43e8325010910c64938453094101f6492807d125217ec48a41a1894e1bca022c2790352011444b843103411bf63fd87a08d0b13ec34246398c720992293c8930a4d192637e8888850309ac37e82808c8b193c324461b99fa0c1c30d873909f61912387cc890a791b5e36b84f28e0713cc17247018c9e187c1fc8d088de71f2c2618cfd0e711b7e67e861a8d873114490862d12ee099a29ec54919320bf429e8641061e13ec47e868584ca347431c467585fa0c3c32088fd0c9313ec68e864585ca18e626184f2860f0c1c3244631860e344230fc8090c91186e4048d108c23327c6584549993a18e229ecc9d1961002e005861e874f002c1d345098c360e9a27dcd4d09f513ce6a6861087f70fec49441cd892223040e641af897606ba13bc9b304ed0506006814088df22b449444458a7a24a220fc93b12510f8e28489288793053c23743b18a92247a0fcc1f9123909861f18926812302442794179888a0982098c3c90261040e0818178871703843a442698dc20ec2048c4cd102d01ee491806b00f61c4203ec92512521fd42fd88f308f613543aa841d12460e5446c888504d2249c0488921083e11a4131838b00f9107e49089290fea17ec479841d11b22214493891901fa25cc48f421d867a01da0fac41f07b501f603e88188123247449289290fea17ec479847b09aa1d5414188dd110a087445c88bf1076248c1ca826912420024318833101fa024448c82b70cb10246490892911e607d404883310e7e1b4a318c9290fea23cc23d84d50eaa0a0c46e8885124e248c246891f121a0a7c42c806b125e12e41f283db085a047c443872688c7118c1c14517912e1c3a23bc89710b2145c37084768bf30a740dd42818502253a2f7c29d0959175e219863685ff114c17f4269868224920bdc91f185e05ea0cec2690339167e02281a0801319d40044429923e0e4439e438388820e0a185cc2f123e2484622852d0b3d05ee61c87f28273146c59b8429061605ec09c42b5816a0ad206fc9bf01bd0eb639785eb075915de55f85771579172e02681a088bb01142334319988a248440d845c8363248418c8833105206c437943398672247a234c2d10d8e16420cdc5c70b5e200c15784c108d106160a7867b030a066a2b6cc3b189e1f82237c255006e1b7a0c2c18508dd152e5c9863117210406011802109b903c607881010bed041e08281070bed11c600c801b09b911764aa89770c550d0649485fb068110a641284cc875b223c0dd43a992322c64397874c86d724a446c88a0866324a426a86c70eaa0cc20bac54b1911015e02b85f9019a03840ba8924868323cc1d2405780ae17ec49440578682249402b80790cc2248449480fd11e61fd448c847b05060adc32b4341924a015c49086c7066324a447987f508f6098a02bc057124624a420e892485eb2df4423891c84771f742b641b38d5e225c41981b1057905ee40b86fd1285015e49280570bf203340708175925223cc43d405780ae17bc49488f3124205d42ac8067124905d649488f30bde01e43308657021e09dc492406792521fd43e6887a80af2474198891f00aa015c2ac89290bf624841a08925112e24a447985fb04f211dc48f83910cc209dc1d6887b0772236420e847b096e21a4361892710aa04d430c80670476115c14f81a105ea16740ba8919026a0a0c3fa88f3096e08ec3d486c3034205ec2ce8831133e06cc2eb434187222434492405780f2198449485fb11e6195c08782771249012e02b804a866324a42fd8915124904e65c2883480f3190c03c40df8a82042a03cc139096e01e2033c09301b2037c1b5806680f319143818921125201e4363849680cf01bc033419392520cc41d48193076509de2e5887a8273191449281390682248c41d8415123904e649489250272249c47983a482730d043428055124a248446c8139078a1fec212845d057904e602a86850682248403c815304ee249447981390f020b7416f83628273110c363827711b21abc3ef88970fea0ee441985c1026a11740d887010f5a10a433d82c1048a04e4238468580f2248436388f3092d174600b80150f4a24e22a4c7c70e52152228cc1590ba10b162ae82c4868301e4490891901fa24a2162c8f7112906662e3887d11e6219203cc925125201e420e892280f324a403c8925123e24841a087f5124a24a446e883b072223cc1d28927053e0b6c42c85c1110a0b140f0835080f3015413b892512420d0448e8133123e0e4449488f3074a))))) (q (q (q (ReplayFast.packedGroup 6 0x186c25d885b124a037c641891b00fa254c61785ff0c5634943a78cb70c4d03de42e887d0bba05a420640df924a245c48d890b123e24841b1874111b212f431c8919124e0534228827903861f2406f891b1216053407080cd0c1621ea06fc6750c120f3c3b882310a0603dc06f87f5057a06cc134858d026a08a4193805512ce14fc21284e08ceb1d0426a40df81be249a31cc91b123e248407e890a8c6b0f3c3dd44bd9236242c0a68363123a180c46d87f509b10d8e25e856b124a12dc48d890b124212f40a68153123a180c49189bf04e20d8c11880668c4f320c2ff817b1242247c2968c45185e146c5b384c3123601f4314862d086632541b344bd9236242c48f892101fa2462140c15304e20d8c16f8434829b246c479890a80fb2abc54c851b16ce0a2448b84550fee01f4140854b120504c60a68130885f247c2878626811b12ec478808c84df0c64137436d924e0a5c25e42d78392245c3e4836d111902465b38b19099a2dbc48c809105ae18d21b3ccf90a920bf4684892706ce322437f8c99085d054659781508c6b232c3d58b67131e232c31a83ac84ef173413b4637929a1f8408081070c2e18ba318c91f123221f43c2814280fb146c5b3828908aa1fdc03e82808bff2d9c557826b16de2e1454c85ff11961ef400282190842144230dc24f11a517fe1358b6f1532245c5c288cb0f7a152c21345ef83921352055c9230156249a2eec4bb0eb502ae055829d06b1081e20d82068af31d04429434d924e248c14f8391138e0d342a744ff8d5a247a261c289074d03fe55f8abd09f215e407f436d8a061bb41b683ce81af21ec30583cf11ae035a217c30f0f9623f467e864f0e72130a137cc390dfe313c187894d129209ba1b3cd0919f2249c6528ca706ce14cc3ce889119061c3a1e1c0e10c0a0f0a161c3910699096654c89170f96096421782c2849b248c1268723064e13fa2dcc60909a9165621084f9000a23522bdc7f507720c2409a841b0fd2006446a455f916e233a216c89d0922157a137c6370f960bf42164075923a09bc0df801f004201d44b488d48abf249c0e387170d2a25c22a6c421095914be493848d0d0510c60348430876f25241db447f8ada3222103c20708fd10b667e842c89bf075c13040b5988a02d449044a9877a1daa05ac56d129a02d40a8448199f2249c4928c950a6618cc37f8c9905fa0c3c3e5861a88fb08243ea4469855e177222ec5ed09be18c2154ccff0c6103c62b6894d073603c408382a8885f10842bb88ae885b18c41838684884f13e428843e3822a1e921e4c4b912490d36491833d09010bfe47984d481ff15ec23e408d996e19d203ec421043101de4938919023a15342f9890502261efc2f74025925223743a084ce802b01f40128015029e2312012c91d004a20ec49240259242247403b8025123e1b1c44b89290fea0054216808d0b822492046c9211252247446d84f1124e11442fa8885124626ac42e80fe804b24a43fa808d118e109c012884309761a5c480408d802a00dc44b892911b61fd42fa8923074210b42b784f1110a124404687db124e0d3422883c908d20bfc4cf855f10ba12a41f189aa885b005403e84bb0e29096e0d4825584e21172121c87d1252218c3be85c30c7107de25b878080ef248400a892900ee24743fa88db09e2249c22885f5004a221407f807d125201dc3fa8921112e0b4400a85b910b903fe03e892304aa053c08e847500560a5c4d4407780fa005425d8714804b231c2fa88db0f3d00564948025118e00543fd807d124a23641b58741039223fc3cd407387ee07da012c923124a0e5449488d9004a00543fd891912421b1c36d86e1123e17fc07f8243004a2484363891f124a248c2e0807d05a2005425d82b90a5e09c43dc823d00e601dc02685bc848722144dd4025804a248c00a87fb123201f4490889710ba10b42178243123a1be40e489251252170446c88851355090e217842d0ff624a42fa88db110a16542e08924804b01f4012826d0976090a012c07d125223c449184bb004a247c297827113261e0a012c07d125223c449089230976246448e8271124a00543fd887d0d16249c367825b026a009403e84bb04fa1d6a012c51702ce10bc21283cd0b7a009445346cf923221f4490889712520f14206827d0eb51a2e44b892911e212ec461861310861a5c3aa8595051a10bc27446798f721d6a322c815123d166e14684ee8a7b12dc25d885c87c724a447883e30696225c06685c90dc906f649488dd0b3624a203fcc45192a14f449240778cf2088200ac9290fea249449486450d9e01dc3678645002a003449281bd123224a403e86d113461a2a03bc91f073201fc48e832d0e821a5c03b892280ff24a42fa883b11ba0b6c442892300fe1f6a367c64500fa12ec3ca4645924a246449485c111b219143be87410d2e1d543a98923051a0e544908923112e1b3c3f182370bfa247c07f87a50d421282368c92911b21df43a089230ea61d5414686970b8224741a589210d9f225c39387e3134d191625d81bd0d9d0686327864509f6345c68c82e50836068427946cf80fa1d6a31cc7550ea6235c371459b91e21d3c3be452f8022005c16585bc81ff06e414f89270b36230c07f41bd92521fd403e81bd124a24a43a088d9118e23fc4b7883b048624720dec92502d2) (ReplayFast.packedGroup 6 0x2abc5b382e306d2316c18182b112aa089c2408b2f01da322405c80a281a30e0414783b506461b043c6878904c2047c0eb863d026208942b08501107a1ba2051c62f0ad902361c682530496249c29180ad076a1ffc36080e0810324940b08165091a0a7c2e8831707221ee40688081043d01fe02588f1123617740b0806302ca24942998741192a059c6928cb71232277447588ed09762a6428d8b67098601f46188ba706020a2458c84cd08aa254c1338aaf124233e449389171a12141444b86af11b206cc07f809118721664265863305fa01fc492831707221394428815e80ff320431586ff061e23f404681a11a2e3264276841b083232241898617129a054428f407b83ba050a025c0631242249c06b891b00fa2464485827100fe012c34a83fd07e6059402681968097249c097889702521fd442e82d1124a1abc491839101ae0a7c24687230096225c3fa885d0db61b841688445077a1a5c0ac404b923a012c0b2827d0f720c5c03d85e1014501fe0a680631242225c48d807d1232242c49381290fea217436d86e1124a236465b8c951a4a146c5b384c318622e9c18082891632133422a895304ce320c2198cf91a120ee40d9813500fe0ef4033407f96fa17fc315836702a6006c00f894700fd012e48e8133037e249c491848d0e4604bc49288d907220a7c13888c9009607740eb834f06a218f434b8317012e11e4020828511a9012e0df8927091a1c8c14f847d00961eca0acc755051a12820a9cba716fa17fc61c891d037e11b448d8271155e018c4908b671532245c1898595129a144449b414d9242246c48c890b0ba5050e0ea82468097012c12a41318b860e2a094c92309761774478816502c2174411080d792460a7c161407d9242018c03e813102521b1c35d844911561bdc06b89248253246c0318129124e0b340fb89251236018c094802f029a1fec1a6807d0262249c2a9891d0286153c119815308a6047432d89210386245c3a088d90c6a1fbc26c855905ae0824256829b097226d2085c0950215053648d812902a6018c4938453023a050c32d8921005e0d34098807d122e225c49287f5124e1d0446c81b30a0a0ee43f781350e3612fc20c84b909da106c4a28271048a08a446a82690d71050e49080fd00f904c6479807c825301f449080fd1231041630587550a6d03de5b3891d16fa11b407b40e183ba077c13040d1924a0e4418b85430a82214404b88391239033654c810481571d6c0b2893880fb246c13880631242249c03e811d08a6093c0a7803500ee22c44ad82470eee05fc0be891d0976072448387f505de236c38986970c3202ac4de407d9236248448c8077921624c436388970fea037a034c87f0825018e49489251242018c0688069123e147447986c704c623cc07080cd0c1621ea034c063123e2484068814300fa246c491814d00d224742a08279124e04c424688f3049e053c11c85df00ee1b1c44b819880ef04a43fd807710fd01a60a6892300c6247c490891b0286034403e8927091a0474363812f04e2093c0f2814f047201a40ac88f30d8e249c3fd89970dfa1acc0c28755053a0a0c0fa41598252066443f4129924e123408e806900861a4c1b68129034a172c110414d829a050c48d841512390536068806311e6247c49086030661050e0318919123e03f449040d19252249403189171242053403e892701a2110c1e281430ad624720a1c91f0a3a1d0447982c70f4211a4427884b12ea0ca2068c917123e05343e480631242246428786630d8e23cc152835f085e171c43e814302e203440c7856502b221b438487070755041604880ed020905364948925124601f40a6891b124e05e419e812f035105e648b8927123601f4031814d023a248c4df8921123e05e4031892101fa247a0bcc1530886069c1e2848d0e3605e4162840304ea0afc49984b1076a0a020d4c65303ed04165b38b19099a2dbc48c898f035204141d6414d80c6247c48c80fd1241018e49480631249044e58c8a99122e0ea4213406380c6246c3a0811312b6186c25d89068227044c4908063123e246c13889191262247c48c887d122e1b1c217835f0a1e1d043e483e7029a09f448e840d037e1c1c38489c10c6206d406885190ac906a65b38a99163213345b78919122e0244430898e829b237448f86c7123210bc394887d0f92143c1df874107ce09f4206889b0e0e1c2435186310cde19a44e0893503922112089c90b123503de253839a80c724a407b89271246123403e891b025e247c49084bb00c6242c48d406387a6225c3fa89190be604740a7824f03ca044c1248681053a0a5c1138221010e18ec0f180630be103de494891b123e248407b890b123503de44b86c70fea037e07b895b123101f6494891f1242246c06f88970d8e1fd403e814d03522494479891f0d8e11240e183cf066106a606f8921123e1b1c44b891b0fea01f40a6819911e6246435d889f0be611244918925124e123408e82790fea236415e8505076604d42f7847d040e1dcc0d4859e840f04740d28206829b22c407b891880fb037c490891f0d8e225c48d8917123a01f40a688f308921aec190892480fb247406f8921123e01f44798603066224920a6c7f501ee246430d895b03921c4a03ec91b16f6247406f87f51242247c3638897174e03dc48c8b1b12b6)) (q (ReplayFast.packedGroup 6 0x9c415d89071382060c125825300760fe41c68143124a09f42f0807d186215e404684910f721a5414a83e48077249446c89210d5e14cc64a8a990a362d9c261807d18620c041448b19099a11544a982670866018c48c85d30fea225c42e82d1071a0aec65b8d25155e33e449389171a120ee40d9803b051e0ed418d870b188a104427c85f711ce02444aa8c3900b100ee49286af122e148c3488885032a04dc29d8149028e00ea02cc6ff189e0c3c4a683b6807704ec1934039924e246c4908063009612ec2ee88f102ca0204640807f07f224943a0827d00fa30c444b86af11b200e44cb8695038e1e9c01d805b05a2108c02c828f06de1ffc0ef81dd07b5016e01d8919123609c448b84bb11e2249c03f85dd02ca00e434a81c713821e9c1fe83f701ca08cc4cb8063124a236449086af112e012c0408c8107f21d040b389dd00fa30c41c6808d051e0ed41a28323012e016c492874106460d143578897123209f422b84230ac21b8436d86050b1612a435e875f0eca049409f405b80b6124424181df0afa21043ff860506d21304051405b876a0a3c0e3823311b21abc44b874107b6047c0ee81d702621ffc1c384c106d2028c4204059988a2a6428d8b6709862e9c18082891632133422a895304ce10cc48d81671a4a32dc55780630a46016c02c40a391460cdc2ce408d9236311454c851b16ce130c5d3830105122c64266845512a6099c21981671a4a32dc557806306fa016606a8b41165e0bac0668c390c56313c24080b5191100ee493807f123617740b280390d2a071c1fb8a990a362d9c261807d18622e9c18082891632133422a895304ce2484031804b097623c40408c8108660fe40b38d25196e2abc14d803b05c2311462d88e712aa1204644894d189e30e42ff809116f6108404a869a807700e449383d907ae018c14d8983123623c403f85dd02ca1a540e387a704a6092c1f983fd07ee265c49288d912421abc54c851b16ce130c03e8c31174e0c041448b19099a11544a98267009612ec0408c8108660fe43a081671a4a32dc557808d051e0ed41a28c45012e239c01d8ba70a362d9c14484cd08aa254c62288e7051e071c261830104ce10cc48d827100c60b8c1b48c5b0ffe25540ec8481040632245bd894d0bfe1cd201dc37f00b2079c01d8955090232244a68c4f187217fc048854d16f502360e382710702148c139837d05c6016415880d503ce097410b8614807711c410b87f8807323c448d85dd02c2018c49088971532146c5b384c300fa30c45d3830105122c64266845512a6099c493804b09760204640843300fe0fe40b38d25196e09f41388aaf014600e416887370f4a108c62287a707c2239c12582530806101c1f883ed028603940618335075e03cc4aa8303165e024424083330c5e30e4644851f01e100e60518921112e01fc02588f11236177403189250e8209f425d8271124e0e3401c84910906122444e87a70496050c1f08423089e1b8436d83b5095209cc24a891c8073018c47884bb071a028c03f891b04e2249c01d80a311e2246c2ee892511b22484357889700fe012c3a0891904fa059c4ee84bb01c2246c49080631232012c2ee807f0146023439188f109760e3449288d90d5e225c54c851b16ce130c03e8c31174e0c041448b19099a11544a98267124e0204640843307f2059c6928cb704fa27741388aaf122e0e5c1b480ad037e2dec2ff8c390c56120464480bb03a22e4401c82e718b625344ae403987c2101c2d1830300920c4c01c40bb84e22e9c557892716ce0f741ef80bb08960b9c20380c5042a316c18180f3007102b649288d90e82277447588ed0976246449387a71382092c05d811f026202b419283e107da1c32056c925123204f42b082ab0a8e12ac1a98326811b23c40b2892511b21abc3a0827d02ce277425d8271124e02b40468345012e249435783ef07fe100413083e103f2047c22b85cf01a102362b487b90e2e02343d340e187020a3c2e780e1023e04c42b084c1064a057c2d183e081c3225c49383dd07be115c20580e10ac100ee48e81bf02661e9c125803b03ae07fc249849507da03fa01dc927080a0f741ef844f07d60fb401d414387d60fb401d86c081ff113c1f0403b876a00ea070c5a50ec500e601c894c817702ec1ef846b07da00ea068c1310ac1028e54c851b16ce130c03e8c31174e0c041448b19099a11544a98267124e246c4908063009612ec2ee88f101023204219807f07f224943a081671a4a32dc557891703720a6c05182e1188a316c4738955090232244a68c4f1872024407684210aee093411340a3923623c42ee8165124e018c14a87170f4e1ee411981b9124a236449086af1532146c5b384c300fa30c45d3830105122c64266845512a6099c02584bb01023204219807f07f21d040b38d25196e246413e89dd11d623b45578917011a016c62280a30922076c2be828b0c7a18143c6856110e2138c0488c390c56313c2408c89165e18da051cba71532146c5b382891632133422a895300fa30c448d88f10bba249c03182950f72248425d8165124a012c3a0807f0d5e236438b87a7011a016c62288e7071a094c125891904e2245c4e08233061a130c18082670102320421983f9196e09f40b389dd11da1c8c0688927052a1ee402d8c450536059c6928271174e) (ReplayFast.packedGroup 6 0x248c47987fb0c06136446e89248073247413c8133017e0254492831f063a1d0426c87ef0c120f6c260829b008a12b2003c0350ff6018c493802508a60474013807d1242246c00389250d5e236401c87410fde00f448e88f304f2048428282bd026a081c01f810500760554141865b061a26b446a403f924e247410382790e62235414d8419136900f6492891b1242018c03e8027004a00d400385130073236401787fb124e114c08e8923069a123414f83db11e6141415e80390836106409a891d04f200f43438155125d00f64918391053e12341e488d500d61a5c2f7403991b61f3435981050f51001e01a87fb004e01f403189211236249c01c892511e6171c45980068073249c479804e806b2494013802500c6271c491891b11e61d0401a8038807716e43934035924e114c08e82d5005e093c0a7842d006a00ec248884f123a01d40a582268077249c08e84308073009403189c712461d0448d8027124e23cc229811d11b200e43fa87ef07ba098414d811d0eea023a01cc921004a018c4e389231236245c01388f3007d00960128927007a0f1448c803912421fec01385c700760104304860b098201a2020c92511b2136201ec92100722464031807f124e246c4908027123200e401d8025124a001e48b8041112e171c48e87fb0cc61d0435788d90af206cc15e84d50abe041443c81350f261934304864302ce12dc1e583cd084a130411d816b02be0a3c3eb86910aaa179c0038097012a12ac0b187650079001e48e81bf04e2080426b820d0936001a01ec03d0acd01063fd8552804b245c4908027007600e448d891900c6249c2e3803f08c600941688496804b1fd403e8c311532146c5b384c305122c6426684550c522dbc01280f504ce2df45c2891b122e24840318027123200e401d803f123a04cc0df846d124e24944958cb70a6632542318d2507f209c45578cf910b20124031892700722484013891b122e246401d803f004a247409981bf124a1d04138829f052a0a6c640805b02ca010446a898900c9016e03e8c311532146c5b384c305122c6426684550c522dbc07a82670866246c48b892100c6009c48c8039007600fc48e8133037e249c492892b196e14cc64a84631a4a04bc1fc8271155e33e41108c45012a23a44e4847108422cbc05c826e80930f84203840900922354288847108b22264640843300b501963f78722804b00ec48b891b1242018c0138919007200fc492892708c6171c3318603058e002403285af10060abc0cd86570982140402a8673107e009421e4065924e248401389190072246c0318917007600fc23189250c062374163829110b20192012c92511ba1d040128845117a24d424d83610fae258c2304065912e04dc2d285ab043500fe3fa892511b201944938897124a0ee409a87410fea23643f7830900b224ac2e388b304e2059c25b83830f8a00fc1c6845f08ca0a5414d8841082e098408d81d7121e247446a820105a6042a032c79309b100ee01c891b04e2009c493807d1232018c49080d70076013c1e386950f7201341b9403b9246018c1c8892701ae0a7c2468039004e246403e8921123600ec09787a500ca018c4938921004e00e43fa885880cb13fc0428087062e0d3c03780650be1013e027892511b21fec2e987d90e9e042447d87c1112e04143b483cf06120ddc36c86ab03f9013e03f892511b21abc3fd885912460e4414f848d009e041444b81b30102249425b831505821a5c42a807281031e4c09b88850f9a01ac174837f123a089c11c822b03d501fe16882cd115626c424b40738982057a025c04d01b100ee01d82d1059a171c24b403b924e249446c892307220a7c01d8391124e0a7c24682710882222c1f087f509fe14ac44b80a90f4223bc122857a80771e4c2e387f5110a128201cc8f3004f018c490891b124e09c4013824f029e256c01788b1048e1c5c48e81c9038a0a54389802f124e0474229814f049e00d4491848d138e0c5c1c883db0ff601ac25c8924804f249c03983f91236242c692803b009600e4490851b16ce130c03e8c31174e0c041448b19099a11544a982671232018c67c88970fea174c29e8cb705a21b8436d894b16fa17fc4928c390e8214cc46c84d50e4a16642658491004e249446c86af0a6632540a28149068a1d9c3828c81188a3174137402789820a340ca85e10ec6102c03f891d026606fc138892707ee0f1c07281ff033e1a543dc88c9004e075c3e888d480ff325448e8133037e249c1fc827119f21c8c1f0863f053e2354640847104de3112039c91b1216349401d8917009600e4490851b16ce130c03e8c31174e0c041448b19099a11544a98267123233e444b87f50ba614f465b86e10db6252c5be85ff187216642658925192a1d0429986af11b20ee426a872510f206cc0ca81370a7605140a48147068a1e3c3c487670ebe13243ee85f7190210fc02dcc4504dd01660e481bf06ad00ee01c804b1232246c1388ba700c624844938917112e1fd4485875b0ba6217413e816105a21b8436d85e101560aec1c68c81120e060c4e0824b04a6249401d814300b20a3c1a2809700b61114039405b84e2249c1f082950f7208cc09b83c30af20c7c24884de80b3249c5d3804b0072245c48d89211232242c3ad816502c2018c2e987f5112e217416880ab1902))) (q (q (ReplayFast.packedGroup 6 0x225c357803d02d2170c2e4872107660b3c017804d05821b4c076815f0686119c2cb809080a324a43fa804300120e440858925123a246c1368919029e00bc08384bb065a0cfc3aa8921112e1b1c031849707ea17cc37a86d30b62228c1478055021e0254049838501ba064c1658050821724942e080430012042c14f8925125223643fa83911242225c08984bb065a1d0419f87530eaa046c29e828d00ae04dc37085e1125e17f40d7835100d612e40f083da8237247448d88b11231046622c881d09720462089c92512521fd40218009123602e4089833f067a0cb43dc80c48227002448d891d008602e41c880e5039604b4040410b924a24a446c87f5124e230c0858113097623fc3aa80391241044e49489271186042c3fa892511b2246c48e80430012248444b80b902260cfc19e857d03920202089c39101ca139439084ea8217247448d88b11231041e05c852080731f9401c8056820b038436f8d090e020fe408240ed8366057a075c92719ee129430f86df02090386399864f01b2099427980df0ea20382072c2cf06fd023634681748087010c2e08924808724a44908113124624942998cb71532146c59780e50e8a0e9c48d8c81174e245c3fa88c70e82236447f80430236042a021cb1905d6010c41d836b124e33e448e8b7d0f5e254c0558aaf10ae325401e898718620bf4046813905ea2afc55e80ed01d60eb2046cc4506321cd437f830f01e61f2c64c82f1011a041a089c923124a20ec089411b9076248a089c91b123222c448e410b9162247207fc92719ee129407f40f781e61ccc67c864f094a03da083c92100122a6408382b505e1042635787dd11be15fa083cc4508fd041606c80df06b903ce36f870101b20b9407984f281eb1bfc320830f01b223f407a40ff8c3e1b7c07bc0d901eb037c38140f381be03841fc8d090e5503c616482a901bd00d601a8928819f24a406783c281cb146c324891a81c3347c28640df9a3a143206ccd2509f503562198548800b001448d40d191e604a2066c8a908ed0096012891e818b23cc2ee40c3820a24a205dc00f028101d603a891e80ff12bc03f40b98022174205ac4bb0c3102ae18286c28147254c31286c280d301a448d4087925222d44688514807f2a6458c82eb16fa2d9c01f4005923a06fc1368133000a23a44c4809703e1021648e846d0736245c3a088c10ce22df455781128087010c307866c80fb24a446e8043076601e649485f5133101d6167867e80872464335804280af21dc2cd40438b921f4a005c2ff1251002600481bf0109002600580850472247c49080091232249400580850392010c1ea86550661010e48f8921124a002c4948085039201d400580bb123a249400589170146246c02180571252155c05c891e80eb23cc19840438012246c48c80430f020b7c16e848a8087028c492800b0682249a004c917123e2484005891d1252249405180850392246c02180090a1e237433080750ab2194432386550bb221f421c81b50d8e1614237832f016901d6005892911e6248448d891f122e02140e480a30016249448e8043125200242ab807510021aca021c92911ba23cc363887d0b8e090c24785af1006155c344807900f9002648d891d124a002c49080a3010a072448b8929056e155c48f850f10fa23cc36380090b8e0ec4344865900f2163435a842b0a4e0b6a005c085037e249449480ab0976028c04281c9122e247c49084b7074a33e44938d25046a088c1178ba70a5a3114617851b123a2dec29a800b060218b441d8087190632dc219893100c6246c5978919163609fc3ac872d05d61d140f986811286254c3f6830b02f6030c051891912361cb413f8b1b165e0bac4a187ed0a361d140f98953123e24842968c45185e247429a8b7b00160c04316843307f2010c3668c9504dd030e64a83668157247c49080ab123224a403b891a8157256c48d408792521d3c29c88f1010e156c36240a3924a001c05589210146247a047c929011e14da05fc92911e21fac29b40ab924224a405584bb1236247c4ee86c7112e242c06f40ab800e247c49080651216246a042c925017e02ac04289290bf623cc48f8331124102fe48f89210156001c2f48084817723cc49440b992421abc49488d9122e198436387f5112e16340c981b110d902ae25b80b90156246a05cc91f1232021449080fd125102d60e98582815b12dc21a4045824e0112055c27102b902a649488d90fce23043a082d8814724a446c87e70c2623cc0828718812305dc0d185ac811f275c267408d8202041c30b408792520abc0de4085810a1fd44944085810a12dc494891f010e186c48d408792622462042c91b123e2484042891910fa1bec4ca81690a2d02160a78994810309c43dc823c80ff0e4c12b827a80fb1a74358822480eb246432f86c700f221f42e2840e80e71fd40d94069829e096a032c6c70ead018e36388aa80b724642c7887d0ed9013e2e686d510c5012622d8610808b045c4d740418b2604c2003c007125100fe1cd80f7000a044a01ec87d0a2d00ee147815e807303bc09b403591e61e4c26a4027825e1ee43d288e4804b248c1c88927053e123406b808507c613f2003c0631242246c4938027004a047422980350ff6001c2978997078e248c479802f0d2a08cc01c8007006a009403180270a5e) (ReplayFast.packedGroup 6 0x16e128837a800b00144948697124a1d3c3a0892300b61a84004405b925224943a089230e9e1a5c12889ab04e2016a043c08900a100fe4948073007d00160028920807f14dc04086b6800b24a4492872d123227245a18b41000a16844854005923a1c740048007059a1fac42988d90b12021c45d89230122261401f850b09321f740024091924a236435788fb0e160a3c056408d924a1cb448c81bb075a18042a28923095602241ca85248117025c2a2849d01b502163dc85b6810324a403b898080570944015407d80fa24a203fc9290222178a03ec0770f0d01ee00a803880f312344dc407791ba2492039c8dd124901ae0df856280d300544918475090e0a5c38b406792460a5c23a405b896e0b7c16e843712ad01460e289088093246449981ab089a0602003c0070073000c0248923007212dc00140398072059c48d40498006002402482cd096e0ae405c80510ae6246a028c9290bf600240248003124a0c5419f800a809317044924015802a246a015c45710fa00aa022cd09130e014201fc9250fae1a9a01cc929124a1fd4058836a804f13042d34003804e0b4400180070012248448d8897124a24a402687370c3624644d084e904fa0312013c009007e24a4013891b0eee174c4904027923624940048027125200fc3bb8038804f24a40138003000e248c49288130e76011425d86070c0a21dc024403f807e016c49485d31241016e01f80270006001c02d899d1249016e48c803f049e249448d8271029e24540e48246808314c4020403f807e24a2020c83510be1ef201fc05b124a009c0018007007e010443b88db0fca1d0446088ff0e76181c024405b9246249401f80398012009c0018007008221dc490891b112e14a402a84bb077600e4370860710f5015605c82b90cf1012600180070fca248448d88570ac100fe492804512462464024891b1242000c00387e5004e246412784bb00aa1d4c3aa8923067e236c004889700ca016c301897d04ee1ea401f838e80b724640a78271005e093c491839111a6072438b80b505261e5c2ea806b0ede01ec4a8891280ab266c42d88d28093002405c891b005e122a022c919004e236c00180070fca1d0446082a111fe256c48d4043820211c410c403f901e0e2a013c027007e24a42e98920807f2464490891d0006009c492891b000e1b7402688b0804f32544928043123a000c2a08929000e011443b8009072232dc48d846d0a362d9c144897f16fa1f9425284c31242311444b852900ee2e9c4588c31037e254c1598b1904ce133435f88cb0e6a015425d83bb071e204c01c82d10dc22cbc2e18c830eaa21ec20f84d101aa021c0a2849111762abc0e78109007e0a3c38287d702ea0e1462e88230092326419d83a3061e09642f682ed060e03ac07080d91a12099401384f3068e03c202ac0b90101011648d891d0006001c48c88b1008a17a449040459242246c001891d123222c449488f3001200bc021854104f20e4400387e5112e249405488d90186013416886e10db6130426983cf046e215422b82db073e088417488050f2e0a4c28284db008a01ac0ea867b02560fa41f785ba808b247425681330e96089c0ff83ed0089013649488f30fca236406188970d7621ac22482630766107c40681fa8087000c0038923008624a448b87c90d3223042598055123201344904055923a246c4918003000e22c40548924809b225c27381c30519010e4918003000e010c49488f110262492021c0031246001c02184bb10262492021cc311246000c003804301522492021c91d123609e465b8ba7116206fc640851b00062d9c144897f12a624742368b7d1632133435f88cb0c56325449189250a661bfc261862904ce175c18782ed12521d0448c891b000e12944908c45112e1abc2ed80430006001c5b38b2f124a02144914043811a32643e580ff060e03dc06c8d0905ca04cc279804318ba040423887050415010e06f83a308b9000e0218917000624a447989250bf609dc3fa88d90186016c004841d12460e441a089270aea221414f88b305b61f6c0358921019a116425c81e107b5010e49489250006107449180090fea23642fd88f3110a0e441a089270aea0a7c0358359018611ec2298921124e1fd4479809104c5000e00185c11249000e026892512521fd400189190696010c25d832d0eaa04dc4904043809a2494001891b0012245c49487f512320d2c03e89270bea20ec471804301a22212021c043009a2494001891b00120e444908897122e24a43fa8919069601f4493883b09ca034442e4003924a013441d89290bea1fd4471804300120e4448b8079053e114c03f8093097612d405a832d074a15bc23d888506b201ac3aa88bf1172248444b891b04e2053c04883bb092e01543ee87d700ce0024229829f12521fd400184b9023a0f6a033c0671236053c03483650c460fcc1fe819d044d019e41583090f9a01cc033895f04260434091884907f6199c045820f0ae1015649086af112e24a43fa832d0eaa002436984c70dea0154087819306720dcc1b2409392b6246a048c2d10d8e046203cc9290fea238c0048391124e13c403c84bb067e02e4072848b1235014617e80f4809b24942e0810b124a247448d826d0086002448b839112521fd446c82a300a219ac43e850f13461a94121892111da)) (q (ReplayFast.packedGroup 6 0x545b3851b0511000600084b7124a000425d89210bca246c2d0803a8087168402c890b123500ee01080590c362462000c001112e2482000c0010bca1682000c921123603f400389270136028448587150eb61e6c48c81690392036448f8399007603f40038921123601ec485871512321d6c0b480d9123e0e645b38b1908e62dec3cd81c9174e043c492833b1246320404d809d014200042f284d512421b741c0828f0f16036448f8cb70dc230c43e782890392124407b8c4519f2249c492853300ee32540678aaf04d6115435f89530146239c0568cf9124e152c3d5861d008604344aa8881008902b64c388cb05fa0c6439a86ff061e03cc35785cf015a13042d982f10b16161c189403b81b60f8403b8925013a179441689150d5e0e042d1803a81b31b1c43e80d8821f246c07e8007124a179408785e500ee0e24413410f913a1e6a07ec33b1246043c19d8923109a24942f280fd1235043e00180a91216246a07ec07701fa209c0e4879a821b2e443d582a703a200743d9403982da25aa00ac0150071042e00a8038805300a4494406b80d624a2039c073125101e603c892880ef01dc494406380c624a2062c0c5125104264988928820f1bc449441038a5224a2080c1cd125103fe191892881fb0a8449440f78c0224a207ac497125103c62e9892881db1d0c49440eb842224a2072c3091251038649e892881bf03f449440dd922224a206dc42312510366206892881ab123c49440d3876624a2068c7531251033e4ee8928819b181c49440c38c1624a205fc7e7125102e63f58928816f182449440b585e202b605689248053248401488f30fea1e4c26c88d9124900a601480b50016249205ac0a90c06247438e891a815324940548006816306e44bc40ad992a14cc3f840a585be1dfa043c0870c9a021c0e484b70f36246a048c7a3050a16fa046c3cf1251021e043892911b22492045c31700cd021e49487b10f6a1fd429b4085924a24a44088914810324a43f5808080d71d0449240298e822492002c91b010a0014494806b097623cc4ee872d123200a448f82510e3e05a401e8920810b24a400288f3000a12ec3b0402980522492039c4bb11e61882014c06b000a12ec49488f30052004c00780170dde1ee448d4029800a24a4479806b0976021c0028073125223cc03583990976022c39b85bd070202141f380d30051022e002892911e601ac25d879b1235021e04387370f36246a043c923010e01cc494800511e601ac1cc84bb12020e041478091010a1d040358005168206fc44e822d0e2e247445280a10136023448c85510b02022a048c79b123502360b98328811723d45a085eb0e5e261448d818d0121021e03989290e820014479806b0732094425d823f04821cdc44e891d070219dc452828f0bd61cbc3758920810b059448d4073800a23c4494406b800a000c48d8167018a24a202fc8f112510016002891a809721cc05281c0807f24a40e481bf0096023a012c923090a07a405b83548043241c494400580be00fc4938929004a0014001872d123201ac396891900f600840418617123a040c490406b875a23ec490405f80be00fc4938929004a01ec002800304a21cb448c892301120144035892300f60944119807312522494303891480e724740df80ad06f21a7a035c06b055e08c418b80670e2e02b2035c9231252000c03d89a500d6247c1928645006901ae277892080bf24a43fa8929000a000c128872d123201ac48e8073004a170c2e4839d0a6e072404a403f92520014001802500f6094439689190fd6017c4918089072a02142e485c300d60e7448e807309ea00fc05f8491096a12bc1bc81c9011a0d52042c72d1232001443b89290fd613bc490405f92520094460874713121de2012c0251249012e03b891c804b0094490403584a2248c043898a804b022c01287fb12520014001872d123200d43a086970eaa1d4c4b9828d0cca247a01ac0250ff624a4002800300f6094439689191682012c48e81bf00d6017c27783ad10fa247c0588003073209b40df87fb1252094446c86af006a22cc3858349010a0a3c1e08165125a028411040b184da000c0b080350691012e012892900e60484025408b804a1fec49480050e5a2464493887701162474039892109de17242e183b30242012a045c72d123200144938877004a1fec001825100d613bc49040259252001400182510e5a2464045891d00d6248405a89210e5a246403d8005000624a4012808b123a017c0dd825100d627243fa80b0816b249c43b8958816313bc25c832510fa21dc1f0829b123d017e12888f513920084041877b0c2e017c493811f092221dc3f58204811700940258920810b06340c88246809724a4039807b000a000c128872d123217ac5a18b41035a23d413880970116249c491804b015a0cf419d83710109012e03d892304a2062c08a8089091a09c44948073009623843cc84b5095e0232056c923011212343cc8475104217e2046c821036d012e2468697062e012c04640958b8e025204bc00310ee1fac29484ef012b09f402d405992521fd426a80cf0c0e04da012c929037e247403981c9000a1cb448c80250fea24a2012c059110a14dc3aa8753051a248402b84ef064a21f4012408b8e820c9c37584ab051e022a049c74f12510246492849f03e1) (q (ReplayFast.packedGroup 6 0x102003c00100062484003800d001e02241ca81bf124a20bc3e18473043a12ec48d88b102ca05a40b0800912320c5c00580971251002e493848d052e0d6c3c880ff01ea0b441e04007800e0004001800f037e002c25b896b02de10dc2de400f8002005c000800308e60044622892100060054000800f124a004c6188735124614cc4178c95190206fc01d8509174e12ec25b881300b2249c67c872512fe020c24889530156128c00e898709ba0c3c17e801b0209005e48c88b11235004e00984b70211004e00084730005004600a8b66801f32dc003c91b0002001c4588919001e03c4490400f8002000c00389608013003c00140019236002448e85a1000600240008013124200040a780111231004e010805a802324740048043124900060018921097616d402f80cf018a1d84008879502d21ee4000803d123d00460018919003e1c52000c003123a000416589008017000c0098017038a00e2004c00900d6248a004c00900d60032004c003096e179400580a50012246c36480028017024c49240098006004400b82dd0b79001e0018019010e007a001c003096e008c00480031236242c054892307220b3448c8447010a00bc1bf8317000e0f4443740079232246c0018009059a021449088971216001c05f8925065602a4491839106fe179416c80e5100e201400580a301d9008e001891b1216249400482cd0152248c1c8802506fe179400589210006246c48580b70186001c44b8022804b000c48d890b122e157400c4023804e24a200ec923190218ac00e401b8036248a00ec01d1249007e0068028803b14cc4b2401b990202d2007c7b900b50036006892300060e5403d800f124e006c14f87a301ae022401281bf003e20dc011400d801e249c48d807b0036035c00e800312460224012800d04a206fc00f826d0f72062c05e8375048d006e490891f0036003448c887d00c5009648e800d1242006c00789271232000c01289730bca01644924025801a248400d8919123e21f403140238f4a247c4918003072a003c49380350d1e00b402980a0803f0944028401d801e249c00189230676019a00dc91b000616d425d8795018a000c128800f124e248c044805102ca022c3dc400f9242246c05c800d123221dc4918103003613bc25d805f001e00740068919003602e401e401d923e1cdc02a401b923605a4062800d123217242e1801b007e034c492401b9236003448c80950005003e00184bb0f35003600684bb000616d438a891a801b000c00d800f003a00340328920803b01a4493401b8006003400d8927023a00ac03189208037003443a80631241003e00189230bca003c12f801b0392007448e8081003e0dec48d401d9246003c00d81c9003a003405c88750046013c046864b01a9008e49180030f86007e0ab815b062d007600184bb0b6a01cc143815b062d006e491800f124a0cec19e801b0bca247400181bf0d9601cc26a401b8bca01dc047833d06761b2c062891a801f249c0018923002a121c02e833b0d96003c062891a801f000c4918015124e121c2f28020801b000c00e801f001e249c006891a801f042c12f89230112247c1d08037023a0a7c28382f3091a078c3d1807112a1003600685e5003a003c062803e801f248c006801d0bca2494001891f006e01cc4c8807f062d0036001801d001a1f0c001810b04be248c48f83a10112003c012801d001a25cc4938921003e00dc08180a11236027425784b50046006c49282d10099008e07d80f90091003e0df800d8006247c4918089074200dc050800d0006007c48f892307421cdc00d80e2801b247403b810b0006247c4b989270172007c00e825f124602241d0803700e60094011800d001e00cc3d280bb0036011c07d80f9044e01b440f806f03da219c2488079008a047c17c80e1013603ac22b86a9016616a2011c00304be248c044891f074200dc063891d00460074001810b00e6247448f8973124e02e412f892301120e8427b80610062248c06484f68063091c03e8491009600c2019c00304be00dc06340238006042c12f8923123e0e840448025003a01cc03b8973124e02e4490801f006e040403e83110ade0334019823f048e026406084af124a034401180cb01f60a640574033800600dc050402380ae012448d401f822e008c00f801d0006097c48f80330216247c001892300ea24840818003123e00dc49180890742097c06380e7003a045c48d8271034a256c4c882ad031212d4149833b089a02ba03ac927138e164403a848701ae027a019c1870cf6246a00ec14f1235006e48f89230532029c21440199242249400c803301be246200cc09111f2006c48f810b003a249c00c8915071224740e4809304a207bc248872481231b7447c801b123e007449387d901261edc306829b00521abc19580908067007449389150dba23e400d8085020e248c21d891f0cfa03d200ec6dd003a2464042804c803b006c48a83890206247438e891a8037000c00380850ffa246200cc921015a02c41cc801d0036006401984c50112248a058c251015b2484001800712361ff43984033925600ca051c0e901de220c494404b81ba012c4944035802a00d2050c251018d02760df865c808b0cfc02240818b6a0202028c01500a1020e00a808281370bdc05882fa808b06e43ae85d48077) (ReplayFast.packedGroup 1 0x2801f0006000438e891a800b00040088007000a2e9c48d8b2f1162146c4448b1905d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000000000000040004000000000040000084040000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000000000000040004000000000040000084040000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000000000000040004000000000040000084040000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 78, 86, 91, 114, 158, 174, 231, 235] 0x88000000000000040004000000000040000084040000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
