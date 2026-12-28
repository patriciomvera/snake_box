import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c22844f891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdfdb824c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc357f2fc)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e23c4580f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfadee25c)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d61b43584b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb2d5e2ba)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x20220438861) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xeb5cf252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd259d338)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1508f0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0xd219c32829) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1288a0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xcad8e240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a228448889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xffdf83ee)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21b43282d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbbd702de)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x2023fc60881)) (.fork (leaf 0x15623c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c828)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd9dac248)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd219431845) (leaf 0x133836)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e42c839) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe2dbe37a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc758723e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x14620c11803)) (.fork (leaf 0x10d18f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12f82e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb6d66234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f4768bd)) (.fork (leaf 0x13224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeedd63aa)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd5da4346)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728e3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe7dc8250)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2644a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x102dfe3fa)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c728c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x5702e)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12d8aa)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb224a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e440879)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10de14426)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622bc568ab)) (.fork (leaf 0x15629451883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43a869) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x102145) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e27c4780f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfbdf03de)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb4d62234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x18622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xed5d3254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d439835) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22644b889) (leaf 0x151872))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21a432829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac678cb)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021f43d86d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61dc39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0x101147) (leaf 0x121892)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xea1541a815)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x101dfc260)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21bc3384f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xbdd742e6)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7)) (.fork (leaf 0x19a2444688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf4de2258)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdbdb024a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10ce12422)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba354668c5)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021c436851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120810)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15222414809)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfedf63ea)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21b43582d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb8d6a236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf0dda256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d439835) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd7da8248)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10a60d264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023e4748d9)) (.fork (leaf 0x2022043f841) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2644b893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6704e)) (.fork (leaf 0x19e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844f899) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1348b8)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844f821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x106a0b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe05b9370)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc4581300)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfb5ef3dc)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61bc3582b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11a804)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x12622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12a8a4)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123816)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c17827)) (.fork (leaf 0x13225c4a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c668cb)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcbd9031e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x340580a012223846010) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x130830)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x5)) (.fork (leaf 0x19626c45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf3de0258)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ea1d432855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e26c4781f) (leaf 0x154878))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10c611266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021c437831) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc7d8830e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x12222408809)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb7d68236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x19224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b8a6)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124818)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x20230440841)) (.fork (leaf 0x17627c4d893) (leaf 0x152874))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x109e0c264)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x129822)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x128649276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5d03a)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e638c698b3)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10e615428)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1a433863) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1c629c51883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e434859) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x108a0f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10c145) (leaf 0xc658523e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x11620c05803)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfcdf225c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3a473867)) (.fork (leaf 0x1d61ec35863) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb5d64234)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x18624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee5d5254)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1328b4)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c71863)) (.fork (leaf 0xf21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe75c7250)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe15c0f817)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc35867) (leaf 0x126645274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d88a)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4f01e)) (.fork (leaf 0x19a2b44888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xf5de4258)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21dc39857) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21a433865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe45c1380)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021c428831) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc9d8c240)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a224446889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xff5f73ec)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c63867)) (.fork (leaf 0xda1ac3282d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb9d6c236)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc78881)) (.fork (leaf 0x11e23445883) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x2023c4778ed)) (.fork (leaf 0xf21d42a835) (leaf 0x141852))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd8daa248)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043c861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x72064)) (.fork (leaf 0x15e27c4788b) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e82c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4c821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x110619268)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c48821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xc3d802fe)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfb5ef25c)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61bc35863) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb355f2bc)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x20220438841) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a824)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0dc17827)) (.fork (leaf 0x114197) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433865) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe5dc4250)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcb58f240)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1005f93f0)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b43282d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbc5712e0)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023e470881)) (.fork (leaf 0x19623c45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12c8a8)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4748b1)) (.fork (leaf 0xea1942a835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12581a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1338b6)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde19c31847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe35bf24e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1021c437869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758730c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x18620c21803)) (.fork (leaf 0x11318f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239c63867)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11b806)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12b826)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xee1cc1b833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b414)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac738e3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc05792f0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5b036)) (.fork (leaf 0x10e18d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf75e725a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc69873)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdcdb2362)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615266)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16629451883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43a859) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12789e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x10616f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x107145) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb5563234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14624c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeddd4254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfa1d439865) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1622b41882d)) (.fork (leaf 0x1422644a889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d21c434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021f43a86d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe6dc638a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf61dc39833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a62cc49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21bc2782f) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d80a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf55e3258)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x108175) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xee1cc33863)) (.fork (leaf 0x17e27c4781f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10d613266)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668c5)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021c434851) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x16224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xff5f725e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1b435865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb956b236)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7e881)) (.fork (leaf 0x1922a444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf15db256)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x114a27)) (.fork (leaf 0xf21d432835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd85a9248)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4d88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d418)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xda1ac3184b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb155b2b4)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023e4748b9)) (.fork (leaf 0x2022043e841) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d416825)) (.fork (leaf 0x1ae2644b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1bc3384f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11e88c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x6a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844f899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10fe18268)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c6789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844f821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e43b859) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc4d82302)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x640a813024043084)) (.fork (leaf 0x15e27c4780f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfbdf025c)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb4561234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xecdd2254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x123896)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x620bc1682b)) (.fork (leaf 0x1422644b889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21a433829) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac668cb)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021f43d875) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe65c5388)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61d439863) (leaf 0x133e604be))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x121812)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xba1540e815)) (.fork (leaf 0x16625449883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1308b0)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10a16d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbd5732e4)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x85)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf45e1258)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63d479873)) (.fork (leaf 0x1ea1d432835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdb5af24a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ce12266)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021c436869) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc8589310)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1322240c809)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfedf625e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb8569236)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15226444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf05d9256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c678af)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x124898)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1942a845)) (.fork (leaf 0x17627c4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c416)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da39471865)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63cc758e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1298a2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc157b2f4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6604c)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e638c69873)) (.fork (leaf 0xee1cc33837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da3345688d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x134838)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0xde1a433847) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e434839) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d638c658ab)) (.fork (leaf 0x10c16f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x12620c09803)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfcdf23e2)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xd618c2582b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb6565234)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x10ea1b)) (.fork (leaf 0x18628c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee5d53a8)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de3ac738af)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xd5da4246)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x108e0a264)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21a432829) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728e3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe75c738c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2644a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde1ac3384f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbf57723a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5602c)) (.fork (leaf 0x19a2b44680d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12d82a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0xd219c32849) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be35c678c7)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x128820)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xca58d240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16228448889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xffdf825e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba56d236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc70881)) (.fork (leaf 0x13623445883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf25dd256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1d432835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd95ab248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2844f88f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10ae0e41a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb255d2b8)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2022043c841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeadce252)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd1d9c336)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15a29416825)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150870))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4728c9)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc357f23c)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x79072)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee19c2b837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822844f891) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x110619430)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9020e0c1c112e1101e3cc879b131510164bc878b144a1e22201c72d122a20ea200c9751292192c37743ff92f20bdc4ed82f285ef0bdc4bc43fd84de144a1fdc39d12f10fe6312897c87ef12ec4bf43f592e2057423882a087e7097c35f86170c1d0fc64b8862d0d0d0fae1f5871887df0d241a2824287db06ec4b843eb8dae1b541f243e98f1a28843c843e7905e20c412043e58f3a1e5c12643e3926625fa1f0c9770ada1e743bd43df89ee12da1eec7e10fca09321e6c62d1062183a1e5c1010206090a1e4c97309f2024410e43c789f212da1e2c7ab0f5e09021e1c78f12f10f0603980e0877f381c70b42b1856231721dec2b118b50eee1588c58876f0ac462b43b585623152078c0f116d90ece0788b6a876303c45b443af81e22d9a1d6c0f116c909d613a8b5e875709d45ae43a784ea2d6a1b3c27516b10d9613a8b5684f709ec5a0436384f62cfa1b0c27b16790d6613d8b3a866f09ec59c4331855e2b7a192c2af15b90bb61578ada85d70abc56c42e9850e2af2153c2a715590b9e1538aaa85530aa454f42b385522a7213fca8f056609fc54042e5856629f2171c96b0b190b864b38570850b2594142414992ca052216fc93305bb1cf443042d792da024c1d180f285ab0a8c17742d38bfe18044c542bd92fa1ca4438883e85771ca4438874c8573028411d42b781ee25b215acc7118e60a9639f82a512f10ac6628800118a50aae1c48376854306dc4b8428992da03cc01680f88503233c4668971008e25e213ec833106a090204ac09512e509ee59a825f166d09d65a98b5502bf18bc4b8815f12e509ce5a189bf168903c65b0826716c503be58480ef1615002e0058b1b16122c2c139800b055a0abc58d80f1159e2b7c578800b163a2be4581427395c626dc57240f196162c2456289af158d002e15a80f1055e2b841568ad305562b0c1538ab304f609d413e8281051209cc0058e151c26290a005c00b14a109ce1398a5e85130a245344281850229da13ec27d150d09d613a8a9684f70a8455240f1855e0ab414382a705522bd457b8ae315ca2b7c5678ad1158a2b1c55f8aad153e03c413f827b14fe2a0453d8a6f02da29b2078ca8f15122a2c07882b0856b2be458342b3856629ac1288a6c856709ec53742b18bc225b2157cad504ca2b5a156c28705562b02143c2ad055e0a1c13f827b15222a4c5458a7f150229ec537816b14d90abe1548aa0855b0a9c55742ab85560aa41508aa285570a9c55842a99532000c54d42a7954e095c55442a184ea0a1c54a427584fa09d4542427d850209f453a428185120a04533428985120a847098e1114810a860058a4e851309cc52e428784ea09fc541427584fa09d4539427d850209f4532428185020a1c7088e0f147d0a1e0058a4c850309cc52d427f84ea09ec538427584fa09d4531427d84fa09fc7078e0d147909fe0058a4a84fb09cc52c427b84ea298413d827d1c16382451c427d8016291a13dc27314a909d613a827b1c1a382c51d427b8016292213aca5704e725a4529400b92ca2912004c00913ea002a138c00913e6002a137c00913e2002a136c00913de002a134c00913ce002a003c00913aa002a002c0051336001a133c0051332001a132c005132e001a001c005132a001a000c0011326000a12fc0011322000a12bc001131e000a128c001131a000a126c96b12ce261a121c96912ca2612120c96712d6260a11dc96512d2260211cc00b12c2002211bc00b12be002211ac00b12ba0022119c00b12b6002210dc957001508664a8800a842b23740054213901e002a0fbc747000d079638d800283c318dc00341df8c62001a0eec60b000507663048002836b174400341b38b9e001a0d8c5cd000d06be2e58006835b172400341ab8b8e001a0d4c5c5000d069e2d58002832b16a400141938b4e000a0c6c5a1000d062e2ce800682ef166400341758b2a001a0b9c565000505c62b1800282df1584001416d8abe000a0b5c55d000505a6003855b0009059e00385590009059600385570009058e00385550009058600385530009051e00385510009050e001854f00010506001854d000104fe001854b000104ee0018549000104de0018547000104ce0018545000104ae0048541001504a6004853d0015049e2958008824b142c00441238932002208fc497001104561d9800882230af4002410f85720012086c2b70009042e15a800481d70acc00240e9855e0012073c2ad0009038e155800481a709d400040d184e60002066c2710001032e1378000818f09b400040ad82e60012055c16f000902a60b68004814f05a400240a582ce0012051c165000902860948000813f049c000409d824a000204dc123000102660568004812f02ac002408181520012037c0a7000901a6052800480cf028c0024065813e0012030c09d0009017e04d800480bb01a4000405b80ce000202cc0650001015e030800480ab017c002405380ba0012028c05b0009013e02c80048073015c002403780aa001201ac053000900b602880048053013c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6660cc896e8bcf067c4b741a1834225ba2f2c25f0c1d088611089728447088c4b9421f843e25ca135c00704d50896112897285e30bc44bc45e3907e25f22f0c84112f9177e3ba89768bbb210c4be45db8eee25da2ecc27112a517463bd897685f30be44bc42ef85de25e22e7c90512fd173600489588b9723f44bf45c98dde25d22e3c83912f91716483897e8b87240c4bf45c191fe25fa07ac0f512d903ce079896c897312e44bf45bb8be625b22dbc2570b5916ae2fb896c8b5317b44b645a78bea25b22d2c5ef12d9164e37889748adf17c44b645378dd625d21b0c6e712e90bb60048536855325f445f84d9098900ce01989770ade25ba05bc361016e2ca45958b21163e2be40848b09161e2bf41548ae3017a2b9205bc2ed1612164c57c8afd05522b8c05b8ae48337066c4b740c1818202fc11d45a387120dd22d0c971030e055c150459f929a0dc22cecba50d2a2e9a201c40312f903e607c896c8b371fbc3fa898a85e725e417782f3052a01541214599919e165e44e8a271129157e2af8a8c85db0bb458945538aa6376a2cac5531bb1164e1768b148a9f153c55c41bb83762b222c7c8c3113916364b9809304b208722c5c97b0e5a1ffc3e0458992f60e244bb872d0f91160e6da88d11b6d06de12b81b68b03345c3f38d188aef1a840f1824d000a090a2b9cc3704c230d22b8cc0717c62faa2b3ccc70f3e33222b2c7f11315158e04889728ac30dc44da837a88871c1c37343f9809216244b643df915a151a0dfc1bf12e10dfe1ef897e86bf0dfc1c7837a86671d642b58776864b191c32782408617253c2b9426192ea0c2c130870b12e10c2e387896c85eb110c4bf42e9828a126a157c96f028a09240cd42ad86be1f9c4bd428785ea25e213dc65f0cc2090213ac2510acd09ce32d8653048105160a283f912dd03c61998d0281df25dc3a888ab0efd03b61a383431311030e663830b1991002e139856101e209d41538b5104f60c94174800b050e0ab41578b31163e2ccc5718af901da2b8c58f80c3156903b655e8ad101de2b945718b21163e2b1456380ed0bb225b2077cadf159a2b745798b0301de2c5a174c2e915da2be4580432595f20c945818b1900162cca2b0c54d16f509ce5c78b8d0ac22df41398b7e8ac30a9c5a683ab07660d8e2a68b78854f0d8c2b082ed16320a9c1928b048ac32cbc1768b1316122c2c5968b2113722c7a176c2a715f22c02154c27f15d10a9e13f82e915dd09fe17685610ac60a9c154855f04fd158e2a78aba8ac306ec565455f8ac2157c4b68a890b122a2a2b0c9790ac2157c4b68a8b0b0e2a222b0c97115160134544455f95120124545455d9886001c622455b98fe00146404559991a25dc2ac8c8d058e323a2acc9790eaa323a2abc55712da351c1d48d448aaf35141d28d468aab36ac24c8dac8aa725f46eb84d91ba915466fb82711bf10cc66ff80091c010c961748af3066206ec1568ace85d30c942a8854f05d115460dd8acc8a9f2ad403f8ab68a9b2dbc4ba866316e1087610e89728a9705540e181be83772b1404a8ac6836f01d403540a592e206dc05281ba8a931ff43fd898a8a8f227451488968a8b22b444d45438ea21506455889a8a7f1e7c4bb453d92f225c446983f10a7a1ce429d453d89b61e2229dc3f1048106ce4be883f143a21020d6c96d035a06cc2f745398f7e25ea0efc971092e077c345453592e612fc299c08b048514c668b8d1906961fdc4bd452f92fe23f45158904844f089c4b9452b912e284444f452989b225f2293c4bd12fd14964bf8933104e23f2289c33501d20cea288c81f10420902287c75112ed1436326897489b3246426c897e8a17079c0f4823a8a13245440b89068a0f26a4103450192de05fc273c96f027a070c0d044e5845604f410444e389ba08bc10244df83d201aa26dc75d0ebe0902025c0b512d90126025804912e113561ed83d90475134e22c845f131113463d187a9049906ae4b685f1035617b2265c7c112f5131641d897c897f087411180a7095f08b412144ad80fa0382255cd8b10ea3632254c7f30ff20932251c97b049a16c41ee87c6893b22ac3ab88968937080c4d28206893322d44bb44978d0e25c2025c04b0b1625e220dc4f9083511564b8897908aa11dc20e82ef036e039c0528242892b37742818dde89271d5c419889689231c844be448f938606f2206c8cd0819122e4158829048112261798978890f2eac5e0447d97ee08c45fc447b93f617da07dc0fb12d911e63e4897a88e7064c0ee824088df1ce420244698c32183a233cdbf04da37021a5cd170696346207ec0fd12d903de4b689ab01ed11964808a17120d118e6748cfe88c335441348d5288bb234c450444b9bc2112a22dc72d12f9115e40a897c88ab25e423b82f2882b10546f5444b882a37a2224c86f10da262a1d2c80d074a25e21f9c63f0c5a0fca222c931125a262a221c4c113a212da21ac94512621c344ac44338e6225f2218c863146a219a217c64b12922272216c39512f110ae20b89788853135c211c1eb0979108635b860e883f135c25e441d92e211dc1f6441b83d6130a20bc9770eee28943ba44159bca09bc6f3440d91661d4420644138d8a1b0c12044098f6e1022208c6eb142e1bc2207c64b113910364a58827113d06560ca82408817190c45044098f6a)) (q (ReplayFast.packedGroup 6 0x192432282408e3315ac13a4717805e12b238ac13502b305641dc46db81721b6a26fc0b909bd1c4e09a817b07711c464b9822d01160882387c26707dd1c2e12683e50e6a17aa384c97d0bba1784394862104991c0e40c881b04811c0639086088dff07340e983ee8de308ec285812c8ddf21c4439824c8b5b16e42d6448f84c217fa113c973044a26c411343ed92e2123c1f646ed8c9622b445044ad849212b2375c25504b62622374c7050dea1042373c02f017605f401546e3853e09da370c97f09ae07c42934429885225fa36fc97f09f212dc36ec1f503e608ea36dc24900e2038236cc26106c11b5638286f30bfd1b460c0836084a7094c2ff46c982ae0ee235ac3d707aa08ea358c199138e066a356c1c3038e090a355c64b1166151a26fc09100e2137a1efc64b07bd1aa64b78249026a066a2dbc5d50b6d0e2e1c587ff12f51a9616582cd04751a8e411882504811a7e41187370c1118e66918d250696342c6768cf68c6f25d432086f70b910ef66c783bc8c6b35b46be43b19ac234f41d846339a3634b2318ccf31a1918be6798d068c4f33346704625994232da2aecca1197915662ae85588aef2ff4609454d8a9a2f9a2b9cbd117cd15965e88bec8a0b14145e04337866e2e722afcb831739156e19b8b968aab2e0c5cb43b5876a18e468e43b5876a18dc68443b5876a18d467a43b586ce18cc671436785ce15cc66742e7856a156c65c42b5856a0b9c1b383b518cd0ad615a8ca285cf15541738631185515562a9862f1829154e2a8862717fd15462a6862517d115362a6856517a51536282855f178514161d6854d17590eb619b83ad17310cde1b283371709123634d81db0aed10864ba86550e0e175c37342b38ca2206c12f862d0c361082131c94f0d690536131814c85171234145414b8a0a052a13fc27f161e0acc2aa8b2686cb09fc1b285511621119e23385528c7b18f42a9464788ce191a34ec63d0c8d1a666c48d9a8d2f361c6cd46959b123662349cd871b311a466b38d788d1f359c6bb468d9a6a0eea345cd151a511a266898d288d0f345469346799a26349a33bcce91a0119d66618cd88ce7331466c4671998a336a337c3af19590ac660f82b08cd33084158466397e6302232dcbf5181519665e48bdc8017002c5dc464f80162eda13fc64f04fe2baa327cae715fd0cc66f78330876737b419843ab9bde37ca1b1cded1be502de05b8ba085cb02dc5cf400b816e002c5d142a785ca2e1a05bc64f06c60ecc1d580b7054e2d3a327c2e5171519361728b88866337c419844159bc610522a9cdd30aa5191e6e885528b2b373c2ca463f9b9a1652233cda908cd18f66d384668a9f36942a7463b9b46153a1decda10779155e6cf83bc8777350c1dd43b79a820eda230cd3f08c2155c6a5446188c2355a31ccd050c6f33c431accdf0c67332c2b9ccb50ab70ad464f43af98de0eba1d4cc6d07510e9e63483a68ab331941b342b5876a15642ad8c63056a31d22adc55b190515662ac8c90856330cc158435998620d62175cc2d05d5157661482e6876b18c41da855d184e15cc61c455d8aba311a318cc110c5f2fec313cbe50c4b2f3c2b2cbbf0abf2ea42a6cb95075b0cdc5c04365964a0aca19bc5550a9a0eb41b28b4716460cda2a6c54d16e51556586855195ce2bea0ddca7b03750efe53c81ba86630efc19885511bf90cc61988e04877f0efc2aa85511bf515561988e0288cf119c6de85551b65119e2338dc68a9f153c6dd85551b61153e2338dc4877b0ef46dc85551b5d0ef62338dc287770eec2ab8d4e877711846ad43b7876e155c6a643b788c235621d8c3b10aae35221d8c4611aa90ebe1d783b1056a31f21d8c55b19150ebe2ac8c9887530ea41d782b518f50ebe2ad8c888753156464b43a7874e0ea415a8c788753156c64343a78ab232521b3c367074e0ad463b43a78ab632121b3c55919250ac615883670ae631021b3c55d189d0d661de83590ae630fa1acc55d18990bae1dd82eb0ae630f2175c55d18950b9e1db82e70ae630ea173c55d18910b9617283b1016e2d2c1d342e58a9a2dda159c2b3075e0d9c1ac8b48856715345ba41bb85d606ec2a782e705660b942af43a5874a0ea44b643eb800e1bcc1f543fb8eb61d441fd8370897f12fc4b9412d84be061c0ab812c8a63345c68c85310ac916261c285888b630e144bd89150b1116b612b85b10b5901ae12b807100d512062a3889d090225e230ec257016202340354507845604f428384e488d3097c234461384ae024403544df84ae137a284c50912fd10d612b807300d5002600484348577001415d43cd84be0f320cfc33b13ba0cf20cec96f033a26ec0cf4611897625fa07bc0f701f50fce41883f2882310444ba40af84ca02ba307c68b12e112de25b897e898313044bf460d800e1c62305c68f12e10c4e189897a8c13000438e4601907a25f2137c26f127914b63c4897884e309c429645ff8dda25d22fbc6e912e9174e13285d28beb1f1c4bd45f38f8625ea13bc00104ed17c63e2897a8bdf1dfc4bb45ed8efa25da1f4c3e912f117ae3c989788773097c0964315862a25ea18bc31712f50c6e18d897a84d309a41dc4319863225ea24fc25700d500ae128802a837b06f44b8417984ce05e2136c26d093d06e60dc89708347068c4b745e9833a25ba031c00300c5) (q (ReplayFast.packedGroup 6 0x812033c0670102081241dc021003e1e1a3efc97d1ad235bc6c286990d2210543ef844b0c7e20ec31d4309998e0c2466448fd8a221c9430443059992331c18288f592f2159c4bb453f998e279466443098a7e0c244bc46338c660ec23aac04712e10b7646682dc858f0b1c4bc875512ed23a6087824280d30804034820691c72fac600436595f20d922a5c54b12e1069601881c7034912be11584ae91c3135c2614717870a02ec38b461192fe13dc0f58610850f25e414389d90911237e49985088dc70f4437148dd80a2015406f48db9b2a34c46c183b711b30e7c6b948bd8df222f42ec40f581e626cc07a4159830e0562468c1450b8d231e0af83b8918b0cec4ec8338886710cc4bb41398272180218ac97b0636269c18a48af827604cc4578974915322a44be48bb81260cea20ec97912e200fc23b848900ae107245cc03d01ed22d64be8915102e22a208ac229022922be37b871b0bed22a63008a030bb922963fc86ef1127000c1aa8242912304c4115849a911f1cec3044225922e2422110c973044a26ac110488d826a0924100412391662282027c24f040100a602780290379045608a812313110b7e46b82de8fa725f412086a30fa5221e12c82a08df7205c499890883ef205c0fb41e58dee1bec2f441e3812603d2030c2b700c203ca0cac1e30512144c121417382e607940ca41f792661024484418b8bde062c0fb488592ee1cb445585ef0eda07de0fb824c83c725b4080808901f1076e5d28ba703b6078c12140a9833602a42f4487d840202ac1024435820a041c4c443f9812210d2026c04d07f225e2370c97f10fa1b8426a487d92fe135c260436584fe0d940848b088c93175c324857f0e311f8e26b83128f1b099c1264777903e278c42042a78fc22e4c4b8896f16fe1f141538b9b175d160e2c187768c7b160c31e468d8f1a1a321d8c7e30f1a0ec21dec5830779155e2c1855688c31e34230464d8fc219322acc78f0ab10ad63f0878f03760ad465e43a78f1e0e9a2a9c7e10376154c60c43a98f1e0ea2337c78f0cdd0b963f082e490f71f84153433783761f8419b40b78fc202da173c7e10f1e06ec173454d8fc206ec2a645518fc206ec2a8436783761f843c7836719c1156e0dd87e10ab51a760dd87e10aa6304a282c7e1037614121d6c7e103760eb21b2c7e103760d9213fc7e1037609fa32cc00b0cb11a462c1869c88cf160c23346478b06191a2a7c5830a9d18ee2c1863a8d1f1f8c34844fb8fc61a3a1dbc78d076d0eee3c68d37077511b63f18d62873f1f8c6b2425d89f611b41cf825d0a3a0bb20adc15b077121e611d829f066921de4ba84210e0e195c12085d506c1110e221897490d70574112486988fa3012432c8a31152262a431c24d0dde1cd443345f38e721e4a2f8c5f3143217c2430c7b10f66090242dc96d016a03e242ac88d112217da421c9790b0a235c296435797ee08fc5fc434f869e0d5c4c44841870a0dda211c97f09f2108a353c97b19de0d2c353483f92e613fc0ae821e907b205c37785e0907712ac6ca48398e56093241bc1bb0fc20eb424385050b3a2e4a41ac077045a0822419c15d037d20c64ba85370b92175c209482b9966335c410ccbb1936329240fc38506f1204e6698c9b0c49204620a863f08961f7a407c52106c1203613d889490031d3c3a982408ef722cc3bd47f786f61dd415f874a8feb14844bf894912e91f6e3a8889a8c9f22ac44f400b8fc2193c3fa8b910fce1f6c00547f585ca002a3f3c7c516f91f8e6ae882d1abd1f865a1814516891e3e3c789768f1b1e344bb47df9bea0cc23edc2a7016d1f662ce8b7e8faf23dc47788608fab221c442824c82132c840848b1e8fa71c8426247d180861f3e017802a881722cc2054085853a09da036c08500d91f362fd85f913151f2e16187c9872a1582180c3010485020e041806c835306bc0d485a483af2e940eb8ba68f8f16745c985548d4f33dc6858d1e84ff2be413f43bf823209aa0ddc3bf006606ea072cca5197503865d286a7174d00e6072803901c11f165d281cb174d1f0e68b835b1a311f066b78d7e8f7f25b404980f28f7b0d8c1d947a990661e4a254cd17095234623b5c76b09951e8e08c82428f3f22cc44b41b188f206c426547958e5a22ac3b847938e3e18223c8c2c5057e08ea3c7cc5f086631823c6cd39071634ea077c9770e5a03ba3c5c5b304811e261e580fe8f0f2c8458f8117822e047412147858bca09023c1c1d504d91e066878d2280db01b424f477f808a1b9a3bec38506e51dee192889687c322fc1f04779873a1582156c2ad04851dde34e863b082a18fc1b1844b07651dd61bb89df06e51dce5ea8bea8ee313140f085dc8ad315a413a45ab8b5627fc2b7476d92ee22ac396818b8bb6062c2f7476992fa22ac40a87088ecf25f4396862305511d962c6876102be21823b0c97309fe05742c6470992fa1bbc384475f92f624ac2c5475b896e13e44b9474d8ede1da42ee474b817202ec11d47498442270c1114747817202ec35a474583ea07cc352474392fe13e417a474192fe13e4214473f922a25fc29481eb0a4d17fe1b08a0b0bfd1cde0f881ef0d491cce4b9822b02a6089a32ac6550ca20902397c183047516a604a80930b511c8e4be898b089222e42f1471d8e0a1c34224418d835615bc0c686ee8e37) (ReplayFast.packedGroup 6 0x6ee66e89bd13ce1a3c1d8878f03761f841da8d2c8fbf12543ef483793ce26f441b4583892a160a313ccdd0c4d0ad64f389bd0d1e0ad22a9c9bd13ce154a33bccdd0ced118e66e8462866f26f419b42e7937a279c173454d937a279c2a64551937a279c2a8455b937a156a34ec9bd13ce1a72282c9bd13ce14121d6c9bd075909fe4de827e890f279c243465993ce1962005c9e700162f245ef4415892a1052225c4950895288e66e8ce49443279c5e34a1f93ce2f1250eccdd19cd28662f9897888bb195c4558949103a1d4422e49d384f622822ddc9790e6a1c2c4fd83c288f711ec2dd44c192fe13044e984b8942f0e641b8436793ce33744de82e70c4e14fc1b34811892a191c4084a0f88fa2f82506c1eb12e5282e29489ff06252826456864b112d281e24c85e8940722ac4bb49ff922a01f44bd49fd8c361cc24fcc8270b3115a62ba856893ef126444b49f592fe245c49c49f38d6a130a4f8c8ab103a225a1d0c3a105d927be40e864e921b04bc1dc453f996214fc6594495892a25ca2b8cbf10ae11bfe4bf8949104e173a11fc6ff121a03b211ec23f047a090a4f4c2c7017a0dc41ca850f12f1197632e818112e1279e5dd81ed177921a64b98be317de21a20f6c1ed12e5279614d823a90631c1c41849e1849e14da4efc8d91b05277632b859893b725f443885dc8e5f061439749d78a0e275a4ecc5770ab1275e257824300f60822029c05301bd27564be887111510cf619e89b1067d27465e6847d17aa238a4e6c249106927261bc89e306ed18060a28600938b2c8458f86070c0a262a1bac39d016a0dd24e0c39d016a0de24dfc4f90b190d961b289bd95c602f457249b997ae2fac4c744bd89f212f24dbc8fd197d26d61c289b3816a0dda4d7c7570eb20902214c4f909ae0fdc4f68428935b08ec4d5c091066926a64be88ab0bb9269e35b86b90481269646788151135268632f85e4933f051426247f387020dd2266c3550fe613324cdc2eb1802305a056c0ad04850bae34782ea8ab31a3c2ac43598d1e0d62334c68f0cd10ac634782b085cf1a3c17343678d1e0d9a3c6c97b1236132a266c78d04850a461488276898f131c266895480bb016c02e821c9333057420c499783e2023c03549959a4618e44c9c5811a05264627c89728d5f2e943578ba683bf25c42c2870703bd263e23e8c00931b133c13847bd8d1e35ec2b28c01182e0bac6528cbb19a2339467b8d0b1a3e11841d78d830d3215cc2bb85590c4a189c31786331ae235fc6cb863b08ce10543de844b0b2a155c4c3cd911b2612ac6b586348603331c66480c30601261648a86fa9307051440b840293031bd437e898a814f088c053821c8d83209423440fd845e08a44c44087810e03f235fc6bf0d820902268ccc709a233224b5c97908fe25a602382ee886f121421b889c92cf11fc4bc47ed81260e6419a47278e4e1fb42fa468f984a093c61140b78d1e02dc4b28b9a816f02dc5d94965974a2e9c5c989cd172112162428785919a25e2351c6a30f09258e28f877c92c325f4311872d0b8f171c51784c492bf14a448a83168bfb17f4301824c894314a425085ce92bb079c1e9815a83ff01f412482010223273c0ff40e992de00cc12481a281c7038c0748318821b04440868318878308ec3a583c085270a4c13b40b3830a02ca4adc97d0c02286c2f049598baa175c120495792f2011c1ce82ee92ab07240e2898892a72074209890892a30b1c1b94067848612bc03d805f80ce01bc02f80ae851325b41cc8288929f2dfc2af896f175e2ec43e28b910aa9125e4b88273092d2536230804d9a3e34842c08d030c5d0126026804912d9252e14082a08fa321843e8483992fa245437787a9116a187c41c49439b22153a48cc20713520822486c1cf03aa0fba3d3cbf7047a2fe218dc97b063226a418d465b8cb62f8c5f7473192fa245c262471d8a522454308470f85360e5419a44fb817a17da26cccc719921e9c4bb43bb8e1225f437784d9140a24ac2f182bd0e620934387831a831b25b438e818c873f0eec1cf43a7877613ea175c2eb074d0b961728bb28d1f02dc5da439f873e1a3a1d7c39f1ae90ea61d4878f075e32ba480c3a9195523f61d48ca8876f34cc1db4485919e12144b8470b8e1625e222ac41d08a920f60b0890c8fa3050447e440b919e209c20547a9907a25f2059c0b30fa117ce3a785f28eb71d5c3d446bd8d7625fc35e875a8dab1b544ba469f8f6a1a7a47fc6b90b6616da38ac17b0e291ba637489748c8b25fc48a881711fd0cce199897689d314a4274461785822462020c041120105661e981588be317c44bd45ff8bfe25d22dcc6b70c2e19142f245af8d7216e42d785b691cf148429488e70a4d0a0e21989650505157e326855e8b8b24cc2e2493d8e5a22ac2ed493b87a20f4c11d49398d76170249bc97f09aa12e2494c4d504ed248e48a897e923b1cb44bb491987a20212489cd31076d2436486897c921f1eb44bf490d8dde188430049078c361792482c9290bb10df61ce837c920725b407c899f01f51a3634684fa920302cc0be87ce8b0f0c14184898883230eb428284870f8a2e42026c04d0b0e25c20a5c14b032103f64b680f9134203f202fc05f00ca0812142c43305091d2640a88cd0dd911b668f846188da34bc23040818e9225ca037c06f0132)))) (q (q (ReplayFast.packedGroup 6 0x1c2e4bc83e50e1615e41f448b7916e21b42ee43b192260ec2561c901197d2a8e018819c8c3b2a8c268457b83ea18721e1c57b07852b06058823a9377060c3f0437d81820df20f0c4990bba13140f0818a930f060c4c348bb89ae106a447c3b504011c9627c88ba8e070904381861b098918564b984f903e626ea2f2c725111d0ece30a85e486c70d8c1d94a3984b2024c1cc8a38957f13e44d54abd964217f458f49eb93d612e255dc27f0aa92ae665f8ab799aa288255ac4d700fa081225bc4f5096d2ace64d8a0e929b18c44a64aad9a22348a481c3990126240a507c55d14f616542b38cb30c4915465e6855113b2283c057461189ae184253ec6250b2912362468ba4943b0e541b847d1849a0f742e947278276050c3e8466992f61fec39343a98cd20ea2158c2b1075119be334866e882b0ac433743ab882a0eaa1b1c41506c519de50e867694af287467e4a21943a33ea172c2e5144102de05b8a2086b330741ac4a1f9762287a281c50312e5254e4a48952892f233424b4a1583ce29f23d4c7a912f5023e047896c89db13b44bf44bb897625fa4dfca1512e9048e46681228c13206430449b994ae25ea4cbc9bf12e510a6214897e897b12f44bf445b92ee126422d8416907b059441e4753869213fc1ca808b05460d02058c0b1132d10de24c84368c931d4c324475b8f621d6a0a4c14502910b8e02482e28f4f1e9c4b9468f8d1e1a9a42dc9b912e51d7e556815a8ab3329c2a6c54d0ab115de1c2875e8917122c2bb443592da10d442d48b992da040c45c4ab189ae07fa557c1f100e20802002cb21163e00143c34a23828a17b2147c3850ee909de14782768d53093c2fb469d92de05ec35440af8d3a156203dc07b015d1e9e5f189b88c4f104c4c24553828a0802175c55305d517b64be88ab0e5a13122efc5ed144e177a1abca490c4e1e9c1ab40678a0e135c033499d89f228f22bbc9af0e3e0902243c4870ac915362a6847d0aed1dbe46c8d6f1b0635fc6ca8d91089718ec225476b902a25f22f3c76f0ed506860d0899d0bcd0a9e1538a1e929f253c50f459599a6288a288c8ab0cbe19844d785108adf25c45c987c506cd155e5908b1f0ade1e1a225c4670aae10542ca83ab08960cc2556c1450bc106664d0814503312aae3c887c895532c8458f86050c0e1112553c48b0b2d2a9648d897e885b1d44163842c9547099c1804a7994f225b254dca9b0ab1269645589a4800b00142fe4aa1834605142624a5194a225b21d8c39f07612a7e1cc88ba81e7096407940f58126096407a416382d2058c0b38862931f263c4b949b3873226ca54ec3af1b052a6e533857690871ce44214a9996fe25bc4b88b930f8a29da54bccbb14f504865908121163d2a563a882c70f9225e2549c0bd06c12a4625984a50401259e4a48485103a165c32786570ea2259a288c511113d2a3e4bf84f505e92a36076833e951700c40d14a8998360d62216c42d06e12a1e6c588751b192a1635a861095070ebc3ef496792ce25c2540c27b0a22227253fcbaf143d29f609a815a8977135c25d448d891a2e9a53dccd1144529e612c82d68adf099c2fe41ab90de21b44b687070b0a15bc0d582d30ddd29de2aa848694eb0b1c3e44a7383de07c411d4a7184aa09aa537c0330bb5227e44d8a13113d29b64558815131a284c44d45438ea2150a4e7c9cf043d26ee0ab858c8407080c4dd820494d7121c5eb4a698102144c2574a67890e15ca3d2c3ef0a6513666638cc909b21e944c544cd9a2e34643e184cc8c5b155c29dc59508950d5e1ab830089b7329c65d44cd8ff21332139c97104e614ea24bc75d12e2136c316849694cb15cc4ec4a6399a2288c67b420f841a083c19a48099012288a3d4c9150f51298639689a890cf1bbc433469b974a2e9c0ed82650d35297e685846c8a670cfc19d82950a65297660b82ea94b70a6c19a420b895e082a52cc29b04ed263640a864e89db13b42648526817f092c4c6408f817e023c0794543902a150c4668a130c9d150e466854294af1cb448a81b094ab362c43a8d8c8d1f33e4685804d0d1e347a3d1c959048215fc13a4123904e2524091411382261e8a091c64b0245291639688ab1489294e4be892b0ed1294604980f4949f090447fc5bf11fd28563838443142a14da526c72d115624ac2624a4b8b5a0902524cc9b06cd291e4ac81aa948b18844224a438c4a189a38fc71f111d29063f285f08fe70e343f9493992fe246c49c4a3f92ea252432586bb0bed28f6399853482471d440914a3b8e5a14e2497c92f13151bb640a86ec90272e4440989709473144c25f4a3784f626f2409c55b1025250e34988d9128528be2a7881094531a343494805901620142244a2592ea252422149e78f86090c1aacd1706aa34624dec8ab0ea222824c2c7ad1309204e24387d9032120266598ca71976204a2e6c8090b99250e6c18d6f121b36546bf89431021224e68b8d190f86224c254415182a224323d4c72d09951cae4be816102ca18843d446a192fa1cac4ed46098e4a1ce4304469b8d361a841264987826a257211ecbf7047a2fe23f0c13507711ef6132824c8b7716ec126473b8f5a1cec3ad43519a2e0d4468c478f92f20f0c4fd85ea8d1f0d2c676463f9af635fc4c344958c7e112a1dac24f0bed0ec624a8cdd0f7906464f389bd0321) (q (ReplayFast.packedGroup 6 0x13125a6c4d703d6017e4bd807d06260c5c43e810b00bd20c64188974945f36446e48a2e96971a944b14b4985862cda136c0fd09a625541364b4792f601f4189805392fa207459440298052014a38cc27b048226bc4ac8718921b25f46b4890c80970e94403804b13912d162198312968708ac0e18178968310cc4cf42ad9a321f0c156439b8a3a0e6c1bd490d9ade243259fc6bb122e173a486cd7b09562432138c51904e10a4e13c8292967b25ec26b8312946707ac07e820684a30fb40df803f04a100d60df80350541226651988988d071a0c59dc9c703712ce61a48316966f0e144e044e583da1aec2728972966b22ac4bb494f903a28223e3c7c7129d24a6494823a966701cc2bd4b31905e25d23cfc64b0f3d2cbe688868b0d1a1a4c3488331092a18ec596cd951b0623644898b2b8696348a594c52909ae173a53bc4f9066914ae294891709810e4e455852a86732e444b8896f16fa167453b4221854a1cf419c410792da041c1c980f8814725cc25782430936028c11043cd8d860f32593c3d314b92c96349876e964734842304b1d849e01f410042258d760892043c259010d223e17e80fc83b305140ec888e95472a8c1214b1b8386054c0df496982a60fba07dc96d020203ea135c979074625a2123c24704d52c664b8817f08ee2b9258bc96d12e6024c12c8b01032918fe12484af00be04f424d444b9af635c46bf863f1b2e112a49fc93f12fd16864b88477008e1682519ca33112d1f1e326897117262e6c3e34b15817a0dc23ffc7ff12ed2c4e4b6823b0182010c0304a6194c225f23d3c2c713e225da1e9c3650c9a2e6c53f87a687a30f4c1e8874a90f313fc26f898710f12c466ca81db8c76076a587c5230a3e14ba586c4df130e1a924aec4df12ba1a92583c8511af52c164b781c700622a823c5c61b0f1502be5f180ae81e725b404680f2834306844b74b0392da2c2c084855a95a317542ff481199362b420edc64710221254417836283af0c1c136407580ea127a0e8cba5174e076c4b7859d12e2075c0e84b0192e6054c2c64aff8a0625cc049851295fb1d2c1c2837295f70c94450452d86760e942964ae5838e00fc1f64a6587322722173cbcd12e62f8c23e82e693c32be44b68b0b021215424c1cbcd12e62f8c23e8a64818f0b0c063428b851625f24b0c977117e247249fc4f707ed237e28f8af089170f1424548b583d625ca073c48901ce0bba341c2610d0520660488aee8ddb25f445688150bc9191623186788a1313543a1444992fa186440d84c4845f25cc0f584ef045e088a128c1530485031e0638977103225fc412897d0e5a11242848645116a211c36286ec818f25dc4be88bf103225fc41287c9018e2184128897309be11344be8a5913061bc240cc51f0f911b06257830301f9073e37e81ce8c3f1d2c1b9460581c21abc12645e592fa187c43981b2844f096c11345a184b21682275c8190bc90446127811089d32c843028b1e88e7035407f4449905e1f2a199c1450de10a2e495828a8623200c22440c78586031a145c97d117e2582063c0c7089a1f22141c97f0d76246c2e1405f895e017c12140c792e6031c57440eb89fe1b02063c97708e625fc19986bb0d8a1b0c0f6893f12e610cc4be88b511be205c45f8403028a04b44f0897712fa22fc239897f0806051443082510c920e5423b87c909be146411d80c705de0be419e803f01d60c4414184af0516126c275812509d1278628488470dd90cce32583328b4f136453d45a58b4e28042d246c185462662199c473127e25fc219897d116a245432288170b9e1ec442786c110c225f445a884f0d822564498886d10de1ba44bb88bf0a920cca412c97d117e18644128402927f11cc4a4897e823712bc08d80fc83a3074412145d984c227820e7c7fd0bb107360bc81cf039a2622088c111009d24463a5837891bf25fc3d688de8bb324fc48885d8949f0f14527418983122b92341c15f0d060a8257bc6f7009d1c560f787148f8f1f1c57ac7e714fd2ba64b6804704b22ba2579c1f100d52bc6161877888e70b0c28f87c880bf01dc02f43a1898a11cc265422789e60e820fcc1f9044d1c0e495870295df25cc27b815d04392bb627b899890d725cc27b886a95d71bdc4d385f6933b26744b948e397aa238c52e47c78abe29fc3e38a1e810f25b4080808695d325b41d18a508edf340c347863908c20edc3b74ae792da011c27c8a7901261c3c0604ae5830e08ea571c73b0c4d2b8635d86f715b91bb64d786ec93a71d44455881513a520be290894912fd17ce41785f28b87170c51a85c095bf25b405a896d04b2024c1cc819495bb17dc50085c895b730041ac4ad98eb22a9e13d8aa6957323f455c4ad78f661ec413d8ad887571ecc3d8827b15ad0e366858ca7075501be037824287030e041c689c8876328846878d2307612b6647b88f311292b5e47b88f30b2d2b5666a86768b0f159c64e400789b2001c2c3491d923a176a1e1c3c312f12b4e15f8a5895a325e4658856714850e461c0839106ed2b3e180826509a115064d78540959b0e643bb4085857e0212565c399016a27221d5ccbb14c50cc61d5833081f7022407d43c387ca0f0a564c6a50e96184a23cc92b08f10bae5f182ea958f0a9439e87ec958b0e643924a4180fe162a23cc5b51481062e0d8818b08f1) (ReplayFast.packedGroup 6 0xa6c53b455586ca1552577c79106e10226080808901fd221e4b8815d110d21c64be872910e220624c7c98f14b91de616387510ef225e2575c6a50ac1210e421897895cb2e6c53f4819903225f218ac1eb12e503b64bd80ed06290f1e28f83c68f0b1e4459b476f852a1e12113c51b044d0ede6818cef19ee344459583a70d4e0edc46c86950edd2a5e161897714d3252441389dc8b8f171c4be4a6592fe147c36e83c691072fbc60248819102220c4c5433b915625da04cc9791962159c54b406580ca026419d48d191a225f2505c91514151a0616186808f7b09ec4d789f08d5f1abc3de4a3189aa22ea4a7c949129d288e4bc897116320b0c38d8242940b14a44ff8312881f22b4207442f915a10ba4fbc97d122a29824cbc4f511c123460a288d11462178a4c1c8730c5610c24b5c50309f2173a4b0c153038607024a5c9790ea21c2a49ac3c712fd1e762bc879c924315a43b4486b90961782056c97302ba00d44358aef00ca02b214ec979053a25aa486c94912fd1c4e08e80de8c53055c389427784f209da1d9c62907650826416843d13ed081610282090a52288a340c2c70d012196432858e915f26bc15c489592f232cc18086749033177450285e28b5716ac4b645cd926a1c3446585cc82ab05544bf47b9931624843844755890a252a38dc10f169d1afe1ca87a48943140c25046a38cae233c44a41dd847e0772340ca6d12ed16e624288cd050d01e64bd8079167115ae40c8972885725cc0ab899687e70d9454c43259b061a5458842d79532260a144cd83121906b643a89a883530e944e44173835a06a429c416d87de0d0204bc975012e22b440e894914120f7c217897902da25cc37b86bb080209844a486f70d761ec43d9832502e604dc57584010be602f4340896d0eaa0b5a0b9c24102e622ba0b6c0971292207450486bb0f621ecc19286230b721a8c0b988ae812f1eb43d887b30c46205c1f9852312ea1aec37b871b15ba2c3c2f985f70b9225cc281896d04c20a24049839914ca2b9407c833b0712025c121822b043e057c2dc86a302e605b44b043f392ee22fc40b89170c461cb442283f307121ec43e5838512f210ac29c84170ad615b435f86ef036a1b4c37b897487e725dc3e589b312f225b41f9864912e90fce43083f314d225c2215c9770e5a22fc2da87b90dde15b43e5842a94d325d44bb80c7024625e24fac56b12c1268e4bf881713e9174e2da85d28e3f20a438f41c192e206fc4d181c08f7b03843de81d09473192c4ba46438c86209c467889c82ab207451c40ad815a05541214a39922e1702020c2cd00811e763ce83e894230b0c50e49eb8a5212942e749cf909a35ea4e5c65d090a28440f8479390021e4a2c1ccf71a221a2c3468693165a160a10ec9cf0439203641388cd1019267623089398696347a03dc08b00f522d64bf89eb0a4d033e54a89f0819303240678312907305142014837916a267213ec94904fa1e7a419c4ff13590fc64b8858511ae0fc2405c979052a2d3c087833d12e5002646a80088f5325fc1e7851f151d1cbe0a1813f028a1a8c4be42ed8a3a0bb2004c80b00111ace4b8847110650bb61cb82ec8bb713e4299452592fe218449c440992fe1024292433986ca0ce20c8c837032225ba25ac16702ca042455e896c83c311f44b941b187b612d41ec874b03621a940f0806a8363147c3e581b08b1325f439685da836316244bc87510361176e45f8839082d162628f87cb12f21ec43d988f312fa274c4ba449f8c2625ca0d8c1b107b60f643a5897d096a147c1b9838b070a1ea403f849f03c302444b941b187b60f643a5851f036225f428f88f30f661f243d8897913a625d20d8c373071625f439685db070a0e2c4be872d122a06c441c83d912de1cbc1c2838b12fa1cb448a81b1105a16240f080330d65176e45585da907325f445f856d10711ace15785ec8aa71f2c4bc42e585ca2e9405b887b16fe2df44e58ba68a1b25c44b781cb0d65063e4b7850d031d0b8601982e0861f0c3c2a94505947225ca128ca6912e50776128897083b307740ec43d38a0a0f4a522c505164d0f0e0b083c283d324ac52241b783d206da568c9750e0a2b42572c93315fd07c65728970810f021c4b6407583e201d2570cb1b12e11e9e16187a6945b1bdc58e40eb88fe03aa460cae112e9107e20f897e916f22dc4be44b7896e25fa23cc47912f51846308897e8e3f1eac38f415b87ae07cc0ad45c192fe173c51685c088cb11944bf43cd8ca20f320e7c8c1039d16962d2896c8eff0b143bf4add905e13ea2f9cadd12e90b263d885f281670b24059408587aa021247fc7af11fd0ab61568d1696c3007400c81d08db7008c00f81d08d3b25bc34e86db04752d7e4b882db05b20a5435681bc8e4f209c4be89f1131a24543308a61108e21243938952807700ec08180fe937b23344de4b5d8a52245c4ff888c93a723344e94b5b87de0cf20dbc091036d0ae640e8392804f034c01382b896b30be401b82ee851325b4049828896af20744fa46b18d6225ba5aac97d102e245c3844ab3956625da2e2c8170b892d4e281881712112bae4ba864b15d52d4648f892513152d36242889c90272d344bd433990260ce2068c0d1169d049609283430dd502b60df803501592d3e4bc82f713460be22e1c5c312fd154e219830d0aa6))) (q (ReplayFast.packedGroup 6 0xd5c26f823b000209ec4f8897c87671f241d9894904be218439343b389be1e421c1c0bd009e25b403585d50bae125c17382d712ee09f44b783950eea0de425984b106490d5e25884b3009e25b403582e70baa175c16b897704fa25bc24b825f02f61b244ac897d028a1c845ae88ab0b8d0c9631484df0f210b9e28f87ca85af013c05e896d0baa01ac1ca82c7103e25ec4bb89af05ce013c4b680bd00d60e5416385d512ee26bc40f897b05ae2092173c96f10490b5e4be804f12da02f40358395058e207c67687c90a3e143c6068b0904fe193405b85d50bae0f9c28987c717b62a645eb857115122f8c42d8a5d064a288464d800b0cb610544158463092e1f144bb859f0eae2a9c4d7865f0d86289c4bd8b931a562be425583b3122a1cb44c28d031a1e1a2c5f18b7f1b3a09fc6b486a113fa17743468abd179a0b9c16b89cf06ae2c920fec84b108901ae035897712f2150c4be41fb8a3e097c4b9845b0a3e25dc12f8973083625ec0d8899112da07ac26181fb0d4a07f424f41fb872e097c4b9841b12f6050c28f897712f20dcc1c4838703f60e0a22dc4df15d5106e4b1874500e501ae027896d017a147c4bb89790ac62564164897b1082258c4bc82c912f60e1428f806b0e6e135c03e83db11c20c7c18b43838362147c20d8383099225bc4aa817f01d303a422d81a08ac7050c4be804f12da25e44bb85d51292274a035c6a50e6e158c0354497809e25b42ea85d707ce280405e89710a2625e42c285890b1625244b884970d45162e4bc851f12ee1d3c164884312f60e94420458992e228042ea89590caa0fc2289c395152e167c3e4851f13ba25da052c97905de0bcc14d80a502fa08ea24ec6ad00c6090a225c39910810d063ff89b2809b18c402642dd8d32112a080c91512f9013e080897912ee013c4b8845d12f907d61c289b2809f25cc027851f017a285c3a2842b01621a92027c1f5009e25c20fac949104e1272027c10112f22334413897309f2013c56381eb0ec904064b9809309f2013c05e83a30bce175c2ea88df0b1225dc12c8047007a03fc08081f512e62ccc1478785096610aa0fac97b05ba12cc0f981f485bb011c4a483e7074625cc0498b010b1a1d84121815f0a260a5416e873b06822a9c087858a8bcf25cc05e83f911be16222c5c48505e105b6011816c8b13209c4b8894913ba25da1fcc96d008e29e2027c04f017a25b449980b112e607ac47788ed146a140c1cc87ed162e0a944b8849d0a3e237c565877707f22bac50b897d12f20e244b7818307b626ec50a8977058e26e446b815f13060f0c431449d93ba25da1fcc39911de237c565877712fa25e41c4897b12ee26e42c4404f809e25e42ea88ed146a23341fc827b093a0fe402789790baa09ec46688ed146a147c4f488a112ee22ac4be449d8b2e25da1fcc04f12f223bc51a87390eba25dc380897c809f24cc2ea85d712e6239428180bd072a013c50c85e70a3e12c41fc86570c9625c44b7865d0eb625da1fcc8ed146a25dc24e897c809f25dc05e897312b2097c4d584b307f223b447885d50a3e09ec2f984a5072a175c47788e5146a2a9c42b89a114220b1c1bc804f0b1625f2508c0bd12e6256412f89ab09660fe44bd88ef11da147c393475b8efe050c3ad86c912fa0514508475b80020e541fc89ad12f60a943ad4a1191561f4a027c14500fe1b3402743f9872a207c1fc879093570e544b985e703eb07d455545e791de23b405e884106e225ec16389770bce284439345e7817a24cc4bb8371058e21044bd85d511de23b44728a350a0625e4164895904be203457589ab0c260a9403f897904f6233445085e70f1d28664778a35096607cc0fa8841155625ec50c8976962f25b41cc8b16905f147c41782829183192c4a488c0910f25c423f815d110e09640238b3a947724ac51d4b738e5a25da0a7c131029e0f6c1dc4b71872a1dda5b7cd030d4d2d5623e89d8927333bc4bd86311271286e4be8917102e2d541268a1b107915f64b6857d0e0e16aa5b6c7c512e101ee116834900f5062e3b8818a85ff25d44a48451059a0b2c532897281ef25e417f82f8806f00dc02a80f696d7005c007801312fe1354532462589ae147c1e784c28b2b29ec2ca853f0c49221e4b8804708fe221a2a3c547112e0b1c16a4545902a15121c1c649104a0902039c2cb0d4a1d2c039861284e3216442e85ea84971384125838304e12da64be8915116d1f861ed87e095f722cc4668afa89c701f4271465392ea194c3618a2496cf02f41b04b6592da0e6407c4231846225ca3f8cd170fe23462192ccb306490a8659d82a0905719c464d88fc864b2404192416d803a0a540b64393858e0e4c4bb42d792ee20244ee82d6864b32fc415428991b20c92081cd7b0d260a2201ec103007a03fa5b1c2ff111d0b564bc839505a924f649e897696730e641b8429d92f20e7414e42c192f20a6c16082ee8c0325c45c8859d15c9066e4348a88815325f4054819b114a1802596c3890ee927b629389ed07ed0ce619c857292c3258427c87a480cb25cc045806504452c9e4b08970963b195c46788a093b725f44ed872912ed2c6e3b8824c93fb27f44be4b11902e089238ac3d70e2919ce1c2861e8ce319c4339853f197d2bfe28f8afe95df0e7405a8aee94b7296c11d4aff874a2baa53bc3a30126) (q (ReplayFast.packedGroup 6 0x21a22afcd6919de25ec55b8a430d0e24e43468d11165611844898a8284df09bc3f587e90499151e1398bd517d6340c6b48cef19662aec533847b16aa2b0c4048ca716de32ec23084fb0fbe343c46c86391225111627b81eb0c490d865f08a66847325cc5f1847d046f2fac56d42358cae0d82119c945046e08d41198239088a2c42139c27314fe287c4b28aba8a6b06645cd8a1f0c0214ce5bf8aba8a2710745358b7f0b3a2db45be419b8cb2066a0ecc42f08b6196c43481d8876f0edc4bd450f92c225c2282c75912410cde0cc833689f7335c51044eb99ae295a24fccd70ced12764808670892f2404660448391fa19c2240c8fd198111ee6018a5c85cb0b945ec400b85ca002a05bc0b717b1116e05b8bda885f02dc005419183221592216c1910ae510760c88bd686cb0d942af427f86ca1932139c27f0abd04de4b88137028604fc467827287e712042a340ad815a25c21f8c4f9158d0f4e0a1879285d70f4c175405989f201621e4c8cf093d061e51d897a829f061c0a7439385860e4a1e3c1830fc10f0e2e2897e876b0f1c4bf42278906089a1d8c8cf0ea90eae59f897e86b324545024325903a10ba181c92711790b6640a89bc859f051c1e141fb83f625fa15bc58912e90a1e4608974850311ec4b6426b93da25fa0f3c1e70c5109464a385cc845f1d5c38f42198f5613aa10ac6b90d6e26ba093c2a717260b940938365153107ee4a48b5681232e4c17282a7012230341588a8907e6049a07ac39901e9066e32d819a83b32a24158419b83360ac20dbc97317c611f4331419984fe193201dc39912e6141405a809304b200ea093cbdb17ae15c208ac949103a0f7a053c97317c611f444140a594ee2b02048c00b17b6196a047c2e5179a002c5ec865a80cb205c4b540598a061bfa00fc01f12da0e64032851f0ac2007c02c80650f5a25b405a839912e613e40498745014e0652032c97511e601943d887b3101a1d444bb406592ea25dc02c801f12da17ac47b88f30f661ec413d83ab090a0a042cc849f12e201940ab897280cb25c44b68399011e25e43c8826b05362c4c06080a5056d016647d88f30f661ec4130897504f6013c1b04037806e090a00fc97511ee23cc3d987b1003e218402c405b852a1c6c299405992ee016433089bd12f901664bc82e70f7a25f2028c9710ca20fc200fc25f026e25d402785e716fe21ec05b85eb11ee23ec47987ad1a061ecc3d8827b003e2f341da8bd900b225cc27c81eb022a049c13087070e0a1c345f1805b12e20a9c0bf873310d2274460685f31b3a203444b8ad706b225e46598499042a086424283950a6201941808091096201440f5832512e10146167803f050e125c028872f0d6102465bf887b016e2f6415388690016196c1d48bd512e22f8c0f5847d1a5628743c88c9b036e15ac676836515320ec202dc97303d61eb427c805904be04dc4ba85eb11f623cc3d987b100b625d43d887b311e606644bb405b92f20e5402d8791152e024455f897104a20b640f8405b92f209ec0278a1d0a3e203c512826100b5049e13d8360822b0b1c00f897303d61eb402c88fb12ea1ec43d9827b0bd6013c47983b5026e0454252851f0a36145c4078a2504c225c409383950a1e25dc1d58485059e00fc1438497060e0c0c3978a32824f25e40cc8976822b10b44bb405b872a016c4b881eb090a07c4167405b954e25da02cc97311e623ec4ba804f0f621ecc13d8683003e28342f585e711ee1eb436c8977033225e41ca8a2503f60eac242822700b21e9c4be4059890a25e45b386d909f20ed412f8137059e07c401f8b59004a0a1c24b829b047601444d0872f00b6016435888c5045e088c0ec812702290b3e399897909f214d42ed876f0e3507ee39984f912f20e5403282c302fe107429a85db052a288a0ccc9d312f9017602e80250475007e4bb84fb0f6623cc47d89750f6225cc2f385eb11ee1eb40fd827b04be007c27c825f0332274c4be419992f20e5415f82c5052a26b200fc199059e007c27c804f072a144c15f82c5135a25c416c82db0db21ab424e42cf92f2274c4be419984f6116c163804f0d52097c16185130f22225c4b88499059e1dd4259880f00da09843568243079200c40af819888b725e44e9897c83f707ec17383ab04f6116a0fdc27b12f21d4440683f10a3e0e0450b81fa8d07110c4b8449d82a606e21f8c9710e0e0fc2167c791057e1dfc1ca84f9135a1b743098083059e0b6c06a80db093913ee47d89750f621ecc13d88f309f623dc51586cf0bd9181e466898c8bcf23dc47987b30f62179c4ba812312ed179e4bc85e712ed17ae2f589790c0e1d444bb46078f661ec44b785eb12f223dc4798afb12ed17ae4b789770f621ecc47988f70bcf0b9c3bd89af1049177e0a285c68b3f20444bb458b9642181c58f45898dee28fa079c96d073a03ca2b1c979080e262c46485ea893f0a0424289710372271c3aa449792e209840af868288b725f4483861b122e22ac43543b191fa19c42318679197e33541d843e780fa135c0f7888c876726bc3cf43838f3e25da079c96d008e03ca1abc2c70ea22cdc4bc42d78bbe25da13ec8a70b1d013e027897280d725f44558730809f013c4b6806b12ee0b9c2eb82d707060e144bd83b3009e25b424b806b05ce17542eb82d712ee09f44b7877f1292) (ReplayFast.packedGroup 6 0x6de1cf81b6847329ac11c421b843624ba215c97312da10ac57340c192da0304079823a8d33326c331468f92920b62341ca7b09d512264be872d0e050f5e40c8529168900de4b684850792039c2448153006d01761eb805c8cef055c1e44671958614d2331cca505e51476535851c8ca329ac243423797aa08da326c1810be507de48b81f6891723fc24542899966329c40482dd197613ac687868b132a0a22098c15d08fe04c231cc2c3043918de58a85f68c5325b41cc89730c2a03043df46258f221f22179c49705e5182e2198b3c8c133034268428392fe218414146018a3e285a2f5c7b30505160e4bd8cef0b05179e4bf88170755174640d8906885307ac21445cd82d2286a2e2cdcb009e37222ceca8512fd0e0e3a783828b331c1c31b8b7f03f108fe5c8897105f2156c11f45478a5e007c4844061879e219c4be403780c200da2a2c97317c611f454d4535904213ea291c47d11c509be137898a8a3b2fac268c47d13350a263468913051106ee5e681ba897f013423044918b02340c685448180fa1f8a234c83b03a110b632f8896881b3294240440192fa10344bc875d080110364bd8973085a103221acca70ab910b64b984f90a3e0f6c0f988e0876f290c1db440d80021d2c20d440b82ea1742200c01f0c1101360268938875f11c44cc43838e421a7a1b4c4d112ed0c0618088f485bb2b5416e849e86cb12942b04353929225dc37286c50d8626bc4f8897c861f07e43008b7e85f32e4429a42f3956e13ec16ec53f19750b064b6839d11710a86124896f0f3e25d214ec4df047508fe53587d90839088e1c284ac802f25e400b80150f220a7210ec2c7070507e61b28a7f143e25942aa41e392ea195c4df41dd890a0fb2098c2a112e104ae5c98aba825314a448b852681ef28e42a2404380ae148c28f851d0a32278c2238453089a010c07b812904c225c44bd8975024625e41ca88b3104e01f41c2897315d2137c07f8319062e10cc29482a90892051409881ed0d8a04ac4b9815703f21b22095c12b0de2000416080490e3104c64bd838500fa25d409189790252098407f897109be0e5441381310176048c4bc8b7112f504c64be8319062e257c21982a9094217040a2833f05361bc2095c011122103fe07f8970825325cc4bd897502460e1403e897112f2192c4138ae909be0774024803f008a04a436186c50e32000424886f10476051409882a9025507764ba812309be25ec1c2807d12e225e41ca882705820fb411f8319062e10cc15481450de2003c488412b87de0c5a094cb6716e103de021897b00ae25d409189790c96148c20587570eb2104c07b89750e0e2d244b640f796ce2dc2021c05712ea048c4bc8395088e209c4f185190a3a148c063897112e6102c3ab875908262c3c281893301ee0984383896d01261c3c021812b025210d2021c97512e61c1c4b6809304c225e41ca81dd016a00f402140f780ae209c4ba8523024625e4063897108161d5c3ac8413161e100409189790c96031c459882701ee199420140f7904e0d4c4fb4043808625cc28584bf044603dc07e41dd84c21c1c528405780ae192c4ba41cf93b2074453341bb890e266c23d847d06c106e653f87e704e506de1d787de82fb0e5400e829516b503fe1a4834503b9030e53387e70859015e061893300ae25ec3fa88b3104e225c3ac82c70926190c4b8840d12f216641ca817d06d225d42098b6713d6098403e8317064e0cac194897316b203fa0bec40d12f20e5402b897b0fea22cc4138897058e207a07fc969043903de07b89788187015c4bd87f51166209c44b82c7081a25e41ca80c3103d03de14a80f6818725cc02b897b069610344bc83951a0633bc41388b30fea227446588970eb20b1c69584930b1e190c4b88b93001632cc6ce8c0d06d225d420980bd15ba0adc37e86f500fa2f3457c847d05ca2ba459b827f0cb62c245f180a717362a241d4882b08c619e44be8d69018612ac4af8359121614a41a483450866260426c811103a2162c4688a7f0ab6273c5ea8a6717d627644cd8ca710122b0c65d84eb076e326c52140c3979a25ec03e824f1166209c4be8d690d1a030c42385e11352202c0a2866b0e521abc5488b7d1b92151a061c97b104e27ac5a386ff062e12cc18740578fea22cc41388970926015c3ac89750c4e25f202bc975039e1fd44598827112e1d642498413181a227446582c71a56163c3218971081a25e42cc8b93001632cc6ce8d03072a015c2068979072a1fd44598827112e0b1c32189710b320a5417c810f067a25ca02bc97317c606dc23e859d0032006c5b0803f16b2030c179848907e60a6c64d8b1f00ae35ec20a83ed112a078c14385f3179a1bd41728af90a62029c26f827f15122e6c4db8a7f15aa2f5433c8beb1336329465d8a7b09d6343c31c8913073e03fc58484690ab606e4533815713b208ec3a58a4302fa207c3478b7d19da11840dd83af1b060b7207fc259012602d407f41e392da09640f1459d9166190c4b8897915d225d44598643104e227444b87590926104c4b88469106e14bc42389f688d3209c36c804f12b214bc42b846912f916662428477113916260e381c30d7d0d4e423884f0c150d36356834d06a625522b5c9f512ed13d64bf84f509750c1e2b58307095d15ce544882a8ad7223c360456588b6))))) (q (q (q (ReplayFast.packedGroup 6 0x326c3e28973056e0b8c4be891715f209fc32b864b054e116c5c98b7f0aaa29ac4bb88ab0e562ba44138871157a303412c8b09148a329465d8571151226dc330865f0006218467785350696340c217865b0cde20ac2318679095635a427c81811a561dfc1ca89491b3a0afc34081dd05a2272c16d8cc70d7e26b453d812f02b62f8c6bd817080d70de41bd8365017212c428b84b300d607c4582846b01d901ae35f820d019210cc03589a9028a21d436481cb02f108460e0850f02be05740ab803f03e2272c3eb87f703ba11ac1528517066a0bdc546821100aa091a106c1a3041a04bc2198ad3047505c62a683b6800725cc15b82e30cae25dc413897d115621c448b872b072a060457480030c96195c4bb8af904fe0a9c22d87c517262dfc2aa8a6b193634ac4b982b705c635a41a58d030ae210bc32d866f05c23034544882b196626dc4be891712921aec28e8ca505ba19e43468be3104e0894496823311561cac5748871157a12ac02786d509f20e546ce8259091e2c2437c854d09b220240b88a431a1e2c946bd8b07054621644ad83350a221b3404a85b68007143c00189cb049a16bc28842e3929225ec35d891b104e151c17189770b2e211c4fb42e3856e25244bd897315d21aec48d88270a8e24b4498865f0cc20a0c430804f0daa25dc4be87270bda298439687570f1621b42a4878c83f70e142c481c70386128403c81fa85c325f42a1897685af02f440f42ab855625e215bc97912fa150c4bb42ab844214b2138c637008625da132c395103d08c640486a6841b281c55041dd92f625bc35d894912fa245c03286810b1207720fdc17d0485072e1068a5a836f176c1a7834c82ef040c0b3855682eb36746e481db1a56236a0b7c92d104e162c4328aa882d32fe41188bf682cf008c0108300828f051c0b083688207059c0b4836881eb006400d8300819f210405c8aea812f01cc4bf80f500b2033c0bf896f012e25ec1c28acb050e25b2067c07312fe01644a4810312de0604067897681eb01cc0fd405980e601644b7804912e603d4143897e820725fc08a894f12f20b1c3e4405992e601cc08187cb009225fc48b86bb03f6252440e815500b21f2416387a7072625dc0b7865f0c9e218424286b712f5040e039897f039612ac0db8d2b15f209fc024897301ea25e42c28b93173605d42bc8cb10f8a245c6e4894902aa2f8c2b28d0304ca25ec67781f506962c24606828701222a245bf85550a3a1274561817708c61a1c6878d2312260e7c6b488d9020611845b789770ace1da453d84b50ab232ea132c9490f621ecc4e98976839701244b980f512f201cc4bf8009102e06dc2c289fb0afe15e448b86bb12921bfc496885110ba217c131897b070a0aac23883f512ee072c1f6826111561d440e3827107761e6c3cc874d06060992155c9790a8625da132c5630f9a0faa131c6bb0f621ecc430827b120d06de03981fa82ef2adc2c3866282ab25fc35d815482eb2bd40fc417199362acc2ae84ea82d7167c317407380e607ac4b9407380e625da002c6db000903b621980ec80e701cc2a1897902e210ac039854312f21f2453a81b70a8625e434088c311961a1424288ab0e5a102c49588150516294c53086a312e625bc437817502de05ac44b893d1282252459685490f9a24d405c86f30dae1c1401381cb0c1905d6455872d08160b8c2c8830b04c60b84286893d0ffa15243e686f30dae1c143064171836e1cb4039854312f222ac117817102ea25b42ba88ff091105c60db807302e105d60ba8177073a02d420582d7058e168a0b8c72d1256150c4bc88151156294c53085ed10e21a8c45b861b04ca04cc0b8816f02d6150444b88cb12820aac43785b50f9a16f43e886d70a922472155c96d073a02d4155893c84cb122c1e2896d08f20e744da41b7836e25ec4558385152a102c2198480836f25ec039854312f22054132897b00e6150c4bc8049051e02e415b807312f625cc45581b702e205bc44c89490e810ade3e48aab0d0205ec24286850d7225ca132c96f051e02f415b8973097a14a430541b780e6205445582fd00e625ec2a18979051e02e44b98815115601243e48395155613e411384bd0d0205ec0ab8129090a1a1438481bd04ca131c3568b5f036d0bf635d8917129207dc09f81430c36268454082f19096256a0dbc2fd05e106d668784611656244c0db4073809225cc03987cb12f215e407a407392e61bc402487cb12f203d42bf86d301ea1b9c0da83e507b20f6c039867287cb03d44bc892b076a1af400f804f0cf616b43b441b592560a2c0da882d07b20f6c26a874b0c2617b4228843d028a0dcc06e80db0d6106d6396892b076a1af400f804f102e10045b4823307ca16d42d689b90be209043fe81b50b36186c2dd46d392de0a2a2ddc6f30da50f9641e897907ca1c2446688890b7514ce2998a668de325cc4bd86f1117625ea378c3d907b601cc57e440b82ee102a305c97b070a25bc45f8623098a01f430546e7859a1b9a372c54d0b3d03d607a896c8a4b197c29246c1890e1342314c9730c5225b235cc4f90d6f16241f646a98b2a33da347cb330f0917360b085cc83732e6c0dc467b8a861a3c200827a82ab25240aa41cb809219ec0e583ec8d4705840b287088d3f1aec4bf462984b218a228ecbe30a3a25ca096c1350259) (q (ReplayFast.packedGroup 6 0x35fc6c8854f08ce0cc429d83bd0c6a22ac0f18633023a2e4c093416382561472093c6e50c5d022640b8abb075a2e4c5908b1f096a110c46b867d011103be001803b12f6035c1ca82c305ae03bc0f18b9281df35ec4be84ab1ad234ac01d897b0696340c6778c0d19362dfc43d842f00b21aec06b817708b6196c20a80030aca2a2424184630cf21a345f182e71b920e145658b0912e6205c4b787c512ee2aec28e8ca50cc6343c6918913128611843538a0f1156047457c854c8113058c2e685fc807725f402c80d712ee00ec4bc82c9011217544e9408980b225dc01d897912fa1cb440b8b690d76035c48b8547126224b436a85490606101c077403b80b225f44bb80d700061f2c173882f0bd61ec401d85d71156122201dc05900061f2c41787b105ce17ac4be89770e5a205c5b48d69181a326c5bf887b085e1aec06b817708b6196c20a85651512120c48b8547126224b4695896f0f8a25cc68186d501b215245c983030a62022402c86bb12fa245c06b80030f9620bc3d882e70bd603644b9806512de05fc01d827b0db1022667684630cf21a34093851d15762c2405a8088824f35ec2558dc9193625dc65286631a1e348c489894308c2347c685812719ed0226161839502fe096402389d301121152093c9d3024e32cc37c8cbb0b4d036632a844281af01644b980d715d225e4091897681af01644be894912da02d4001839912e6024c12c8b6500b2245c4b7817f0d7601940ca8acb02a6070c06c80d7043e02ac0d14175993625dc4bc8cb10ace2ae202cc05912fe000c4bb8973031a25f41458623117e25ec5b58385019e106c05d80b906d6135429585c700fa10cc0ba8318836b2be42ad418d92fe147c0014179816a112a0b8c0490b0a0fd202cc97f000601644bd842912e501664be8171000625bc0bf897702f225cc02c8a950f9606344bf874508a20ed20c6c561074a0e641f4897712f21e644be892b119a101439c881511562934530861b12b206344a086f90ffa24120bcc0030a3e25fa0bbc599054d05d618e892882e3000c4b6897f0732147c0b889b512f505c64be800312da25dc40a88ab016a147c1fd839912de05fc1a08a4d0e5a29bc15784410ac1049e2fb88550cc2149201dc39516322c9c3d2400392e625dc001897f024e00ec574864b0dee22cc0b7852105161d044bd416f8be6085444c40a592da1854573403b814a25ec4b98127000625fc574803b0cae0e544be816f058e26944bb416f870a0b5c1bd852103c500ee4bb897d0a8632cc2558d69054e3034001897f014a25ec1a58cef12e613e45bf887b12de049c6e58d9d1a0615940ec8a891056118c33c8d2b072a1dfc346803b0ce2343c691891311b21a540ed8d951b0635ec1518abf0d6a184201dc2a7172625bc3e28b7f062a147455d803b1611056e274815a823b2c8458f84b50c0604741dd415b92fa2c8458f84b50b16180c3dc40a592ee3034093800312fe056c2908c9b16fe21ec2178a1312fa29d44d282a708b6196c20a872d115624ac40a877102de276c55e87c90d0229844e78b930a8612ac6b4896f0f8a155453585711512120c052415b981a05bc5bf887b12de25f46b48815095624ac45585430e5a2774530877110e22e4c04882a7157a1594544882b02b606042cb89cf0149056e4be881513ba02442a18c0d16fe21ec1538565151220ac39688ab12561dc40b78871157a298443a8a4d028a2e4c2558d6912de049c3bf8973000625fc0b883950546056c07583d5106505c66bd80a596fe21ec2b28a89196625bc093877f17c6000c4bf8d2b12e61f146e58d9d1a062be42aa851d15860a242a68b090c2a02920b7c97315d2049a097c81507bd049e4bc897d0a8625da076c1770a99032632588b112822262001c00312de252415b86f7104e087435d83950c962524138406b81160d24462400392fa0b8c1c282b7072a209c001897315d22be41a587c505c232cc35d89491b3a340c3d382d70db201ac0bd864d0da22f8c37986f70df230340f1870d16fe2e4c153812701221554544851d10562b0c6958b3712222c2414d897713e2165c3ac848516b203241ca829b067a0d1441b40c99b92268c1d5892d02de215c26c854d04c62b54653880919de19e417986a7036901ae4b989490d76000c17182b715d20e543d382d70db2245c0328589104e17dc0f18b270d7e07c4018843703c9000e13f842f05c61f1415b89730d76252432f864b0cae19840c08b7f054e2e4c2aa845b14d6196c2b88c9b0cde209c001828303f601ac4be82e30696340c330894915f209fc32b864b054e116c3e28b9316fe155453589771936197c001828319de15c4217865b0cde0b844b98c0d151220ac2318679196626dc12c8b091b9234ac41382b715d2367448b88ab17c6147429a8d0f1a46244c1cf8d690e5621c446c8abd0fbe1534118846080d72c9c0e0815d1af625f433089490cbe0a0c677864b0cae34ac15382b712e60b8c1a587c505c232cc35d8d03122e12ac03286bf047203d441589b715aa2adc33c8d0f1a4635a451481748007197c32586570cc206041718385056e0e54170897309f2089c2c4800310c20844330865f000621844bb8973056e0b8c4be88ab122e13e42c482270cae192c0278181104e1dfc1c283950d76252413089c304aa094c03582e11966) (ReplayFast.packedGroup 6 0x4fc30d865f0ba207f456c409180e600dc16387f50f91023619b8a7e810b293c06a896c809b0cec4bb80f3016a2c2457c827f011a1f140258815010a041c5c98b9b14fe116c055800302aa25ec1c28cef00e600dc1638973181a12ac6ce854301de32cc6958b7f012215545358571151220ac2318c9b1ad221c45f1851d018219c46528ab319ee01343ab8759134e205448b86fb01f21edc30d865f0ba20bc456c404d9b962cbc6bd87471ad234ac4bd8c0d04fe1f145c98b9b14fe116c2aa8a6b0ae22a24677851d0ce2326c6528ab319ee3444595891311b21a2c1d389b7070a1f7c230834b0ea61f2408e80eb0abe01341808517084a109c18286ea820f233c32b889c820b192c2f940f3806e25ec03982c7070a0e541bc40c192f62be42a68b21163e12d455e807d0c061bbc31080c081df1bdc325816e8157000c0aa897b00e625cc046810512d902160398037058e1fd43e44073809625e42a18976806f000c0258085043220540398037016a25b447f827b0676225a01bc04b011a25cc0398107010a25dc40a80031156150c536842d112e1984245896d04b20e7402383c9006e055c02c407392ee04b4001804b02aa1fd403989471282284c0838085015625cc07780b5017a049a077c04b14da251c4a08a130fea000c055808d01de03cc596872d1156086449588150eda17bc37781e9108a0934442861b0f4214e44ac86c70d9a1b2c2c98705043609ba079c96d01e6096433b8aee825b000c02581550fea01cc4a38941142602340838085015625cc082828f017a25dc093c96d11fe0864495881511561cb44d486a3091221bc2b4850507ba16f43e685d30b4a1b5c1884107809625e42a18976810b0234093877f0096000c083825102aa25ec67780ab12e6303457c827f085e205425587c51b3a34ac0828b0912ee326c455854314da32cc4678b93173629fc22d865b082a021464d8003009605540468973181a2be413f842f0f8a233c5c98b9b14fe116c32d8415090a25dc2a18cb3115625ec0828b091a561dfc1288cef102a12ac6ce87f512822524147815b0ab629ac2b88a890a3a19c46528cbb025a25ec14780b902f62aaa096c1f10f9233bc64d8a890906118c4bd80b91ad2372c15f87910dba04b46bd858314f6092426b807d026a059c1054085941210b444b8b7f030219842aa80f914d6372c2b88a890906118c6b48171010a29146bd8671194a2cbc65d8cf714fa2f8c2a6408591562054426881908661c84042827b0dba095c0b1823a82e322ac40a8b21163e12d40ad8603124e1da20b1c6b5109a1d7c294893e825b1d1c1bf4127809625e42a18976820f25cc574804b12f2150c4bb410584b21a3c59b817b02ae0ec434040f98d7607da06ac2c712ee1d644d783c50b6615dc4e040ab902a228c461889e812f118c343408d811a25dc4b7828a811b012c40a808d12de192c45686f7000605544bd80970a42087459b896d02de25da04bc08d12f60e143ba896f0dee02f451f89730e8225ea046c04b12f2150c4bb404b8096000c28f81548097000c02582e702a9012e4bb804b12da000c4bc873d119a02340398154811b25e440384048097000c0aa8105008225cc12c80b501560f641ed84d5011a15ec22880f9000625cc05a8259020a25dc0558041012e1354046857b00962bc406a40f992f20e74023847306f9035639e88cd080902ae05583990ac102ae4bb810512e6096405a8003058625e4039873d01561a94046857b00962334202404b874a201c02580d501f104164bb810512de0a2a082c1f512f503be3f285b5165a061a04ccca5013233da060c3d70bc101365c9897317c61f142a6804d1486059c07a8836815707cc0964059857e0b14060403b85962ce201ac25b05d9000e4bb800300b20a1c001805912e62ba40918978800701644a48977020a02ac077897b070a25f4001810712f2233416c865f006a02f44ac8097035211ba01ac0ef12f601644be88171156041454a8b1d12de02ac0838979119a1aec48b803b0daa00d437c8097024e1b3c4ad403592f2000c0bf805912fa25cc01d815d09fe11c435d848f02e2152c359803507de0aac04586ad05322d6c1d2840510ba11142f341078f96000a082c977007625f400180590a3e179c42c885d10a224c4496843f015603bc4bd896f02fe205c48b89730d7626a44ad8721028a186c4ac81a10daa07ec4bc87510f1e1d341818406815703bc4bd800312de05fc4b9803b09fe25b456f82590126097405a83990386041c5b2819f020a0d1c41f84d301560682077c059129203ba093c853109a201420240ef92fa2dcc02c8817122e00ec35d854710a2280c40c40d78e6a1e5c15d403b81ae0164143803a8113210c4ac403b80b225246958b7f10f610bc4b787c5193625dc06b8d7b00b21aec60680031a0605dc22d865b082a25f4255803b12f633bc1a5838515962c246b480ef12f232c42b3867508c619e434680890b8a159454481751a1e348c489894308c21a9c04c8ca508ba058a044cd7b12fa12ac6b48d2b007625ec1a58d0319de303464d8b7f10f610bc02c86bb01ae05dc22d865b082a25dc07789790ace32c433a84630cf21a343498003070a2b2c584881712de1f144b98be30aca2a240ba8d0f1a46244c46c8d831b2a2be4044851d194a026435384611ade))) (q (ReplayFast.packedGroup 6 0x97c048814503fa091c20187d50c92256447c8a4a82b320542f6818b028a056430f431192f207ac1e7851f132e25ec080897d09be007c219815d12ee0d1414f818911561d4418888150d4a1d2c0c583728667057423884f7079e10642e3829f06650d1e4be88150bb90d164be84f7079e0ebc43a897d102a245445585dc8157208c39c80aa848f25b405a83cb048d0cee209897e866f147c26f8508830b061405d87ce817f117c05f40fd838e092422c84d30dd603f41df4335849205fc2808aa2866325ec1c28812811b25b4585810901190c764af810b06b10c661328978862b042c07743118bbe0ee2187c97b09ae0c5a185c97d102e275217bc003179a2c240dc877305ed00165848004861314a453042f3899213bc26181b10a4d063616382f282e706340b94307858e0bfc3a44305966a1a82181c3cf151d0bf64bf8b5d078508de4b9847d17c62f340cc80b7014e08da0c0c86903010bee1a5828685f32d3c5ac88e8846f09cc11b418b87120e140c5897a85ef05a44cd42f392ee25f448a88bf03150bc616586e2831725f44bb872d03150a061758280846b25d44a4823485db031c5c842eb80621c4a0e7c4e90b162714440887f157905ae32e89f080ab340c2368b23039e05aa016c05500590b8e4bd838501dd000e0018974823b277c08e42319486040c118423f89b608fa131c6710a7e2ada11fcc9b047d047608e87c104c60b8a0b0c20d02c10a1e322828685cf025c556868d12261a4c4ef812704ba0b8e07c82e186c62cc4198416181ca340c0b042dd8cae2892016c02d05f50b6e64d824a83fb0f844bb41e592da25e42c288d70e16210c52340ed961225b45f1897314c603b435441638f9a07920b0c2db02c2058a0e1cab70385058e6818ced12f61e040b181fd09990b6e676866301ca067e676897b0f02058c0cf84a885af2aec15741c384aa298c10c81c285ab340c1a58a5e82e3244c061caad092205c2002c55b161225b4533800501850b4e4d78214856f33b415b42bb972225c45bf82bb12dd0b460a98242858335ec0e2ca9d12fa35a425581c4857711b45918d171a321f0c31787f9091a292215bc78102c6073c1c6400b85ca002a157c65109a20aba15acc0d0c120abe1b0847a855713744aa428b9156144444e426f922609ba144c973060a0c240b380f50dd620da0eec7c112262a7434681dc84ff35a404b827e850f1e040e1426f873e09ba0c8cd7b032109fe346828683871a34489827e82ef25f46b484ab02fa05dc0e1426f84de25f2125c4350d5105be125899302dd0a1e3c0891303210a0e4be8d69095609fe4ef817d038704c412e81c284e31ad425b419192fa35a4255819083bf234c0ef42539226086c4ef87c103bb364434b81dd04a5068e3418a6304e208640d142558696092a129c25504a60cc2131cd9104c509c61a5809683231a4c0c841a38d1a244c0d1426f953a1a5c093833101f212ac12e41f5979a07d20e4cd0b02e2244c54381a393be05f408e825d034502be17580af194e0ad20e0c27f038207220dcc2f9033206e20eecd9703b9098e6cb854e823b365408e425d9b2a077212dcca7092d09566ce862c824f367409341319b3a04c2129cd9d0c7905be24f816e84a3118c0b7424b893e1a1a11fc59509d508c6118856e83eb08fc0fa41f783d607da0ddc23f0375085640a8214848f240c4b641db83b625fa061c0c3067108fe0468512809702345c9855b0a26012c4b841819512066c0c0404b890e1f9c025423184620d9a112c23f0449023604681c8841b340c1a58780837706ec3e2820c847b207451b421591562c720a9c153042908e64bf8933102e24543d68464846308c452142338ea2181a118c1670d3508965f5898e820f2054083421f96a214e210ec6610eb2225a10dc631133908661a58aac842b04f45a140e196fa25bc64d89771492290c36d80e1159d008600c897300421c444e18a3c806f22cc01b403588ea00d20edc6c50f6e172a0ebcbcd12e62f8c23e81db13b107560ea81d6842325e423f8045058a0b52106cbcd16fa012c0f0899a841707442a241fd9a1603d453141f983f21c3a0fdcab70a6a059c07a823d1335073e5e687c306aa05a40e741f98a0613e429741f789ae13dc4f941f592e607d436087d9009507d62688972839309fc18741c59b2a35bc6bf817d145d070e0968330836f071c0e181c9038a06da0c8c9df1b3a06420f9c3a5108107a63578ae483cb0b4c12641c1838207e20dac9c5036907766ce863a83b7299c23480c2839725b405a82c083831f9c57241a381f20cc20cfcd0b028e298a046c2730fce02320c8c1271b2a06441b1419585961d1456441918c7603e20c6c7ff06e505de6b78176830332c44bc86750b0e120a04cc977193602620bec8d90d2905de46c8d8482e33444692416f9a1e1a220b1cd0f1a49056e217865a8017002c32d414f8cb2196a098cdc90d2104b66e48494824f372c348411d9b96191a07ccdcb09290186416806081b303644ba403589fa00d2079c79d12f10296052897281df12044bd40eb826225c206acb63060d0306011817c815705041e9409183de053a025c04b0321021622f824a80e707bc1e3404d8fea2542025c1f9083900de46687da800725f4001804b006e01cc026809112ee24ac40a88ab045e1cb43ac89a7010a) (q (ReplayFast.packedGroup 6 0xb9a11ac23512fd05ae0b5897e832300240c84271801209c2137c00904dd049e0048126839300240e4427f801209fa1bdc94f12fd0de6004859c86df0e0c4bf4043808625fa02bc05712fd0db600484f4822b04544bf43698ca625fa1b2c00916d509ae004826a86c723444bf4361941625fa1adc9fd12fd0d660048a6486ab27dc4bf4353801224d21a7c35912fd0d1e457897e864b0c944bf434580121ea2199c00911690c56272897e85730ae44bf43118e4e25fa182c9f912fd0bd61e6897e85e3002449f42df93de25fa164c2c912fd0b76004841e854300242764299801212ea14bca2512fd048e091897e84a727fc4bf424780120bd2111c009098107f622e897e83ef257c4bf41dd894225fa0d8c009126d06ae00486e0831b21844bf418b8012108a0c1c0090e85057e00486de82a3002417a41398012149a082c7b512fd03ce362897e81d7205c4bf40ab903a25fa052c0090971028e00483f681231b0c4bf408787b6079a039c3a301262c0412c80470f11017e4bf86c50f66170a00fc01f12ee048c02187cb12f1016e0dc827317262df4321866d1061007e413894900b6007c4bb405b92f21aac4bb401f904e252431c80430f91002e4bd8ced02de030c4a681dc801325dc004800b12ea2524119897c8017002c4b9401b9a1605a415d400b92fa0024005896d016a25e41ce81cb015607ac4bb897512922074455821d00b625dc455881d001625b405a8979073a072c05581eb12ea2524124801b12f6007c48a872d133e017c004881d12ea25244bb88ab043a2b8c052405f92e20e4c1b283791482080202dc96f0c9618e42498b4d06ca0de4209838512f6007c48a8b5300b600244ba8a6912ed016e4b88087008e039c051400b92fa0024055807312de09240f589771156209c005801b12f62454396899f106a007c4ba8949043a29a44b8897913ee1c9c43a82c70eae054c4a986270486140c1ca805a803709244bb8ab110720cc2005cc9b196630340558bcd001225dc4ba805f14d22e4c1728073054e21a454489b700161054241897112de1f145bf8d7b12f22524695801b003a03d43c380eb12fa024428d8517094a25e4004897712ea29a44b8803f015601cc4b78249104e07ac4a4891511561cb4582899f0cba126c2cb87a701aa16e2075c97b19de0f9c3478ab712fa35a458484ab15760abc072825514c61a3410c825314862be42a84091803e00244bb897512f2252453a872680e700244bb8975104e25e44a4805714ea1e7a02fc0ab03d625e44bb897501e625ec1c284d700fa017c055800901e625ec26b838500fa01c40f5897912ee25d44a4824900ce2ac44be8031028a259c04880eb00e6088a075c971007e03aa02fc96f031a28b4127814500be237401c80bb017207dc048836f06da01cc1ff803f12e103ae0f880eb0cba09845b384ac81e725e409c897108fe060c082803f031a25bc0f880eb0cba0984079410592fa060c4bb800912ea252440e88ab043a054415082490eae25bc209810482a304e44b8815112ee1cb448a881d12f211fc05581eb094a12c40c5415182a2057c4b7418d92ee00244ba89490c9622cc24985f311f20874209418392f204e44b8847f015607ac4bb8183094a12c40c6897d12f204e44b8803f049e25dc00489751292207448a88ab0e5a06ac004897700ae060a0d5c96f160a19741f9418d92fa207448a872d031717b417484af035a0a5c57641838272093c0a8896f12fa057e004897512f229d44a7415192f225c423f84f7015607ac4bb877f12fa207448a88ab0e5a267c41a815112ea00244a4881d12ee22ac4b8847f03e200fc32e83f282a306b40a98243052e26642538aaf0d6904e64bb800914d225d2079c00912ea25242e48353082102ae4bb800912ea000c5348970812325f44ba86c30d8a23e44758009129222ac10e87d280e702f405a896d05ba25d2037c87d00dd0026004897280e30c5418b404f92ee22fc2b68416801325d4027897d102e062c038896f012225b403989710c821c1c37484110dfa002428f87ca801325e446b85850012183c3338665036501ce038896f031625d40398976812302d4038896f031a25f440b80aa80e7031c091897880ab11b42c08054801325b40048805035501c64ba807112ee25f41618979036201cc0f3845d12e101c6038897680e701cc4bb807180e225b44be818b16e6245400f881712ea013c28f87cb12f210042b083a5012223c44768a951156274c07985ad060a2c6a048c51f0f9610044bc897d0316245400f89751292254c33082d880e7137c352407183fa01c40fe82c312f21d144be818b16e606c448a801f0122205c28f818302a201cc56289b307e216c41ad88a5119a04e4463843080e31a94038857a80e70b0c4bc897d0122205c039815f02ae0b7c4b841fd816a18020d8c18b036225da0c6c51f02b2063203ac0b900e9063626f8a3082b3003c0088158831725ec28f84df117628c41ec83db02b30b3433941018c82110a048c0910a3e0b0c3e4409192ee25e4048897112ea11744be40ab92f6007c28f89b30c020e240c6409192f20c4417889770ea2137c0c481eb079e147c4cb897b020225f400f8977115605644bb83cf0a3e07ac4cb897b12fa1cb41a2829909be04044558347003e02ac4ba82cd161a1a944ae833312de) (ReplayFast.packedGroup 6 0x2a245c98abb00aa25ec26b8cef12e62f8c0eb847d11220bdc12d84db05b608fc3c38255043209bc070821a805307ac4b94025804a07ac4b9402592f60e144b8847f12ea02f44bd84d700fa00244b7864b066601c45988025049e14dc4b9826105e213dc0ae80ad07aa0172012c971000603bc4bd807d09ae0c5c038847f001221f4100806f007e009401480cd06d900a6142828d029a052404d80290379009604e80250292052c0c740758d3209fa004c97701961d444bc897b001201d428d8517014a0b8c219805512fa22ac40a80d312e6018e4b8803f038e00c400184d700fa2ac40f581450406178c06a887500c6046c2358783032e0fb2069c0a512e200240018249066225ca065c009014a25c4001824912ee25f44ba80cb0a8629b44bc80d3066225ca069c48503e225ca065c97d00ea2cc44bb88ab0cba226203ac00912f602944b8800305c6135c1c2807d062e0f9c03a80d301960334123831f0ac1034e38b8a72814b25d4052865712ee25f42a189a514ea25e2052cb3112fa25d44bb88ab020d013e4b8875112da049c383805103c90026004890d12e900264be8977115625d4055821d12f601f41c2804f03ee0c5c18d843312e61314004833b0b82077454f896d01a6192c05240d392ee22ac055897b00fa013c1c2831b086600244ba821d067607dc4b985c1062e077454f896d01a6000c1ad887712e1034e5e68b09033217742e78b0708fa2f8c6958c0d16fe09cc2b281d915121dcc4cd849d193635a46818d1719de198c2558286814b19ac2f9400992ea02ac4bd838500fa013c0fb897308fa25dc455831b086617744cf8be31ad2345c6958c0d01a6092467781430282000414583470766142c4e78971025a0a9c5bf8003014e21ec5e689cd0a0e2a240ec8773150e0c044cd8c9b093a10343318009050e0394681836f1965013e4bd897712ea34ac1c288ab01560874606807d19de326c02782c706ae1d443ab896d161232cc19d897317c611f40528977009e25d445580ab043a1d5c3a882c701b2047413d8b4d06420c9c5ac40d992ee013c4bd897502aa22ac055821d0eae0cec2e089730a5207fc09e83ee814b340c1a5834901d2029409f887712e22e4c09680030372029c5e6837d0ee62a246b4864513361a3433180e5041a244c0bb82d514c6332407a83010ec603c40a981ff10ea14a44d440a592ea02f44bc839512f60d2c4b9847d17c625dc45580ab043a0cec6958385181a01f4677824104f60a2c06c825f169a25c45c9812d0e96000c0dc80a705362f341be8773151235a45ac899b01e22a1c33181ff050e0294594411d92ea0cec09f8408809f25d40558977023a22ac4b9804f046625e208ec97b070a25cc4bb82b912e2000c16f848512ea02ac504816b115609244bd807d01e20fbc0ff8ae109ce054c270811f024903c64bd813d07de07dc5a0831a81d30b1c3a8831881af09e418d40d38e2e25ea052c8591af5021e29481fe80eb25ec26b80a505ba068c18f807501a6158203ac97b05ba0c7c3a5884080ab25ec03e84d7070a01c2027c8971396227a020c0c112e500be43e85d90e6500ae43a82d0802709240e38a8a801f003c0ca802b001e00bc009897a805f003c28f80b5142d004e39b851f016a0e444b78041005e05fc15080b10682135407486a4801f00ac4b787c516fe25dc695800312ea2c2400782cb059a1cdc02a851f070a004c027807503561d2c196837680ab021c1818d7b181a2f3443d80b704e621a454482c319da05d428f897d095635a416682c71936053c20a84830ace0cdc5f0845102a203c4128868d05fe1a4c10a812b00a9021e0e186a5010e25ca05fc22914e100be1c380be801f003c19b8972801f00ac4b789770a3e003400780bb005e2d2c4be897b0e5a0dc43f98373072e0e1c4b9896f02fe09240f5818b03060bcc294882d12aa067424c8aa0809f147c26b8159036100ae4ba851f00561584183897c805700ac166833712e500ae4bb851f0006077c0a8897d117e12ac6b483d907b61d2c4168399161225b41d283451af61f2c6958c0d12ea0dcc57e838b12f633b42f2872d009e105c57c84a9006600ac4bd872d12da161446b8707080a1cd412681730e7e25ca015cb93023a340c39e832f07ba2bcc06b84d50312093401585bd0092169420285f90bf606bc46a88c9043d04762b38cb119362f340cc80b7029e105433a86450d1a1a4c4348a8902ea1e04489811d08da342c466894b14c612d4072855b0375077e27c8972838702e457941a392f60e1403e830e832b147c0bc405599da25ec64d8cb1179a0abc15b80e51226298c08e8d0b00a903a60a8813509e6255407440138026135c28f81ef036104c61b28194824f25c432b81de81f303e4093813082e705cc4bd40e181c2167a004c1c30012068a181c51f00120c0a11ec90d047a25fa18ec33512dd075e00181d684a7094c18e897e80a7135c02941f58f2a25f20ddc1bb03e9019627c806512fd02fe28a80be830b0b340c24187830e25da1c1c76712ed0dfe0048740866f002419b437d90d2066c2b942058ed608120facb9112e2156c0fa42e593be0b86349812704ba03e607c82e0811f2e4c4b88003011d04b65c9897100062f3417240f9825a002407c401f803e25fa185c30b12fd0476004811c80a7014c4bf42e78012)))) (q (q (ReplayFast.packedGroup 6 0x1c44be84ab1ad200242c08979072a303402a812d12e2000c5e682a710d22a241be896f04921f145bf825f19662e4c0f584df04760a6c5a7895701aa2c2455a8abb19da194415a867105ce151416d40798ea225bc02e804b15b212144d7825f11160b1c037897280eb25e44ab80b113c901c60048d7b139e29844b9852909be0de2037c97d12f20e5402a8971000600240f584df09f208ec387829b01162d645a7833d05f2043c0a9863f10ea0c2202ec04b15b2222c3ac8009067614bc423835480972cc4025405980ba0022025c90d181a0154096897100062f345c9804b161606e44348a8912da01bc64d897d0a8632cc4db8d690336120c05a828f19da0e7469580090ef22cb42b080710ad6090412f805912e501c64b78b7f0f8a2aec157826301ca05bc34680710e2a064448989e105b6030a038c96d01621e42037c9790a8625f2025c04b12e5015e4be8815001221bc02b404b921a01544b8897d0a8625e43e482c5057e29cc1508c0d011e326c20a8cb3152a29b400488ab095620546b48d2b1282251c13d812d08fa13e411384df03160dfc1a988e70c4a09c42678ced0142027c0fa8a610d42097c6bd886f157a256412080070ad219d4254806710d22a240368b0912e2000c5e6899b15f2012a036c0e514c619c4173406784b20ec2030c97100062f345c980250b1a2c240dc405d9af6273c184833280b71ad438e8a6080af247c530405592fa016c4be88cf00ae015202dc97912ea150c4bb40578d0225d202ac97d102a01544bb403b84860c040b6868319da00ea010c97303d613e401040558f922cc44ee897480a309444c98096809b07844ec403b94c60b9a014c1eb09f61a0c676816701ea019a006c00d0052147c4be897912ee000c4ba81fd12e100a60068977000625c44bc8b3112ea195c469859708ad00364ba800d12f225dc2a1897c801b25d4006869f000600ec4b8896d0e0e00a44bd897912ee0b240288959046900364b98365009a0e9457f8561001a0054228815e809b25d44bc803b0006013c4bb403b809a02d450b82cd058e00ec4bb802912f60d04001897112f2015446b873d059e015c0b289730c5601841ac4057800625c4163897712f2235c39e82cf005225ec1ee8973026225f403f818680ab00a40268973016a285c166803b073225dc4bd8341136613e41b2874502621c941ac897d0d4a09ac094806d00fe037406d882d089e10ec3968187070602a2029cc0d00060892026c00312e225d44bb897903fa25f2014c04d02f200a44ba890d000625c432b804d0d3e25b43838053152607ca029c003005225d4486897112f2195c34f896d052e175421087070b0a14f2026cb3112ea000c4b8865712ee00a41828385009a2b2c05e81e312d901364ba8977000625e45668777074a013a014c975005225e44bb854312f900a64b980290a3e05644ba800312e225dc4bc88d7009a147c1c289b2809b25b42c2870709f20d94067841b074a0dac05c84050b521354152822104460c34494402992fa147c1c28975000625c405e877d06ee0b1c1d282b3005226cc4b6402992ea000c0448970804b25cc5f18522801325f40128009121a25d2004c025005200244b7837b12e900a60298977009a32cc4bc897b005225c4001807d179a023c0968b93004a00244b788ad16fa33bc16387571a560e144b98be3014e11f44ba8c0d0c960c9402a8a89075220ac02e805706ea25b458485f300de016c4bf406f957604443b98af91336075c3388ac309b60b6c12a821912260e7c1898145015610cc2f189cf05050176004896f004a25dc4ba8055009a25e4055897b070a010412985c080a70094004896f0a5200a44b8800312f601bc4bd800912de2df40128029009a25dc64d8cb300a60394294897912e2000c5e68b9310f61ca44b98be308fa0172037cb7d009a25dc64d8cb300a603945c98979179a21ec4b98be308fa0c2c02ec0ab12ea303402a899b0b821dcc06081e880a725ec004896f16fa0094014812d12e2000c4bb852900de01346958d691966023c0558cef136e13ec0298cb3136e095441580a70751014e346805d14c6332452a88690cde20ac4ba837b00aa1d8c2e080531152340c58382fa80df25d41bd823706ae2c2202ec97b004a34ac02e897b0a5225dc01280ab001225bc16a85c100aa25d202ec219122605da02ac37b012203cc4d7404d804a00244b7811512e900a6004896f004a22b44ba890d020d00964b9802512f62cc41bf4025804a25d4004896f115a041a012c97b001225bc4ba8025005201344bc88150c720992026c81507bd00a6598828f070a01344bc88cd01ed00964ba802512f2150c4bb4025804a35ec606897b12e2000c26b8bcd025a2e4c0048b7d19de34ac1c28055016a2c241398abb10d2066c54480291a060d2c03c81d1055e127402e8b3100e901764bd80290696340c6778c0d12e2000c5e6812d00122df405a8b0904e6066c4348a8917262aec02a84d7070a01e40e882af093a19146958025095635ec4ba896f025e32cc338820d12260e7c6b482e480533034096897100062f34004897b00fa135c1c2831705c600a40128d7b12ea25bc02e897b00fa135c1c2831700522cc4194813880bb04bc659837d00ba1d2c06683290145017605a8d2b15f204b44b88003179a00245be8b0910d2) (q (ReplayFast.packedGroup 6 0x95c4b9800796622a544598c0d1a5601544b88003011e04b45c9800903d60d4c22b84f903160dfc1508037113625f46b480570dda016447384cf19da25e465984ab14c217b43e4862515d2089c43a81cf028a009c64d8157000e2be420a80670cea2c24434855b151206ec0368351112608ac0e640058016095c02a897100062f340968b93001225f46b48057102a12ac396823312f232cc0408c0d000a25bc325840f04fa34ac465801719da0704434837d15120084338897315d21754025802f0326069c014897d001235ec4e7821100b500a60148925007625cc4bc8ae91966002438284d90a62326c036403b8a6e26043f887fb0cd20b9c2fa82db0fde18142a240298be2132c10980290a9100be005897300aa25c44be823312f200240408815000a25bc2078d2b0c96005c67680031726015c13e88cb03822f340108ae919663034096886915120df42558d690be62b4437e84d90a62326c0368d7b042201c2014c981005100866068bcd0049005e002896f1a56002c4be8815046625e431c864b16fa01545c98a09001202041ab8b091576005c4898c0d025a25c400180a7151232cc5e681b9004a2b0c04782b1105625b42ea897303d601f426b840f0dda095c132802f01762b3c03f805d181a25c40018bcd1726326c0e0802501c9005e004897d0102303402a812d12e2000c0538a89046632cc5e68b93102a28241ab8b0903720094561897312f20084004897d010201544b88233102a28241ab896d0baa25cc03e84d7081e232c4bc86390c9609f439688ab00ae1ebc2df839514ea089c28b8017036617b44238849124a1eec3ee8803130200a43914021841a0304010820b047d00a63828536802f01544b8800312e607ac3258979028a0ba457b80d50a6e01145a78261007e0a5441b4005801600244be8081046625e440a825700aa25c43bf80970052165c695897300fe244c002809b19d900164be823300160024040805512e225cc12b809b001600244be8081181a00a4044823319660154096897100062f344348a890ce2030c16d81331ad212ac39688ab11320b1c04b8d2b0d1a005c4b9847d13b21f142a28be3102a165c4658b4d0b1e015c5c98005001232cc33880c312f21dfc001824912fa1cb44e08c9b0ffe03940b08a630f5e051c08184a302ca07d403a861d0a5207bc09a8068800b2c2401d8063034e00143fe89c5008d00164be872d12e2000c5e68b93074224944e28af90009018e55d8b7f0be61bf40da404795f2001201dc05512e2000c5e68b93001205a44ec86ed0a65005e69589790efe32cc12b8003001225b405a839d008e005c01d89c11af6326c67687ff05c2039433889df1226030c0b08a630f5e051c08184a302ca03ec30e4029801600244be8081181a0154096897100062f3432582a710d22a24119837d16fe025c3e28cb3095620546b48257172600a45848abb055e2b0c2a2823f00c61604695897312f225c43bf80090e5a026c67682db05ce35ec23f82a30d6a2bb438e81ac80c725f41198cb3001202046068055025a25c4001886915122b0c11f897303d609244bc872d115620541ca822709f234ac03782db19da141c1bf80c10f4a145c031406f9ad21a34004897d0102340c119897900aa25c43bf881504ae030c0e489131af601fc23f87150d0201ba00bc0170e2a08ea04dc4f912f2089c1ca800303d61dfc12483e706fe2ad414c823b0f22145c06a80d0807b340c4f387808053002c004897d0102303402a812d12e2000c5e6864b054e08cc1be865d012e25e465984ab1ad20e7405a8c0d00aa04b44b88003179a21a45448973004a09644438b271af600a201dc3e70f0900a6561897304b2000c12480091a561a3464d82e101ca277c014891302c2160401084f9012600f401d40978112002c02a897100060924004897d010208cc659808f025a25cc0538c0d15120ac44158ac300f2326c072408980aa25c46068003179a00945c981c08103248c02f4079805205ba039c663012d0176341816e80972df42aa404591320b1c2dc84571139002e13d804b00162264455897c802325e411d879105360bba005c04b00aa25c40018bcd011e04b45c98009058e289c3a889af15b2222c69589791966121402e8c0d00f2004405d877f008a25bc5be897d1ad212ac30c81b3057a25cc5f180a715f2273c23e81eb15120ea40e0882b0ee60094561826519da07ec1ca802109f2039c64d807303a2039458480ed001618a42ab836680f3017454a804b15b226bc13d8079013a25cc28b851b090a1d444bc8395058e097c02a89710006137c11d829b05de01245a780d5181a04b45e68b9300ea2c240dc886915120df427c81eb08fa232c4618cb31a56222c513800912fa015c376872d0c3211240d982bd17c600840128081124a273c55e8ac3012a058c2d2809b12fa289c00481b310ea01544b880810e5a0aa425580571ad21d446598d2b0b020cac40183fd13021c8c1448705193614dc03680bd0111026e037833f16fa0be455d8af90db61514057823f013605bc489807e813b01740258ad9090a26bc12f8751058e01544b8807512d9026e681820d033d02260748cec80ff00244be8d6909561a340be80f904ba277c6bd89cf06120de203cca9500ba145c28d804b15b212144d787511a56222c163807912e6) (ReplayFast.packedGroup 6 0x25d403f803f16e600ec02589cd166a267a007c97712ea028c4b9800312ea00044bd897d0efe0924007822d00ee022c03f803f00960812007c973001e25d4000897b12fa2dcc01d8b19058601fc01f80130932177443a8153048610f4005401392e634ac000897b001e25f400189750efe01fc68184df1ad230345e6812d018e0a9c4348a890336009424e8b7f163205fc1618b9319da1f1412484e70052279c322868d001624ec6bd80130b422c2464d8abb0cc6151401e824b1226342c056401392e6137c00782c3000225ec4be897500fe002c2268624801725cc14a839503ce002c19e810b0521003e0038974800325d4003897d007e000459887ca800325cc001897d00fa0e14007800100c214a40ff813d00b60fbc4b98b4900fa0e144ba800504922c6417580390e0e02f4549867f0b5500066068c9b000625f40078b49161206645e680b702b61054161897700fa25d400287c50efe09240f68047006e018c0538a890906004c156801b0002015c00a807f19de00744ba897d00fe00044ac83850afa0fbc06b8064803b2e4c01181b902420d7c012801d15f20082011c97305860e1400d839b0006021412481ed09c625544ba800100ae001401b895900fa018c023817f08ee25dc1f68049135e09ec38c82750066067406f820909a609dc089402192e634ac6b4868d179a066405b80a7151206e4012866317c625f423e855b0a8a092c0138913012e09ec02182d9097e2dfc6598230802b25cc00a82c312fa092449d8617052622ac219863f13ae14a44cf401d92ea01cc03f8cee803725cc4ba800f003625cc4ba877f12fa003c009824903da01f4031838500a6024411d874b0106090c04d80688037015c0058973000625d43bf897d002609240f684e3010a11dc161897700fa0e14002813503ce02444eb8919008a0e6c071810d01aa006c1c7835f06ba2d3c21c82690c922724062869c803725cc114826c802725cc0f68b4900fa0e140028249163200c4009800100a602441e04013806e256402b82eb0af9003e4b9817f08ee0b0c001807d049225d402087cb001e07b4009897300c60e541c2829b16b600b401880de8027002c09a81e713ae10e40d2400f92e600d41ca800312fa0104042847712ee01f41c2800f09e226c44b58059003a01b40ff8343064610cc455813d16b6028405880fd10ea07544c4400f92e62dc405a8975017a0e5423b82c300fa0e140028249001e04d409e800b0d7e0a6c3878b1916b202543838280801f25cc035800312ea2dc405e80350f960e54042817f08ee0b0c002877f049207fc007897302fe25d40028b190202004a007c9d70a160a6c387833d042e0c3407f8a590e0e10e42ff8028800b001c4b680b5000a2dc44bd4005800a007c4b7400595f2001c0178c0d12da0424585800512da2d24003400599da001400781ba800b00146958973000e25f403f896d073a02cc04988791af602d41fc8b711a0600fc6b48af9011a2c2c0cc845b181a2f340cd886915121274124847d0212072c051801f00962f8c026825b04c6014434680211a562f8c00f80a312fa01fc6818023007a244c04782db00350086010805f00ee08144bb405f9a562dfc5c8824303a2099c057819f05b6244c68582bb011d012e4b981ed03f2142a002c97d000625c402589770566001402f82d280cb25cc121811700f500764b9805b00ca231200cc019003a00a2026cbcd15f225b40848b0b0672013205cc2cb0ef902c612281d3023202fa056c46d011d0016002890c81030014040405f800a017a055c00507c502a600280f0803f001400f40a5800a0b22051c005121902860028362813f00140fe409d800a048a04dc00504a5025e00282c08123001417e408f800a0712044c005047901fe002823880f300140ed4075800a0dba021c005008501c6002836880df00141b1406d800a0d82034c0050785019e002834e80c7001418a4061800a170202ec00505e9016e00281f680b300140ee4057800a0cea029c0050209012e0028aa4808f00140794045800a243a01fc00501d500ee0028922806f0014048402f92da042458583ad16060bb45bf402992de1ab418e4027818608644bd4021917212ba00bcb93037225bc5bf8016801f2f8c029400592ea003c0028976802f25c45c987c505ad003e28f87cb12f225cc28f8977001e0cdc05d82cd12ea0dc430083a5009d003e28f800f0aa5001e4bb8005801200140a1813b0eae008401380050eae20a40a08143002e25bc32583b30192251c4b984df000d009e4bc854312f90086486818d0621005e4be80050eae29b42428055002e0024117882900422984294897312e2000c124813503de081c0bd815712e207c42578295072a089c0c5820f0a2e06dc0df40219ad200143ab8a6d090a150c65984ab00aa25c400b87151af6000c1f38ced02f607bc047812d10ea21cc6958c0d12e6029c27c815703e2054c544806113ce2b3c1d4882b193601b200bc05512e20014000897300171dfc14e400580aa25c40018bcd025a2e4c004800b04ae0014598890d1a56303400b896f16fe0a9c3e2824910d2066c544897d0a8625e4659882b12e600945618d69004225c44bc861515dd00865848abb0a8a136c11f80790d1a2aac001800907ce1c54676819105b605c200bc00b000a24345098941128e))) (q (ReplayFast.packedGroup 4 0x192c002897512fa25dc04f8973000e0024005896f161a0f444bd89870e9625dc3718433053e25f427f838512e20ebc455803f10ea26a40018086801725d4006864b12ea34ac005800112f6004460680b51612066405b800d10d22a246778175041a06041a58d030c8a244c1cf800f1af6023c32b82d5002e0262008c00512ea003c4bb80ab12fa00fc03a807913a5003e0518974801b25d4051800512fa0b644bb400b979a001e000800c800b00044bc4003828a25f4037895b0866019a000c975000a00044b88055000625ec5b880bd00e225dc4ba80a3000a25f40008971042a0b4c3ab804710ed000e4ba80a312fa00044b8808112ee0b4c12f897312fa25d41ca801f12de028c040800112e201540028707013e08541698071026e27a402484df088e06140084001800600044b787cb008625da001c00712e900064ba8007000225ec4be8b73007625d4063817f049200fc0078499160a25cc00a897d007e00044bd897500fe000c5b9803b0586126421c85dd001600aa007c973002a14644be800112f625d4009808100fe00d41ca80c7000625dc0bf84770586003c002824909ce00a414a833d069a0be40d085e9014a0514019865500ba20043d1401585861f22009c0a312e9000e0018b310f95000e4b9808b00061dfc000897b12fa) (q (ReplayFast.packedGroup 2 0x44b98007001a25bc4be803f0012002c28c897b00062b341c281a907021ddc1cb807d12ee013c455843f08a6006405481a1055607fa006c00b008625da005c97d12e625d4002800909be000c4bd838506e61a944bb81590172142c005897102ae027422889bb12dd002e4ba8005013e25da001c975001a) (ReplayFast.packedGroup 0 0x12ee00044be8975000a028c04088cd014a0222000c975000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004000000004000001000000000000010088410000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004000000004000001000000000000010088410000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004000000004000001000000000000010088410000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 76, 82, 87, 91, 100, 156, 182, 218, 231, 235] 0x88004000000004000001000000000000010088410000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
