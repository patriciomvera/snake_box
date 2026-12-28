import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635469893)) (.fork (leaf 0x1c619c32863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xee15c1b817)) (.fork (leaf 0x1a224446889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d638c6586b)) (.fork (leaf 0x108a0f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xcf597242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6789f)) (.fork (leaf 0xd219c32849) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728e3)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021e43b869) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x129822)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646a859)) (.fork (leaf 0x1ca1b432825) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xe21b43584d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc05792f0)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x5d03a)) (.fork (leaf 0x19226444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf7de825a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1a432863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e27c4b893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61dc39853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61b43584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11b806)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x10817b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b8a6)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1bc33863) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21dc39837) (leaf 0x1448d8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe35bf24e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21bc3382f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758730c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12222408809)) (.fork (leaf 0x10e18d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xd619c31823) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xea1941a825)) (.fork (leaf 0x1aa25449815) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xee1d439833) (leaf 0x140850))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x123816)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb355f2bc)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2844f81f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe05b9370)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1b43284d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc3d802fe)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2402803004003004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfbdf025c)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1a432845) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2844e88d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1de39c6786f)) (.fork (leaf 0xf61cc29833) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c71863)) (.fork (leaf 0x1d61ec35863) (leaf 0x125643484))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbc5712e0)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x5)) (.fork (leaf 0x18622c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf3de0258)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1be36c678cb)) (.fork (leaf 0x14227c4e891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a472869)) (.fork (leaf 0x1de1bc3584f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xcb58f240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1308b0)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0xe619431843) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2644a893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021c437851) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd159b244)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb155b2b4)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021e434839) (leaf 0x14685c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xea5cd252)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239434865)) (.fork (leaf 0x1be2844f897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e638c69873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdf5b736c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da39452865)) (.fork (leaf 0xfa1b43584d) (leaf 0x13c848))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11e88c)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x73066)) (.fork (leaf 0x19623445883) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12e8ac)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be35c63897)) (.fork (leaf 0xea19431825) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4b817) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd8daa248)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61bc3582b) (leaf 0x13a844))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb956b236)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023e478881)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf1ddc256)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1bc33847) (leaf 0x115623444))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1dc39857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe45c1380)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1de1bc35867) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19e27c4888f) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xffdf825e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1aa2744a815) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd55a3246)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb5563234)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x10ea1b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee5d5254)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1bc34867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12789e)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1b42682d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11f88e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x13a2344580d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219422825) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61cc31833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdc5b1360)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ec3584b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d80a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4e01c)) (.fork (leaf 0x13224444809) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf5de4258)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe75c7250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1bc2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcd593242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13a2540e815)) (.fork (leaf 0x14224447889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe260)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619431843) (leaf 0x131832))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xba16c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d632c5586b)) (.fork (leaf 0x10c16f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122894)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d21a433865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e43a859) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe95cb252)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235464859)) (.fork (leaf 0x1ca1d432845) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da394628a5)) (.fork (leaf 0xda1ac3284d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc157b2f4)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x6704e)) (.fork (leaf 0x11e23445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf8dea25a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3646b897)) (.fork (leaf 0xda19431825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8569236)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf0dda256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xce18c23827) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xf21dc2b837) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c728a9)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc8589310)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x13e2444788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xff5f725e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea35462895)) (.fork (leaf 0xe619c31823) (leaf 0x10760740c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2d44c895) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf61d439853) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd45a1246)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d21e434865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb4561234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023e4748b9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xed5d3254)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ea1d439865) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe0dba372)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xda1942682d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc4d82302)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2444688b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfc5f13e0)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1a432825) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1e61ec39833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdbdb035e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x126645274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x7)) (.fork (leaf 0x18624c41803) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf4de2258)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6a8d3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de3ac718ab)) (.fork (leaf 0xde19c2782f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x121812)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xde13c1780f)) (.fork (leaf 0x11018f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1025fd260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac33863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda19416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd259d338)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21a433829) (leaf 0x138840))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb255d2b8)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x105159) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be36c6985b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x1be2844f88f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e634c59873)) (.fork (leaf 0xf21d439835) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de39c63867)) (.fork (leaf 0xe21b43284d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc357f23c)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2102202402803004)) (.fork (leaf 0x19623c45883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfb5ef25c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ca19431845) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf61cc31833) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd9dac248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba56d236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023c460881)) (.fork (leaf 0x12622c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xee1cc33857) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xca58d240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e27c4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1005f93f0)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4c897) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1e61d439833) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb6565234)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f4768dd)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeedd63aa)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1a433827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xe21bc3584f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc6d8623e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744680d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12f8ae)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ca1a432825) (leaf 0x10e615266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239462865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbf57723a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x5702e)) (.fork (leaf 0x19224444809) (leaf 0x159eac556))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12d8aa)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21a433865) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728e3)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x106a0b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xce595242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff260)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4207c0e81b)) (.fork (leaf 0x1a228448889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d638c5586b)) (.fork (leaf 0x10a16f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xd219c32829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738e3)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021e43b839) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1298a2)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea19422825) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xea1cc32863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b435865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc0d7a2f2)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x6604c)) (.fork (leaf 0x1922a444809) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf85e925a)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ca1a432863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1722d41c835)) (.fork (leaf 0x1ae27c4b893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61dc39833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x124898)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb7d68236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1021f42e83d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf05d9256)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c23746d89d)) (.fork (leaf 0xde19c31847) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21dc33857) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc7d8830e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x10f18d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfedf63ea)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3746a895)) (.fork (leaf 0xe619c31843) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2744c895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61d439863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x123896)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11a804)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xea1cc32835) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe0dba24c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc4581300)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x13a2444688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfbdf03de)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63857)) (.fork (leaf 0xea1a432845) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2844e81d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1e61ec39853) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdbdb024a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x109147) (leaf 0xbcd722e2)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x85)) (.fork (leaf 0x14624c41803) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf45e1258)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac678cb)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1dc33857) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcbd9031e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10d18f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x101dfc260)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c698c3)) (.fork (leaf 0xe619431823) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2744a893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021c437831) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd1d9c244)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21a433849) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb1d5c2b6)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021e42c839) (leaf 0x1468dc))) (.fork (.fork (leaf 0x104159) (leaf 0xeadce252)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x17e2844f88f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d439865) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x79072)) (.fork (leaf 0x15623c45883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfadee25c)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xca18c22825) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe15c27847)) (.fork (leaf 0x1422644b889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1e61dc39833) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd95ab248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb9d6c236)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023c470881)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf25dd256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1dc39837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc9d8c240)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xffdf83ee)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 22 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe61ac31823) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2644b893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61bc3686b) (leaf 0x139842))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5d64234)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x110a1f)) (.fork (leaf 0xf61cc3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xee5d53a8)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1a433847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe25bd24e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc658523e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12620c09803)) (.fork (leaf 0x15a2744888d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12f82e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ca1a432845) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xf61cc2d853)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1e61cc29833) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d88a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x4f01e)) (.fork (leaf 0x15224444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d82a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe75c738c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xcdd94242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x102dfe3fa)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c69893)) (.fork (leaf 0xd619431823) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1422741081d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021c437869) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd0d9a244)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb0d5a2b2)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1021e434859) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe9dcc252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646a859)) (.fork (leaf 0x1ca19422825) (leaf 0x110619268))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2844f897) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da39462865)) (.fork (leaf 0xda1ac3282d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x6a054)) (.fork (leaf 0x15623445883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf95eb25a)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3646b897)) (.fork (leaf 0xea19431845) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee1cc31833) (leaf 0x141852))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd85a9248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb8d6a236)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f478881)) (.fork (leaf 0x1021fc3d86f) (leaf 0x148860))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf15db256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1dc39867) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c72869)) (.fork (leaf 0xde1ac3382f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x120810)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x19e2444788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xff5f73ec)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1c61cc33863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd4da2246)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4d62234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1ec3985b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde1a433863) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1be2fc4f897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21d432835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12781e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1da1b43284d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2744688b) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfcdf225c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca1d434865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2744681d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x142854))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdc5b124a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61ac2582b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbdd742e6)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x87)) (.fork (leaf 0x18628c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xee19c2b837) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x121892)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1025fd3f8)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd619c31843) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61dc3a873) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d21c434865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb2d5e2ba)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c5b877)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12a824)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be36c6585b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d439865) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c53867)) (.fork (leaf 0xe21b42682d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f2fc)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1962ac45883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfb5ef3dc)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1b434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22844c889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1e61ec39863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12589a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbbd702de)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x20238460881)) (.fork (leaf 0x14622c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12c8a8)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c54869)) (.fork (leaf 0xde1ac2782f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcad8e240)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1341680d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x130830)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x107163) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x10e1ed)) (.fork (leaf 0xf61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd65a5348)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6d66234)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x104a07) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12b826)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ce1a433847) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1be27c4781f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xf21dc39857) (leaf 0x144858))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21bc3582f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc758723e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ca1d436865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd219c32863)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbfd782ee)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x5b036)) (.fork (leaf 0x15226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf75e725a)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21a433865) (leaf 0x13783e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728e3)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e43b875) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe7dc838e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d638c658ab)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xced96242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x14224446889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25944a845c5839a26f22e1c8ad115e0ae22e0c9c50f7224a43eb45bf87f615222dec63f137116ee2b7853c8b7321c443d89d68b6b20e42da45b790ca21844eb435386a60d5415b45b590760af22d9c643137116c616a82b68b5f26fc2b780a5045516b60838109057516a64df8571015208aa2d3c5890a91168e2b8853c8b171fc43fa82b88b130d441a782b68b0f0efc4dc45858fb6271213dc9c7103209ec40e4583937e02ac11585290aee15ec4e488b1129d11963f7846487d70f6c1f585818fde21622bfc32f066a0aea2bece611ce1106e20d8ca68ae7106c65245678836328a2b1c41b194114ee20d8c9e86730ce45dc452b86722eda293c3391769148e19c8bb28a3b0ce45d8439f873e2eaa289c39f175114461cf8ba68a1f0e7c5d2450b873e2e8a1d4c3a9171914261d48b8a8a0f0ea45c444f187522e1a274c3a91709130e0058b7c87cb0f9459544b987ca2ca225bc3e5164d12ce1f28b24874b0e9458543bb87762bea251c3bb15f10f2e1e58aec87370f2c575436195ba0d841cd8ace89430d84565449b936e17c2246c9b70bdd122e4d985de856326d4158409593620252030c9b500c1122642a8a7110b1121e4e4898108db1e6c468446b937602ac234c3e101f1119e402846590f2214a231c34b056d117e4e284e5088b0aa4190443f8582183c3fd8606887b03f44dd4437997632f4155c79d0556271220dcc9b00023272208c1c913790fd64dd80f9005a03fa1f9c929137a016c4e243f1916622d415c43ef93860bfc0328306879b2c0c58283af8c32271a057c0af137d0ea65c082c317050e7e5cf8ba102d326f40b489be871b2e3c5078b9086732eb41638bae862b2db45b58b41140e2d0a005cb2f00160f741f28b67062a2c6c5958b3b00160f941d28b67062a2da45a78b5116822d0c59b8b2907de2c6218acb5916ae2c444ff8b1280170fc41f983e5165a0f7458f83cd161e0eec58083af06720e341cf83a9062a002c7378e6d1521002e0058a9e862b0c5455643a987522ada1cfc39f15890e361c68ad486730ce457243af875e2bca1f9cb2f167d0fc61f283dd074a2d4c5aa8b4116862cbc59d8b2b163a0fbe5858b0313f22c121b0c36115720afc55d436186c22af21f2cb21058a2c8a1eec3a5079a2c321d2c3dd07ca0e941cd836115be2b8456c8acd159e2b2455e820515750f961e58aee87bb0eec57e43cd879a0f2c1d78af0879b0eec57f43cb95ce000c57443bb95ea0b0457b43af86720e945714339871a0ce4569438d873e0e34561439f87520e7c55a43a987520ebc7368e6b151d0ebe0058a9c87530c5455543a586720e6c5684339871a0ce4560438d873e0e34559439f873e0e947358e6915190e960058a9a873f0c54554439b86720d8455f4339871a0ce4558438d871a0e6c7348e6715150e6e0058a98871b0c54553436186722abc1b0838d1cca398c543438d80162a521b0c31515450ce619c83611cce3994544436180162a5a19ccaa5062b26d4550400b93622a4a004c00914a2002a184c009149e002a17dc009149a002a178c0091496002a177c009147a002a003c009144e002a002c00513ce001a163c00513ca001a162c00513c6001a001c00513c2001a000c00113be000a161c00113ba000a160c00113b6000a15fc00113b2000a15ec9b71366274a15dc9b51362274215cc9b3136e273a15bc9b1136a273215ac00b135e002214dc00b13560022146c00b13520022144c99100150a1e49b800a850b24d400542839266002a140c88f001509fe3d5800684f71e9c00342798ef6000a13bc779000509ae3ba800284a71adc003424f8c5e001a114c62d000d085630280028427180c00342118c02001a107c5ff000d08362fc8006841717dc00342098b9a000a103c5cb000508162e280028407001c2df80048403001c2dd800483ff001c2dc800483f7000c2db800083f3000c2da800083ef000c2d9800083eb000c2d880008383000c2d78000837f000c2d68000836f16a400441ab8b4e00220bfc58b001105f62c4800882f7161c00441798b0a00220bbc583001105d62c0800882e7142400441718a0e00220b7c3f5001105b61f8800882d70fbc0044159858e00120abc2c500090516161800482870b040024141857e001209ec2bd000904ee15d800482730ae40024137856e001209ac2b5000904ce144800082630a14000412f85060002095c2810001049613f8000823f09e4004410b82fe001207bc17d000903d60bd800481e705e400240c382ee0012060c175000902fe0b98004817b05c400240bb82de001205cc16d000902de09e8000816b04e400040b3826a0002058c0c3000902b60608004810f02fc0024085817a0012041c0bb0009020605c800480ff02dc002407d816a001203dc0b3000901de058800480eb0214000407381060002038c081000101be03f800080db01ec000406b80ee0012034c0750009019e039800480cb01c4002403780de0012019c06d000900c60358004805f01a4002402d80ce0012015c065000900a60188000804f00b4000402580560002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2db45b583150f5212dc5ba831516d62db45bb867716b22d745a38b2f07951ea64dc810f16ae2d745a38b2f079512de25b87a90f5612dc59783cb16922cc4259871d079a128c1cd872f09422b1c4f68ac88f5712dc5a18b47165e0f2a3d4cb41168e2cbc1e547a793821d4c34047a590ce12223d1c9c90aee27240b383a48f43034c06882b68f3f26e43a686170b791e764de818f02c210423ccc9bd02b6075c0e9409593720ebc04a4795937609b402a80f88f1b101c15b40ff81fe26ea192c9c506420c9414e878b80d20aea397c72f15b515562aa8e348f03155471944b7896e2d8a1e6c3cd160d1c7638e8b148ef7248448647799386010c0358300867b08f411d89c305760a4c19e83068eef26fc055826d04550ab64e282ad09ea1b3a3bac21d142208823b9c221142208723b8ce0f125638423b7c1510216087a3b6cd11066e344a3b5cd5f107a35823b4c27307ce198407d426b90aa09ac35b476587ea0aea3b1c9c305fe04f4180475f8f7e0b9442a475b990209cc63f47599082275a181c30313851d5e4dc80e91406039a3a7c16708ed1d064e18733860e27ac18145ed937e08cc115847700fa1b4202ec05d0bda26ea333c9190ccd07460e889bc8e6316dc42c45bb8b76272a37ac2930902113a078c9b901e227ac07646c38aee08aa35ec9530fe6271a30fc9bf047208ca2f0c4ef030e12fa2e8c6bd0d860ae2261c9990bc109ce4e084c304e626f2261c769137511ce30f89ca864f0c9c4e243dd8d8a1b1c15c43a988e627221d2c4f50de90e7e15f85d0871b1fec3fb82b8820726ec21e89fd02050ce642b8a7510a5002e1c6873106720e7c1dd8b9d0752002c59783a5166e130c18a8b4a8017130c18a83dd169e2d940058b7e8e631b245e3438d97b22f5c398838d17911cc61dd8b990a2614ac284c6c917890eee2848731096e2d941dd83dd16a11cc65bd84b716c22d5c5ac8b7916da28245b544b787762d3459783cb86c22cca1ddc361074a2ce21b0c4b70e621ccc1dd83cb0e5e0d82399c3cd16111cc638e8b168e5f1cc439789bb15ae17b456c4731938a26f456c805f15ad1cbe56b805d15b11cb66468007191d1cae664800519951ca666b87bf19b11c9e39389bb1b360f9c6cc47279b320f8c6cd46799c0a135c70345558cf238c42aa8e2e8cf319e44e544b99ca20c2472943e59cb2002472d43dd874a2cf41f2871d07ba2c6a1d2c4b90e4e0f341d247278e3a2c621e6cb03079a26e40498b048d932eec4e086c9177910de65e843713920abc65d4725847a0874391c0910e43271c43389b8845708ac4df471f8bca0ae43d788528e3b2c440578b128e37342c68f8d211a22344c6828a3719f518962eb863a839b20ac31241c9937a072405d81cc8e330af438bc2c505751c5615182e305151c4e4e587f90dc51c4600082d30e1f0a441454667921a29cc48443c193720f0433385bc8e1b175c2e8470b9002183430346478c8e16f2384c345067e0aea121c9bf046608ac05182bb048a090c4ea4707937e1ab4382c0a305751c0e6af8d61108e271a380c9cb129e29dc4aa4463868e118a11ac235137d1bee03b807d0435150e2a189ca8df3272c4c088a5129d1bde1b5813906e111a64dd892907e611a44e246f5855211ba379c89d113e0ae219ec9c3047208ec11f82bb06760cf44ea46f183ca079c15b46e392c222544ab46e1898213244ea46418c8226e236fc1870dbb05340eb81a2867b270c260833d060d1b6e0f380888db31ec43db82b880bb01744de46d7898e101422546d18902120c15d46cf938a0c9c19589f307c626ea366c00502fe05f416446b98afe0c0235bc819138d1abe11d82328d5b08ac11880bd0d5708f415d46a784c61cea352cde911ce37aa351c84510920af234fc57f0651100634f8401120d1a7e48388ab13911a6e10d89f7043d135e26b89c28d2b120c0a7844e8d27272415084810d2311e450a84728d1f21cc43f89d68c0315c4300468b8d1a1a3c4eb46898c1a18ea343c6d90db6275a341c9bd138a18a427786050642072409b80bb0575179640685e48d03270435d86fd0e7519ee71b857b1c7119e67178e3112ce271a336c7530e7519ae50981ce8cd322a445382b88ccf184c4e34665864a2712331cbf51815197e62082411885197633986750c411966440885e820304044dd46559042271a328c9bd03a628542e2464391aa29b446c46399c320bc470d46379bd237ac47688ef057918d613681028c67040c4dd40fd937627ec07e46319a6a351a317cda705de36a2313ce3b0c4d18b62a985408c571cfc4e04629938a13bc19245ff8bfe3912313c5ff1c851896402885887c722241f189c48c4325ec4b989d68c3f151c50f853c8c3b235c4e4461b93721d4c31e461992f61d9c4d246158d822432308c9c509de0c9a304c1e90a8518164de84ef0b89180e6f484851bd518060f485488bff38fc17d8e408bfb198c4dd45fb8dfe1bf415c45f98c7626e22fbc6c11219121e4e488a5090d074e0e989bc8be3220442b42ab85562722127c24f057917be4ba897d13ad17a64e581e90aa6151223ac475145e11da2f2c80b0571177e4e28329145a0c92194c3291389163617d858c8bb315044e545cf85a20b2c15b45cd8896114c07984810575172e4de816709ce10422d8c2dd0b6117260b3846e8b8f) (ReplayFast.packedGroup 6 0x1ca639687288f73311c62d4759988e3182397cc1b18611c9e60d8c3689d313a45f34719979a2f9a364c4e917c11ad65e68be08cf31ad433c887b1b791ad63938dc88cf318e42b188771b2118e629d88731af514ee28788711acd143e28788631aa1143e287885d1a79143e25188471a5d128e21b883f1a3110de21b883d1a0510de21b84a30a1e14ec6584437886e33b2251c5f5094620dc63945f58b3e20d462e459f8b3e20c4624459f8b3e1ee4619459f8b3e1d6460e459f8b3e1cbc606459f8a3a1b245fb451d89d214745f144e98a1613a45e74035801e003415f80570b9e00d21a2c3450fc61fa419f87188afb266c35a4501933617d21f6c999123d09d64cc87ec80c709d403142b387da0aca20fc501083d0e2e2cf838a86c30d8444843cd86c22d741e6867916e5142e1b0850b0afa2d7a2aac6390aa922264448554911b18e444648e791122232470cde71bed237e6f28df691bb379c6fa48db9bca37d246ccdc31ba9235e6e18dd291ab36142b948d39aba35ca468cd5b1ae5233e6ae8d70919b356c6b848c99a6a3522462cd0d1a4523066878d22917b343c69248bb8a4e33da395c72b19ed106e633841a916331a420d483998d220e2457cc3d18a522b661f8c549147304c61348a1982a30a2005c00b180522660058c0091232d74285436191220d8459a489196622d221f2ce4907c914ae72383e48a27392472645099c8e39321ddc3bb17d512861dd8be880170eec0058bec879712845e843bb91221424295851307960eec5cd489189422f52447c4a117a50f9672583e48bff38f42ff45559c5a1552446ce2b0aa91e0671487809117389c3c046399c0618e2444ce010c711c766ff871c910f37f438e463f9bf618fa393c87b1b7115ce6cb85728acf36542b3462f9b2618bc3938da08c5f18bc6d7487b90ee21ec6c687271b3921ee3178daa90ef35dc439cd6310e33534431cd3910bb34ac423cd15107f33fc41ec43719d1149e65b85268e5732e42934523996a148a288ccb30a211ca6657850e886f14ec394872b195a10dc65f472b8e563332394c72919b5106e63d841a907331f420d44f198f213c23adcc7709e112ce63a84b28e5b31c4251453b906e14ec3968c6f0eb6320a396c72d192120de62c8835988a20c661787b998321d66604872f97e61b265ef851d89d22f2a285cb71079913a633c86c90a3a142c5c98b6f09d11b263648bbe8cf32d6c2becb3116890e6e564839a89732b1c1cd43e58afa0f9425c8e5687cb0f9472f457d8afa19e425c8e548cf30f9472e46398c72385c33c8e0c8c7318e4710471d8e3a385433c8e0a8e3b18e470f463f8c7e384c33c8e088c7f18e470e45738ae61c9c6d245738c5e36ca2b3c5670e4e368a2b3c62f1b61158e2b187271b3d158e3178dac8a4f149c2b18437198d158e3958cd48a4f1ca467145238a46149c21b8cc48a4f1cac66945238e523382288c5110a4610dc66145238e563342288c72919bd143e2878511086e3302288c72b199d143e3948cdc8837106c287875b1915143e3968c9889e315cc278875b191113c63968c968967159c259875b190d12ce3968c948947158c251875b1909128e3968c928943128429383cb172e1442250c6c917850f361e685230a1e13c45ca43cd8d922f021cdc4b30e3a0f34251839b09421cba2eec5dd008e26e21f3cd8b1b1221a44e343e387c60f9c4dd43018066270c0848069023626e418088690c7d1c362e886d9057217ac38646bd8aa6156c35e470f80021ee438789c28d5b1ab44df413f8586063c0b0813e8e07357c6b087030eb11df600087af0f261df2044c2c1011e022238ac0010e2920b616183ff029204fa39cc73913811c2e160870a90570afc3864829858202a404446db85821b6a371c6e313951abe4df815b0d5d0a2e000829107fa0a2a344c6891371181e16086068c7b26044e489870b9226fa30cc75313810026004861885bf0b5c16782df08ce27122d5c371145e0dca2d2c6e7087d0f66275800907b216642d54593937218f452b85b286130ef418484c90b261692413c13d02ae113a0c0c2c7090605740eb814f030115160cf8a0b034115064e585451476150207ec0fd02011cf639e89c0818b0b1406248218a8a272a29ec53d1395151e2a389ca88df11bc4e4481f80021df240ec8db13911eb646a89c8800b00143d6481b91a2272240cc8d913911f5e3eb89c4902f0c242d240ed81da26e231dc63b1371204e31e89b88e7f1cfc4e0473b8e762702405c81f138d1ac60b489b70d611f7e000828a8fbb20744e347db8fbe27123ecc7dd13891f563ec89c487ef0b0c09f42ef85de0fda3e9c2c10111039e07389b881d303a44dc40eb81d626e2077c0ef13710bfe17f89c28fa30afc01a41cf839e26f217ec2fd13850b2600282c888e311c44e4447988f2272223bc47713911a5e16381808a1b0bc428641cb839626f203cc00300f109f61618696845f08bc4df4231846226fa116c22d137d001e003827c846708cc4df432386462712183c30713850c1618289c28f9b0c044e147cb8612267a195c32b13890c8619089c48f9325544e547c7929e272a3e2c95713951f0e4a989ca8f8325444e540fb81f626ea07cc0f9137514fe29f89ca8f570b0430347a98e7a2702283c739138112de00485aa8797141c25b8b7516ee))) (q (q (ReplayFast.packedGroup 6 0x28962a98a24946b270c17e8a350609287e4408852939b0b1c15e49b3938e259451e44b98972287a1f3c4b907ce26cc6908d331a3627324d8c4b91361222625c888891ab0f9c46a456393660f9c2b1463f897218fa33cc77113660f9c1cd89db0cf2377a317c3e70c5d223e3b8888e8e53276c394451193b61442291c9db0a4522ee4ed88ba89431dc425043cb8ee20f2a274c39b0ee213a21ddc771077510de3b889db073610da287c39b13b61dc428744a387361dc44ed84a31a591b261cd87710d9117d63b8839b0be9167e1cd87710b3e316a28ec77107361472285c7710736142a18ac77107360c52451c00b1145228600588a091cf12e4473455589721552446c4b911191c7625c871c910f12e444348d99366236246bc9b311ad159e1f385668ae70f9c6c38572954726cc6df4aa19366370254fc16507ed2a76153836a9537067401b81a295330aec368829308992a5e0b38232855f197c62742ab9226245c4eb40ef855e0aaa076c0ef13d203b254ac7ff10020ae2549c4e702c61042548c37b02820aea52ec04504b624aa519c9030e7520e64338a328707270c01d898286f70dec1c189d48e57270c19a8041060913c64ed83e7136612e44df8c2d0cbe1cbc625875918ca13c441c85230e5633cc4628d090c62347c4668d3311aa350c46b8d5711b635b44738d810bfe159c52e8dc10c4e373c4458de11be2221a547c2d305b20ada304c9cb0ae21822546cb6d0cee2daa545c9bf0aee059c1164a8991361f12543c85d077e216a540c7cd14fb0cc419989d494f721e442f4a778afe0a7c19543af852a0ebc35b4a7581261ada4fbc9b901d627dc0774221812208f41104a7382a6011426a81a694e333f44e28d1f1a4229b63b68d0519ca33ba535cd1b1a3a1db4672872c94d312e46f18a1911c222344438a678bfe222c3138a5c94bf0f74483489987c6220419042ad8d9e0ab4155400b8ee2226400581df17b5002e250800a936736d420b8db68ee32e3c0aa8b9089731dc44e489b313790e6e4e184b900920e6a52ece4f07c9139627284be94b713942374a598072131c52bc15303390e961d289c889ef13dc273890a94ab0f8c43e837494a32db40878b6a949f015402c89bb11022712526c2a907a60dd2525c057149300e43e84a458ce619d44eb4a3d938e0a54519c6170d6d28be26a81531256112c01e89a6945b139c25f47d9938a26f40b387d90fb6017427b841090df21bc4e34a27807a1f424e6cd311a8a355c4e64a258ade1522511c09b0115287e6f188e1136228666f88df30c06375c6ee477f8efe207a1e6c559102d078e5f781e317e10d864e4815d090611d218ac361062a0f32507cd1b141333bc68241df97de077c5f84a079abe0e1c6b049ff857623e401f8996936b26d44e249fd93920ea4516847693f3372c6ee49ed937602ac07c49eb82a608624f3c5530a91279608086f70b591a8e6af86a31ac1278e0a984508453195411486b693c30a9c23749df89ee26f24eec2e705c20ada4edcca9052a32aa23ec47f08f91a6634c827c939b234c41f88d51b02235c2b389cc93b32724153869093a7355c6b64825904a1f72045c08b0fa5274602c8940939f245448d89d6939b236c6e089b11b9e26de6f08df0936b1e6c49487da9367383c27b8e109363239c44385ff11161424313852a88fb11f44ea49ad935a27224d7cc1f186926b623e84e108ed26ae26385e09353188c3d549a785220ada3f3c7770fca05a440d47e5937e15dc0b387768423084c10888128b0f1f9c3f289d68783161c1df866f0781269629e8571137d268e06680cf056d2686043808301dd267e4918913121d1e163c2877c933b270c265804505fd266e1178a130461266606680cf082525264a481d090670abc419836a932f067c50681a4932b1d8c47c819e9327272c2b884728c8f26e430686470c0d26462838a5f0e7d263e2658153131e06340ce498f8996054c14889890339263612f873e931726fc11d815b12b926260c582b6876f0f5c06583b68c87190c4e446bb8d7e1aec15c48b787fe0ff415b48ab856e1bc44c24417916e272c20b88ab1391261e0a3816307ed24e64dc80cd12711b6e1a580cd0db526160a3818307ed260e3e68a29060925fe4df823d12f3028c11748f18f4223c24bbc9b90c2619bc2de494f912e253a4b6c26113a923962b8857b0f8d238e47188e5057925a61d789b892cf09cc39f496383b6010c2a2495d937e08cc50082348cd726f433585c492ab1b0448c891092a70b5c0678872929f1e0c3be478d880a1e324a4c26904de27524a2c7610e8e1cf24a0c039019e06143e8493f854e1f7a49ec1f303e20ada49cc9b904b6023c074493784e6141a49ac7610e8a1cfa499c1890a0d099e133873e92630a4415b8149081607c4497c16107ed104e20a8413056d24ae26a8153123f066c50b819c91f3075c0ed82ba91e30f5c1db46918d22272236dc0a9011e1b6a448c04303b60682333c6c10ccd21ee12d8147033921de4e5896111361f02439c03b03221f42175c2eb05da0ada438c791103d218e3de885290bb21a44e3484790d2219c4e189b9099601143e6427984ee09e440d4295852a270a41fcd6f1aa634dc69f483d9b8e376a2b1cdbb1b1e158a41bcd651af120d669d8d54906334ec6a747ed9a2e34b2396cceb1a01) (ReplayFast.packedGroup 6 0x2f1c4e44bcb89f6127448644658f6611925e3c4f517612f162bf89c29787272c5cd87c69783257411d8706977f02ac1eb836a977b31b412f8c6a87770eec5ee8be4977734a469387fd138d12166f484851bd513ee27d89df138a24a44e44bb9938a0a741ba814506512ede10c811f04352ed650e82169767270c262829105fd2ec64e4856f0b912ebe0c68896975b26f40c384109757271402d83db06412ea60ee81d913a92d4e44d85fb12b12d1630687aa967f2cfc5a28b53018929864878a61120d0fd64dd83d707e92e9e4e483a509ea0aa451f8470805b00b403381ca974b2f2438c8bf917f6077c5ed86b496170e345854ba3966e2c2c4e34ba1871a207a5cfcd691ad61dac6a5883095432a841cf4b9d87e610425cdc7f9138d20ae0fa882a97330ef44ea4b97952a2ce25cac9b90c2619bc3204b93900a21f4429482b8ba220aa550c04913852a064e58553147122b64568c3918592366008801708c60a8c1e9836a8dc3270c3708a8091af26ec23183d70dee1d9201bc44f0346067401b86d08bdb17b44e445738ae62362288c57311ad12ce2598510894312845fe43bb87762ffa46ccaa111b12e465508dd08c7318bc6b28d7e8a4f158c4ed839b0ee218e2291c52313b6149c67c4b638a4633d2551c52319e518be3178aa28acf360c2b344fb89f626f2375c6eb0d821d2c39d468395ca1a0a59cc1f9167107ee0fd88b30db20a5440f49a987a60f8c5c4460f8fde183c4d44a938ff22b62544c1f916c511b623689c885b70d2416d47518e9a1d42539ca891395292e12d8a72912f03245254833831e2a4a2bcc57910651e1644b8784934b1ba44e586eb134924d649a89c0971f1b9c30787aa930f060c4c34945928a27024a8c9cb12c222544a8487385ba21ca3a7c9c90ade1d3a524c05514911cce39989c2900f201c4d44b8d8fc61c243f489cc890b12642424b8b87fa0d1c1538710932326444e049839306270a4a7c7f7129d1c6644787189713219c42c4b879376027c07f4b858f7a2e0e3dd82b8970326043e24b7f89a213344ea4b7d92ca1f0a5bdc17313a92de637487c096ef01641904b7582a6085a5b9cd810acd2dc636c89c496df01643e84b6989b2205a5b3c5dd05fd1a86350827c96cb22944e54b6383ea1fc43cb8b3896c329f418346078c1a181a4f8c40908160ada2e9c5d3073d16064338580820326ec07f89f10201235646a88d68107054c0414a49819206145244b5f8d4a272202ec05d13792d7643389c696b7219c42c4b55937603fc4f9863296a701dc03e821c81e326e404880f096a3224c4948954969f35a45a6caa31afa18ba4cdc01f003226fc355809f13352d2e16789c28d0f2fbc3438bf09693045433b89ba968f266c4df4b45810a02c410e4b3f8102021c10e4a53937216f45298640967b2cdc42a8867138d2cee3d9888110a52cae0408b2a96731bcc3c1881e946f344451b8d12906f20dc2b14b378ffa271a59ac339138d14564ea84e303ba1712041c5310a2a1bec2908b35010626fc4cd89bc966b14c428a821b047a26fa599c7bb07b92cc63d4827304612cb63528ddd1b8a372a595c087043528e64e5853f14722082594c6c51152241a593c881164b219c42f45c1938a1e6c2e04b23834a27bc0d14b219392120c0af89fc88db24a423640ed81da26e216dc9c70ffa1e92094c2db1385048e23e812302521b4258fc14505752c7610c8083043d29c661a8c4a947b26e45a18a3c8e371c6c5384b1b807e076c0d3483992ca20e258cc839138d1aae11d86aa81cf26e4022825b01cd11be237813b08ed2c5e4e5856f03d21502401c803100e0ae258ac7bb10062152589c9c10bf6141a22fc9c5059e117a515c9c5064e28ac3324b1193021b8a587c5d7073d2c363fc8b0b90ce215238fc71f10a52c264e184c50d712c1e26289c280cb019403480e6960b219c4e34af195e22162580c0a70fa52b4606380c9056d23b629a852f16011216242849713920aec4768ad096070f144ea4b01829626f409f89be8ef31d8c3bc82ba95ff2a846e7418b83162b5a57ec29d06e92bee049821a95f305944fe4af190aa12241f18af095ef2724273846e95eb27242738476940703e450180fa95e70dc4515836e95e31efc5724aef853a0aea576c9c10d7619b256ec1f5037e2b744e04aeb80b618a2574c85d10a92b9e0558370958f26f45638ae5938a26f402984ef0cca01ac3024ae380a203f2570c0ab137525a63a686170c75024e049896895af132c56b4adf80a20aea56ec74b0d761cea56dc85909121b3a56cc6e912ca2562001c00307020aea56bc04503391ae64e182cf0d712b560b1846e95a701044fb4ad180060af2399c141028a1cca567c797103d2b3623388790e3f1ed438f4acb80b626ea0e7c9bd039e27c40e84ac984b60862563c05b0d052b160a5844a90c7214c43187bb0bf5098e1318218958709b44df4ac180820aea55fc8951302256255ec73f04e6074a3a8c9b90ea200fc0754abb8e961d440cf4ab9815603ea55bc43d00f603e2559cab307ea1bdc15d4ab599f63474673872c956726ec08380a101fd2ac6074808101d52abe1f080ab06d503060ce80c1033d2ab610c80c304392aae0ac82ba80bf1ecc50f405d80be01744e24aa989022a9e1498448954b021c0408216947b0c542858a5116ad)) (q (ReplayFast.packedGroup 6 0xcf42f48153093a12bc345825f0ea6068c25684ab03d61bf437f8735137e05f42ad85590aa6155c18489bc867b0cf4275855b0aa61f0464f89bc867b17a40a9849d095e2a6c25284ad09560cf464f89bc844b2c343d288670f761ef448089c5138621642fd84e5007a0f8c4e48c6709d617ec22584550ede087c58e896110ee2d4c55f8c83057604ec4df857b06da169c11283f689d7112c43b81e9137d0cf66338455163a1b4452289c8806f113c6608036861326fc64f84ed036606bc3e2833d0af608ca0bec9c3094a127425684fb0896115410f82190612209c0be833d012621bc2758b71196d1a2e252849d095a12ac65d85e902a632e434589bc99771e944e285e1137932e6252849d095a12bc25589bd193e28b44e48a4518cf156c2a987c0948b112c4a883490c0226fa413c30707de055c355433d8472270c4e683ef06791a2e413809303d617a44df8c3719721bfc37e86d9095a128c0a984a5093a12bc25584fb193e28b427689c91976156c2ac85570f8a15ec4bd897318ce1b0448886d5123624542c98a450d1626ec1eb8777015609b40e280fa98cf26fc4e18891197a273419e8b470156319a65dc4ed1386129424e84ad095e13ec2258455043608645db895502fa09744e688910679319e59389ba904f07ac2f484ad02a6129424e84af0956319c41384ad093a07ac2f489bf186e32e437f86fd0db2054c25284af09f6226c4b089550f8a15ec4de8c67137e128c4e184ed112232f465f845502ae1aac5a386fb0576124c65d48278896209c4de855b137e30dc25189c3193e13b43e28cbf0af609540ec8269034e262c0218706998311744bf4cbf8aae32ea65ec25503b2068a65dc9c3139a0bfc02488670c7532e6252849d095a12ac4e285e1137932de44d89611222231c35b4caf938632bc1834c67860e21bc4e184a318ce0c0a53dc7b314f532d60a9855308a932ce30b874d1952083c31d4ca993861d343cf8ca90b2522164e288850bd61f5a2f4c9bf1396129425585710bd132c63cd881c9443272c2a38a210a7d32be4378c6696c327345b04cad90ce2152655c09f01f532a60248ca790de0bfa652c14907ed328e01e8bf49943054c2a9844a94f7219c53d44a393860efc4ce4437980a2eec59784370fda31d42514a678cf622345334c9f882e229451689c8993b05345918c9b81ea087a64cc9190d82242264bc9cb0ff221da64ac57715ed277e4ef84e7120d324e44087b310ad32466028b2f0d92077c3314c8f90ea2f623acc759096532360228c889917135c4844c898292321e26a819c990b030c4ae4c8382b2042c15d4c81815a01a458f4c7f8afe260a63ec3df096d31ee4e184d505f931e64e587f916f931de2bb89be8d3f241c3d9869f138531d667d8a3719f919ee33d89be9143301460888a095d72bac4e24c73939622943e44c71831226f2603c149125d301660281eb180d0abe4df8c2d18720aba0f5c1eb137d31be4e583490ae230ce4e58c330a7928462298a11089d31b608d80fa80cf019c15d4c019ad23002635c2910f4130de2b88c368d73010c35c498995fe37823d7c7af0f6a0ae20c6c18d131131a63dc87289613270c15d80411611319e024863a98c302fc085895c98bb0dcc500837492f315c44bc4a71982e197c60f8a7098b7154c10f4c5982a631624f1c4030aa6278a62cc25b0441315647c814f0341314e5b68b6b0cfe19f44eb4c47938a0f8402d8c4698a30ae4401881e989315c43bb4c47938a13bc1678320827f052c09f451d965e26ec5ab8a8d0a3928f635582348a172cbc2858a3c988b0e3442a4c3f954634224f1c4c713c530f615b8c3b81520daa61bc4030b360d244f34c339486150a618c6e50dce0ae2617c4031501092e2bf824b14f9142e2858315151a2d62613c7530f5130764e2829d07be0caa56ac5fb138129be4e4841305522b5240cc61d14de206260dc18f03220d4a60cc2930dea28442294c15820e04545294b998c8216f4529804904be06724e6c3b9173121161c0884513991c2668887091a2530362598c4b18bd2e366888b8d1a25302e033802f01f5302642e83990911300e1f1885298032d346e54bff810e0aea41cc839138d2ff60a4844a8c5f2ef4317877113b60e6c29d8d7e89672ef42594527977a149a394cbbd0e511d6e5de875a91632ef4458441b977a106a21bcbbd086d128e5de84a297ef15dc051836e939b273415d429985321f7a527c8a511c324a448747d58f1a131425f40bb80ba016452787d4817302ec05c81a28973375c4e48b911bc212e44708dcb136237143528df097eb034c02a87d097e716242ec4bed8ffa271a038c07100ea08aa5f5c16708f52fa61ba807f06d51c6e685871a8b8f272c3fc85c697cf272c40287c6913f1d343a146a1913e1a825f1c1ef06a2029c0444be182a2120c2284bdf8ed6352a45cc4d71172105c2254bdb90ba0efc42a87f9138d1fa668887e91a2515462a88816907b37b46f786a51b8a20f2242cde91bd623bc2424abf92c22afa5ecc7470eaa275a5ebc85d13392f5611d821e97a7087c10d825f012618ea5e8c0f308a5296e52d89c88c2327142bf861095ef27240b38af6979f08fc11c89d496ab13ec4948bb093e7027c5aa46ef938a0cac4f983268ddb1bb437782b8979b271427a805b06412c0e1e38b02978f) (ReplayFast.packedGroup 6 0xf32094c2a30fbd001e00381e9137d001e10989c3059a26f44fa84f909c627044dc812906920f4c43389c909f6337444989bf0ae2338426b84d913de243c48687b30f7a1eec5998bb919ca0c1412a89b90c1a26fc0ec82690472262c3838b47000e04b405785bd0e6a2d12670c9bf0ae2270c16689f509f2138c4dc834907a6219c4b181c30dba075c0ad814d131608ec12f825504ba151413986970f521cfc5b0804902f61b143638ce10d120dd42fd8b8519c533964df857119c208fc2fd8b47015e1c2a671c0ef1671070e4df8ce3038609b44bf89bb057623a45dc4ce3937e1c1c3568bb9015623a44dd430593860b344e68a7d060933862af854d0a852d864e182cd16c1337e5f4857e8aa309742a84cdd93860b3427c84e30aa6054c26a8449107a1a144df8571182202a45a3483d93860b3441e803d19b70e6417f4ccf941e11525cfc30713de0c12580c9f113cd1a162a9815309aa27c422541299392270c4db84fb139231c426d89c3025226e434289bb11d20d2410983d3121a135c4df81e90ae226f44fa81bd03762ee44c5897f178215fc02183028b3f167c3944685937a06ec34249b7882e224c40ac4d519411a164df81e91891198e06880a701f1160e288856711b62bfc4db866289b7241c48584011126135c65042139372272427d89c50f662e7c1eb89c30b06270c5cf83d7138a1ecc4dc8867139213ec1a48213138627143d984fb18e2242c483840109b629fc650421393822ca44748cbf0aa6054c26a844b082e100420584090f4226f4667800d058207bc58080a7011a0f7404981010efe2e641098685057a26fc163826d0ae2235a2c1c9cb114a23a4527890709b631c44de89c10d8e26fc0558815075a0d1c3ca84630de2160c6034815937e02ac13689c312c6272c1eb8cdb137e02ac4e183d7102a07ac0f381e511ca2a3c1b58ca315a920564e089bf015609b44dc89c312c6272c1eb88670b060ecc1cc82ff00921ab42bd88e50f8a1cd42fd863b102a1df266dccbb11d607ac3e2857b0d592b5609886f08b0726fc055826d1372272c43380f9038a06d42c187770a8a2b5439a857b00921df43e288150c7529a64e58a69192d333e20589f1151e328a65fc34907ae1ecc4e48893121e136c4de8963137e09b40f4857101561ab2604c49709320aea5cfc9c5137223a44dd496d939627c45404955894a139c4de485b84ae25b236fcd411aa634dc5cf44a5894a26fa256c259033d12960be89b9093a12b43a089c3137a13bc4e287b3138232fc4e484a5095613ec0f485710dbe07a461b46df943e26ec055826d19b2333c4aa899d17ae096c604885b0dbe03fa66cc055019221ca66bc2b90bd60e7a66ac1f1180d334e28085e2806b00ec01a4cd18156280a07fc9bb07c621e407f85ad190204dc1b647d180761f42667cac50b12279a666c8790f66216a665c261078e1542562c5531589332615c8cc78c462e3a662c76d19c92b66452898115b1330e39686269983270c1df82fe997f2724252849d1396229465d817d1372272c4e084ad0dfe1bf465f817d137212b42514cbf97ae2e1442a4cbb939623ac3e04cb9940626ea5bcc9cb12ca2de2347c5b70d1d035e2ab8a7c81ab035c06a82fe996f125440e48858db22212653c7b3122132764e086c10dd21cea639c98b0e0d30a64b987c487ef052c1fb4789970a2c322edc5db0ce2164a3bfc7890efd304e1a483bf076d304611f8239138627344134223844608722d1c3490b45303e4e086c10e752e8e1a48ba292ab224c4aa4c0583d61cea0b5c9c3009205aa107c20f0b791ab637b86ac941f33f44e289c319ce1db45074bbd90ce18ea44ec6d90f050be617c854490e3024c30b821a8f071e0c44e88708e3b1c745334bbb979e08ca5cbc60d0c461eaa5bdca0705760e066af83811ac12afe3f98abe94d733f44e28cf11a0a29aa53dc7ef14f51a3e347885e8007357c6b08a0700061a8a597c793103d2c662bd85710dc529a637e86ff0db217ec3c98b96919323244e14a4584be1d4c64e4235813e08d24edcb850ba721f442f4213938a1b64109820d0ba61e4c2c245d387ba174c15c49b182be1a5a475c1530bd123a63d98b269193164c0248ca70b7905e60bc8374914723a447589d682fb05f44e0488b8f062c623f1c7e3057920f64e1803d0fa20c5c18147ed9a6e0e6a3b8c677000d1b264e48dd71bba20f2345c88b095d05ae17f830302d62dea2a5c54b0a9e275233dc7ef10fa2e222f4c55b12c2112a0bec17d0bd21ba40a984a5093a12b425587f919721e944e285e1137905f62f487f902f918be12f873a8ac715dc63989c8897319ec25c453b97763014597862e8a4f2eec5978c050a4d0e6e5dd8b2f180a2ef42b189db07361dc429d8d7889e32eec33d84f08cf319ec53443e7977619ec1f346638cf626c2318cbbb180a2cbc5de86788c4f2eec3f645ff977623222facbbb0c6113a659784e88a1f2eec6028b2f177a143a2d3cb2f0d91167e5978c050be913b65978c050b3d0c56597831489d7301433144e5980a228a005cc050016304c61444df8cf617fa257c67b0c4d11565dd8d30867b30146084309980a303a112cbbb1a6505f60be84df137905f62f48153094a127425684af09561a2c12f8753033a2a6c11285e902a61274257868b04be1d4c25284ad0956)))) (q (q (q (ReplayFast.packedGroup 6 0x1bce1ee86f3121924762b682b70b122a72035cbe900d62c7a489cbf90611230e4858a7f120d11862318c3c88b3118422c8a1091430fec650465d86a21972438c3511875212626a8cb4908b020c2bf483d8456086405780930f55209e68d84548ee709b4235412d83d215c4096477199822ba417f472f86762f3a396c1ed03de0ada385c07d01622bca003c9c3000e29744de470587c60c4c42c885d03291bb61e281948d3f0cbc164465d814e0daa316ca1d0459189e4df81e50b4305843bb459d981237aa296c21b1416087228fc4eb1841140e0518b4687db24741f686b289ff2d1c37b86aa89e303bc40d44db918e230c35b44b9844e0aea259c4eb0e5d107e1138706845f02fc117441d9abe3584503837287cf18fc1e6c781095d0e2e2b88b0087131cb45c6862686e7212442243178e5e31a2182cd051aa605b668d84551a7d01ce5358454800f26e400387a5195a1efc433885907c626f44e289f51386089c4e48073136e26fc2b881e909f605b463881bd037624345e084d7013905b64dc800713821e944e28cad138601cc4de89bf10ce21640f485710f7e0f8c0b689f5044e13e427187bb02a62c8c12f82b3060a012426a81a0860b1a242c983dd0c9e1ea2159c57103d226ec159815b18910ace4dd826d01561c1c11880fb0563258c11c823f023213644ea416d836605b2113c9c5053a0cbc194416d938a27d40ed81af03ae05cc11b80a30afe05b415d417995fe38940bc4213807a06720e2cd3f1b96354c5a741c386ea0dc414e8704832f317c2594193811a1f4a0bdc37517d22aaa0b5c0a910521bdc04682ba82670a8c1b5409d9386010c19a830280e727244e588a51c46001c6ba89b917920f2c1dd88a1067a2d042858ba5061230944568dd71a9637e44e18ce713821e946568b7909aa271467e87bd0f7626fc61682af0eda17ec53888b10f82254463288bb0ab637143ad88c502a62a8c2248d091a3e08942ff816b1392272c00389bd138226e465687bd0f7617ec4a888a5138613543e0855b02a611246e289bf11ca32ec3d289c513ea1efc433885907c62de47118d751bae06ac04e81e50b3a168420f841d02660a8c194836b17d20cd405782270afe1c2c1ee862f0f3201cc495416b98ae317c2598cef141e341422a83e71a8a37ac6ab88ef0932234c41f800311aa2dcc25c8b4d1ad2354c69b8d3e813b054c4e289f5137e1efc67e89b91386219c0b58c2d1682142c5d28309182e307c61a8bc907960eec19e8c25055e228445689b91bf231c40dd862f0eee147404e416b92c632f40bd825f04ba18bc4b38b3313161c1c344849102d505ee10f876f02e505e66f08df1110e299a0b9c9c5047a1aac2bf816d853a0ca204ec153182e270c3b68ce71a962c743b7857f0606010c0c98d3705762fbc1c0849709d637ac27840979812112204ac9cb0dda171a003c9c1000e06ac1d5839707420ec41da89b91392270c04a8591012e270c27d8c7109b61ef44de8185013a224c33482c10d0902761d883ab09f631c426d87b3138a060c0c2817b09c606ec0de89c303560e5c48684d7060e0cc42c889bf0ae22f3c1194097832a26f404b8317013a289c0cb409d832a05cc4e189b90356219c1868317144e13540ca89c3066226e417f8049013a15fc0a686dd197a097c4ea863b0a9a0934438409782e606ac1d583a10762272427d89c509fe1ecc47485031652136c4dd82b30d8e328c65f86850aa6054c26a80150582029c22584490572147c0ab879305620daa04ac9c3139622945bc84d5137e0c1c17f83ef02e6012401e8073137a02540f586f10f82254465d88e50ab604c41ba8be902a605140b688f9034632f4224825d012d02564df89b9012a05cc4df89c31372219c1868317065e1aac0e1825f04aa282c12e863b16c2024c2b281790435070e4df86dd03860aec5008373010a02c43b94095938a23a44dd80ab04da04044c580f9190207141b9809512b9065e0f6817a813b2fa428f855f025229f465e8147056e023404e87d2832b2e7c4e1417b83de14b409482b6825b105c452862c812f05ec4ea4095826e1aaa039c049139622944df84fb09aa2de44dc886718e206540cb89070f661ef43dd89c50bf60c34198832f0f8225444728be90d56156c557837506d6112410f8217137605ec0398093172a025432080970ce20e2c4228388800f27241098007138226e44de89f5139622944df83d309f6270c166812d13860b344dc89bd09f2138c4e588a5137e2de443384fb18e206140de81bb142e060c483890d08c61ef43dd84d70bf61f044a888e50c5e156c0a9892b089201241e68c110de2085c11682a3012602ac18286410ee226ea096c4d5107a04b40f581e50de223942318001054623645f480af044e2d143cc83dd0d3d04b64e182cd13ea272c45289bf13720f4c27d8963025a325c3718b190dfa1bfc5c28907121e1b1c39a83dd1226245c5348b3901de0ca419786ab168e028c05588f91376151432e80490b2504b64e1896309f2138c4df8153197a04b412e8b610aae159411f8827089104b60a98cbd09f2138c4df81a3025a06cc0d7823f12b9209e5a3849109261c121e6c15313860f4c10f8b1d0ede209c2bf83910606010c6418afd0d55018602e8060860b0f4c0a9812d0aca155c1ba817b089104b64e18b61139a) (ReplayFast.packedGroup 6 0x2b8a2c1cd6d1ad2160a2fec25b13d517e64518dea8bc7014408d843c8a7f272c0f48b450a7d0a5e14b87de856716b421e428584be1cea002c0051386272445289b7139505c65cf82ba823b04742a54005938627044e4800709f600144e5898113b61b8c38086ff0dfa135414289c31392001400389cb1302270437184d516f2054c3e2855b089205c44de8a5d137226fc38086fd0dfe07ac27d84f9170a32b448382cd18220acc12e821e850b27143cd84870db220741298285121d15f65a284ed85b2178a002c005137a29744e143ed830621ea142c6b1050a0fb2002c007000a29ec4dc41938132064a162c18503060ada11ac4ed0e51001600289c314ba26f20dbca8907b900160028705137a27140db89c109f608d44838c7113922ca44e289c30e0a0b3448784d7137226f44fa80070c2e1d346548501062626fc2be81f90efe270c16689b90e9a185c28088670f1e18ec16289bb00920b1c1368ae915f90b164e189b90e9a185c280832f0c7632cc02482bd058a31542bf4005938627144de84f909c61c1427d89c1046a243c26b89c9000e2a24166890707ba17e44dc89bf03d218344e289c30aa22724166809d172e1cd428088c9066e16d4338866f11c6001440c82c702d225e42bf45f993760f6c5ca45e3830a328a2bec74d120e31c436383dd1862331c4b38799173e15fa280c759137108d64e287810e0a26f411a81b7938613542a9815308921544166809d09c613e44df81e9036e30445058b4704aa1bec5b0849309220aea159c153138613544e48c7107ba32f43cb8cb716c108d611a89c3138a1e044de84e309f21c144df89c909f6212c26a89c30aa207a430f81530aa6024c10d8bb7047e2d8211ac007137a1c144e086c70d8a31c44df81e9138a138c27c89c3059a27d427d884b109e2e1415989b90c1a27144fa89c31392201c31187350e6e16f42fc89770ce20124471848b1032178c280857d091a1ac42fe82c709aa08d2159c9bb07b60aca3c0c9c50f021c122cec59d1bd12e7e4dd8b4919551e064dc89c10e9a185c4de89f5000e212c3dd87bd0b7a30c439d89c3059a31c41ee8cc70b4a26ec05789bf07b609b43cc80f901f60e645a487808e0b001c4dc867b195a1efc4e28705137a26ec27184f913ea26fc0f48b9f037631225cfc9c3056508d64df826d013a270c1818545065e15fc0d786ab04692e564e189c5137a138c27c89f518e20ace15989be971b1ecc4834b4586aa2d125b8c22b00fa08ca17cc2f705f12d161a989f114052ce65e7852c963f1bfc5c24759995e0c0a397cc4b0eb106de0b889c309aa15440f482cd036e15846088b6104aa282a2dac72f0d5500162da88e3000a0af2580c5fb157d25a64b489b895fb2adc2bf453f8aa627c429f4885938a1e6c4424ae98766336a55ac57118e50ace11382b293d7154c4f5483b93e23282393c83b101513ae275872693b7257c3e2478f90ce276a3c3c887095d00163c78787000927a60d189e903412abe47c81a09557272c1f88b78941b105c1fd8b7880d701ac1ba48178552337a3c0c57f032919765b6811b16d512be2aa863f09be1e0428984af07c9153e1f0865c83ef07dc585445388a6283422644d38ec21cfa1e1c4d30a9e0f0c1328816953b060c603467f83b601e233ecb6d16d619f433f862094ff2d1415c477393960d2461947178ee626ea34ac6950e5118de6f48deb0c6e126424b871694d722e44dd4a6999a226ea51bc0a9151d283e0218c7a9407060c66a49ef836608aa282c26d01f1018e0318504917302ac1368a02914300f4181406f80de03a23f4c7b311851f8e3d988c2895b076425647b99722378224dc05d09351bd624a858c8d2b12cc3dc461f9126136c486444f889e290c224448199ce270c4e28cfd0eda330a22ecd111a261fa43f1420f841e18ea22ac455146e2ad222dcd05104d0e160a984d30ab2112a089c11313a90df66af8d6106fa0e144ea4459808a321a093c1270245115e26b8a10834b00fc0d24387937e09a430f403798c61d6a003c9c3000e13ec4f788a1141e29a41c3845902a62e2c01b8007138629a44de84f514ba271459389b8806f26ec22b89071216105c45c8a1108b611744df8bbf069600dc53589bc806f12040fe803688af31c44de8a1512c61f940f584568903284422c845d12fe1b444b189bc88af054c22c84570902105c34a844b006e0aec0fe897e870f29a450788a113de270c00384fb11861bd44df8c71137626f427a89c5164e0e1c4dc4a69941e22844e589ef1382270c0038a691142272c4e088770dfe1bf45c24a6994d22e2c4df8a7f09ea26f253fc9c50f621edc2fd8457082e0fc4508862f0582117401b89bd14d706144554037937e054c22c819d006e00f43784a6993961b1447f89bd08ae13d437f8b70941f270c0038a0f0f4a271427a89bc941f26e452e89bc8deb21dc0f587e51379115e0a989cb0f82319c47584570891120637a8481082e319c22448a193de270c00384fb1142283c4618c7114d229ac00389bd09ea29fc47489c494ff26ec53f4a6b937201141df8a0110f624e45474387808a1b6c5354373870e0dca53fc9bf03d21f92535c87b151e2802534ca0f137a270c6568a5d1371283e00389bd09ea1ecc4e245518b220ef42a84a0b82a6316a500c9c3008a33024f7c4d51385)) (q (ReplayFast.packedGroup 6 0x14c658b87530aa6100c29889bb00b61cd427789c30d821cec3d481eb04e626fc60882db18952c5e29889b9061626fa249c191162d09460b48410849b124c2c6417784a2093415d417582ea05dc34b4b3d82b608da4c3c9bf04da30f20f6c1ed130d22c60ef8912861726ec02d826d17f50bbe4dd830b116215fa086c10d05dd18460ae8af48a631cd427786111372317c3fe8c5b0b3614842988b3d17121e943df8c210f7e1d4c27786c10f52270c1398b9718e5316e39a840318b5317e2a98403189626fa59fcb8510bd0c9e2eb8592827b04d409e83269613024459f46118806184257ec7b316a11846308859b0e6a316a308c611137e1cd43fe84030aa6312a2b4c56913a91c9642e87250d522c22308c61113860a4c16784ef0d82154c13989bf03d2284c2b8897f0f521d2c02f8b970d562bf415d46118806184439a87fd0aa6312c4df4c5b986e2a02625c1e90ae21762308c4030c2131262b48c7c98232e5c515813d156918465a58c1113863124010801f026a017c3084c49989213bc02f8b96989326fc0f48ab4987b26fc2b7816704552a5e4df856f152d30ee3a58c310e7530de0f489be956b2ad44df4c11982226fa610c135027a1b3a609c4cb0bc113262648cca9823016439a8bf2979700845e54bf383d2154c09f8bc58ae22fca39ac4030d821cd2159c9bb03920aca085c1510d36042c2284b95831e07b40b183f6909f27242b6884e93e704d409e832c8fab26ec08389f28e6b1cd46088b95178a270c5a587d4982326e43a987a70e761bfc3c447d59376336427787050fa927f64e4815d090627f2354c23b15f91a663548698980f04d409e86ee978b2e5439a89bb15861fe45a585350a4a26fc4cd86af178a26ec02d8bfa978b26e43d2886710b20f8c5e28aea97f726ec1f08a6897c71abc5f14bf9972e1c1a5f1c707179705040e14bc190ea1cc25cac735172a149428b8535176e2f044dc4b95969613bc5ca4bc18d82270c1498ba4976f1b043a987a70f121bfc39d4ba5937e1fe44e1805f169613bc5cb86ab168e028c15d86af02a224dc374869a972f014c19a8a2a972b270c2a98a29097e06440c787d503de15244df47358e6a26fa5b0c9bb00b615c438b80ab11b21e823eac2910faa2c5e0c782b695fb054434d4ae780b2254a571c6e90e961cea565c7c3150a1f02544c9bb019626ec13680ab07ae2aca537c74d0e751d6e625875a942b105c4834a0b99a6126a501c7f70ff60f7420049eb82360aea4edc7f70ff60f743f14999808a0efc07544a59a3e0892002c4a5000925e64e583fb0ada17624aac1d7164522ee12d8ad691470b8409448a185ae304a44ec1ff0d4521c64e182d11141116e4e28cfd0eda116a0c9c193056d137e12d8a56860b33bc18243e589be0f923f4c74d0e8515262b885890a911e0e30b89b88e4f05bc20184c7194114f60f586e90a7915361a4854c8ddb03bc3cd8bbe8a9b0f5c2a645679ad2159a31fc63b0acd184e5b18d088b4335ac2b345838c261c9a2a6c57115cd05be4aa816e8a5726fc2b881f10b41128e4e182d7094514264e4898119611386284852a895709b405583d70d5911ce2b88870879b183435b4353862a1ad20e3cd1f094103a602283bf01d105be25584fb000a001c4e189c1114605bc44d863f138a1fa44de8a151176280426b87b3121d05be45189c1113a12ac0038005079a25e44df856f03d205bc0678999137a11cc4c3835282df26fc0f489c309b215bc27d8045138a160c16083bf13ee276c63889bd09c213cc50a8783070e0654376816f046627540e3854d144e104a4edc9c509f61f8a4bcc00509ea26f2451c00708ca271400284f513792276003889d000a13d44de489d94f6271231fc4f51379160e44e87e88abb356441a8582895700144dc88a3000d0f36255855c86db37346ee8df3110e155426f83e5079a18fc3018dec845f26fc1b686ab045e0aea1b6c159053a0db2028c05100f125de6ac8d6c927f0f5c471c0ab02011e563d08794895f37b425748c987f6154c58b45af83e616ba45dc9bf0f0626f2458c09f197121ee43e88588abb22c44dc89c31382001c00281ab10f6096c2ae8c71137a285427a84e1138a227416084650b2228ec4df856f0f0607a437682330366071c5918941028e104c49f82b68ddb270c12586ed179d15764e184fb000a21ec3f189c509ea26f22a6c55d0a9a15022dac4d505fd092e5e783410b690926125824914f92276362889d07b916be4df826d0b5d22c60038a7b11611e0e3df82d905a61e0c1ee82c1082622aa458c005138a13d44de48a394f6271427a89bc90f70fec40a484f8026003c53741f7837e07da291c8b10a45106e20d85228bff22c445d4513883622ea26fc4df0a25142626f8508844b08942ff4833844a3512250c2251a850cf6250833c87770eec19e475b98ca1d6a184cbfb061120ae2bd89be81ff220407f438b83d20e2a40cc1eb0e751f7e4ed89ca8cc7198c4dd45db8bb626e23c0c7f911d11dfe62489be8eb332544e4473583d230da394c879138a0f8c43e8acb0cc907ee0df882a83f307e40fd45518816280a1e1c5910785136626c8550806b032401a4705818e2f8a36fc4d7179511d623a89c88cdf20cc4de448d80ba123231dc6df138d188e0588c82807f00fc08481db009e01e230fc9bb0212) (ReplayFast.packedGroup 6 0x26fc36d89d10f1923ee4df813f018a2e6c36d89d1056d162e35483268a9327241fc87a3137d14f60a98ac88a43272c2e18cb0831f14844dd805b031e26e43a9854903d6100c27785530a7a219c4e184c50d8223ec27789c30d82063c4dc853d10ce14844dd805b0ea615240f581910f5226fc139858b091221641f18aeb01ee0cd455a48fb897e16542c787a904e609444df88450912215442c88fb12020f8c575832106620ccc0bb80ef15ce2a5c40d857f10561aba422c7fd0ff2312a2c5c4030ff22fca29ec4030b3626aa290c18f13721d4c2a481eb09de148443389c30d82324c3d48b97176e09cc55a8c5f065e0a743fe8ada8a43100c2cd89aa831f063c18589be8993052c34d418f831e15240f58403018a13bc26487fd0b161d2c37286e7137e270c26084c50d821d0425f8b8506620cd419785950b1e14843b887a9007609cc29e85888b1713240c7854903d6100c06284ef0aa626fc35489c3098a1d0442284be8a7b058412144c98a9207ac20180c509921d2c373853d137e26942cd858f1386130426286c10e82162c3d48331066a0cbc13985710486056c2bf80a30e1608c2264c18f0a9207ac20180c509de154c4e18bd1098a132412b86c10e8212fc197859b0b2a26fc53e8561174a176260ac481106114f64df85950ad614f25e8c55303d630544df45d38fde174a0c7c4bb031d04de5e8844a81ef04dc57540bf81ee02fc0ea4c6b83d226fa0c7c40309de063a61ec665026f04dc19045498d8215243a5873a986f1d4c39d425184e60942583c921122115262a980c50e76097c3a989bf186e30544dc418f960e30dc2a984030322063c2a489be960f2c1c25f4c158d52270c2628741066a0cbc1934be3912a27225d5c5fb0f812e6e1a388a2965f02a461e479d865e1e72584c5f511992bee0f48b4695cf26fc4dd826d03d2266c04f856101f604444ea4a538c1a294a572c1eb0e75130626083330e8113262c784c893e70f8c1ed833882ef0cbc19a817684970ccc125409b81362d1a4f5c18710b723e40ea424984de31220bbc17704911e7614e832a8e4b09b43ce42e9859e270a131c25f04c504f6077879b1755031606282cf1385031617489cb09de031420b813d1376016c1f089f30e4a1fe40e489c3084e10ac4df830b015609b44dc80fb0f4a2e5c42d81eb13162cac15d485b8ea6303a392c13d018a04ac386c9bb00b6101c3d08717137d07264e586e90b8d04f617489cb027a1c344e184ef05d2031420b813d052610ac21389cb0ff22de44df81c903d61bf437f869b18222e5c35541c993860ba40628417027a0a4c215842713961fe45bc812b00be264413989bf09de2e5c355869b03ce1bc4249805903920aec048821704be303a386cbb7137104f617480c507f2272409e89c30526272c3fc82ad0856109c1e989b90f4e1fe43a989bf0d82320c39d87a903d61bfc4dc8867096a23a459f8ae50c9e1aac57d8a5288bf0f4c02d80ab04da1e84082413d818a101c4df812b1956270a062c2e9139626fc06287f908be0ba44e580c5027a26e438686fd0dfe1e22386c753181d117e4dd830b00b60f84055826d137203ec3a987a510ce2154340845f0dfe1e2222fc8670ea6016c0c3873b0f761a0c35d860d18290ab64e586e912ca2b2a09ec9c3018a0ba44e587f9137e1e8c277845f03d61ba437e86ff18222e5c09e8059027e0a4c14886c1056e1aac054808f168e1dd44158c770aea159412f825704c21ea44a28a7d04e61d9c4ae8169114a218c3ef87c510ea0ab44ad89d71242206a09ec4ef13860ba44e5845f0dfa031437f8c11172e1ba40f587f9137e04f4515833306621b0406b83598d56262c15d8707012215d42b2885b0ee9035e139826f04d21cf412f83590ab2035a22fc9c3018a0ba44e587f9137e1e8c565855b12ca0a4c14886c10d4e0d643788059018a13bc4e189bf0f460ba44e587f90d821a9c49b829105262b2c4b2855b03ce287424981c900be2e5c15d809102a6085a1acc4ef0d520c9c5cb872509110c9e3558b09057503164df80c51376016c38b89c3027e31aa0b9c9bb173e27aa062c6c1137e2b9c0f584ef138628a409f8293052232ac4dc8c8313160314029805905761aac15b8463011a257441481b9076a12fa062c35905d2272c4e189bf15ce04fc1488cab1372320c14986ff0dfa1e8c1e98295114a2f8c006834b018a1b64597870c818b0ba44e581eb131626e43a9829509de2e5c190845f02e61c1c4ae836502d203145cd8677064e17ea5f1c8a503d60a5427782b70926172c15f84110bf605a45cd879303f12e6e4c584ef172e0c8438380ef1056207c47d881a86b30ba45cd89ca818b02a44c58b97064205cc5f182bb06b202340624beb8aee2faa573c6c1137e04fc39d875313721b6c4e1829115cd32c64c08700827f079409f4beb85522faa657c2b70de204fa655c6db15cf2b9c15b4ca38ea61cea64ac26d137d321e3d78b2695eb27240b38af48b97124c15b80590b9507860f082ba990709cc6314c7d80a619925dac3e307b621625bec9cb0dd22df2131cbb504c52c464e587f3162131ee4af87ca98cb01643784c638ea61cf262dc9151221304644087af06712c5e15d857f00a60cb239ac26d0b95162e43e873b06721b945c245318b163322174c735080614c41748bf3137d))) (q (q (ReplayFast.packedGroup 6 0x26fc256899501460dec57940c1817e13bc0c380ff011627042cd858f0b2a291c40280c11392271c06282e9137e1d3c42c89c3108e132c0228331095a11f2121c9591202214a060c80513822b644e340bf9382030405f8981114a2a4c4e340f382b627aa05fc0c107c621f44dd818701fe106429a8a47139202fc5648ad0817f02fc4df40c1938603fc04585330a4a14d42c78595056613bc167804509960f8c0c389c11102090c0798b9704be1d2c55d80c1095a23e40ee837b038626fa159c30b137d090e0a0813514a903ce277818713821ba439f8be704e626fc5e580f305761c2c28140f383ae03ca07fc08b13720a5407bc9c70ff220e2045c0ff138a022c4e3886713722d2c5eb408b81161fe44e340f382b6074204cc3dd14dd022e4e086e90b36215407b859b10b202644dd885501fe27143af808b07c6270437485250a6a163c2ca82b304e6195c4de89bf030e13bc18b89c3133a13043ce89c7078a090c482843f02d203ca159c9c10dd2166c42a89050e7103de4dc890514dd03ce3508b848133166c42c885513821ba404c89b901e61984482873881e703cc07f89c508322b4439289be81e7166c07f89c50ebe21641f189c5137a061c277805b01ee0acc13689be81332704374890514dd022e2cd885901fe27143af88550a2e291c22984c7089603cc04c89b90c46291c2cd80ff138a21543af80991372145c22984c7089603cc5fe885913821ba420c85330a4a14d4045841901fe27145d78bfe81172ebc56882b705821f4c04589c7012619844b2826b07ba1ce2045c08b07c6270437487d3138e024c4b287dd1202256441186f713c9188e4dd887d0c46270c3a0857f014626fa311c0ff138a14cc292853515e626f4263809d0c462d1a04cc9c10dd22414537408b8132022a4f2cadf13c92ffe0538bfe93cb27944dd40ff8b36271c3fc87a5137203fc5eb848881ff166c4e387f90f7e287c4dd87a51372106407f8ad111d903fe622859b138e1fe43df8a1f13761e944dc89bd0a4a14d44df86a704da02ac4e18045146a03fc19c4c458b36271c3fc885d0911299e4e482a114cd30060ad824297ff23b415b4bf990ea18825f3cbd1137d106620c89c68dbb26444c686dc97a326f40c384ef062d106620c82911385039e3fc87a510b2271427786ce80cb26e412d8aad0a5a039c0328bfe9507095410f44198a66166c00b8015138616c43fc8419138a1e944dc8bd709111e1e12d86ab064e053434d46d782a61b5a364cdd71b9a37743648df30f0d063e0c789ca908b1fe442289ca8e4b26f4277805b0e4928c64e284fb07e60c84484ca3106451c5654189088833106438a4085810a01dc1b84bb7815a01ec1b84ba5970a31125cdc88f137a2f745f288b096eb26e430b88670b792d9e4e288790f661e6c3eb4b0784be07ac39d49b18da20aec35589b09593058c65249998db2335a074c3d305522fa2040c0e9010226622d5c9bb014216ac05680fa94cf05ec348475993920a9c207875894b3221c5334a5792322422528c0031801026e4df86f10d56026a520c6db0ab908d661682348bf317e46f445059376029428248fb811e14f2475c9bb16b229442d3455d8f1a32ba0f1c4a1119e15720f0cbef17e226f40f181e090e726fc15b86f102ca08ca386c25f16e91a9e4df815b0eed067612f8153033919d639d825f14ad19ce05586f68c3f07ac374852c80cf265c06080668baf272c40286f88a93272c4c08be686b3096c52c431783b6014c335428389aa270a13ccc17137e30b432f831684ef053464d81a681ab035416789c2817f27244dd805b09de059c07e861f04da1d3c2b7846f020e32e405f82ba831f15bc2ec40d5831e272c06a874b1939092e368829f08f103560c789cb0496035413b89b8817f029424980be84ef1b0461b87a70dfe1e2206ac9bf01aa26ec561805b17f5035e0a8848308990356360824b031e272c3fc84ef06b2105c1fc89c304ee270c1ac8417031e26fc52084050496272c3fc80c50e82130419a832f01ae1aac0f586f10d4e319c02c887301aa054c10b427793722c3443387a510b226fc5cb89cb0ff226e44d4879d0d56220c43a8c830ea6251461b8c6303d6193c2ee895d0b2620ac0b485d70f8a17ec4af895b04ee09e44eb82830f590d660c789cb04960d645db89b887b317ec47243598496063c4e587f9018a270c26284c10e82035c0f589c3018a13140c783d913961fe44758aca81af0cd4198832f137e035c1ac43d98f4626fa125c24b1376016c06283d9173626fc38b813f0f410f66202870c84971b041e9818f13962e9437f86fd03d615245648417137e23ec4e180c513721d4c52084ef1906262c583857b12f625cc1ec85dd0496164c339867516cd2c1e2a4818f1592105c5d288fb1372272c5e887c512b6257c37f86fd0ea61cf44a28767170a219c59f887513ae273c5834bd1831e1fe44e54ba591f61b044dc87530e752b2647d89b90ea615240c789cb018a13bc4df83d3159207ac37e86ff13861314360894519061ea44c58767174a15ec542897307b2092c2c9867516ce17725d2c0c50a92270c262818f13961fe44e588a511d61f125b3c9cf0db224a448845dd93161e745fc424b938626fc2ee8b6706060ef42bf824b0a051b0e4df81670d852b2647d89b90ea61b0439d48fb91f6) (ReplayFast.packedGroup 6 0x26e40f489a3016e1f1c09581310ab615ec39586dd04c60cbc1fe815113920aec37c8be8843b02cc38a89c101260eb41da83a30f7e1ecc3de87bb0d82270c4e289bf0852088c10e89c10d8226fc3d989c51386105c1d183990f7e1c944fa86df085605441f78571083d1c9621487bd0f76270436087b313860eb41da83a30f7e182210ec9cb0bf6303c61b825f13722ab410e89a3047a04c438ec57f0db9088e4e08273126e1ea42fd825f0446150a304c9bf138a18243ce8b97156a17ec49b4715882e27041d68851076a1ef43dd87150ab6290c05b471593821eec3de80930432097c60789bf0bf6182205bcbab139502ce20b82c3016e02cc4e0809310a22e1436082150e76097c63382188dbb271419489f506551aee56589ca8d731d743e546a18d421efc60989c28d431ecc4e2468393821aec61d46579bda388c38e4623809a187e20189aa8c2305a45d6407f816201fc11645cd8476075c34b4497892e1122093c23b030103163a98a450189048e02487cc8243048c09381210da114f64dd83db00b62ada29ac9c5125222121c3c9bf03d20e1a296c9c10e9a30c439d4525914a106228bc8810671140e3d48a630a0d140638a890a84a3094426eca1703950a2e153828a8983271427a805b12122f3225dc89b193112a651e89be894f0a9414544699392104c14f8bc688a726ec0558468883324a43d98a60878b005c00885890ae20daa1d7c9c507c61b3c4fa8328863f0f8c1eb8856858f27242b78af8850b270c19a8a0e8497272412582ba84f70aec14985cc84d726e4020810901d5093e4e482bb0da218420e7cd6b1699042e4df80ab168d039e11d8b3c811709b43ea402b806600ac07d408590ea275a032c9bb15a20adc02a8102809b271c042808b00ca278c52384c71942050c28b85350b36073c042808b00ca278c52384c71942050c14a84190a2e14d42cd8093009a1fe44338b0d0d6e250c482873a809b26e408580910576023c0c68a4700ca131c65080930b361fe40428295083223b40738019148e01942638ca10126166c3fc8085052a013416e89c2809b01340a984c704b62c6c4de404d937203044338859138a1adc1f1804d12860a12073c2b7011e26e443386b71286039a0e7c52d0a7a073c12781871379093e4e089b9161a219c3fc80e70dfe270407386fd1709073e35589be81cf1cfc1398af0810b022c03289e3148e131c650814302a6145c29a89c104be2c743b782bb010a061c4de408595361d4c4dc8b1b137901962cd80e700ca1efc58689c680cb166c07380651386022c28b85350b1e1654042852d138e1fe4060886710b227141f1817715d626f2042c1cf097627042cd80e71386132c04585330a2e149429a858f0b2a024c4e387f912c22c3406088670fba216413d89c504d60f8c04e80850b36039c4e388670ff221641f180c1138a01944e1832f15d626f2042c08513860b1c0a68a4504ee05dc34d824f1731021615d808510461ef45a9424f841e093a13bc7410a01073e07381cf063e271a0e7c59b01ce270c04585170a6a163c2ca852d039e05dc4e280c1138d073e4e18277008614d428b808b0a5a12ec07380650a6614942cd81cf0b36039c06089c6839f27140e784ef1379073e4de81cf0e16271c3948580839f073c60380c1138d0c7e3fc896110ce0eba0e7c9bd057623e405e81ce84ef039c03289c30996166c3e6885d138e1fe4060885907c62bac4de40e791da26e4032841901ce270c4dc806519b226f2073c705056d019604585170a6a166c2c785951376039c25484a700ca09dc4dd80e70b36271c06089c509de26f213bc9b904ee26e44e1804300360064265885d0ef2292a13bc9c71386132c3fc89610912271426084dd013a0f1414a8a75167226fa032c9bb01ce129c254859b1386132c04585330a2e149429a806504ee0c7c2cd80c1138d0c7e4e280e709de26f218bc7f9171109de4e189b904ee1ccc4e387f9091221644e283e310fa0c5a13bc9b9008a096c13b8327137d0c5e52a831f177101964dd80e7094e12a44e184cb0116145c29a885d08a61d8c3e680650b360c5c4e280c1138d01964dc806504b6024413b82ba88a70c5c4e2859b138601144dc80c1138d0c5e4dd80e709de26f2073c9c10b36270c04585170a4a14d418b89c10b36270c265808b0a2e14d42c785950f7e1ecc4e289c701ce270437f86fd1709039e4de818701aa24144b1862f137e054c06a8ad7043e26e40bb86ab10ce0a740734317862e253442a8a1f137e21744e282cf08a61304355861f0e460aec0a6869b13722c344e343178a06270c26582cf137a061c22989bf137a0c5c3558ab5168e09cc05186dd0575140e4e288810672271a260c9c30996006400d86b888a7270c197829d08a6220436744538672271a159c7bd02aa05a413e8b82850b1cfc139868282bb26f447c82bb02ba073a11bc16704da08da05fc0310575022e2cd89c70ff202fc4e2808b00be26ea045c9bd0116270c14a80f71372061c66c8705126226fa121c05d0fad03fe2e182b90bca1df2062c963057503063fc87a4817f26f405f87f9138d02fe06080bf13821ba42cd824312ca271a060c0bf0b36251c06087bf10a503064a380c1017e03fc29985250b36163c2ca818713821ba442988591386217426580450f9a24141998ae3050a)) (q (ReplayFast.packedGroup 6 0x2432390cb3b19fa339c61f407b80f6021c116402d937a13cc0b3802c812b1eec3de80948d672ac43c589828d630ae43c88c508b7707ac37485ba8c23013c08142ed85da29222f3c1d7029e069a254c9bf015612a22eac9c3099601143b145c186922f0a284cb6d02e62daa281c9c90ade0fec590448794ee0aea1cfc4d7098a14021a2c5d50bce0e7a19bc9c912521422129c80510f21ed4129885e850f0a54281427580f62d1a129c27504a50a06452827f9252241a13ac1c1037e2b344e1879b10f2081c13a820713861ed413f88fd0fae1f8419b8847138d09fe42e89c3149e24a426b87d70fc20cdc3e680450e4109d616685c084a7270c3da89c110ee0b7c0e0885d0f3621e445289291222135c091805d0bce17ac4dd89bd1252229448889c310f2061c12984ef137e061c395826d0c22121a129c9b505020a1c4df872b04da121c284879904a61ac413f834504ea1aca316c62d045509d613a87ea8247270c3eb87e1073e0cdc091487783ea06fc452892914bd20f60f5883c87b326041ec8a650f8d20f629c87c6907326ec2b880ab04da1bdc07d8bb70575208e6358ab490371ba43a68966902f15dc23047f582820564224459984be1cf22b4c5990ad116ce2d987d58092270a2b4c3d5096d008e2a280230cd5157e2af85688fa7053c0eb89e88f57272c54a8b7881af2f8451480d68d7b1cec39f89bd04e6016c0c484108797154c35e89ca867b0cf45f783bb07962f2450d8bf08917270c024848a8bbb17744e240c58e9a0312255c4ab137d05ae0f3816a89ff13fc4df479d995226e204dc015013505ce33b81728b97172c4de42ef861e0bba3c7cbf313951df63f7878e8ebf07a4512475d87ba266239acca313811cce5e289ca8a6b06fc29a472b8e6a26f2045c08b13751c363a6870c833b1d4c0ce4725925228c238dc4f517d51c563ce89c48da72b8c4e046c9986e270233ecc4b1395182663189c08c0329bc4e045e5882a2e522e4c2cf1825160e5cb89c48a07160c4e3436d86da1b2227ec7f315b1129e27d84fc892f140c4e0445392ae272a09fc407027d0ff617389d087df23244e543ed8fea331a1eccb8113950ec64e086e90e9a1cea131c9bf0de212a207cc3b101f21724637423784e608aa07cc9c3059a271407c82370f02271a11bc3fd13860b344e287bf137a08dc2928a4f09ae0b4c16c8393137201144dc83ed12720ada11bc9c913860b344e289bd0b9203e411b82d9151e22dc54e42378db6271c3c089b881f327042e483ef07660e744de84a7074e0ff42e489c3059a27143df823704c626ec13683d90c02021c05580f900ba114c5b386f705761a9a1f7c9c9137a26ec13680ab0d850f664dd80ab105615c42bb89c908a62294594890709aa1b1c2f283d90f8a0fbc0fc855b103620740b48153092e12a211bc9bd137609b44e2889b046e20ac2b885771392114c5278b29171a1b1c2f283d914e622fc3be4237937a26ec13680ab01f2017425382630cfa26f44dd826d015613ec22989c902ce08dc30486aa8cfb19f44de89bb04da02ac361467d93922d9c5db86f701ce0aea304c9c9054211c40ac83768c0326ec0558b468013220c49380088b93172416c89c28b931bc416989c28af713ec49489c90aee1722253c8e31375098e4dd826d04c5107e4e485770d250f662f283d887fb0b5c4e143f58aea15945d443ef8f260f6437642798f022712131c9bb01560fd210cca1d043108564e1804304c5078e415856f17c62562059c1e3075a0ed44df8609137e214405987bd0f761ecc4e289c3075a1efc10a83f1114a23fc4e484a7138209e458985fb137209cc3d589bd019e1bc420f4215937e21440f183ad076a08543008215137e078c3d989c513861eec3de83ad10a20ed42bd83ef07fa1ef43dd827887fb26e406789c107fa02da300c7c50aa61802304c9cb0aa62882214c9c10d8230ea20fc0af0d850ff639689e687df0a444514215937e1ef43dd855b07de15ec49d83fd137e21443de87bb03c61ecc4e289c3075a27044c88c0f042a26f43608c3b04e6097c4d182c303ca052c0b0883d17090ff613c89b887df156c4df88510f7a1eec0f183ad076a27042fd86010f8d09e64e086c10bf6328a10ecc3b1381078e3d989c319ce1eec3de83ad10a20ed41d187bf082e08744e08c570d8217ec61d8991181e30dc4df8c2d137a2f744dc8b430196033c066850b13762d5c4478b9b0ece0eec61282af14e200dc0cb8aa319de1c6c22d81e3019a033c3c641e39bf21b4c48684fb03c609e429c85190c1109e62fd8877138d078e4e289c30eda33f46738c2d182e13944df865f115e144c46282250eaa1d1c20b8dc5116e27c44e389c91bae388c3e38921119619f46f58c910e0609e42408d411a6e078a131c3351305088e4e2881705520caa10ec9cb137e07a41da8c6e825713ec48640b3937a04ac0f580b313820eb43d986c11386271461b89bf137207944d1821585461c42095c12b13821efc3d987bd0f761b046078c3b186e26e44df825f138a270c04983a307321dd411e823b0afe1b744c18041053a0aea095c0b313820eb41da87bd0f7617ec4c989be816704ac05989c1042a1b945c2412b938202cc3a58c0e8167105c4e08093075a21441d183990f7e02cc10e81eb0f661ef43dd86c1181e270c4e28c37137e) (ReplayFast.packedGroup 6 0x179a53ac6fd0f1129ce2ad855308a5158e4158562833700ac605819a94e326ec0508bb701f500c601882ba942f097c39d482d87a60ee42ee84e303762eea090c163105901ee3a58c9c805b04844de89bf04de059c016807b0da1212e4dd83db0a0912de3d88ace866f1b44604833683970fcc27d89bd0396285c4254251937a09cc0b4825085ef15444ee41378afe0bdc09b43e983d21aa2138c27107d212da47dc40b158914164dd805b0a09005600a800d0e5a23ea3bdc9150ef529be3e985ac8e2f26ec02d871694cb0d24544472781d6053c48f46d3937e02ac13686a703a216b439382ba8b8f09cc4c84095920202522a3cb551379116e36086d288b30d2422c43f193960fc42e3445588b61154413419393960d242cd854681fb0a8c3d0406988c6064a018c03100d203f20c7c9cb0aa60fec0f4818e94c71ecc59b8b5d10bd29563f78ccc94a70cbc19a8822878f07a44df4265878e09945b44a4993920a945e34a45938203544de4a439396154c4bc4685802a1a1251ec1ef0e5a1a161488684897f0b5c2cd84be82bb061c010801d0036139c0ae4a31939607245428c78944b27240af8483075116f6049808f0b79090612089be9083357c4208d60944313ec27388c289bb272c3f98b7c882313742084a1f99fa271445e88c5198a2a8a428c8511405286e14982ba941f154c33e48e18f662382393c04f02091ade4e386b70e4d27ae0a6878a888b27141e9844493cb0e3442f46b7852a1ada4f0c9c3008a132c1df82d70ec50b8e4e282a305c60c82465c2af006d17664e283d30bb9150e2a18a470bb106fe0fa81bf119527463df80f9161926d61f18881197123063638b0a8d131a244df479789f231220e8c9bf014601f4118402983a226f2012c029004910563cb8c5083db10540f648bd917a230463a8d0882670adc2c48132878b0f8405582a307891ad628586b481c7038c081499d8b22165c4ea4431886210e44f443758fde2c920a0c13502820dd24cccbe51225254e4dc886714a5168e2cd85a28a9322542a446b3938a007c010895281d703ac3b186b28493165c1244993977a26e24c2c929194d019e0758ab100cd213e60c86aa86e3272427a884e816330e4627407d80fa02c41b84025804a0c824abc3d30e29254e1e9871c92a30f74421494d8dfe1bf4421494790ce191630b86448187271c42e87f910b102e606180b912b91ed63da80b692871fe45ad493b8672219c3de838d10b1249e5f68926921f24a43d9890e924f2e244e345f7923217da492c3d3065923b61ef89d48e8b13ec27786148b871d142e147c982b22c5a0eac82b0ae21f220e8c15b03ae074207ac05303b60752061c0c301ea068a1ecc3d913951d0e3a986c10e85238e0b08984893f105c24f8c8a890f27142bf84f518fa121a25bc4f9096d232e1ee88069193135c48c8962917f13ec19548a390ae29e442a484b89f62e72421c6d90501204e0a88bd4900f24a45c6471d938a0b3438e47c38f660a023acc9bb009e31b239cc4c514591b5e4e786148d77135c262890c8d13056c6424675898a13bc25f466d93860c0c02487411025182e30588068bdf2e14585428f851e0a5a2f6cb9913850a6614782988b97001c23c422992b608a22e1c7610e8514864df81670bd9145e3d98516875b09cc39c43ab82962a7a19fc33f13850e8e27d892914550e664e086c10cd90a3659789be84f327844e4424f937e05843bf419182be11da05dc2cf017627120c0c9c10d821b4a05dc7bf05ae287a025c1eb138607940f38a1d0b6226f442184c5138e1fe40c089c7108626f44e1804b077e0e644dc818703ca079c2d880bb0de200f45b782788097271c3fc89c3108613144de81e503ce16c450e81e9138207ac0c889bd1382271c06a89c511021fe412789c3098a07940f385b100960adc14883070f1a27044de89c701aa271444081eb13221d843b387f903d2212c432828d12b6161c2db8759124a1f6c07784630e210a360f586bb0eb1093e3d9885e832329740c381531372258c65e886701761bc415f803d1256221417f87630a8a06744c6825d057607744b386470322172c13c4191939214842e188e5014608b40d781ad0ad2289c54883a3075a0dc20c0c1810ff226f44e080d5167627120c0ca5d030e26e44b187a517122c341f18191138a13bc0c08487120a028c49b8a8a832327243f586550de200f44828674817707ac14886d70fd61d62025c9bd1382271c06a89c503d626443b087670ff2270c26281e503ce16c40f481910d121f343b188a310ca219c43089b912a6033c02589f701760a344ad87c10d761f0c20b8c9f105617bc1d083ab176e093a05dc865109627142c385b7124602ea451c9c7137a270406a89c511021fe43d9885e8d131fe44e08049007626e443387a70ea61a2464348858996075c2a24843913607a40f588430ff2271a421c7c112c2271a34ec7f912a1195614886d68427132c3c6815304250af60658852845308a432a8843057916fe4f882b70b1204a6148812888b315b42df415582aa1a7422c47838e821e0c13b457b925227244de82a70af51fae2ad8553138e1fe435d47e1958e27120e8c9bd03a227d40e9421d93821b0439587bb0f7a08723c5c1e90d351cae36085008ba31e2c2e8872b0f7a14023c5c8a70f76243a395c5d10cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x282a087c8670e9a043c4b4420d938613543b182ff05220adc0a48aae80d7271c433806b0c96196c3298645087e08141068b330c010836433885f071a1b14300415d841a082c322406b80d61efc4dd89c309961d344e38617009209cc02e815d00d626ec1f087b3138905760ae81d7014e1de20aec27300ba0ea43d989c4814f028465c815d01f501ae4dd89c3138e219c30b874d00d6272451880a71142264c1078c0f0981029e4e3806b139228c443389bb063e270c3a686170092017419c80a7032a23e44e184cb08060a4c51a81571969029e4e3818710ce21540fb89c309961d3430b8049014d13061028a0a832b26ec13980a119721da40aecb4916e9029e3fb8aed0a8901ae4e3886713760c7c4e184cb030e1d3430b804904e6017432884c102ba01ac16b877914f616aa035c86713760c7c586833910aa228c4e589bb138609cc02e86510ada16ac26081db03ae23e43e786f705420504053817b00d606542d889db140617045084049808a01244c9430193761e6441c8301145116c633785b08983271415484c081c7036c071448d891a334c245411b80ba192c4dd831f023628a23d6c1890c01190e32187ad01de311a566cc710c01185636a86149417282c2454605938a0aa41f084c08753061c302415f9392120c1fd815f0ade0ea223cc9c90ada104c23c4acb90561abc3834285813a0e4c1424a0f941e272a1acc92906b112d620b8c71096a241a2e0c4d513850d662e089c8831b0adc0c6835892b31fe44ac4031956e00c234ac9bf185a197c34a410f821e251a564c5530b1529a632f8c0c91a726ec1eb8a6880e733c467e80731a0a34fc4198d5911a614446b68d6f0ed6352c6a94ac792522d9a562c3e3110221e457086f68ce7145c232833913760f8c3394abb93920fec3494275803e007400c825f0e961d4c19389b8810f021c13a4ab98f7e0f8c1ce8852956b13d44de43938f7e21741c988549563076c02980788c8b1d343224aad84b6054c2638aa1830e2c6a33ac4030ce92a2e4df857f0e1a29f21fcc5b107f129e62638ca0943b166c42949e983ce20a244bc1870996258a3a4c4cb097d18ee6a5863a88bb11744e1876d13891c2638489c289a71d24269484f93860aec2bf84e5877e1392250c1c70942200663a8d048c6b26ec052805b0b5a031c31a47c18f7a2a8239ac9c3065e29e2386c0a30aca091c11843cd938e20041e6464193860cbc14983028c331b6c15b4611938a0cc41e7832a8b8313ec4de826d02ce013c208445f8dfe1cd21afc23d0da2213a126c9bb0212184210cc8f9057600cc2a24163937e02ac3f28a1d1515037e53e81770499001600289c0806b1b64530400586960d1c002845f09da270a002c0350692271c0b189c90432037c0f589cb069a262c4df86fd0dfe0d2c1a3805b07c2270c16684ed056e189c0b0835f12ba08f438e857f12a21e4c19681f90009117e2ae89be806b17041a489c702c6272410c80df03d6272c4c589bf0dfa1bfc1a3805b07c21b0406a846b108600d410c898b137e189c0b0835f12ba08f438e89c2806b118c22f8bf513860f840248035044e26e40b986190b2517061a58347058911ae16689c2843309b44df40df82c627241a489cb114a037c2e0882b0c4e061423140df82c6272406f8349139622941a387a10b8220ac31340df8692272c0b189c9114a271c1a6834b00b60f844e08b790b821f044df882b0ab602ac2358627020a27742318bf5112e19dc43380df0faa19042c9809304be1c340a98218912f225c4dc416393d2058c02d84f508212a8e055862c93d309b44df416382c6118c27689c28a1707ac13985068613142c1848bdd0d69104620889bc903f13542a2442b852a24a44838a6107ba31c44de879311f2207c4f487f9088610ac39945618d8229744de44eb8ac215ac53e44e58082260a259cc6903c212ca0cbc4eb181a065c32f84e4953f26ec5ab8a8d0b4d2a160ef891294b7077c2594a29937609b455c4957938a0b344ab490d89f613bc486440f881e0a9452d454f8ada0aa42a746258ea61892358c6b1055d249e35a84b2917b0e3424448a78b12290a34fc59b0671139661584b288a30a4c34f444d88a228a42264353950a272203ac7f91396154c422406f80ea01ba179c2f306122f741a9441b89ca106a290c521139113a654984e88943348425048339a4220ca112cd210449223e68f88328e732d8c6854719954622f20cbcc4d032d0cf619e8c2287770eec61146b187763092005c3bb0015142e2858718862b142c44742f3862a1c62034c7a100d104de17981368ceb0b3c33a43f987f21ce22dfc7af0d61168e2e785be8137006404d45638ae2158a25bc8a7096d15262d189ca875715244e5424989f20922165c1e5075504a6165812881870efc06148e38692249a435cc2f13951a7634e89ca8ebf0fec3af410b9056042a090c183024101ee03d89c088b7116c4e0415d82ba26f22a1c54313951a1600886848d73246c43586b8907b07944714535882e20f20e0c1c10a692a6e16086689197339c45748a18b362282335c8f90cd522e61eb88b8883722b4465841a95131edc5444a93862a223a333c89b0ccd2a262f581fa915f315c28988af17ba0cf2058c9bf185a197c0584a8582ce2e9a53cc2930e8122be61689bf0016197c4574a7789aa) (q (ReplayFast.packedGroup 6 0x24f415b86c3058209a42bd847d037a11d2322c9c70a2e2de44df89c90c8a022221fc8f903b22ea423e854b087d19464e48b8b1385192e1ee81f913860efc26a8a8f05fd19164dc81851392271c506841f04b617cc4e14089937215441a4857706d60a9c4d1891d127a02222bdc9c90af6145c4dc83c3083e15dc21880ef0c8a1b644e186c50c9919164e4857702ce26b4322874f08fe192a326ca1700cd192e5d489488af70a9c38780010af6297a322c4fb000e241c0fc83dc811302244dc463b937e26ec13689c902c5041633b810488ab33c468284548a8b154c5f0406b8dd21514035874d0e7d04ce4df80a30e1604cc0f98b468c3f0f4c4dc8045191229dc4ff806708c60a8c5f446079372270c1df804501f21c9a218c9c902ce26b43498bb1144a1a4427980070862076c0ec88f915222fda2f9cb8b00cf26e41df804509aa32344d180668bdf1fe42d588588b871ba42e145b583b6265a29ec53d137d16ce26a844d11221b4222ec1890a0d09066218241188107fe0ff820108b916c600c801b0e1116ae4b2895912e616da2a2c6e90a8a1d2c6074545937229744e1453d94d60c2c1f189c50f66214a28fcce702b9130e31d8b4c898306bc4f744bf938a0f8c4848898836f2ccc0db44a19232087209ac143026a1a4224dc1870e91123627384c5097d0ea65b8885a874f11944e2431d968a30ca18dc8b913750bde4e588a5013221dc3d542d993760f5c16c420f937e083c4dd4031938a26ec1ed826d05ee00c2180cbe515090b960c4849685b326ec13689ec841f09b4107429783be147a127c9c3059a0cd4272420b87fa2d12103c1870ce906560f5873e8237082c14b8207137e093c4e581951386029c3a6805d02361ecc16d84d50312271c30b886714f60e3442f865907c626ec07c826d0601082e14b89bf032a271c4338617040e029c3a6805d02361b041c6820b128e264c39f86e7167e0f8c32689bb04da032c250420b8416123214bc0a7092d093e053874d0dd218aa102c6c1092d03ce07982ba832b029c08d874d138e1cfc24b86e7040e17ba009c5cf001a004c2c489bd0f7e26fc0f980a901f22d1c429870b07c60dac37b831b063a19aa08dc6e50d8a1fa2087c2e50b36187a053c11b00d61ba44e589bf0dce1b940f580a7138e043c2cd8c6e821f01743d28c1110ce1ebc1c689bb10ae0814055810f0ed1029e4e1811b138a0b3c03586e913961b94139874d00ba100c4e385c9030e166c49d865b014d046e03581eb02361f944dd865b0c961b9c372874d138e2e144a38867040a279208dc9c900d626fc37489cb052e15c439b86e70dca07ac139874d00ba046c1a481950db224a41278906832b01ac37489cb03d626fc2b887730b2e16441a489c304e61d3402e89c5138e0b341e981950c2e089c0e8864b074e122c43783a88237272403589bf0dd2272c2b887370dce1b940f5874d00ba2e145d182d90236201a16cc9c505b2271a245c9c309aa26fc10a87cd05760c36198833318010b6603586e50dce2e144df893b1616219c32d8205061625a2127c669040a17ac4e389bb11a602ac35383d705b2164a0cac9bf1376093c5b0411b8cd208142f589c7128e26ec49d88670ce61a9c1f1819502360aea14bc29714f6271a14bc48b138a01ac37489cb137e1b9c372827300ba271c3be855113861354166874d137613b45a284b708120a443888297093602743c1830d0576056c20844b793761e8442582b68943043c21e449b93760f6c29e8b9f01961e72245c06b0dce1b945c288a310ce271a21fc2470b1910ae413883285ef212c17b4031937613ec0e58c3d0cca056c01843f18d82316a125c9fd04950576677815c806b24a401a43b78fe212da1d9c1890e750ea61df879e874f01142d942e1869226ec1eb89bf041e02ac51485710f320b821a9c9c90aee0d4a1c8c9c301f228044a08391153624c21c8c291052615444d18941126224f41608a230db210aa1bbc16709ea1042170c9c505460b841bb8c810db90b663ac8838841f26ec1eb89bf0a561e844f642098312061c140415d8e721282081cc5714d103964e58a950559038e49189151215036e4df80ab0ae22bea053c9c513760f8405387e0813324a4594406b938e219c0358b370132192c32d86530c0e191410288e307e10266104806b166e1d344e38617138601244338cad17460e441d389cb136616d2035c9c3138e219c3a6805d00d60264325865b0ca619143cf89bf087e081406d83bf01ca038c3df8acd0f660fc45d28b33144e271416188191052168a071c3bf10ce215a04cc74d138e185c02e827300d6038c4c9820510ce057424d85f30986122c365860080d7271c433806b0c96196c3298645087e081404c87bb166614b2035c209137601ac4e189c710ce0574139805d063e0ea41db82d9059a0b4c33183b3138a0adc08182c3021e0814107849b071a17cc42f84c30f9e122c365890a876f271c0fb8cad0fee0f7430043a9938e219c4dd831f159a1d3430b89c3009209cc02e83a909da198c1db873b076a1b0455b820c876f26ec433815d0c2e1d341db8601181e264c1038a0a8753271c0fb8cad0fee0f74300409990ce217c3fb80988413271c433815d00ba082424d85f309860ea43a68c0f09150ea64dd87b3138a0f84433896914d626fa107c2050daa) (ReplayFast.packedGroup 6 0x9b405581d10d4e0aec027875914d62dd2092ca5d1371019600989bf00ca0fbc4e4406580ca26ec4e287b311022cd2032c013139226fc1f78013139626fc4e483fb138a154426a8571157609b45078b3700be0b6c1a7835113720b14537806481ef1b0448d850081cb0b4c05f40cd9372185c4338625161502262a9854504f501be3008cad0d8e0e3201ccbdd0d69004e4e180890762271c03780130112206c36086c50d8e039454a803880d715fc55882ba807300e416689bf0dd2271c4b2856300d603dc14a81e9000e1762044c9c3138e01bc3748a3101121ba44df803907661d2c00981830312285c4dc83fd09aa168c0668606817f011426a8291198102264e180bf025e1ba44dc8a17008a004c01c83fd00de271c04483d3137e01ac45286e912ca158c0e48181005216d409281d115de1c72097c6e9075902fe03786c5138e1b1c07286e9137e00e44dc8013011225942b180f9025e271c37489bf007201ac4dc80130d820ff44b2856304e6099c05f89c2825f00a44e183fd07a6154409983bf008a15fc4c1412587a624f40f882a302661c7205fc61f01730a743594013937e00e4035806f017e271c45286e912ca158c0e487f90026250c43389d10f5a26a440d83c7017201bc45289c7039200e43fc8013078e03dc14a89bf00d6206c4d486e913a2270c4b285630d82001c2ee40b9913e193c3cf8a1703a9004e01c806f138e270c45281c90dd226e4022812507c60ce41e380130312060c1d98185075a285c3a5822c802701bc45289c7039200e44df806b017e04941f183c7138626e406183df079e004c02286e912ca25644bd8563017226e43608a5d138502e61d68a170b8617bc178877b09aa02e425687cd132a152c54580a304ca2d1c299870a824b26e40358039137e01bc05f89c71386011445281c90dd2049413c818903060ecc0c28a170b861d2c09783c7045909e609289b9002601ac01c89bf00de271c45281c90dd225942b18279138626e43608a5c84f3285c1e381d4845b13542d1891f05820acc2d441d59386135439a818109aa00a402289ff132e12b405181d116e21c3426081ad0a66146c515879704ca0cc428a412f8ff22594452895912f604bc42a412593721ba42e38a5d1385004e4df803900d601bc05f89c70ff2270c45281c90dd225944ac897b0ac61efc42a8125002606242e1812f920e24842d54125914a15440e440bf938e1ba44dd830b00b60f8413680ab13721d3439d86c50d8e06240728a9505c232b43df89c316ea089c3ac882280df26fc1a9803880d701ac01c89bf138e01bc3c0806b0a4a26fc01c806b00de145c4dc80bf01121ba4452896503aa270c02283bf07fa0f4c141898314021cd418c831105222fa458b846103061f4a05fc9bf007201ac0378517059a270a037c6e9114a25940ea89bb0616016c05589b90e9a030439d88d90d8a1b1c10780e480d700e41a989be8073271401c85250dd201ac3d6806e81130d241a682ac80df27143d98039114a1ba44e3896512b226fc0ea806b02a62714060861705061d3417b82db103601bc0448877138e24a45948a95149e22944cf84db122e21b42698620811315444e188911046270c149844f02b2055c09d8783146e0dba037c9bf00d600e44e289c705ee206c16d86e9114a25940ea80c1137602ac1eb86f713862244411406b938e00e44e2806b03121f0a035c9b900d626fc3748039114a25940ea89c5050601bc00f80a3017e1efc3db8a0113860a440338a170d8a03941a48088817f26fc03780a3007227144dc806b114a1ba44b281d512522ca443b82f7069202262a8801f050626e437489c3072203e41df804514020a4403389a304be26844b3822d035a207a037c28313721f4c035806f0f7e28044e18293008a23e440f406f807226fc4e2828312522ca443b82f70692270c1c880f9077e01144c18763017d01ae4df86e9007222944b281d5138a0a0c28b87c30f6607243fc89bb03121544429853d04da02ac02a87d307c6270c2c48ab306d601145688125025e1dc2023c8f511fe1f5a01cc07b0c7600e44e28781138d00e64e289c70c7626fc4dc8047015e02a405187f90071011e4e387f900d500e64df89c90aee059c3748a0d171e107c47c8039116a22cc3ae83dd008e285c4cb82c504f227642e080070872247a01cc9c9141a145c4df85770dd22de42a883490786194415b82c5007210c44cb80ef0c96285a035c9b9138a271c31d8517137e2724506841f00d6061412d85f3138501ae035863b138a0d5c45988b5138e27244dc85170dd201bc4e389c50c76145c4e489b90582096c1a38b8b138501be3ae83dd008e285c49b86c3011226e44e289c70a2e0d1c1c7806e868f0adc1628c8d138502265c589c280d7271431d89bf138e272450689b90a2e01ac0c2825b083e27242f989c280d7271431d8357116622d44df89c90aee271c506841f1372145c03586e901122df41e489bf138e272450689c50c76145c0b3834b068e22aa1e4c36b0af20a9c1e482c10db21d741ee8047142e24dc361806f10d219621e4c9c7138a145c37482c50f6622043eb89c311ea19321abc9bf139215dc0b389c7141a26b420f89b90a2e1ba45bc8349078619141ea83c908fa061401c843106ae10fc40f89c288fb145c4dc865107860d242a889c902ce))) (q (q (ReplayFast.packedGroup 6 0x27140e0866904e20874372803484e3270c1df80f909aa011417f8295017e004c1f689c503820edc1ee852d1862285c303426f86aa27242b783fb15ea306c2178435145a24bc175424b939213d4125422d89d2244a10ec74b0d821cea05fc9c30aa202fc4d1408784e62dc203bc087134203b403b8b4683f70d9c153893d0d8507c656389c483a3016c4df826d139207444df81670b5d074623489bf139207440b3856f09ea060c0f883a883a327242098a49056d071643e83ed170a1a7a0c9c87d0d8a2414363880310a5058e56e860f0d0501ee4e184d50c8201ea099c5b9167d04be18e89ca824b0fb4092877c823f165c2b58270821b1fe459340cd8d7e2c3a03dcc550575019613785688027004c03d806514ba270a009c9cb0026100c4e1810d0b92271408f80cd03a22692066c0cd0e96303a086c9c70026272c066811f021a27142cd8516823f004c4e189cb00ca26ec66c84030f1e26fa086c0d5138d03861e8810c819b270c52e806480df32540b14065937201bc03289c3019a1ba43a68013146607244e340cd80262724273840d009a126c3508b0d138d01be03289c3139603844e2801313921034273849b00de07ac37286e70fca26ec60889c680df272c4dc80651386004c4e4840d09ce126c09280cd00de271a070c013139210343d189be80cb01944e586e91462271a053c7590575019603289c513720b6c05389c710ce185c31280e10026100c2cd89a5073103863d287fb0fee1a0a053c9b9138e185c43389c300ca27140098403014e25943fc80c10d6e126a053c065138a271c4df85710026100c4dc82db024a04bc2a9819280cb01944e586e91462271a032c9bf1372004c2a880650b122e8c15f87bb014d0196009810f137e2f444dc874d00ca04cc4e340cd8f761ef4053c90500e330c43004065937e15c44dd871700b60f8413683c514e201c2009c06500260d4c4df40138026019408f89bf019a0c2c6168c5717ba1b043a58e25139637e46a5821d09421cec4e18ce7123624546e282050dca1b9c3b688cb0ece1d845c280a700ca26fc066811f040a09cc10e84d70026272c0f4857101f2093c39a8c72814f35d407080a703f62c2c4e340e196860c545f288b10d6200dc38c80e103a22cdc59a89c71a6e1c8432786610e0617d40e3865f16da2d5c4668d570b4e23546b6829716e630d457f8c0d038a19e2070c11f1386232c673831517ca22c435880370e3235d4032830b0ec21d9c3b68dc5122a246c0098c2d1bf2352c4e38d370a2e1c0c19c85f519fa21d43278661119a30fc2fc865f16da2d5c46a85a7052e30d46068cef01c1071666781c4819b03344df41f3937614ac5b040cd9372047c3608601024a1b9c5c281f3019a271a0f9c0131396049408f86c10c021b9c5c28ba30e9630142b88501123230cc26b8c27014e09cc4e1806507a6092407c8591045a01f40fd852d017207cc33480ef14c213ec2c182bb0d12318422782951742271a118c2a9102d047e08f89c683e70b341e980b90dba1c7419a830c833f352c13c419593860b342ce84850782085208fc2830026272c08f8349026629744e1411f823e29744e140e19a0a37147128d4b104e08c46ab8d6d16e62bfc46e8a591be237840c78dd680d7270c26a87350fa60114035857f13fe03844c1417f8da21c6a08fc283026626e4092811e826726e43a68b7510ce049449d864f0c92125c2d286c7174901f6051807d168d047e4df80f900ca004c4e5824907a626e430b874d13261f542b88551023e06240c282e5180a04cc13987730b220e5c4c189c3065e122a08fc9bf01f226e430b82830e9a264c3ea8b7510ce0194009811f057e2dbc1c683b518de07ac0ca864f0c8e2cfa08fc0f91386135432089cb0aa209241e985710b4604cc05481f311f22bcc5a38773033e047c0bf8591072e29f44c142b387c60f4c19c428380ca26fc18589b90e9a1c5c00989cb13760f14055826d07c2016c5ba8b9f0eb201c416d835117460b143df89c30f3212e2038c9bb015609b42b886f7107223e40ad86a700e207ac1628abc84f320fc1188d5684cb352c4688d571a6e0572118c88f100220ca033c9b91386011426a8067059a0efc3b142118abe2bca01fc335007d07461a48517138d01964e38065138a084411689c5042201940e889c8845b1b043a587a90e76029c37286e70db200d4587866883a31b043a581250c02074437389bb190e2a241c642119372084400989bf13920fbc4e28517137601943a586c103a22722108c9c500ca1b0400989cb12521d2c4df87b3181e201c20081eb0dce1ea43348273057e08441a48a0e842315c428b833913760f8c055852b0d4e29ac1188589009e01f433982ba83ab19a429582bf0b11074660287e4830326ec05583d70f29019603289c2824b1b94362860080cb27143d981d1024a01944df8181138a271c4948b2710a201d20c0c9c500ca074400989cb024a0d2449484d5137e15c44dd86ed0a9a046c3eb8585030226ec1eb80ab04da271c30b874d01f2219c5ba804910fe2134108875906e6202c3ee829512de25ac1818ae90b0e1a3408041d194ba26e20c0c0f9069215c405580cb07ae13b437b86d3017e24f2092c0650026272c4df8571138a1ecc04c812505b6271c097c74d0f66145c433806f067226ec18f81eb158a) (ReplayFast.packedGroup 6 0x352c69f8d531bae27246e2863f1062262446f831907ca0c444438df1143237a46f58dcb093223bc001836a81db03b469f419992b625620c9c82b0ae21c0205dcd53017505566a58265106223540e78dcb02a9022e1a38b7307222f7c0454179852a0f320b1ca8d086d057e6e6835482ab0d541ab83728293180c5af412f87660c42092cb4f039e281c1c488308247237c1b6410f931237c46e58ddd06a2195a01fc03f1381041e19d82c882030ffc27a88b713ba2dda078c89b14ad03b622a89c2817f272c40288a507b102ee2b3851106ed025618883e4808f111c023408b931237c444388cf169e23546e583571bba12ba03fc9f701e22b02036cdf9110d01ae3d9827e80cf339c0ae8178808f11043a0403f8026271c01f806d10fa011c4e2818701aa019c01f89c7008e271406a84c7002601b443e87ef05d2061c201810f135621640e2819310a6163c2ca89c300d621a45eb88470dca141c50b8901008a0ccc198827315ae05544df827d095a1b842a5843902d213ac123807f0b19019e4e581c90dd222944df84dd139220ac04a890302ce0a5c5c98375142e019a023c9c7002601b41f6887d007e1fbc05d89c7002601b443e803f0fde011c3d98a1c808f270c01f806d138e081c02389bf011601b44e3801304e21192023c0470a2d02ee4e581c9082e26fc15684dd138620ac26280bb01862bdc07787b31556240c47b85eb0245022e4e3806d0a2e004c045803f0806271c4df84fd0dd61522045c03f138e01b428b80479392100c02340779b8a0d32036c06d138e00fc03b8a5d138501de00980d508ca2712036c9c3007e004c03683c1114226ea036c06d14ba270a036c03f138e004c06a89c508ca1b043a589c700261fbc4e48a0d007e1cec4e481eb0dd2272c4df859b0ade16ec1378820808f061c24689c2807f270c52e89c7002600fc43e804706721eec3de8c3102c5011e4e38013007e270c1df89bf09aa01140728047078213f407c8551078602fc3b189830382049419983fd04160cc415b893d1446213c0ad806d137e271c009803f138613541df8045008e0f0407c87630382082c07283fd127a02fc2a882b71446213c0ad820504e616a2036c60700d6096417284eb04e604bc11982451339011e4e38013007e270c072804509aa26fc1df83ed0fde2724506816700da011c0f586e90dca2a744e5877d134615bc07c80770a8228043b188f9088610cc0d0869108ee06140de81fa808f01b44e380130fde2724506803f138603944df83ed008e093c1fe84f50116271c0098125007d022e0458c710d8e019c555825f0ade24f44b38520808f01b44df89c902ce271c009803f1386039402284d5077e0fb443e87ef138a1ecc474865910ca022c3628c710d8e0f743e98aab0f2215441e180f9134624d4500898301d60a5412f82670b7e259c3b380470fb201741a185870822074c17d84f31751022e03689bf1386039402284d5142e247c0a489a30c0d01b64df89c902ce271c00987ef141a00fc4e1804509aa0fb410e81eb0dd21b944e58b8501f215bc3b8854100da10cc1b3869080db08dc102403f8026271c3f789bb007e007400f806d00b626fc045809f04da18d40648cb913e60fac55c89c30f761ef44348c310852135402282ff0f9a0a4418982b7058a0584646825f0d7901b64dd803f020e004c4e387ef138a21e43d98a7b057a01b44dd89c50f66004c4e387ef10f20af453d803f020e26fc04f8101071e0244076406d999a270c434804513ed00fe4dd8013138e1fbc0af82ad00da092c01f89c280db271c009815f137e1fbc15689c902ce26ec13689cb0dd2271443c87b314f6119415e885f138621a407284ed008a07440ed804f021209ac3a8806d03322af20e8c9c70026057c0e487ef138a1ecc43c8465082e137441582ad137e27240b386d108ee1a4427d80ef0fae017418d415f8026271c0af89bf061627140f8805d063611920afc9c302be2972036c43d0c6603b41ce806d058a08320afc74b1376057c4e380130fde272450681d1181d057e4dd89c5137e004c43c87b3138e1fbc4e48a0d057a057a0bccccf02f1057e4dd826d083e093415d815f06c203bc1b184fb048629aa1e0c9cb0dd2175a1acc26d03b6013c1ac84b503a507464e484f503d6261c4df81d113f6059c2b7818501ea14821b9c31906e50d361a68a19110e0bdc1e083e48793077c4cc41799a7e0c7c6a988d5068e05e21e2c4d709ed07fe6a981ff02d908b60ef822c82f3236c5b98178878315541dbc8df06a2180c6eb43b3969e221c6e58a188763372c1a643a999ce1c621c8c31f1aa6235418e88db16e60c644c4837387ca37c41b9437791b6262418c8df109c20dce443831086df143c6b5853a86d735a431c4357972223721aacb911bc50d4657f88dc869b2bfc6f143479ab235ba18fcd5711a10c766ab8d6e8017002c45643199c46239a188ce230d150c3671288e68607389444642f79c4a1a2a178c3bd059a20b2018c92900610ae620a82b880fb01f44df40658aea019210ec21d13810606008818083e707cc4df42eb910212fa170c37713790b4e61389c0859713944e1409b88be2702006c00d013502e605c89c4854f18b44df4297881e2722141c4d3138109e61ff82ca8497272c00987f31392004c26e8a0d1056092a0e0c01307da)) (q (ReplayFast.packedGroup 6 0xb3426a815307a602e42b8824901fa26fc2b881e90aa6208c3558a13168e25fc06f40fd842a22442c181bd05e1031601e819c80cf27144e1876d19fa2d0418a8c17077601e45e4830918ae106c46282af006e26e40018c1f138e13544de85531bae37146ba867b19ce30fc25289bf185a197c61a8c0d199e33bc132819f11aa2dcc4c480670ae207a42a982cf0486225c1038403030e150c3c780830159019e6fc806718ae26fc32f8c1716820c2460f8c2d186a303466789b90cf615c40f48ce71a9635d44e089c503be1db45468cfd0ff22c3418b89d113521ef43dd8bdd0bf61ad434a84810986048c3f68b5700b619844cd82270c56117406240679a6e019a03cc9c7138a26f44e1876d0006272467e8b41062a305c00583bb137234dc67389c118ae1d4c36085130f5223144df8c2d016209cc2fa865f006e2f741e48c1f186a303408b89c5059a26fc4dc87530d82206405c834914a603f4411812d13ea076c0218215121a01e443786d50cee186a08bc9c501aa37e44e489b9022e019e6ba867b00cd045e4dc89c501aa26fc2b88a5310ce1d4c36088190bb62294586831713a200243fc87bd0f760f8c43a85fb0bba1d0c32384fb0dbe1d8432787890cda1b5c34c829504510446310819881fb271416689bf0ae21762069c51d0d29034611c8a828143354c2d8816c805734dc1b74003938a00ac00189cb137a07cc4de802b0006272c4df8571137609b40f480ab01ce271402d855302a60f84120865f138226e44e180a11bf213543b68d7518ae2d6467e8b41062a305c00583bb19ce30b40588513006e231461f84a5138e03446068c35183e08b432e81c90a11034669b8066814313540a989c507c20b3c2778403030e29e42f08aeb0b06271c2c7859506660cc417a80d5110a01ec65e8a9101060284108402b937e26f44dd89c50056016c16c802b0006272c07e89bf1476154c4dd80d101a627c433e40fd938a26ec0158003138603f44de84ed137e26ec1ed85050a7d03f60158003139626ec06880d3138628f44b6402b937627141f089b900561efc4518867138d00ae62b89bd138a000c4e589c30eda26e42a98cfd16820c5460b800b0776339c28988c5005627144e189b9138226f400189cb0d820b4c139875315ca271c06a87ef16b632b44df89c51376016c4e489b9044e262c3bf8a2914a620bc0b98169074608c44a988f30ba100ae0a982af006e30fc25280fd137e07a401540fd982e2d645e482f3183e135462b89c50eda35d44dd805b1bae27246e289c71a6e1fbc3b581c703e2233c46a88db137e30b432f826d186a30346678d3f12ee2dcc4c48df106060f9417b88871bf213bc44b8c3d01e502b601e807a805726ec02d824104da26fa002c8fb0b9d000e4de89c5137627244dc89bf138622944e08003000a27144dd800307b6270c16689c9114a26f44df826d00b626044e387f314e6092c0a982410276006c19a871d0cca13ec12240058e2e02ac0698111138a26fc38b89bb07b6016c51480b9000a09b40e6802b003202b42548c5d02c203f2015c9bb137e09b44c586c1138a0f6c02d8a2901561c5c16688a5048e1c742bf83250056045c15184f909c61b7c3d08627027a1f32088c11103d61bc446c8193138d044626a8153138a26ec1ed805b137e28a4136866301720b344e488a5131605d400c899b0222090456584a90aea15640b48a8b046105d605c89c50e3a08dc10c413d8aca273209dc4d502a627141ed82cd137e09b402d89c90276075c11d815b0d5e204c34b81751506072c12e8c09103a03bc09e832909f229f209dc2bb02762a9a125c1eb03d21be2122c0ef06ca1f9a0e6c1eb0731000e12289c1139222946fc89c513861db44de89bb137e09b432f8b41062a305c1dd80b1185a016c5ac8cfd001626e46ba8c57006e148c50f89c71a6e1fe44338b0d0bea2ed43df87bd0f76339c2fd8c3f0732071c5e4815309aa0bcc60f8c35181a089c00189c9138e219c3fc88a5137626fc136805b1302175c0f488e5039a294c1d187e68007000c472882303d21ddc2ee81bb112104ee4e2857f057604ec36e4247844e262c15d4245938626fc4de89c51376016c4e489b909de04fc12283db09da0b8c25b4245914a27144dd83e113822714121815309de0b3c4dd89bf04da016c3148c3d066a03cc04f80fb138e1fe465687bd0f76241405b85fb0ab618bc5524243859e188a09cc1390645090637d8b2b01f508de15182c4846708cc50d40df86d227141b3835d0dba037c2bf423382a21dbc226423193920e8c27886dc80ef272c44088e312f1019e6738dc504ca23546a58cfd19ce30fc6eb89c91b8a33bc6678067033e34fc6f48deb16e6354c477849914a201da117c3d3171608c2001cdc51a960c7c46a8dd71392339c6778ccf033e34fc5b980030721087637e86ff0db1002e1dd800a841b067c0d0412f84be1d4c0d140039aa626246f48deb11be12644778319000604bc1f2420b914e272a08cc119179d045608a85e3057504564dd8115170d02ee6a58d3f033e02ea102c95b185107ee1c982fc82c72d044dc89bb16ae058a0f8c9c710ce167424282870509074e1a480d301a20e2a0e8cb41153e26e20e4c22f053a1fd422841c5982e281c1c08241096507064e5857103d2154c16d85428117352c6a9808a8343) (ReplayFast.packedGroup 6 0x112c0fe81a280bb26ec055826d07ae258c0cd81890c5d00d64de89c31372000c4e089c70182021404589bb09da26fc41e8463015609b44e48929114a13540a986c101360e640f586fd13161b640398911142217a41c286d5006a05f44df89b9018201940c386c10ea626ec055826d139222941eb87a90b261d64255882b08a62a54066805d0b8a094407d81d900ce190a045c9bb137e02ac41e826d09da1a1440a872d131601ca042c9b9000629ec4e3407393760f5c14882930f4201a43b2406798121254247811280b31bfc40487c6801b26ec13680ab0302039c46b4003937a26e400189c3001a272c02c89c5055227044e5855309ea1d4c3608ae505a625e41398ba311c6294c3df86ce80b300940f489be804b272c0f6815307f6154c4bc8a390416020c0c285b2801b270c4de89c500060034012800d138a0f4c4de8003137227144e0800d138626fc03382cd09aa054c27a808503d6079c0468073138a13d402c830f116e022c31e83ca80e70c8403982e1054a06244b380c50de102364e284f50656177c1528c64810b26f44e289c3001a0b3400189bf024e121c0b38084804b2e2c012808d0de226fa046c121045e26fa045c9c5059a13d4190810100b2269c2254085937e15dc4bf400d937a27144e08c570006270c69b81df0eda271c27a860319fa37145a08315182e002c1dd89b91aea02143fc88671792339c42c8b0d0612144c1f187bf183e0abc46280370bea1ef43dd8c3f0bf60234546867b1a962f7415486050e2a1ad41908b57032e016411a8ccf19de12040cf8d3f0c7e20d400689c509ea0aa4190805903da022a006c9bf02aa049c1a985771bf2121c3f5800d0caa1572046c6051375022e2a983fb0ada162406b8222810b27043a98c0f0d021bfc3c440738a160b82033c18304f100e6154856d08f500964e284f500b20b9c222400399fa27144de8dc516820c5460b83bb137227246eb800313861db403389cb09aa022c16688a51382315c06f8c1f01fa0abc20d8037118a0f4c4e389bf185a197c61a8c0d0c26129401280190036014c19a8043156203441d18677011a24ac0ba825503ce2714166858309c613e46fc89b900860cd455886771396014c1d1801b003222944df83d31a96135412f825d0b260df430a88cd19ce0854667819502ea33bc69b886f01760d2c2de83951051009603389cb139200e401281eb0fd500964dc89bd1386019c4e5808b01fa271c4e489c5114a009401c85570ab201cc6fc876d19fa2d0418a8c170776315c06f841b118a0abc01b89bf0cbe307c6168c35181a184c2528d4b1a6e147c18f80b90d56077c6e280851792339c6678cef033e1fe428881a114e6120408580d2811b26e43a986150b2501ce4df80b9138a0f4c16684d502a613bc0c38a4500ca32f4591892b14fa23e401e86290dba028c0d681b10546098a01cc025011626f44e180fd017227244e28067139622944e389bf0d561db467e8b41062a305c1dd8c5701be106c46282af006e197c60f8c2d186a303430984a51372077c0a98dc5043e07ac0f381e5032601cc0c38a45007101ce6fc81cd179228bc495803d08c61bc40988bbf1a6e14746738ccf0d2a33bc0398481041900e61098a2e804b022c4de89c301fa02e44e489c500ce272c45289c7137e1aac3b68cfd16820c5460b83bb18ae037c20d88c5055e00dc32f8c1f185a30d46068613094a352c0ef8dc504ba095401281fd1a6e147c18f80391bf202145e48ce7199e33bc0cf87f90a2206845398bdd0216058a01cc557139226f44e280671396270c04582cd114a271c4df83d309de019453e86290dba0164151855d01522d1c41587f914e500960128df9137a270c07e89c500ce271c4df876d19fa2d0418a8c170776315c06f841b118a0abc01b865f183e30b461a8c0d0c2612940ef8dc5010a2f246738ccf19de09940cf85111a6e068401c8480810b000c03389cb139222944e089c713721e9c1cc86c10ef61bfc30489450ece0212012c25504ba097c04589bd138602e44e489c500ce272c16688a5138e26fc35583d309aa13bc0c38a4500ca195404681eb160e1bc40c9898d12ce23f402c803d16de009401180f30c52094407781dd06f629f437a861c811b270c32a89c5137a13bc04582cd137e019412a825d04be02e435583d302a6086c0498103014602345a3855d0aca016453e8628820727144e189bd01160b344e38a45030e012403d40fd9392019c4e588a51382271c4dc800313021c0437f86fd0ef9037e5a0831517ba0f22068ca45112d022e4de81df00ce272c4e289c30eda000c6eb89c91b8a2d0418a8c1700160eec4dc8d751382315c4e3867b062e2c343fc888310ea22944df8c2d016200dc2918a1f0116271c4e08067137a27144e189cb139226e40018b0d0f7e22944df831707c613bc2c187150f7a1eec482804b0bf624dc0c98c72811737e43de87bb0e4217ec05b8bdd094a0e64141895f07922f242fc8c1f0d6a30d40818695199e12044478d41011500e601c8694810b272c45287f910ce03441028085167d03464af86b880f324841f84067938627144de815309aa1a1403c8067059a26fc0f4855101fa270c03c89bf03d2054c2a980d1137a037c03340fd87a60d242b8824901fa01f44df84ff01520b1405682b681bf26fc0f484d9138a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1436387bb166614c416089bb025e0ed4049411b8ba626ec0988104813b04f40814065938626fc032809d059a00f44e086e50dce2e1401884d5020602fc4dc874d138e185c5ba80490efa0dd44dd83e3137a09b408f805b020a2e7c204829104ee0bfc5748331066604dc08e843c813b04f408140658c0226e2018c03d1382040c01880650dce06dc4e34065813a040c4e080310d8a1b1c4dc8803138e019430b886712e216044128a7e813b26fc0a789c1006226f41368c71020600f409e8029017e154402d89c309aa26e43a68149059a0f6c276857d096e102414889c7051e02740b88b748063053c4df803d112627044dc8103100e27140aa86e50dce2e144618501137a0fcc463811b05720afc3e08161020600f405f8551138613540a48031096e0a4457441619146219c4e341558c0226e2049c9c309aa26e43a6861710ce2dd402483eb0c82024a0a7c9bb0293270408189b902921b1c0a780651861053e01e89b90c1606dc4e34149938226e408181490dca1b9c3be89c6829326e43a6873a827b26e44e28a7b138d010e19a80430cfd04c634289c2820b016c13683db138626e42a884ed0f420adc25b8867014a04143cf412f938613b429f41039382004c4de40d38ae6034204ac06d0762375c1db86030129034608180d280db1ee446f80d107ca0c440728b2d00d9034e6e280d2818b10241a7812880d30fec034817e812f025c5ef80c4824b04c4101812481a70ec41db80d3025e0f92076ccfb01d904ee4dc841d16f619c40a785ec812b03440728094826334dc4e38b4f113a0492089cdd70225049667d8125138904be17b80e500da180c6eb89f88247270c4dc87bf059a2c3202ec6c1190500f64dc805d137627244df803d024626fc1a989bc824727144408a63031d045e4e086c105a500f601e89bf137201744dd89c9137a059c2b781170a5e0e944e28781138d045e4e489bf007a26e402e89bb022e26f41a989be822f27144408a630ebd04564e087a707322c7c25d40fd89ea03f2089c0df00da033427080d7029237b2081c7b911be034c1f282f702920392080c7bf067103f602982ea81d313d41668a4d01d21f2207dc34f051503d618a83c9137903ce4de8a930601039e1cd8dcd0c6101b66f9806c81cb37c403640df9b9a377206bcdf907cd034e6fc830c81a337e418c40cd9bf22222062c225063d02ee2fa831e816b1294466409b844a233204bc225119d024e08a89ba811b1a6c5e9408b927e26ea042c205139501f652d89bc80ef03944e1400f801e0602039c03708360ea2034c16709ea03d2032c9c712e21fdc445405d939201bc4de40598dfe29d201ec9bd139201bc4de89b91376271c4df8353138a1e044e54035937a2f7401a40198032270201ac1df124d005e0ad8016804b272c4c0889512c21fcc2294019802626f200bc14d0b99003600c805c800700344e5800303d226fa001c9bd001a272c4dc8003002e009402c8a3b138e166c01a89c9125227044df8553007a19f202ec9bf003e25fc5098c7280b3000c0068017004a31bc4df403d8f66280c47440258a2e271a00bc00d1396270c34284d5000626f44dc89bb002e07bc51e805d13820b1415f803d033a2b9458289c70d8a22f200bc00d139626f400b80650692016200bc9bd138600344e580171382000c4dc802513921ecc5d189bf038204b404c81bf1616271a033c1530aa62c74119881480cb000c4dc8a7b138d005e4dc801713821d4c0f58c0e80bb13b451e40359396154c03780771375005e00689cb0aa6005c00189b905b625e200bc00d1396272400b89bf006a28ec0968017001a272c01a859b1392000c49489c10d822e3202cc9bb137e272c2a985710cfa12ac204804f041d00d64df800d18de005e4e4800d1396000c4de89b9137e271c00b89290f66219c4df85f114c207dc4dd81d50259005e4e58553080621143d2400d800626e40068781138d00364de89bb00de019c4de89c31376019427689c9006a13540a989c1000626e44e389bf001a26ec4df80ab04da0f5c27684d502a6061c16b8405080e225c3c684b10de2118c3d089e911e2262c0498a7b07720ef4039816b07ea0be40978276801b016400b89bf13760f5c29785390a6e14a420581d300fa003200bc01712c601740c4894c802f272449489bf015609b41eb841700d226fc055826d1392105c161801703ca02d4313895d04c620ac0c9823d05261bfc4a887ff0f2629cc042406988c6022c41581930dfa1bfc4a881f50ffe29cc4e48929082e1c0429a85fb00021e4c0fc80690109022e4df86ad15aa2efa042c097103901664e48929137e09b420b81530fe61e6c4c0846d0a6a1f9c53981690a52064c4ae80590dfa08f436c895106b207e419b844880cf26f44dd89bf1372000c4e189c1006a01944e389c9082e24a403384170d8226e43a984ed080a101c3c687a108c627a404989930daa2612033ca610f6e1ec42fd839880cb000c4dc80c1138d00d64de89bb00de26ec4dc80031382270c4e380c1010a0f5c4de84ed09aa054c4e489bf107a118c01a8065137a000c4e189bb02a6271c4dc80c11392229427689bf107a02ac13684d51056064c0f5898b00e6112c3fc8a7280cb01944b1805d043a0822032c9bf137602ac13682a702b61bdc63982bb0de229c414881b9035a) (ReplayFast.packedGroup 6 0x1ecc43f8338801726fc0f485710955001e4e58059192d00064e389bd137e0004001803d1372001c4e58713192e20ac0f5800b02161ddc4e086fd0dfe2744018894f12a1002e6738b41062a000460b83bb0162002c2ff89bf0cbe30b400389cb015e26bc3ad8719137a271c0018c9703d600f45888713105600346a587f9137234dc4e189bb16ae03a4546878100fa27444e28cfd0e5e1db44d4815d141202ec0b68d53068e270402c805d01722f240f08bdd0b3e120441885a10ae601b462b836e800f001c4de89bf000207a43bf80db0ae2270c4e389c1013227143b68d370cbe2d0418a8c17077602c461680af135e1d6c6738cfd187e071c00585ff0e3226e4433803d0006224c0158d7500621efc0918c9917ba2f2401a86b50e5e28240b688a300de375c69b8d4b0176315c0148d53068e2dcc0694031938600044de899b138a26fc136898b0afe0f8402d803d0006224c51582270746138c27c81bb0e0e17dc1588042805727144df811f09b2029a003cd371386271c4e08099138a1db46738cfd0002305c61680af135e26fc32f8b4101d226e44dd807d0e5e28240b68315077602c43ad8c3f038e00ac33d8d4b1aa60d1c00585ff0e32025c6ba8b730ae626f40f48571001a001c69b89c3138e270404c89c50eda339c67e8001182e30b405789af137e197c5a080e9137226ec03e872f141205b418a83bb01621d6c61f81c7005619ec6a58d53068e002c2ff8719012e35d45b98573137a07a42b8800d0006315c01480311a6e271c4dc89c1137600ac33d8d4b013203a44de81df0002305c4df8c570d2a12044188273022e2f2461680af135e35d44e189c50eda00a46738cfd0cbe2d0403e872f141205b418a83bb01621d6c61f81c71aa60d1c00585ff0e32025c5b9857303d215c4006886700061fe44b08b0d00b20eb44998bdd1666012430683cd052a1354142813a806303446eb812703da0fec38d84d5041615fc21d8870800f315c0148031138e26e433d89bf0ae202644e2800103d2219c4de803d0006224c4e187f912c22c3402c8009062e274408a89a90f7a1eec4ac828310ea17744b982ab09f6001c0bc86f2806303446eb828d018a0b14034402b937a26fc4e389c10132270c05c89c501f200c41cb802b04e60854411402b9a6e270c4e389c1013227143b68ce719fa000460b8c2d015e26bc4df865f168203a44dc89bb151a2d5c03e872f141205b44de81e90ae2003405c81e118ae1a54240883500561dac01e8003062a0eec058875b187e071c1a3800b0bfe1c6404b85670ae6219c2e987bb0f7a2c04049836b022e2f245ee850e805700c41cb89c3138e270404c89c5137e26f405c80f9013a34dc4e189c7138202644e2876d19ce33f40008c17185a02bc4d789bf0cbe2d0407489b913762a345ab807d0e5e28240b68315077602c43ad8c3f038e26f40f48571001a02e40f08c570d2a120441a8347001617fc38c80971a9620c42d0857304e6045c5e480e7137200c44e08273022e2f244de89bf04d234dc4e189c7013227143b68ce719fa000460b8c2d015e26bc32f8b4101d226ec5468b5700fa1cbc504816d062a0eec058875b187e071c0f48571001a02e40f08c570d2a120441a8347001617fc38c80971a9620c42d08573072e23e426c824901f20d24001852f17ba00ac032852706fa0ccc27184cf0a1a10ec18340e781262f74015409d842a208a018c9c7138200044df89b9137607a42b8834910ce000c01e80310ba61ef43dd8b01186500c61a489bf138e000400185711386270404c89c5137a07a407c809d0ff2017407389c7138202644e289bf0ae200040f48d3713861db46738cfd182e30b405789af0cbe2d0407489b913762a345ab807d0e5e28240b68315077602c43ad8c3f038e26f400680b903c2315c34a8481106a0d1c00585ff0e32025c6a588310b4215cc26c805d17920f4c12480f90692000c01e826917ba00ac01885271abe0df419984e30dba160c1ad84fe81cf1764003842d13cd02664dc89bf000207a443389bd007a000c44989c312521ecc16d8a7b0fc6243c0df809918e22324585838d0ae212ac32c89ba80db26f44df803d1386039c03640e997ba0742073cdd709ea049c1548b1681bf34dc09240af96822f7407a40a780b60b344df826d03d215c406d80b91316176438384e30232010a02ec9c3059a26f401e80010006224c4dc891900ba1d142ec409d937e07a4637409381a20fbc6eb4065807a000400186a506ae0f4c4de89bf1386057c07280cd07ca035c6f680df1bae049c15480e90e35012601e800100061a941ab89bd03be26e44dd8a8d16ae26fc32f8c2d182e2d0441b815f01ca03341f280d71bda037c0738dd7024e1c22018c6a506ae057c3af8112805333f46a58ce7137e197c6168c0d060a352c5a781cf038a3052000c9bf0062040c4e080490d8a1b1c6388029000226fa014c09d0052271a024c103138226e403280490dca1b9c5c288a310ce271a024c601137100a64dc8803137a270c26a874d0c2e219c5ba85810cf62c2c0248b1507c626ec3df8641186229fc136805b015e00a45cf80a6800326f409e86c70d8a00f405f89b9138e024c3738c310efa000408289ba812726e44e38867137a04f401e80bf023631c44de813d13721d344b38029007a271c27e89c3059a)) (q (ReplayFast.packedGroup 6 0x26ec07485530022000445289c300aa106436089c5004600143df87bd0f760f1c2fd825b132209cc4df858b0e6a1aec1f98bfa800b008c0088001114a015420c89c513862704074800d137612ec53084d513e626f427d872507e62b0c4df8cb9138a26ec2a983e9013e029417782bb0cca0a4c0024023938600444528055083227144e086c1000200344dd87f90082093c0848335004600bc4de8ac3010e270c4dd801100021efc1e3898301860f8c332843d035206bc36f80c9018e1d044f8829107ee2b42043ccad17b6135406d87cd018e173c2954055938600440008a5d137900364e080110002270c4de8a5d001a00444e18001137a297436087f912c203c444d89190cce26fc3df87bd0f7604ac4e281e90bf602e42e381e301320f8c2ee400d801a1e044e280b900b20e62006cb43002203a44e18001137a29743608553137e07a41f4800d017227143d987c313920fec0b3856f070e26b404380c100aa277c4a585c7152e08fc06840558022270c00089bd14ba1b043e189c90ade0fec0b389ad0e9e11fc068400d937e02640088517138a03a44df81e9182e0c541dd80b1185a270c00089bd14ba1b043fc887506a615c4452877b001a251404587bd0f7617ec39d875502220152045c01101d2270c00089bd14ba1b0428b89c510fa251462b8353114a1dec6a58875110633f404b876d1aea154c1f4865f1b8a339c3fc8c17011613545ee80f5135e1d6c61f8c0d0bf21c0c504806d085623544e98b7306a234dc0b68d53169e0ec407280cd07ca035c6f689f91bae0aa407e83fb04f503460f489c30aa603e422c82cb06822672060c9c9057609ec1e2846e810f09d4043873c817326f44df80110002093c4e180e914ba1b042a983e906a61f0c05c8011137a26fc4e1800114ba1b042a981e9003e09d439e8273104502e605c82ba813300443fc885910c221944318517138a270c00089bd14ba1b041a988a500121dec4a281110e61020614d8bc080ab1d1c36080090ef6323c3984011937e012c00887f9138d004600889c500aa2cec4dd405580aa00444e287b30022271423380ab0ae226f413681e9009a0ce44e34055802227144dc80c1138d013629583e3136a013c02a85890d5900464e080111392020402689b9000e271c02c8abe809b271c4de8bd101d2270406a825b030e1fe45a584ef03d201344e188bb099617240a68519064e02642ea8741018601a4610409983d20cd419780d0810326f404c855303d2100c001825b098e02040a98aa10f0d0046008840d009a270c2e489bc81d300fc0094011937a271402689c7009603a40768011069e0e2a076c04d138e012c074849304f20fe44e140e9818226e438285171375039e20684c50111022e4328854801f003c36d878d011502be05782ba811704fc007808b08c60a64520408b9376032c2d6808a81c3270c149833f0e81037e0f284c881b7042456940d18d56096c4f58326809726f406889bf0db6012c03b855c8097034417689bb02a6012c4df40d381a2272c1d5880504a617ec3c284a281a300f4003800300e200944e340718b3601c2025c9c3008a278401f825b0996061c0d388f9044207a402589ca817f2754581833b01c102ee14e89c30e6a1b741ef83cf16fd02d62a982930f7e1ecc4e2829d0afe1b741ef83cf0abe2754248837f0d9a1632056c379015902be4e183bf056e2a3c01d8762815b0a4c08340a989ae30644e1409d89ae02744e140a7900a272a050c3cf11d9002e5ab800a813b0b3439a409b9396203437f87c6813300fc00940979386339c3b688af118900662f28019056d00562a980148007004c001408193c6050c53c4071937a01c400089c51386100c2e440719372001c53d89c68027004c4e28007138e29ec4dc40139382025c4dc89c710ce020400380010b36228c0098b150f7a01c204bc9c30002020420185c91379024e00080d51381020600380bf007901f612d8045131d01b605a8a6d0135005e5048d4b002d01a643483bf091100fe01f89bc80cb270c04089c3077e01141668c7e80bb272424181908063272414982a10b95005e00b82010061014602284d50e6a0a4c0fd404993920fec3688503058e15fc2e78383056d00d626b87348047042401140319a9634dc4e389d3063a028420e402380820cd4028401985aa03ea00bcd3702ba282469b89c713a60c740ff86a28017169c03e4007800e000401889c5137a270406a89c6800f001c00c8002800f26f44e389c1137e00040c38031138a13bc4e182cf0b06132c00589cb007a26e409f87f9192e001c58c81eb0172003435588f905762d1c0118017015215742318423025100c601e80190006270457e89c70002270c4de8897137e26e400589cb0032000c4e0803d01821fe434e8031163207ac01a89ba8087219c3fc8488806b003c255862708c500c64e5803d112a26e43fc8961129e1ed4086402b9a6e03b46a980de8017271c0054013800226e436289051181002e01e8001138226f400980030016035457e89c4801726f44df81e90ae20034000800b009a291c4e189b9112e061c0e0878f138a0b74056400b8002270c201800b138a0b3c4d589bc801700f400589bd0f6627040098b510005002e00581e9137d002e000886b138e00044de89c3112e1ecc4dc878113762c3416d800a8053) (ReplayFast.packedGroup 6 0xa7c00989c513920a7c2b787bf00421ff43f782b318ba05ec239800d004e11e2009cab90026270c166833908e621f438289ba802700744e484130026173c4e1401d85a2270a00bc72b09ae246414988fa802727242b7816508dd004620b82c71126052c226400f9216230c50a8456801b051409c400b88ca271a004c00501d2096c0f48ac8800b270c0048005138d002601289c6800b26f400589bf000a271452e800906a5002e00889c6800b1ecc00280071386013c2b089c700220034005839f00d2011412d81530096137c0c5805f195a12f44dd8bb30eae023c0c6400d8026012c0028007002626fc36d89c913862e2c4de816704b6003406788b7115500364df89bd000a1ecc00389c3009e004c00b89bb01f200a403f89c70102158400689c9137e26f40b38005000e270c00785610f66013c0098017137603e401480e30db615dc4e380810022196420b8a3f093e285445b89df125a0afc01d8471198203ac077842700621aa44a280b700da0a242db400d883e26f44df86db139215dc4e18b8b001a006c00e815100ba08ec4d881a9036a06cc3e88872801b27244df89bd02ce15dc4e18b8b001a00ac26b84d109ee00b423a402b801e270c075803301ba00ec1af808a8053001c4e18a5d1379005e4e4806f1379004e4e3801100be26ec4e489bd00dd001600b89bf002607ac3d98879014e217c42e8029007a012c62c89c714f6270c00280770ac2011426a8069127227244de8121024e02ba00bc09f010a026c2eb89c90f6600a401e825b10f2029c42f804b02a601fc4e1800509aa028c04f87b30052012c4e38879014e217c43086c101c60f2c015801717b2303a051c9bf15520aec3558723042d027e3d98029007a270c52e89bc8137175c4e489bf024e26f2002c24f000900f601e800101a6000a002c9bd138e001404f89c50f6600a40278a7b008224e40ed8077058a292a002c9bf138a001423289c6800b027c0f48005138a21e43d98089138e27244de809b14b9027e4e2803d0002000c4de8afd112d022602c8b34810f272407380890da2135c043890a80e301c4003409b83d2154c49487b308ca1b0450a8571005d01f603e8a7880e301c44dc886714a9026612d81db0349025e010801f016901464e1832f00a1003600689b8812b04b45b2403f936e2d92009c03f002501c6038800081171bc43ba4025804a00f2042c03f0025003e01f8012800b0014007400b8016272a004c0091395020608689ca80ff199c4e54079800a290a039c0050a8501b629a89ca80d30a044e54065800a1cca02cc00507dd01560028772809f2f6c4e54037800a2a02018c1f9139500be0028540805725d44e5402988ce272a00bc97d139500463fc89ca801f272c2cd886a80171fe4004c9c30012002c06a89bc8017003c4158005004a26fc45280850016002436089c512521ecc1f8891112361a3c4a287471376303c34087a9015607ac37f8273045626f4025871f136a06e40d68a4a801f339c00289bf114a2de432f8c17010a002c0048c2d0d82315c01287010fbe1b8c3e2809b0dfa37145c28079001e352c00889c519f61a3c15a89450e8e2d643d4868713762a4c13980ab077626f45ee80b1009601bc07980371aea1c7c02c88551bae26bc03989b51686203c69b8811181a013c4758d610a3e2c2407f8695002e23541a2802b16e618dc087401181aa26f2007c8a5000a026c38086fd170a01e40f589bf16f2009453986a90fbe0024042800b0d820b7c0188945137a035400783a680170024005800901aa26f2005c9c5009600a2004c055000a26fc017845b0cbe305c45286c10ef630b462b80250ff2106400480851386339c4e28cfd128a16dc3b68097002201a44eb8c53108221d442f87bd0f7602dc2fd89bd17ba258438085d70d92096c2e3833d1b8a20ac6a58b43016203d401b89af187e30340368a090856274c2888d3702da354c2b3809506d620c42408c6900ca305c61689bf02b62a8c00540118b6e1fe4008406992be246c3aa87ca80ab00bc45286c10ef600144a287f9001202142db80110d8200bc4a28009114a1dec00287f9010a16dc059805501ee2fe442f4011810200444eb89cf18f501560028025140a116c4df86c1114a1f1c53981eb0dfe1bf43548843138a270c127846b0086213c19386ab014609d413082570b3203645988273130615d45454043938a02740958956806316dc099402f800a26fc01288a50832271418589bc804b001c0128002804727242b68aba80232f643a38080800b00144e3400d877e01fa002c9bf0046271400289c9001a03a42a9801100020fa42b7802f0022000453d808b008500be4e180550ff2008c4e287b3001a26ec01780550ff200440008023138a01a4074855307d200144e483fb001a26ec23280cb01b60aec3688293109100be01783d7180500be00289c90ade03a42a9801100020fa43d983fb138200343fc802f05761b4415080310a8e1b0425d80a91215022e53289bc810f13ec3a789bc805f26ec00089bd009e29aa011c9c3000a272400689bb00460b3416889bd005e11942a783710b4500be30289ba804700144e48ab5005e00144e480550afe008c00689bb137a016c154832c80ab03a40088001137e07a462c402f81d2154c008800107d226fa011c00d07c226ea002c9c1001a))) (q (q (ReplayFast.packedGroup 5 0x1efc4df83e90afe011c34d8239047e008a005c01f0002002c15d40238afe160c05d82ba803f000400280e9003e07a44df401f812217f200ec9bd000229744e1401787fa1862009c01300b226fa009c9c3002607a44df40138026005c19a8079166e0aa44e389bd09ea014c00e8517137601ba00ec58315720c8a00bc0e90aa6005c1fd803700f2007400986d1003e054410f80bd007213d44de401f87f600dc03c801d05761b441498848803b03a4041401784b60002009c9c5138e145c4dd89bd00dd00460a68954801f2ab4001400d9252224c0008b8d121e270c4de8c7111920026004800b800a00344de89c7001e002c43c804b1386004c4e1804b10f21fbc3d9801f082e00442b08087125214043cd84d5013a1f6c07c80e080271ecc0028561011201ac4e4400f937a00340028571001e0d240098005001e15c40f483a100a9004e0098021082e025453340139386012c2b0806b0045004620b8893139215bc0b3846f14421b0409a816e801f00142b889c7137a00343d981e90672145c4dd80ab04da21e4026400d937a003452e89c2801b005c36089c5053a004c4e1832f001a001407481e90aa61cd426684d1004a105c007803707c21bbc38283290356015c2d180df002208fc11c8159017d003e007800d0026005c0138005138a1b0414e82c3003a105c4548bc71379009e5c282c11386271439a84d1099a001406280e90aa60a74197801f004207a420b8037004e00142b881e90aa600bc4e2829d065e217442c83af1379009e1c180490b46224c0a580df153208fc11c809701420cac19481ab094e018c03040259386271439a84d1099a135c0748553053a0cbc095801d0c2230745e780de803b270c4e2873509a2133426b80e90aa60a7419781e90256010c56d8611183a21745e783830d36109403240178d82271414e80050026270c197800d138e03a42a9873500ea135c26684d1082e1084212812b015a1e2c60e8bce8027271c00281e900261ff42b8855300e5004e02889c4801f00344e389c5000a003c4e1832f002627144e1832f0ffa1fbc2b882b30e2a050424e87408027012c4238854801f003400784fb138a270c2b08016801f271c006800f1386011426a8012802f00d44854013938a270c19787410ec63084543400f938a008400287fb0ffa1fdc3f783dd0ae20a74159817b0282070c0078145117d00364e287bf1696003427d89c30ac2285400287bf138a270c0f48b4b001a2ad44e4801d09f6154c2b0829311860e7c47d8064801b00144e289c70f7e00344e187bf138e271400282cd059e0ce41f189bd061621f414e84730b9e005c52e400d9392) (ReplayFast.packedGroup 4 0x100c4de82cf1356163c2ca800709de1fbc4dc886710b21ca40bb81530aa61f5404681e9137d002603d8ae6800726f40018a5d1385000e4e189c10012002c4dd89bd01aa2714001800f15fa2722007c9bd19b21c1400c400b801600244e0400b801a002c28b89c4801727044de80d514ba270a001c00f01d2000c0058015080601f44e1400f80122702005c00b00122702005c9bd1386003c0748003002226ec66c800a8023271c4e080d5138a003428b400f84b6000a006c9c100960022005c403001e28f40334009800a002400f800101d2004c00a89c904b6054c2a989bd13862974022868509aa0b142f38b1b05760a4c41d803f089210640ab8871138900264e189bf00122714002800d00262722004c9bd003e00040048011137e002c02988930afe005c3df8c9914b9005e44983a30bee0072004c9c9003e00442bf8009137e002c02984f5138e000418582a90a2e03f40808a2a8023006c00880050042208c0118936801326fc012801700120002008c0010d82096c6388010802f224c1668001077e010419a87cd09ae23844de8053112600041e983a3065217dc1518017028e060c04c4025859a27240128335137a014c27a82a9124900964df80090001008e0f5800501d2007c00080130aa627244498807137a297448c8c990256)) (q (ReplayFast.packedGroup 1 0x270c003800100e2219c3f78403138a13bc04982cf112e26ac0c3858f0b2a21ec42c89bb07c61ca402d8333066200240018071138a270c00680e90002) (ReplayFast.packedGroup 0 0x4e08005138e26f400680031372))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008001000004040000400000000000020009000000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008001000004040000400000000000020009000000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008001000004040000400000000000020009000000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 84, 87, 101, 154, 174, 182, 204, 219, 235, 250] 0x400080008001000004040000400000000000020009000000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
    exact (j4.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
