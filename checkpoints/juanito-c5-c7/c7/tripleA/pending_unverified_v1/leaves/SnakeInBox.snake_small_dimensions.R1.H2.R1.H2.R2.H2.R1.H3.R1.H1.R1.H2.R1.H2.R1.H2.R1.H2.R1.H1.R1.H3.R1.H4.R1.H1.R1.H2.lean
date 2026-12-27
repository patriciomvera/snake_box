import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d80a)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15229c14827)) (.fork (leaf 0x1822c454831) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0xdb5af24a)) (.fork (leaf 0x1f23a4728a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x43)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xcd593242)) (.fork (leaf 0x1be36c6989b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1f22e45a899) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x14224447889) (leaf 0xe7dc838e)) (leaf 0x1fa3e47a8e5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 116 [114, 124, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 109 [111, 105, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 15 7 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1c230450899) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc4581300)) (.fork (leaf 0x3d06e0d81aa3104a054) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1d232454889)) (.fork (leaf 0x16a2944a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0xe0dba24c)) (.fork (leaf 0x1fa3c4768ad) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x11221404805)) (.fork (leaf 0x1762b45582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x123896)) (.fork (leaf 0x400708de1b836068060) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb8569236)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x12b8a6)) (leaf 0x1f23dc7a8e9)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,⟨(low h 106 [108, 110, 98, 122, 74, 42] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 118 [120, 126, 86] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(low h 112 [111, 110, 108, 104, 128, 48] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e80c)) (.fork (leaf 0x1c2344678cd) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021e438841) (leaf 0x12681c)) (.fork (leaf 0x1f63b4758e3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7f07e)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xd159b244)) (.fork (leaf 0x1fa3746a8cd) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb4d622c2)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x12a824)) (leaf 0x1fe3e47b8b7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 104 [103, 102, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 117 [118, 113, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 110 [106, 102, 126] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x42004)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x120890)) (.fork (leaf 0x1f23846c8d5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x13a844))) (.fork (.fork (leaf 0x19226444885) (leaf 0xe45c124e)) (.fork (leaf 0x1fe3bc7586f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x19e23c2780f)) (.fork (leaf 0x1da2b45588d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x124818)) (.fork (leaf 0x1ee3bc738e3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0xbb56f238)) (.fork (leaf 0x1aa32462885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x12c828)) (leaf 0x4007c8f61e83a06c0b8)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 108 [106, 112, 124] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 14 7 (by decide))⟩,⟨(up h 119 [117, 127, 55] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 115 [113, 119, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 98 [100, 106, 66] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xbfd7823a)) (.fork (leaf 0x1da3446688d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x19231c24847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021fc38841) (leaf 0xdcdb224a)) (.fork (leaf 0x1f23a4648a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x70060)) (.fork (leaf 0x16e2a453827) (leaf 0x106605262))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xcf597242)) (.fork (leaf 0x1fa3846e8d5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x11a804)) (.fork (leaf 0x17e2ec598ab) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0xe9dcc252)) (leaf 0x1fa3d4728b5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 4 4 (by decide))⟩,⟨(up h 102 [104, 118, 70] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 56, 32] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 116 [124, 100, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 110 [112, 106, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1c62ac538a3) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc758730c)) (.fork (leaf 0x1be35c69897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1822e450899)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x14e25c47887) (leaf 0xe25bd24e)) (.fork (leaf 0x1fa3b4668ad) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c4568ab) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xd5da4246)) (.fork (leaf 0x1ea3b4728e3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1822e450841) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0xf15db3b4)) (leaf 0x4007c8f61d03605c078)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 107 [105, 111, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 118 [126, 102, 86] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 114 [113, 118, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 96 [92, 80, 32] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(prev h 18 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f2fc)) (.fork (leaf 0x1e2384688c9) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c35863)) (.fork (leaf 0x16e2cc51833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0xdfdb824c)) (.fork (leaf 0x1fa3b4758cd) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xd259d338)) (.fork (leaf 0x1fe3846f8d7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb6d662ca)) (.fork (leaf 0x1822fc5d83f) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x13a25449885) (leaf 0xeddd4254)) (leaf 0x1f23dc5b877)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 4 (by decide))⟩,⟨(up h 104 [100, 112, 120] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 118 [117, 126, 102] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 111 [112, 107, 127] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(inc h 17 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x5a034)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xcb58f240)) (.fork (leaf 0x1f23846c859) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x119882)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x125e44274))) (.fork (.fork (leaf 0x13623c4688b) (leaf 0xe6dc6250)) (leaf 0x3dc3c0778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0xd95ab248)) (.fork (leaf 0x1f23a4738c9) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xbc5712e0)) (.fork (leaf 0x1aa31442845) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1422644a889) (leaf 0xf45e13c0)) (leaf 0x1fe3f47d87b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 108 [112, 124, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 15 5 (by decide))⟩,(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 116 [115, 124, 100] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 98 [106, 66, 34] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(prev h 19 4 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x17626c4981b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xbed7623a)) (.fork (leaf 0x1d63346584b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1021c420831)) (.fork (leaf 0x10e1b1) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0xdc5b124a)) (.fork (leaf 0x1f23c4748c9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x64048)) (.fork (leaf 0x15229c51827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xce595242)) (.fork (leaf 0x1fa3846e8db) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1f23045c899) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x1298a2)) (leaf 0x1fa3e47a8b5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 4 2 (by decide))⟩,⟨(up h 101 [102, 117, 37] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 12 5 (by decide))⟩,⟨(up h 116 [120, 124, 100] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 110 [109, 112, 126] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 92 [96, 76, 124] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x2023fc788e1)) (.fork (leaf 0x1c62ac528a3) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xc6585308)) (.fork (leaf 0x1ee3646b8d3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x139842))) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x12781e)) (.fork (leaf 0x1fa3b4728cd) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x11e21c07807)) (.fork (leaf 0x1762ac5182b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd4da2342)) (.fork (leaf 0x1ce38c51863) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1822fc5c841) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x13225442815) (leaf 0xf0dda256)) (leaf 0x1f23d4748b9)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 6 3 (by decide))⟩,⟨(up h 107 [108, 105, 123] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 118 [114, 126, 102] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 10 4 (by decide))⟩,⟨(up h 113 [115, 81, 49] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 96 [95, 92, 32] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 74 [76, 66, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c22844f899) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc257d23c)) (.fork (leaf 0x1e2384688cd) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762dc59833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x14622c42883) (leaf 0xdedb624c)) (.fork (leaf 0x1de3ac718ab) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xd1d9c336)) (.fork (leaf 0x1fa3744e85d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb5d642c6)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x13225449885) (leaf 0xecdd2254)) (leaf 0x1f23dc738d7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 5 2 (by decide))⟩,⟨(up h 104 [102, 112, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 117 [119, 113, 85] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 110 [126, 78, 46] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(inc h 17 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x4e01c)) (.fork (leaf 0x15229451885) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xca58d240)) (.fork (leaf 0x1c236464859) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f4708dd)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1922a44c889) (leaf 0xe5dc4250)) (leaf 0x1fe3bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xd85a9248)) (.fork (leaf 0x1ee39c718c7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xbbd702de)) (.fork (leaf 0x1aa33462885) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1422644b895) (leaf 0xf3de0258)) (leaf 0x1fe3f47d8db)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 108 [112, 100, 44] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 15 3 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 115 [113, 123, 99] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 98 [102, 106, 66] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 76 [75, 74, 80] (by decide)),(inc h 19 3 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1422744d88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1de37c6788f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe21b42884d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021f43c841) (leaf 0xdd5b324a)) (.fork (leaf 0x1f23a454869) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf3)) (.fork (leaf 0x16e29c51827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x122894)) (.fork (leaf 0x1fa3846e89d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4561234)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0xeadce252)) (leaf 0x1fe3e47b8e7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 103 [111, 119, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 116 [124, 84, 52] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 110 [112, 126, 78] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 16 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023f4788e1)) (.fork (leaf 0x1c629c51883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xc8589310)) (.fork (leaf 0x1f23846c8d7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19222443885) (leaf 0xe35bf24e)) (.fork (leaf 0x1fa3b45686d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0xd65a5246)) (.fork (leaf 0x1ee3a4738e3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11c808)) (.fork (leaf 0x19a32462885) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x16e2644b893) (leaf 0xf1ddc3b6)) (leaf 0x4007c8f61e83a05c078)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 108 [107, 112, 124] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(inc h 14 5 (by decide))⟩,⟨(up h 118 [126, 86, 54] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 10 7 (by decide))⟩,⟨(up h 115 [116, 113, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(prev h 18 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1c22844e821) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xc3d802fe)) (.fork (leaf 0x1aa34c62895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x19231444885)) (.fork (leaf 0x1ea2d459895) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0xe05b924c)) (.fork (leaf 0x1fa3c4768e5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x10a20c02803)) (.fork (leaf 0x1762b4558a3) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xd2d9e33a)) (.fork (leaf 0x1c237c6e8a1) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x11b886)) (.fork (leaf 0x1822fc5b83f) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x16a2744c895) (leaf 0xeedd63aa)) (leaf 0x1fe3dc5b877)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩,⟨(up h 106 [105, 98, 74] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 118 [120, 114, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 112 [111, 110, 80] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 17 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5d03a)) (.fork (leaf 0x16a2a452885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x121812)) (.fork (leaf 0x1ba36c6989b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f22e45b899) (leaf 0x126e46274))) (.fork (.fork (leaf 0x15a27446885) (leaf 0xe75c738c)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12581a)) (.fork (leaf 0x1d239c648a9) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbd5732e4)) (.fork (leaf 0x3a06c0d019231844048) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3605c09912c25044018) (leaf 0xf4de23c2)) (leaf 0x1fa3ec6d8bb)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 109 [110, 105, 77] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(prev h 15 6 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 116 [115, 100, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 100 [99, 104, 108, 116, 68, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 19 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17626c4988b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x11d88a)) (.fork (leaf 0x1b63346584b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xe21a418829)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0xdbdb024a)) (.fork (leaf 0x1d2394648a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xcdd94242)) (.fork (leaf 0x3e86f0dc1b63284d05a) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb255d2b8)) (.fork (leaf 0x1822e454899) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x129822)) (leaf 0x1fa3e47a8d5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 101 [102, 109, 37] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 12 4 (by decide))⟩,⟨(up h 116 [114, 100, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 4 (by decide))⟩,⟨(low h 109 [110, 111, 101, 125, 77, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 92 [96, 84, 76] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1822844c821) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc4d82302)) (.fork (leaf 0x1be3646b8d3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1422744c895)) (.fork (leaf 0x1ea2d44a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0xe0dba372)) (.fork (leaf 0x1fa3c47686d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x9a11406805)) (.fork (leaf 0x1762ac5188b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xd45a1246)) (.fork (leaf 0x1ce39471863) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb85692d0)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa2644a885) (leaf 0xf05d9256)) (leaf 0x1f23dc7a8b9)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 107 [108, 105, 111] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 118 [120, 126, 54] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 113 [114, 115, 49] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 74 [76, 66, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x14227c4b88f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11e88c)) (.fork (leaf 0x1c2344668c9) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x14621c42883) (leaf 0x12689c)) (.fork (leaf 0x1da3ac718cb) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x10d1a7) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xd1d9c244)) (.fork (leaf 0x1fa3746a89d) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb55632c4)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x12a8a4)) (leaf 0x1fe3e47b877)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(up h 117 [118, 113, 101] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 110 [106, 126, 78] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x4c018)) (.fork (leaf 0x16a2a4528a3) (leaf 0x130830))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xc9d8c240)) (.fork (leaf 0x1f23846c8c9) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x13222442809) (leaf 0x128820)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a624c29813)) (.fork (leaf 0x1da2b45582d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xd7da8248)) (.fork (leaf 0x1de39c718a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xbbd70238)) (.fork (leaf 0x19231442845) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae2644b817) (leaf 0x12c8a8)) (leaf 0x1fe3f47d8eb)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 108 [112, 100, 124] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 115 [113, 119, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 3 3 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1422744d895) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc057923a)) (.fork (leaf 0x1de3446788f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x13783e))) (.fork (.fork (leaf 0x2022043f871) (leaf 0xdcdb2362)) (.fork (leaf 0x1f23a464869) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x73)) (.fork (leaf 0x1ce2a453827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x122814)) (.fork (leaf 0x1fa3846e8cd) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11a884)) (.fork (leaf 0x1f62ec598ab) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1a625c49883) (leaf 0xea5cd252)) (leaf 0x1fa3d45a875)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 4 5 (by decide))⟩,⟨(up h 103 [104, 119, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 116 [124, 100, 52] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 110 [112, 102, 126] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x2023f47c881)) (.fork (leaf 0x1c62cc538a3) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xc7d8830e)) (.fork (leaf 0x1ee35c69897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c236450899)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18e29c47887) (leaf 0xe2dbe24e)) (.fork (leaf 0x1fa3b46686d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x12223c0880f)) (.fork (leaf 0x1622b45582d) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xd5da4346)) (.fork (leaf 0x1de3a4738e3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xba56d2d8)) (.fork (leaf 0x400608be1782e058040) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x13225c49887) (leaf 0xf1ddc256)) (leaf 0x4007c8f61e83605c078)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 107 [105, 123, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 118 [126, 102, 54] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 115 [116, 113, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 2 7 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 128, 32] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 75 [76, 73, 67] (by decide)),(inc h 18 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c23045089d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xc3d8023c)) (.fork (leaf 0x1c234464851) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x13225444885)) (.fork (leaf 0x1762cc51893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0xdfdb836e)) (.fork (leaf 0x1fa3b4758ad) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1e22043886d) (leaf 0xd2d9e244)) (.fork (leaf 0x1fe3846f85f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x11b806)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x12d653278))) (.fork (.fork (leaf 0x13a2644a885) (leaf 0xee5d5254)) (leaf 0x1fe3dc6b8b7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 5 5 (by decide))⟩,⟨(up h 104 [100, 112, 40] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 118 [117, 126, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(inc h 9 7 (by decide))⟩,⟨(up h 111 [112, 127, 47] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(inc h 17 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5b036)) (.fork (leaf 0x15a2a452885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xcbd90240)) (.fork (leaf 0x1f236464899) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb0559232)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x126645274))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xe75c7250)) (leaf 0x10d1ef)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x820f41081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd9dac248)) (.fork (leaf 0x1f23a4738a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xbcd722e2)) (.fork (leaf 0x3a06c0d019231044048) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b22844c895) (leaf 0xf4de2258)) (leaf 0x1fa3ec758bb)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 7 7 (by decide))⟩,⟨(up h 108 [100, 124, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 116 [115, 124, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 3 5 (by decide))⟩,⟨(low h 100 [98, 104, 108, 116, 68, 36] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 76 [74, 80, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xbf57723a)) (.fork (leaf 0x1da344668c5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x820fc1e83b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0xdc5b1360)) (.fork (leaf 0x1f23c4748a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0xced96242)) (.fork (leaf 0x1fa3746d89d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb355f2bc)) (.fork (leaf 0x1f22e454899) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0xe95cb252)) (leaf 0x1fa3e47a875)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 102 [104, 98, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(prev h 12 5 (by decide))⟩,⟨(up h 116 [120, 124, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 110 [109, 126, 78] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 92 [84, 76, 124] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1c62cc528a3) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc6d8630a)) (.fork (leaf 0x1ee37c6b8d3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1722dc4c897)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x12163b272))) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x12789e)) (.fork (leaf 0x1fa3b4728ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x134838))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xd55a3344)) (.fork (leaf 0x1da3a4728e3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xb956b2d4)) (.fork (leaf 0x1822fc50841) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0xf15db256)) (leaf 0x4007c8f41d03605c078)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 4 (by decide))⟩,⟨(up h 107 [105, 111, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 118 [114, 126, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 10 5 (by decide))⟩,⟨(up h 114 [113, 116, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 96 [95, 80, 32] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (.fork (leaf 0x1c234466851) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2cc51893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x14624c42883) (leaf 0xdf5b724c)) (.fork (leaf 0x1fa3c4768eb) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xd259d244)) (.fork (leaf 0x1fe3846f8db) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xb65652c8)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x16a2644a893) (leaf 0xed5d3254)) (leaf 0x1f23dc738b7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,⟨(up h 104 [102, 112, 40] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 118 [117, 120, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 6 (by decide))⟩,⟨(up h 111 [112, 109, 127] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x54028)) (.fork (leaf 0x16a2b4528a3) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xcad8e240)) (.fork (leaf 0x1f23846c899) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x119802)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x125643274))) (.fork (.fork (leaf 0x15226444809) (leaf 0xe65c5250)) (leaf 0x1fe3bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc5388f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xd8daa248)) (.fork (leaf 0x1ee39c718a7) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xbc571238)) (.fork (leaf 0x19a31442845) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x13225c4a889) (leaf 0xf45e1258)) (leaf 0x1fe3f47d8bb)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 108 [112, 124, 76] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 115 [113, 123, 83] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 3 4 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 19 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc157b2f4)) (.fork (leaf 0x1a233c668c9) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021f438841) (leaf 0xdd5b3364)) (.fork (leaf 0x1de3b4758e3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7c078)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xd0d9a244)) (.fork (leaf 0x1fa3846e85d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xb45612c0)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a626c49883) (leaf 0xeb5cf252)) (leaf 0x1fe3e47b8d7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 104 [103, 102, 100] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 117 [118, 119, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 110 [112, 126, 46] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x2023f4708c1)) (.fork (leaf 0x1c62cc51883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x120810)) (.fork (leaf 0x1f23646b899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x12363f272))) (.fork (.fork (leaf 0x15226444885) (leaf 0xe3dc024e)) (.fork (leaf 0x1fe3c4778e7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x15e23c1780f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xd65a5348)) (.fork (leaf 0x1d239c718a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11c888)) (.fork (leaf 0x19a32462845) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x13225c49817) (leaf 0xf25dd3b8)) (leaf 0x4007c8f61e83a06c078)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 108 [107, 124, 76] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 14 6 (by decide))⟩,⟨(up h 119 [120, 115, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 115 [116, 113, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 75 [76, 73, 11] (by decide)),(prev h 18 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1c22844c891) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc458123c)) (.fork (leaf 0x1ea35469895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x19a31446885)) (.fork (leaf 0x1ea2d459835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0xe05b9370)) (.fork (leaf 0x1fa3c4768cd) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5209404805)) (.fork (leaf 0x1d62ec568ab) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x123816)) (.fork (leaf 0x1c237c6c8a1) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb7d68236)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x13a2644a815) (leaf 0x12b826)) (leaf 0x1ee39c6b8b7)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 6 (by decide))⟩,⟨(up h 106 [105, 122, 74] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 118 [120, 126, 102] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 112 [111, 108, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x60040)) (.fork (leaf 0x16a2a452825) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x121892)) (.fork (leaf 0x1f637c6d8d3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xb155b2b4)) (.fork (leaf 0x1f23045c8b5) (leaf 0x13b846))) (.fork (.fork (leaf 0x13a2344280d) (leaf 0xe7dc8250)) (leaf 0x1e23bc58871)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1c628c31823)) (.fork (leaf 0x1e2304588a9) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12589a)) (.fork (leaf 0x1f23a4728c9) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xbdd742e6)) (.fork (leaf 0x3a06c0c918c31044048) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1762744d893) (leaf 0xf55e3258)) (leaf 0x1fa3ec5d87b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 109 [111, 105, 125] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 15 7 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 116 [114, 124, 100] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 100 [99, 98, 108, 116, 68, 36] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 19 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x22fc07080e31192121c04d88d4918b114420e8331118923661d58145088d235e1a5844891ab10cc46980f304421122469c04f043210d2468c3af076604d40b3848d02c1233e3e8882c919b200c41648cb86ae20b2464c451083a0f1421d83d103220fac22483370865231e1238830918b20b41ab88c387ea1062460c37b070220c245fc2bf057210fc070843a917b03d424380f291770c6c22448b987b20f4c21d817508a122de09a8137086e06d412a48b5848208dc41848b3878a1042458c06d011922be21e83fd04120b4a456c435069e0d2c02388ab8042111a454c267010a20c4425882e914f02cc21c48a58f421ec241ec83d0e15228e41e8708914320f4383483b907618c244fc83b0c5d227641d862c913720ec3154899907618a2436c86d0bb91f0e3e185cc912f1f0c2e548958f861722449c7c30b8d20e641c85ae912320e42d6488f907216aa446c8390b5121ae435859e911721ac2ce486790ce161a444c8670b09218e431856490e321c42a7483f907e150241bc8370a65217e42f852490cb219428a4835906a1412419c83309bd216e42d84ce910f216c26648858f4612ea441c0b708712206175843e90ff030c21d487d810610da43dc44f05820f141f34879889e0af443bc3d107d121d6122824b106121ce1e283c7016521a61fb840c8f6705340a8882e907b1c0c41e87049077189441d862690d7219c2c5886b0f65219e431886710d121ae433886b0ad5218e43888630aa1219e43188670aa921c62a5854d10df21bc21a81df086521be015843103ca10ca434c5670ae215da431c863107e150a431c863106e14d2431c85f10c6149a42fc86510be145a432c5110a2621760118435037e007c218486d8f8621b42e747c38b8621042e2486d90d6219c2b8886d0af215a42b585610aa615340fa843290db20e4436885f10c620dc433883f0b7e15c42e085af10c216742c487c30a2e149c42e85350a861552430c5b30b2211f42c9485d90be218c41b883f0b6616242c5857d0afe15dc2b387c30a2e149c29a85430aa2152c2a6803d041610d23e1c57f0afa16cc2888513007e083421a486d907221b42d848398b4a20e42d3486d90da219c43585a10b4616442c987c30aa615ac3d985890f6b15f423c857e8f6715c42bc47c38b2616442a584770a9921ae433886b0ab1219e433883f0a89219e43388370a6d219e43188670a5121b642f886c90c7217c431851890bf217c41a850690bf217c419885b09e613d427684ef09be13342648461099521b6436886310ce21ac41f88370b1e15c42bc858d0afe15f428c85290a6e15142ac856b0aa615542a5854d0a8614d429385170a22144c020820f086921ae435883f0a8d21ae43588370a7121ae433886b0a55219e43188670a39218e43188350a11218e42f886309f1217e419885f09c120ce26d883309b921b643685710af521b6436886710d620fc41b883510be15b42b7855f0ac21f0c284851d0a5614e42a385570ab215342a285370a52146428387b309c213cc27781f708651ece26d87b309b91f0e431885f09ee13e427784e10f861372436c86d107e20dc4358867106a218c42f885b0ab615742a585470a7214ac28d851d0a22142427b84f909da138c00684c90999219e41a88670a1520d628088350a0521b641f886d0a9120fe29e883f0a7d21b641b886d0a7520de29788370a6121b6435886d0a5921ae43588670a3e1484288850b0a021ed4281486d90da21ac291486d90da2174287486d90da218427f486d90da2194275486d90da21a426c486d8f5e1eb4263486b90ba219c286485d90c2217427e486190ca2184274486590d2219426b48698f5a1eac262486790ba218c27d485d90c22174273486190ca218426a48658f561ea4261486390ba217c272485d90c2217426948618f521e9c260485f90ba216c268485d8f4e1e9425f485b8f4a1e8c25e48598efe112c3be484f909e1aba42bc84f0d59215642786aa90a7213c35448518d4e213e22086a4909b002424c800a9097002424b800a9093002424a800a908f00142498006908b001424880069087001424780069083002423f800a907f00142398006907b00042388002907700042378002907300042368002906f00042358002906b0004233800290670004232800290631134221845a905f112c2208458905b110c226845690571104225845490530e5400548278726002a412c3910015208e1c7800a90430ddc005481f86ea002a40ec3730015206e1b8800a90330dbc005481786da002a40ac36b0015204e1b4800a90230d9c005480f80160d94004480d80160d8c004480b8682001a404c33f000d201e19e8006900b0cac00348038652001a400c327000d1ffe19280068ffb0c8c00347fb863e001a3fcc31d000d1fde18680028feb0c2c00147f384f2000a3f8c27700051fbe117800a8fdb08b400547eb8456002a3f4c22900151f9e113800a8fcb089400547e38426000a3f0c1d3000d1f7e0e880068fbb073c00347db839a001a3ecc1cb000d1f5e0e480068fab071c00347d3838a001a3e8c1c3000d1f3e0e080028f9b06ec00147cb8372000a3e4c1ab00051f1e0d480028f8b069c00147c3834a000a3e0c13f00111efe09e80088f7b04b400447bb825600223dcc12900111ede01280048f6b005c00047b38022) (ReplayFast.packedGroup 6 0xaa421c4a23842210d2510c3610891287e4238342943b0bfc2224a1b8602111250cc0b10871285e07a843e942b03f421f4a1381f610fa508c259086d283e0be844e941b03cc21f4a0b81f210fa504c25b086d281e12a8436940b095c21b4a03834210c2500c19f086127fe153843893fb012421a49fb8222111a4fcc115088d27de007843093eb0bf422249f385f6111240ec829103922a604488a893e3029c14a843a8fd310f43f487eb05a927be430844893db034c032808c93d706cc21949e988520f1420549e787060df441849e590860c82498c0e101ce10f41fb845093470edc1da8452903b20744d148b9917224c24f1c2190865278621b813500f920ce41984f09293252431b49df929218e24eec6670cd1276e333866a93b319fc34049d78cfe1a0a4ccc9990d1d27564cc869093a7252431d49d1929218f24e7c6670cd92736333866e9397199c33849c98cfe1a124e3c67f0d0d271633f86889387266434949c193321a524cbc9970e3d26fe4cb8720932b265439f49bd932a1d02424c8490eb1264e4c98764932326443b549bb929218fa4dcc9990d2d24de49b87948f871f0c2ed497d92fa1e124bdc97b0f1521b643685ee91570e9445548b982e222e422749b7889e0cdc15e83ea936b0e8c1cf88ab01191ffe0ca819308a522c611e82390862006445847fd88a21ff43ff841893670cd4224490b847e08f446d890a928b23ec4578944936310dc1c3827f04a926be21c82a90faa0a924cec43910de076c4ce80ae935b207441849ab81ce11424d4c0e101f5269e1c3838d02bd269607080e508a210ec1e8841893471fa441849a18fae1f6c47d499f83fe0804416499d80ca10c24cdc19d0861222e07482e3087521ae21d8831118e0a5c15a48878696107c2064885809e087421a4835835e06cc21b80571069216e21981fd10de234c251892090c3086c10e80f2906b025403e47f9807620aa3e5c43104061f2c416819f0ff20682432c0a3015210ec15d83d1118e0ad241cc5710ae921b643687c38f8620e44318871107e20dc42f8865106a20cc27884ef10c210dc42d8431002a13b242dc83910c621c441f883710be219441a883309e213bc21981b309d9218641c886310e220fc41b885f10ca20d441984f109de13b40db8432907320e443385710ae920e641c85bd112216ec4308598906720cc42d8885097212dc44384c908ba132a41cc83910d622242bf857d1116164423c8592929318cc47086349333266421e8949087e1a34072868a93332664228868d05c21a2a4a4c68d12921a2a4ccc68d128e1a2a4cbc71b10861c724cac995088e11241a5873c932b265421a873d024a1cea4cac73d06aa1cea424c75510921d5a4c9c76312e61d824c8c767109a1da249bc7910f2624dc1ff843c926f1e4c49b879092fb1e044be844f11d61e0a4bec781078e1e0a4bdc7870f1225ec498c93108a125ee4bd897d089d263e05180b2931b0754416498b8d620bbc3594911929a24424c4c2b30875261e21e8205051e23ea4c2c0f7087d260e423882c930305f40b7896c92ff0a2c055843a92fb1e1c0b8878892f71e1c45c878892f307f42194977812e015c048496f92de11423dcc1630f72057a4bac5df049217824b9c1370276113c1c5844492e30664218496f87a225a24b6c451126225a24b5c83510c925a620d84508fef0bd43fb493f8872028c49f49678872015c4aa49658d620bdc359496383da07c44164961879e2392470c09d11c210fa4afc41708a125760148430928b08144164949929225124adc4470222118c08a495985ae0b6c21e80a30875255e21d82b5094e0ab24aac0b50871254e00c8053011922de09988b70889254601980371055253e227833711720faa4a6c07300e220ba4a5c439014602d24a4c0ed05b210f24a3c0eb01de10fc4a2c2dd0875250e010804492831144165825f0592106c1e6883091670fdc20e88b2927f034402b8882927b10c40d0849d033524c649883dd087524ee0868446915b0d34456493980f220ba49bc3f902fe114249ac10f088d24ce1f6844e926322e40b9844e925f012c21a492d84421122495c3e7089d24a60bd844e924f10dc0328069086206bc12a492582060432491c44f070a0f9a490c045086920360a1808c901f203c40681531236114248fc0e701c203a4228843d07ee106a48ec0c1087522f610e821b1179246e1d883b31061231e12188c692330c6418d815e922f045c0af491580b608fc21b491381d6038c47d82870879244603f8436921f23f40b3490d889e0f1421483e69217036c04d8141011921de227842310ed241e48387269213241c394484b90961d7a483c723108a1c92425c75b10961d7246ec25f11b923be4778736920b23bc39c4903878a0f1c480c0af087123fe424812691fb053c0a5882e91f70b4c21e48f982d2120c0b148f78216111247ac18f0752062422883f711ad23ce1248077087523c61a28349105923be39988470e6923b621b81af046a096a475c16d11d30f2c21c48a984ca22a2473c0e701fd23961f5844e91c705e41c683e691c3026414084368fef0f0c1a883208fe7114420d84190fe61fdc2294803900a07c4401843b01ce237e20c845091af10ac46b840c91bb097441848db803210c246ac423066e0faa462c32d1189232604f8436917f)) (q (ReplayFast.packedGroup 6 0x263c5308a2f087a081454a88dc95170e9c1cd8aa115152a8e48a88b11201229e053829f114d266605180a7087a0fdc4cc4aa1945a0e6c3f44a9f945a0e5c3f44a2d928e28b2409c811102526b64d68a0494232914517494188a210f451d88fb11ba0ecc4a04a89886e2a245084a9b87022a6a54ec77512361dca3f4c93101c21fa248dc91b0f652a6e15d83d107820fc254cc6c109121afa410c6b102121aca3f4c9ad0fd2247c4108830952f1b8c24586e0934b10ec44582bb07a2269451a88ca952b232c40d4a93887e02540c88a0c95231ac417986b2951f10e402b89009037206c4af49d393a610f240dc81b11bd21d62f088750bbd2a0621f80a115012a3621f819101362832545c8c708752a262508a08950f24c42074a85924211e402649fd925e11a44fe494394fe0d2c1a68943088d2a0e08f8121105529761fd83f314b926b63f489ac9503064450649458ee625ea3ffc12f02c923161fb840e94cb025402b8955018a051c048496f88a2222c21e896f14ca2312500c16514020edc3ff47b7886a0ea4223811f08d2048449780c70f6e10f441589f1108a251253fc34f0891296e22883f314b521961fb83f310ca10f24f6c01913d923ce43a884d11e529be537844e949f10fc04f8a4e94fb21144164a7b925612bc51849178272245a521c139148521ae21881bd10d6288c49e87dd105a0bc44f24a7987ee104253bc74306b61d1253ac931082129ce1bd8a3294e3232c46f4a6f91ca12b45184a6d887e28542428a0a94d70e6c1d38830945b222c2284a67849e299a4b7c45108760f4421e83f7052a25bc46f88fb145e233440e8a2c90d707640f4882c918b24c452f8a6110e524ce227845108760f444728933118a0d7c1bd838110d6237a532c45103fe29944cf486b87e621aa534ca651059233640588cc94cf09344184a6591960f3c46f4a6387ee103a530c0a7014623ea3fec451089e0f3c3fe88e494bf24c42074a5d88a2038c21e4a5b904625ba52cc397073a231a52bc143088d29564458a14946b28d43ed8a2894a71ac408286b294a318240438606949f062450949a788720a241198a248fa31f543e88988923325cc48c89a6949b114421d843d07ee237c465829313422622525c28d10bd29260ee8434948f040447f4a4584ce09944184915922a01a421c4813902624aa3e5c447022e1f2a521c11702c9244622f80631221236e0ee81e111b610d2520c4ed13d613ba4bfc64112fe190a3fbc5e100ea177a4b8c43110ba00844b882f7088d232e1ac88ca927300c4017882a91e723cc49c491b9082246a3e5c447003a24923f2c57f007215f2492c925088d1f9e3f387e5145d23363eb88cc933710c44cd849f140527ce22281b105da27ca42fc37910bd20de052888290bf0dfc418483f834626360f1898c92930c3c22949df8eea246c3b949d390620a3412e8a2e93a324ac40b88e49247113c19d8922936310dc0d789b0937710f44ccc8a9145d26f637183030dc1264e36586c913261b6c36b86eb0dce25f442c87130e2226f4425874f13211eee3dd882e93ab21bc4bc49c3802610c24f5c01513d610c24e0c43f031e28324dcc11d0672113a48cc919120f046c22249098d6a1b0a428c6b50d8d27664ec885093bb19444ee489991321912477c5f50c1524162fa860e912717542f1488d911a224a3e6c2070f9921c619b8448935326a421f4833906621c2431c83310c5265e4198996932b10041dd48678802094a431c86310cd265e431858290e321c42c04937926e1e624bdc77712f526464c88770937f26fc4cb49bd937e1d2241ec6f11079264e3778992938b1b3436f484f909e1af24e5c9cb138920e632686589077185441d496b8c2a25aa436c86d0c092246436860291132224448486790ce20e2438c8710ae521263cd879c932f265c3a5484b932e1d1a438c8710ac5218e4388862926f1e3c49b497b8ef625ea4c8c751132126fe38a89be907b1c0441e49938dfe20f2451c6fd114525f637d88a291431be445048598dee2282427c6a3109d215e350885690ab1a7c42a48538d3a214a428c69b10a1271633e89c4938f19ec4e349c98cf227224ebc67713ad276633a89d8939719944e549cd8cc627324e7c661139d276e32f89da93bb19744ee483b8c4220ea4b5c6231075227e30f889e913b187444e489b8c36226a44cc6191131225e2dc8896912b16dc44a48938b6a224a448c59b112120e62cc8890911f165c447488d8b2a2232431c863107120ce419896a914b1e7c452497b92f621644be49919322264c4258753109126fe4df89bc932f265c4ca49bf937e24124cbc99711dd26fe4df8730932f265c39749bf937e24224cbc997120d26fe38c89be932f1c5c4cb49c5938a26e24e3c9c7138127264e489c293af275c4ea49d993b2266241dc83b1375227e44f89d0913b22744e9489b9136277a44cc899129121c6438883f10be20da4c0c981089d250612e89408f9b1f343e548d7831e235a4d4c0c91351242e11c890a933b07744ce498f931e10e24d2c0e3134926d61d089b4924f015c493484390861fda46ac8d5089d28fe166843c947b0b3c21e4a3b85a210f251cc113088d28de0408436946b0abc21d4a3387d2113a518c3ef089d28be16a843c945b0ab421d4a2b856e10ea514c2b50875289e158843a944b) (q (ReplayFast.packedGroup 6 0x205448f49b581aa2044219844f136a27b4409840910e227445358925013603fa492c4331022204c53f89ed01aa26d45448925013e28341108448924b0ea4223897311b210dc1c48a8b088a045c0af8925014223b2408c433151220444f6881301aa06440c4885b089e112421d8407127a0884536493d8692114451680e1087a24f440b83cf11ba1f7c478493d887a114449e89689513026c5444a47886e06bc5234a8981aa2a242198a59141926d64da82c71191291e11d8a06951327b440980d5032212140c4844f0892114420484070866216c19b843b125628c416283cf079a28544788a6b145a038421e825d0fbd26861e78a3290b7113c0c4844908a210244a1c3d1136d27b604d80d5086627b45068221089127b60a3809b13da10c440980d5032206244a1844f0892114453f8409080e22b419b8041011a015c21b81af058e29bc42d83d1079e088421d88f1142a038451689a09287250c22448138136204a45bc447116e10dc51c8a89141211140d78a4708611eee08b892491ef026c4094925924a111a46ac6b1020e1aca51cc447086e22dc5448a09088a06dc0d78117086205a400d81031472235447b87bf00aa1eea492c01b124923b64768430908f00a448048d5836a11140d78431005206dc0d789f78862040c4fb483780a220da3eec209147d25de1108448953f08842244a5984421122409c0d50866204c2248221141926d61628a0c902703544098a95136a064422749b18afe08142be49b581aa204c2198437136a019421881af122a0e7416383871362281452c843b153e2852409c43301aa063c0c88189089e11242288337102625dc3ee88d5080a0f0c423843b07a221dc51a888b05b6285251ac43b08a228d446f881906ae232c5358963052e2622423c0d50866114422488471116088450a484781aa10cc228844f08921f7446a84050752111c1d388d9108e263c43e895c908f11241108a1490fb113c06a845111aa0f0c1e283c708920cdc070898f087a21bc016802710fa22e41e683cf07a2237451787df014e232c41689551442257c423805f023220ac48d8a4302ca111403d81b1123a00c44bc487d81c210f42288a33123e24f646f8815119623743ef47dd8752111c1d388d908a210cc06a82c1058a0b1c15e8a15087628b449880e1081e0f1c1e183e3123e237c465898f0fba1f7c437802904e224f23efca3b0fbe28ba49ec93d12aa02e4053887d145e27ac1368a02927b018402f893d1236290c22247dd8fba1f8447d498f9262103c1e183c701c228b406a8873131e25bc4fe497790260644227843308920cdc0c788d90312114406a89ed12ee015c218808d004222ac2238399155227cc20283c7078a0f0c4818a6514c210ec1e8887712e628dc533822114aa28d2530c05712aa11444a5843d14c2222c16b8a1494c310f4053845114c226645178131148a20d44ea88cd1035299643780d500ae255422881af12f2088450a8a2d14ca268421e88cb13e2206c50849f38866063c0c881890892236440989ed01aa015c0468aa911aa1142554c021088e10c402b844f066e035416082c5058e0af450a843b15520f1c1f2895513e602e409c8a369553113c15e8a5f087527ce222831313e5204e0c8818f0312204c5544a4780de291a51ac451146a29c2409c44f0866112419b8437058e204c22880d511aa10141e18221142a28b45458aa1134a10ec1e88a4c95430f0c20283a9088e03545168aa101c2210c2188029003621cc530896f0f6e2a12421c437058e11440d7823b1412281413483e1147628bc46f87df11952356227844911aa103c1e8843b044224c450a4aa9886610dc46c89ed086206bc0c8844f08920cdc16388130312114406a8aa910de009c1108979142a28b442184470042023404780ad122a0144033894f087624cc52d83d1118e10141e189a51499253e5168437035e06442278449066e0b1c40988d90312114407089311006253c1e189a11196237c4af83e1104626b24a7c447089e0b1c19b845111aa253c49588e307a20e24222811702ca246c3e0895f105e0d5c3de891d03de00c44168a8313ca0be449d4843945a10c40c8844f086e0b1c22483370312114442187fd080a200c555843b10ee25cc5004aab873228b42188191089e112419b8437058e204c0c4845101c22aac4d082351196206c41847fd945a064422782c70892062449989310ff92aa6219843711b227b422480d515522a8c5568aaf04422852557c191089e10cc2248337058e204c0c4845101aa28b4557843b14b6255a557ca2d11b203542238021011a019c0478191089e10cc2248337058e204c0c48451155e26644394aaf831e297a556c449155a088450a4aad873206442278449066e10dc1638813031211445168aab0876255e1e88877118e26dc4ab88c1053221ca555ca2d073210dc21881af0322113c2248337058e204c0c4845112621ff43f48a0512e60f84500835911bd1ff622782c708920cdc49588e30ffa2802554c433031e0644224818901aa2aa41108a149553113c21982c708920f1c22888d507a2297c21d4a01886206bc224833711b211441cc88c1046a2a9c1ab8a2112be085410f8311062e0c1c1848a00954f10c44c688431336065c4164aa5887a23745174a9580ae26d24c7c451081e0f141e18873114e) (ReplayFast.packedGroup 6 0x35c1ab886b13e2253602e895b0302255241dc0c9107523f654988b9086e0e8404f890d075a057c09889730752111c48b844511f223dc3e5844f029623f44208a6b07ae10ec073894d142e21fc0528439057e24ac1998448952710dc1d0809f121a0eb40af89730752111c48b844511ee1f2c2278a310666112247bc8f708912a2651682e5142d23de1d083ad086e24343e5844f078a10e447b8885136923de21a8217086528e647e894d014a21fa486c449121a06442278a3911ee10d410b8432947328e421d890d032211242278429031211441e889b70865243651c843b08922434217841f080611445448a93106610d2549c439086e027c44b8a2d01c610f41438273145d2a262248437121a10bc214844f151203544428a929043208452984309513112421a8217086526463a7899090bf032421e490d88922434227885f11ee10d410b843290bf0e6c1d48447022e111451c843b121a1124227833310be22145448435042e10ca42fc44f14f60de421c88b510bd24362248885086e243421a88e701b22a4a538c45107ee29c2473c221086524362248217086528e61d08437013e0ea42238117088a28e4486819111ce10d44d5892508a211241a683ad02ce0e9c1cd888510c222f410d843d142e0fdc4dc88eb13020ccc3ea4981886e2604507880f123602fc4e98a3700be10e23eac3a9088e04642248435069a28841d3839b0faa035c21c89d313c621c2475c18311d6103a492c44901ce24944428a169357112421b809f121a0644217841f08a2039c4428a1691cf24340c884370892027c473842f083e26ac44b48e7875a0e8451c8437013e24340c8816708920e9c1cd88e7080a23ac4768439078a283c45c816f08a22214449843d137227bc4b44893819a20ea473c90d11ce10dc04f8191112625dc21948e7875a0e8451c8437013e24340c88167074e0e6c476843911ce292c4f18897123e28b407089ef901e274a525c3a9088e112408b844511ce0ccc4768439086e027c4868191074e0e6c15f8a4b05ce27bc4e987d306f2103c1f880dd079a1fa24f7c19113de20ea3e9c3a9088e112408b8445066610e41d3839b13a61f4c1bc88f107aa0fc2473c44911da239c06680dd081e10dc486819108f6027c1cd83a7069227fc50b822108651f4e21e87d3087127fe21e8439145a039c4e984511036232c3e9c28f0fbe23ec13687d313fd239e224888511da10e41d683a1147210dc04f890d0322059c1d48447022e111408c83a7073620ec07f88e7145a11444e988d1102e26044b4896d103e24a44d989f5143627ac24e89e10862244400d81090f7e24d453f8181081d292e442844891db0e8422488851369243621b83a10892113c214890d11da10cc5258885136928f614d8a3c94970ea42238449022e1114227833308520e6c21c887b06f222d4525843d0442288a47bc44908520f142048439110a23da476c449086a085c2194a4f81ce293a492c21b089121c6407891e9497113c21c83c510f60b045254a2388720f142248429013e22fc4f78885142925fe320864312fe0a4421e4a4b949628924f7c0cd019e10d41a6840e90bf10e42278a7b0572217c1448a24921b0ea42238449089e10a408b8445066610dc08c809f07361014498840714422214486845107ee105421e88e505d2032c50a490d910a113c199818911ce285c174821b1256274421a885f01aa033421c843d116a0a345124a398752111c2248117088a10dc04f83a7073625cc09a815d089e10a41998a39087224341e282b9057e28c421d89e31262221450b49e393c610d444b8a2d01c227ba4f1c44913c622f450b8a2d13df039c4e983cd08a128e621b813502ba027c51c843501a627ba53dca7b089d1f56516843d086a0d34214893101ce297c22883c306b2232c4cf87df11f609c43ea8a2294730e84224844f0852013c4da47cb813e06443e54a27887628ac2588a268f7710a422448b181b222c2449c931112f284c23d8a1694bb10342058a5d0792231a419c2170865281e050809f140d260e0f789829077038407f493990de24541508900930707cc4c189389327113c1c4833b1255205646c815e908f10e4032884695172a2c40a89929123224441d496b912225aa520ca411065218e4318896932f29044cb49bf902a26fa548ca9111252646545899090972054425492d9522175a45bca910bb11f0e3e185ec908f211c21c47e991ce1142463ca2d118e1fa421d4807900e20b24f3c3c702da113a540c8b902ee28ca4dcc2e105ae285a444c01b024624823dac3c511891f663ec88ca90db1b8c18286e08f9704d40af4a4981ae0374524843894af295c3e54a8f90de0a8c54749f1815227c421e48918f8622442f985f110da177c24085e090c7290443185930b221ed44444a978de62a5c37a48158e562054222872d1372112240ac72b13661cb2545c76f11b21db23e1c7c31523174448a85d2948310cc27784ed148206dc21b486d8bd621b2444c9971111294e5298a9108892a264f683a1136b035440889b5013603fa4dac0d5136a10cc5448437152608842244a8993da035440988d9102226d41d48a7f073610cc5448a8b102a2a044f388b7125a2a4a4f3c447047608c421889e70f76111245bc8b702d628e2540c27b1501205606a89b508660b0c5464817902e)))) (q (q (ReplayFast.packedGroup 6 0x1f7c469898b13ba038c21e80e708760a1c41e8a2d12a6111c25281dd03ce075c43789fd115e20b451488451312297412187f914d627b44898405144925fe4c58191086e027c469897f1419228e06c898a94fb29f43fc483d907a234c4fb483d885e11224c5c43f0442112246dc221089121461a283f5082527764ee80d90322026c46980fe93b3157c4c1856093bb10fc110844892ff088422448ef91de214c4bf88b713ba1b244ec885092a7254c04d88da9383114420f8a7091b7234c46d895301ba2704110844890a31b7442886d913161bb441e88a28fcb1f944164953887e0884224497d803225f44a949058c1a241430486071522099c43a4a0b8c122914303490f947610fa4a9c953121d236e22488db085e10fc06c88db0892234c0eb81e7094a282c217843f0136283246dc1d703ce129446d8a0b08920d2c54b844f078a0cdc4f4894910f623944b988071442088445d8815087d2a5e54b843f01b22a5c4698a8c902b026c40a4a9784421122505c449141610a421787eb889e064421f4a0b9416112422783c51292088421f81890fd61142505c4490322088421f497d80d60232484c43b07ea24224c4c43b12c60f7c4c448db91b625f406c843e921320b44b1890891b7112421688db08920c5450584a503ba079c0eb886f152e11444a3889501c6039c21e843b050e234c0fd81f5124224bc4c48a7f1442200441682091012244a44ac97d087d24261ed89889437113c1c38a1a9317262c48448d591aa2252446c8d5111921464c58850909f262c427497f92fe22624b5c96b12fe20e2467c97f0c8d22de4c586b68f871f0c309486390c617a24bac97f0c9121664bf864a9533262c35c4a8b93161aea54bc449062a21bc4df8a7f11a624823f2c57f0fca2a5a403c809100d25f6110844894171124110844914160d2c21f897d08911fae50c87ea92fb0c540f381d712fa10b41cf89bf08a2061c4f4844e937f232c0fd8a2092fb06140c68451089e109446583371441282e4698a0a9143228436586c90dba1bac4be883d137e2a2c3888a9910b1228e45088a290970084047489181be015c4064a51887e025450a48a38dd2228a4b5c7c312d6294421e88911096185a528c7c314a225aa3e1c8630f86179c4ba843b116e1fdc2f8497590c61f0c2f388b712ea17ca4bfc97f119e10e24c5c98b088a20844b2844692d7184c4b5486390c6235646985b292cb259446a843094af29fc1a58a5690cf219c142499188521122403c80110591f7e0a188b0952f082421e48b1813622c2450c70f11761c32515ca2d1262237a483c44908522882412c40b104a103a4a4c40f0966104242cc6c510b21b6437349f7887e036454649c3938627da3e7c43f0136270250dc44f08520cdc4954a1d888a0bb450e8a1b0f9e06b44a448bb9176241a406c02110192a663688a990d9d229e1a283f50819234e4698432902729fc409481b903610f23e1c7c30c0122de3e185fe90c7218c45b48d38446234c21f4a199432113a4f3c9e7114d22264448434906f20dc21c4971803225c2401ca2d1005293e527843e92ab255421c49fd93fa10d2484c6d30daa2424368498b9042262c22348e993ce23a24dac9b513d9250e4a1844e919f19044f88642945328a44678a2a9477088422449098d9e2a64484481b9036237c46e83cf14751fe601a87f89147228c4df871110b2228454b86e494330f3c19788e492ab255423a8a18947728ec3ef8806925b10f41fb8a2e8fd70fd44164a8f93ce2a3a402c5f70bf217c43fb8a90945328a44028a2a9413025450649b5874226d2503c0a1140e28243f588c0912b2254496484b8c12098430349bf8e2626fc4258990921b0e841d68437121a1f2c22788f70852112248bc32d066220b247bc43707420eb448687cb11ee245c224818908a2063c227809f086626dc1e783cd07a210ec44289af081e0fdc4988217044210f450a80cd086926be1cd83a1069a23c421a89b508720b0445a89ae910b221422449b78742245c22483ad086e24343e5844f08660cdc47b809f11ca26dc16082c5087610e4442818908a211240c78811086a0d3452f8a6310be285248bc3a1075a10dc48687cb089e027c1d48447122e1114549833308912a4e54984370742027c48683ad02be04c44b983a9088e245c22288f90f7223dc3e5844f074e0e6c53d892b146210ec47e8439135210f445c8a2d126203c4073894108a2246c1e783cd12be20c446e880b10821f9c3ef8a2f105e20b44f887ef0f7e253422484330692103c091895b13f627e4218885d05e606c441f494d887210d41a98a63129a21aa45cc09f0f96113c0af897314f624ac51888b9135210f421c813111f22a2444b8a13086a035c51c8451079e0f341fb8a63106223741a98347105a267c51e4a398876052c51c4a89813e057c4b987cb05d224aa4d4c439087626a4162843291fb21ec2194a93874210dc04f890d075a057c4b983a9088e245c22288f70f96113c1d3839b152623f422883cd07a210ec224833312562a2441d8439057e285c070893113a520ee1d08437013e2a4c1d6890d0f96113c47e845107a210ec47b815f12e60ea42238917088a1124199892b151223e409887b907360e9c1e68831108220bc3df83cf123626d421a834d107610f41fb88dd14c6257c4e987e7145e) (ReplayFast.packedGroup 6 0x28fa4a5c94b066e11224a5c90d058e23a421c80df087e10ec4238431070e252c52383c3078211440d787eb0fa22a044bc88d3032212140ad8a6d1466112451680e112620f3421e88a912022554046880d012227c40208447148a22b418a89069153114421881af0fd61f4448a892711520efc223895f0fb2266a523c27d148d22a621e815b0876037c3f58915124e019c502827d077e23cc425895f130622a446689e7147d260e21d802d015a260c48e494b91d210e406f843b00ae252c228843d07ee10fc04a8a950876206c46b8446920f241c4668a3e903710fc06f8451087a0fdc04a8a9500ae0f0c1e087eb0892063c406881b10d125c64b888fe921b243421f843304421122486c90d03121142486c43901be23a421b805712aa211c218890d0322037c3e88878921b24340c48450921b064422484370872015c47480df0876252c48687bb12aa063c22783c10fd602544f6843d07ee27c421b809500ae037c44384470042024c0468149137628b416b88d314a127b646c89ed00860232486c433121a28ec21f490d921a10e406f88e9086e015c4238955032225cc0c4845092e710c406f87d110f3113c1e88433057a27c421b809500ae1fac0c4844907860cdc43c8973106a28dc54d80bd0fca07b451688cb1212237a486c433121a292421f490d832224340c48450921b1124227890d04ea09ac47088e90872037c21b843b00ae252c21e89670fd606240c7886907ee0f0c1e0895910352436219890d121e0624228490d886e10e402b88e901be10ec4a5843d08661fac486843f05ae2202486c1910876243421b809511d210e406f8057129610f421987eb089e0fdc1e183c10312063c43484490442206a54dc4ab12f121963f5818908a2250c22447e591a60884536481b91a60d7450a8a2d01c2206a4d8c57d13621f92524c22108911fae0c587eb08a11f463e8819114921fac219844f10ca10ec22483371536250a432c865086625fc22782c714921fac3e88953087221bc50d8189031e11243fd89931432111452b843110a226323fdc44f12a621bc21c80d5058e23a43fd83c113ce2a3c4818873133a211c49c80a308620754515844908620754465843d07ee126c4a9843900ce113c19b886f01aa20dc47089a1146628144c688f1079a1fc451088d30442085410f88bb14da24ac516828312be0a143d9881d0fea265451f83b90f9a0824426845313fa24bc41787c9088e022c3ff8a1c94371f44219886512fe29243f5827f089e0e1c4a98439058e03544378449143623a43fd8873108e028c218843d03aa0fdc4df49a1889e0cbc4d049bf91c2113c2248337119628cc1e788f1137e0ef44698a15145a039c4af492b92a610e42278449066e03544378a3312560f341e089e710e6028c21e83f711ba28bc51688d314d92196219844f10ca0cdc224486592fe219421d844f14920f443f58a9b14dd2196219844f10ca0cdc22448658866254c43784390fa203544bf844f058e29243f58865071211140c4818f0892295c21881d503c628ac48b885190a2234c4da4a2b8892232c1f088731456028c21e89c105ae234c5364a57887203540328a571206220c051843d07ee103a432c44f1256249c4814a9b8fa210cc3fd897f149210ec3f58a9b12a610e406a886f10e6219451682db11a629b2524c7d103121142477c43d0ce6282c4eb88ee91b72a2c4e689c710ad25860ac8155011921b643688a08fa311242198221087d219621d82bb07a21fac43287d10892232c0c488de922f113c416891712c11fae210841d0fd51eee21c80df120125fe4bf843f031e25fc21f819112fe10fc22787bb11b62924486818908a210cc53c897f087e10dc46d843901aa2a3a53cc449087210fc06a8a79128610f421d80e111a629b2524c97f087e113c3dd88db0872035421b886f151e025452488910892111c4a483f7086610f44a1893f087529264bf843f03121142440c4a9110125664f88959125925fe224822108652a9621e83f707822a9246dc95308652a5606f8a9492a707842188953088e006c0ee886f11b625fc0918a4911a624824bfc97f089e07842188953088e006c252886f078a228c2138923088a112419b887b070e10dc02c89c2914725fc22783c5094a079c0eb88a313a2114450c882d07ea103c1a2844893a3228c46d897f089e0784218818901b2112419b887b12e6274453f88e513d2236404d897c93a321bc0ee8953088e0784218801b11b60364469892091cb25fc22783c51146129446d81d703ce0364224833711ca21ec4e8818914fe20944f4840f11a607e411088b511b224345358813100e28944d38907087624645278a06914725fc22784290891236e46d843e92ff0784218895303ba21bc4bf88a3088e234c44448a39146114443781dd12a6111c0f084310036262c4bf8a29107a234c490483d90de07744a9844703c210c400d883d11a624ba41ec953088e048453f883d13ba262c51681e703ae254421e83f7118a0a7447d88af14f925464a98447024229fc0eb81e70892232c41e898b13ba1294070803912a2211441688a707ea287c2078827053a0f2446381f5144d28a62248191086e027c4698221141925fe06c898a914707842188953088e006c0ee886f114625fc469892092ff228c4c58953088e29fc091812112fe)) (q (ReplayFast.packedGroup 5 0xa1c15c83c50556254c2194a0994122454485890d087e1f7c458844711b226444a183c5136a102a485c90b130d2826486844f11a627da48ac437122a285448688d31411245621b8915128610ec21e8287012e24b450a87eb1286063c06c8191031220342278451088e22cc25987b4925b2434137843f0312114421e82df1259282606c8a08915b12d445648b19162250a3efc7df1285242e4858942930f243421f48ad88a210f41fb8349068a22b44c38a68936b0d2c224495383ba254c21a4a6994d2114250ac43f121b11241108432953f2a7c21f80d90136283254fca9f0865250e224894311a610e421f80d5121a026c5064943844210ca432c19110c924362248433044210fc486818908a1243621f81910866234c224890d087e063c21c80df0fd6250c21d8485142a26d453a490d88661124110890d089e064421f490d886624341108448921b10cc48688e90872037c3f181af108e10c23f1c90d087e06243f18449090a0f0c16388d308a20f4421f843901be1fac3e88a15145a2a6c22881ed12c6232c46147e3887e11241e18189121a23a421c80df0876211c21881af058e1fac3e88a9b0fc6087c3f28a2d01c224c421e894b07c229c448f87db03d61f5c51f87f31052098c460494b8d3210fc21d843901be252c224890d066e23a44238431035e1f443f280e10ce6196c327843d031e0f043f582c7032206242288a7314161f0c10b859312622a6c40183c31362265c44788d510c61de4242874d0f2e1e344528849126e15c43f1821f145a1fdc2f885fb0c22227c42c8657139a271c42b8a8b12d6272c42788d314ee2a044f3844711ea185c44e89750caa273c4e4885515321b2c4e289271202255401680b913b2177c52085e5111a17dc4828a911136233c32989db11de25ec3b989df153a05540ab8961046a25c2493c431035e10ec48a892700ce28144cd88f30fe21f1c3f6828310ce09424f3c3c3078223a421c80df108e10c40d7843b058e050c4f3898312aa20344f88aa4930710ec48a8067130623cc50249e7887a0f0c1e089e713fa2a944258a47148a1f7441647f7887a0f0450587c3078626c44cb888f11aa218c33988e90872037c32787f712ce17944f880bb0bfa157c3088a41113e223442c88050cae236c4484a73879a29ca448c64f12d619cc4e5884f087a0cdc1e0845114ee243421881af08721fac3e88aa51416185c448860d113a111c379889b12ea233c32a8653139e276c4e489d710aa214c54c88b70d9627144188235154e266c1ab89bd0f8a06544af88a113462512418c9df106221b44bd494b887e06244a54a47887a212c4fe8a45040a) (q (ReplayFast.packedGroup 2 0x3643e787eb031229b42248a2d150e038445648bf921a10fc45f8a150322113a45fc8bf121a10fc50480cd0136234c4c248bf92862824486843f117e113c0668a0d121a026c21f4a15942a10ec4a183c510ca10ca504ca09089e243421f80d911a62a32506c90d087e06444698a0c941328244a1843b087a) (ReplayFast.packedGroup 1 0x866112410b8435121a250c46989f69287234c2278943078a22fc486843f153e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000100000020000000000020001000000000100200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000100000020000000000020001000000000100200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000100000020000000000020001000000000100200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 56, 96, 113, 161, 188, 253] 0x2000000000000000100000020000000000020001000000000100200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
