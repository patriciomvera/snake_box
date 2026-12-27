import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12223c0880f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf1ddc3b6)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xc6d8630a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11c63126e)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x2023fc7e8fb)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x106605408)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xdc5b124a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13e8cc)) (leaf 0x1fa3b46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc21742884d)) (.fork (leaf 0x2022043f871) (leaf 0x153876))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xfb5ef25c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x123896)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x128649490)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xbad6e238)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10fe18268)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe6dc6250)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x145683286)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 24 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 3 1 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 42 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1c628c31823)) (.fork (leaf 0xfe1dc3783f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x12d8aa)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xcdd94242)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc216428821) (leaf 0x12263d272)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb55632c4)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xea15429815) (leaf 0x10ae0e41a)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xe0dba24c)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1408d0)) (leaf 0x4007f8fa1ec3b86f0be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d232454889)) (.fork (leaf 0x3105208c11021441004) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x130830)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd7da834e)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12d653278)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xc057923a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11562326a)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xecdd2254)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x15069928c)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 1 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 11 3 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x13a2540e815)) (.fork (leaf 0x1fa1f43d875) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf45e13c0)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xca58d240)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11f637270)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xb2d5e2ba)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x108e0a412)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xde5b524c)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x134e624c2)) (leaf 0x2023fc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d638c35863)) (.fork (leaf 0x1021e438861) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12f82e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd5da4246)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12a64d498)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xbd5732e4)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11361f26a)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe95cb252)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14585a)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 19 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 7 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 34 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 28 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1021c420831)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf8dea25a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd159b244)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x125643274)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb8569236)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10d613266)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x13f6774ec)) (leaf 0x2023f47c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x15222442809) (leaf 0x63e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x131832)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd9dac356)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12fe584ae)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xc357f2fc)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x118e2a26c)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xefdd8256)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x1546a1540)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 33 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 26 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 40 7 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 36 4 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x3205c0a813)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf35df258)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x120810)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11de34466)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb0d5a2b2)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0xe214424811) (leaf 0x10760740c)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdd5b324a)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x133e604be)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b634c2d853)) (.fork (leaf 0x1021f43c841) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfc5f125c)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xd4da2246)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12964b494)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbbd702de)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xc216424819) (leaf 0x111e1c268)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xe7dc838e)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1448d8)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 37 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 43 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf7de825a)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x122814)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x13a8c4)) (leaf 0x1e23b474871)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11b806)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10c611266)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe1dbc24e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13be70280)) (leaf 0x2023fc7e8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1722dc4c897)) (.fork (leaf 0x15226444885) (leaf 0x2b9))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1025fd260)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd8daa352)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13d84a)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x11e88c)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x116e2626c)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee5d5254)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x105177) (leaf 0x15369f28e)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 39 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 46 5 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf55e33c4)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x121812)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x139842)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb3d60234)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x109e0c416)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xdfdb824c)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x13766727e)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1021fc3c877)) (.fork (leaf 0x14a23442883) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfedf625e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x124818)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12c651278)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbe57523a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11462126a)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x108175) (leaf 0x14d69328a)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 19 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 1 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 35 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 4 1 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 44 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xa213424845)) (.fork (leaf 0x1021fc3c861) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xca12422805) (leaf 0x12e8ac)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd259d338)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x126e4648a)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xb9d6c2d6)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x10e615266)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe55c3250)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x10616f) (leaf 0x14267d284)) (leaf 0x2023f4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023fc708df)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xe214426849) (leaf 0x105603404)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x130e5a4b2)) (leaf 0x2023f4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc4581300)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11a62d26e)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf0dda3b2)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x157ea8290)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 33 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 2 6 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 26 7 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 41 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 24 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 36 6 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 18 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x15e23c1780f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12c828)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xc7d8830e)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11d633270)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x119882)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xe218428849) (leaf 0x106e0640a)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xdcdb224a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13365f4bc)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1021f43c871) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1921a428849) (leaf 0xfbdf025c)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0xd45a1246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x128e4a492)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xbb56f2dc)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x110e1a268)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xe75c738c)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x146685286)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 24 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 37 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 3 2 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 42 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x15229c14827)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf75e725a)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xced96242)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x12363f272)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xb65652c8)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1338b6)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x12781e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13ae6e280)) (leaf 0x2023fc7e8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1422744c895)) (.fork (leaf 0x12e23c44887) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1015fb260)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd85a9350)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12de54278)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xc157b2f4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1368bc)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xed5d3254)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14785e)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 32 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 1 6 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 39 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xc216410819)) (.fork (leaf 0x1fa2043e875) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf4de23c2)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xcb58f240)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x11fe38270)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x11a804)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10960b414)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdedb636a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13f8ce)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1021fc3886f)) (.fork (leaf 0x1021e430841) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfddf425e)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xd65a5246)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13c8c8)) (leaf 0x2023e45c879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11d80a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x113e2026a)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea5cd252)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14c69128a)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 19 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 10 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 44 5 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1021fc3e841) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf95eb25a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd1d9c336)) (leaf 0x1722a444829)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x126645274)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb8d6a2d2)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10de14266)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x128820)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1428d4)) (leaf 0x2023f47c8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x2023e4608b9)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x104e02262)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x12589a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1306594b0)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xc3d802fe)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1378be)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf05d93b0)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x156ea6290)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 33 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 2 4 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 36 5 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x420740c815)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf3de03be)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xc958b240)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11e635468)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xb1d5c2b6)) (leaf 0x1422444788d)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x108609264)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12681c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1346614c0)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca38c32863)) (.fork (leaf 0x1021f438841) (leaf 0x15587a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfcdf225c)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xd55a3246)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xea19431845) (leaf 0x129e4c496)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbc5712e0)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1358ba)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1298a2)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x14968b288)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 19 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 31 4 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [71, 70, 80] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 34 6 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 43 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x820f41882d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf85e925a)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd0599244)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x124e42274)) (leaf 0x1e23b468871)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb7567236)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10ce12266)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x13e6754e8)) (leaf 0x2023fc7c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1722d4548a5)) (.fork (leaf 0x13222442809) (leaf 0x2bd))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1035ff260)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd95ab354)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12f65727a)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc257d23c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x117e2826c)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12b826)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x153ea053e)) (leaf 0x5209404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 33 3 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 2 1 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 26 4 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 40 5 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 5 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 46 6 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x820f41081d)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x10613f) (leaf 0xf5de43c6)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xccd92242)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x12163b272)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb45612c0)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10a60d418)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xe05b924c)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13866927e)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x13a25446885)) (.fork (leaf 0x3105209411821441004) (leaf 0x158880))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xffdf825e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xd75a7248)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12ce52278)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xbf57723a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x114e2226a)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x12a8a4)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1468dc)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 32 3 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 1 2 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 38 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 35 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 45 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xe21a428849)) (.fork (leaf 0x1021fc38861) (leaf 0x1528f4))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xfadee25c)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd2d9e33a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13b8c6)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11c808)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x134838)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xe5dc4386)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x143856)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x2023fc788ef)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x105e04406)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xdbdb024a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13165b4b4)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc5d84306)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x11b62f26e)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xf15db3b4)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x15b6af55c)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 42 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 36 7 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(prev h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x13e23c0f80f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf25dd3b8)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xc758730c)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1388c0)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x119802)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0xe214426811) (leaf 0x106e06262)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xdc5b1360)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13365f27c)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xe21b42884d)) (.fork (leaf 0x1021fc30841) (leaf 0x1538f6))) (.fork (.fork (leaf 0x107145) (leaf 0xfb5ef3dc)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xd3da0246)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x128e4a276)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbb56f238)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xb215424819) (leaf 0x110619268)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe75c7250)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x145e84286)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 18 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 37 4 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 3 2 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 42 6 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x620b414825)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xf6de625a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xce595242)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x122e3e272)) (leaf 0x1e23bc76871)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xb5d642c6)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x133836)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xe0dba372)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d280)) (leaf 0x2023fc7e8f9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x2b3))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1308b0)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd85a9248)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12d6534a4)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xc0d7a2f2)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x115623444)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xecdd23a2)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x150e9a28c)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 32 6 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 1 5 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 35 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 45 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x13225c0c817)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf4de2258)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xcad8e240)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x11f63746c)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb355f2bc)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10960b264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdedb624c)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13f84e)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xf21d434865)) (.fork (leaf 0x1021e438841) (leaf 0x15687c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f8ae)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13c848)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbdd742e6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11361f43c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe9dcc252)) (leaf 0x20230450841)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1458da)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 31 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 28 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1021fc3e879) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf8dea3d2)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd1d9c244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x125e44274)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb85692d0)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10d613424)) (leaf 0x2023846f861))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x142854)) (leaf 0x2023f47c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23dc5c8b7)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x1318b2)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12581a)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x13065927a)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xc3d8023c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13783e)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf05d9256)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1488e0)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 2 3 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [111, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 36 5 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 47 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1a624c29813)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf3de0258)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x120890)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11e635270)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb155b2b4)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xe218428811) (leaf 0x132834)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdd5b3364)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13466127c)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1021e430859)) (.fork (leaf 0x1021f438861) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfc5f13e0)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd4da2342)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xda19431845) (leaf 0x129e4c276)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xbc571238)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13583a)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x129822)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x148e8a288)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 10 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 34 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 3 4 (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf7de83ce)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x122894)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x124641274)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x11b886)) (leaf 0x13a2644a815)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10c611420)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13be704de)) (leaf 0x2023fc7c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23645c899)) (.fork (leaf 0x19226444885) (leaf 0x2bb))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x102dfe260)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd95ab248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13d8ca)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xc1d7c23c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762726c)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xeedd63aa)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x106a0b) (leaf 0x153ea028e)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 33 2 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 74 [76, 78, 10] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 26 3 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 39 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 46 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x121892)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x120e3a272)) (leaf 0x1fe3bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xb4561234)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x10a60d264)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xdfdb836e)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x137e6827e)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231444885)) (.fork (leaf 0x3105209411822042804) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xff5f725e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x124898)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12c6514a0)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbed7623a)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x114621440)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12a824)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14685c)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 32 2 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 35 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 4 2 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19231c24847)) (.fork (leaf 0x1021fc3c841) (leaf 0x152874))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xfa5ed25c)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd2d9e244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13b846)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xba56d2d8)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10e615428)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x108a0f) (leaf 0x142e7e284)) (leaf 0x2023f4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x2023f4788ed)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xa213424811) (leaf 0x105e04262)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xdb5af35c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13165b27a)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc4d82302)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11ae2e26e)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xf15db256)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x15aeae55a)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 2 7 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 12 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 36 7 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 18 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19e23c2780f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14b866))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12c8a8)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc8589310)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11de34270)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb0559232)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x107607262)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xdcdb2362)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x133e6027c)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1021f43c861) (leaf 0x154878))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfbdf03de)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd45a1340)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12964b276)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xbbd70238)) (leaf 0x1b22e44c897)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11161b268)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe7dc8250)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x144858)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 0 1 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 37 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 10 3 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 3 3 (by decide))⟩,(up h 76 [75, 92, 108] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 43 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xe21a418829)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf75e73cc)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xcf597242)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13a844)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xb6d662ca)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10be10266)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x12789e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13b66f280)) (leaf 0x2023fc7e8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1722d44c895)) (.fork (leaf 0x14e23c43883) (leaf 0x2b7))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x101dfc260)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd8daa248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12de544a6)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11e80c)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11662526c)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeddd4254)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1478de)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 1 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 6 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 35 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 46 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x14226410819)) (.fork (leaf 0x1fa2043e86d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf55e3258)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xcbd90240)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11fe3846e)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11a884)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x109e0c264)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xdf5b724c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x136e6627e)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1021f43c875)) (.fork (leaf 0x1021c430841) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xfe5f525e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xd65a5348)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12be50278)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11d88a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x113e2043e)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xeadce252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x14ce9228a)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 31 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 38 4 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 3 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 44 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x820fc1e83b)) (.fork (leaf 0x1021fc3c871) (leaf 0x151872))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf95eb3d4)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xd259d244)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x126e46274)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb956b2d4)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10de14426)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1288a0)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x141e7c284)) (leaf 0x2023f4788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fa3b46e8cd)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xc214426849) (leaf 0x105603262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdadae24a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x130e5a27a)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc458123c)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x119e2c26e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1576a7290)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 33 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 2 5 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 6 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 36 6 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 5 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1322540c815)) (.fork (leaf 0x10617b) (leaf 0x14c868))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf45e1258)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xc9d8c240)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11ee36270)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xb255d2b8)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x108e0a264)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12689c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x134e6227c)) (leaf 0x2023fc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce38c33863)) (.fork (leaf 0x1021f430841) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfcdf23e2)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd55a3344)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12a64d276)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xbcd722e2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x112e1e26a)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe8dca252)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x149e8c288)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 0 5 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 34 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 28 2 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 16 2 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 43 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xe21b41882d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf85e93d0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd0d9a244)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x124e42482)) (leaf 0x1e23b458871)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb7d68236)) (leaf 0x13225442815)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ce12422)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x13ee764ea)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1922a444885) (leaf 0x2bf))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x103e00260)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd9dac248)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12fe5827a)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xc2d7e23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11862926c)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12b8a6)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1546a128e)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 33 3 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [76, 66, 10] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 26 4 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 40 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 36 4 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 46 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1422741081d)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x12d82a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xcd593242)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x121e3c272)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb4d622c2)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xea15429845) (leaf 0x10ae0e264)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe05b9370)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x140850)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x19a31446885)) (.fork (leaf 0x3105209411021441004) (leaf 0x158900))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1005f925e)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd7da8248)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x12ce524a2)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbfd7823a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x114e22442)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xec5d1254)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14fe9828c)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 32 4 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 1 3 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 35 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 28 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 45 5 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x19a32c2684b)) (.fork (leaf 0x1021fc38841) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfadee3da)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x123816)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x128649276)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11c888)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10f617268)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xe65c5250)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x1438d6)) (leaf 0x4c018))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x2023f47c8f5)) (leaf 0x13a24446885)) (.fork (.fork (leaf 0xc214426811) (leaf 0x106605262)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xdbdb035e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13e84c)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc6585308)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11be3026e)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x14a864)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 21 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 42 1 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x130c3df4dd59b4e37746e78dd318fe375c6e689c71bc627244d88de1133a26146ea88ef1202377c48889211269378e4db89b512b2205c4ad4de1936e26d44c6881f131d377e6e78dd318fe37344db89b5130a261c4b9897512ce253c6ea88ef120224444908931125224ac06484df0f8137564ba8973136e26d447388e9019613843e04ddd9b4e37744d94da7934a369c4d34ddd9bba375c6ed89a1134626344c78dd51266254c63c89851bb325cc40d897498f331e44b54dd5931e263449488111255376e6eb8ddb1271375e6eb8dcd1245375e6eb8c7f1225375e6e98dd7120537766e78ddc9ba7373c6e988f09b9f373c6d188dc9b9f373c6d08dcb118e232445e88bf115e226c44a87ef112d37766ee8dd31bae376c6e68c7f131631e44b5898912ea25cc47889031226248c49c8953126624d4494892b1242244448088ef11ce23a406684e50f8131e66ed8dcf1b46374c6eb8c7f1b9a34a463c8dd1126e231c4a888dd12da23c44a689031266244c4914ddb9bb637344924ddb9bb631fc48a4ddb9bae376c4824dd79ba6375c47a4dd39ba6368c46f4dd39b9e374c4664dcf9b42373c4584da1915236844554dd192b637444ac4ddd9bba373463f8ddb1bae368c6e9896f12e225644ad8d2912a231e449b8925122a241447a88df1196374645e87f7117d31e64ad89591252203c4954d2992b6256449f8813128137766ee8dd71bb6373463f8da31b9e25544ab893f128234a446f88f5120a24544928937127224a449589231226240c47888dd18f222c446388bd117e025c26287be98f322a463c88aa9a53374c6e788cb119a22fc4588d29115537766ee8dcd18fe376c6eb8da31ba6373c6e5893b127a24a44928915120a23cc47a88e711be232c46688bd1166004c44a889a9baf368c6eb88e09b4723546d188d69bbb37346ee89269b9b24646d6891a9bbb31fc6ee891698ff24246d2890a9bbb376c6ee89069bb7376c6eb88f711f2239c47088d518fe235a6eecddd1bb623ea6eecddd1b9a23926eecddd1ba2234a6eecddd1baa22ea6eecddd1bb2229a6eecc6f18da224a6edcdcd1bae238a6e6cdd11b9a23426e8cdd51ba222e26eacdd91baa22926eccc6d18d622426ebcdcd1ba6233a6e6cdd11b9a22da6e8cdd51ba2228a6eacc6b18d2223a6e9cdcd1b9e22d26e6cdd11b9a22826e8cc6918ce22326e7cdcd1b96227a6e6cc6718ca222a6e5cc6518c622226e4cc390faa30da6decdbd1649371e6de8b229b8b36f45904dc39b7a2c7a6e0cdbd163936fe58d8dbd8f9a2c626ddc00910a2002a6dcc009109e002a6dbc009109a002a6dac0051092001a6d9c005108e001a6d8c005108a001a6d7c0091042002a6d6c0051016001a6d5c001100e000a6d4c001100a000a6d3c0011006000a6d2c0011002000a6d1c0010ff2000a6d0c0010fe6000a6cfc7d70f9e1f9a6cec7d50f9a1f926cdc7cf0fae1f8a6ccc7cd0faa1f826cbc6f70015365637a800a9b271bcc0054d918dba002a6c7c6db0015363636c800a9b171b5c0054d898daa002a6c3c6d100153616367800a9b07002c36680089b03002c36580089aff002c36480089afb19dc0034d7b8cea001a6bcc673000d35de33880069aeb19bc0034d738ca2001a6b8c64f000d35be32680069adb192c0034d6b8c92001a6b4c647000d359e32280069acb190c0034d638c82001a6b0c63d000d357e31d80069abb001c31c80049ab7001c31b80049ab3001c31a80049aaf001c31980049aab001c31880049aa7001c31780049aa3155c0014d4f8aaa000a6a6c5150015352e289800a9a9314440054d478a1e002a6a2c50d0015350e285800a9a8314240054d3f89ee000a69ec49b000d34ee24c80069a73125c0034d37892a001a69ac493000d34ce24880069a63123c0034d2f891a000a696c47b000534ae23380029a5311940014d2787120022692c3870011348e1c280089a430e0c0044d1f8702002268ec37f0011346e1be80089a330dec0044d1786ba002268ac35b0011344e1ac80089a230d5c0044d0f86aa0022686c3530011342e1a780089a130d340044d0786960022682c3490011340e1a380089a030d140044cff8686002267ec0090682002a67dc009067e002a67cc009067a002a67bc0090676002a67ac0090672002a679c2e3000933c6170800499df0b7c0024ced85ba0012675c2db000933a616c800499cf0b5c0024ce585620012671c2af00093386156800499bf0aac0024cdd8552001266dc2a700093366152800499af0a840024cd5853e0012669c29d0009334614d8004999f0a640024ccd800a0a5c0034ccb800a0a540034cc9800a0a4c0034cc7800a0a440034cc5800a0a3c0034cc384da0002660c26b000132fe1348000997b099c0004cbb84ca000265cc263000132de0ce8000996b066c0004cb383320002658c197000132be08b8008995b04540044cab82260022654c1110011329e0878008994b04340044ca381d60002650c0e90001327e0738000993b03940004c9b81c6000264cc0e10001325e0388004992b01bc0024c9380da0012648c06b0009323e0348004991b019c0024c8b80ca0012644c0610001321e0248000990b011c0004c83808a0002640c043000131fe020800098fb00fc0004c7b807a000263cc021000131de00f800098eb00740004c738036) (q (ReplayFast.packedGroup 6 0x368c6f24f918f3a1f6a7c7cb270bce2ca27c6c7d31bbe014c30e8f8b8bb61ef27c4c18b105e064a7c3c79f0fb53a360d68e8d0f953dae3cc87da9ee33dc47b54f858fa609743f882609f070c0c1848d989efb3df43df4f818f7e04147bfcf671d4a3df679d808901493dee05980bb1b313de609c812d1b393cee3df8f271e16202479d4f778fb215f47a587c71eeb0f6c1fa4f738f9603e42c787be9ee3085c2db87c89edf163c3e54f6d841e08643e58f6b8b721f1a7b4c05901a53d9e3df808300ea02aa7b2c7cb0886082c1134f638fb21eac39f87569ec317a42f78ef69ebf196c3338d9a9ebb1ee438187829eb7030c7558d9898fb1f4c12c8c7d04c13d6609981370fb93d5e251856b0af53d563e080d5101a035a7a9c7bd08c6216c22e4f518f7e00a403a80a69e5f3cbc3a587c69e9f1f1c0dd81d89e9b09643e94f4b8b1e16447a4c7bf1e8f0b343ec4e578d16395a7a2c1411b393d0e27987c09e830b146cc4f3f8fb202240418d9907a60b141fc4f3d80ea3cee03e8d989e731d7c20587da9e6f0f4c1f94f358eb23cce37c878a9e63096c3e94f2f9cc60f8c3ec4f2d81ba1f02795c7c71e4a15b40dd87c89e53189c3e94f278f7e02943f580a89e4b075c3e34f2387f2214c1fa4c8b87ea1f62648c7c71922322c0eb4f2183da1f226f3c11f1bcd3c7e2ad855d0ac61f0c08f81889e3b08d412c4f1b8fb6082c1ed8e4c9e33197c3298d9a9e2f1f04278885d09dd3c560c481931956346c6ce4f1381a61f02788c39b03113c3e03c80731b313c366c18d7f07663be43ed4f0b81461efa784c20b040208343ed87c90eba1e72783c5950fb13c163ed875d0b6a1ea43ce4f03848e1f42780c7c109e2218c2794eff889207f41124efd8e261c446cf4efb83aa1f1a77cc7170e32367a77bc4cd09a61f7a75ac7c11d6a366c26784f09deb20b41134ef38a0613fc1144ef18f860dc40ab4eef8f7a12142ed845a9ddb09e41e14eeb8f8e086476e4ee98246147c3e14ee783560e6422683c29dcb055c3e14ee39d720f2a770c1fd03560e640c44edf85aa1f4276ec1d30f8d3b6e34a8e949da33b445e04ecf9d9e302a76cced117853b5e7688bc49dab3b3c6064ed389aa13ba768cbbd1b662efa767cc071b723022766c7c70416074a760c7c704163b0274ece9d17a93b2e74e8bd69d933a745ec4ec797ca0c445f34ec5984e0ecc6144ec38b6616d42db87c70fb63b061ed81d29d7f3a342ae8dfa9d7b1f0475a8d9b099e13b275dc1ab04553ae61d583a51b393ade2d687c89d6b128425c8d9a9d67076c3e34eb19b620f4c1514eaf87d606fa756c1590f853aae26b80c70f913aa61e68827078d3a9e16182b91b313a9616082b51b313a8e295813f0f8d3a866db83a106a13a7e33d86851b353a765e88db517a53a6e39d87c49ca315047284e998f9604141124d1d885634742164e978d0e3a5638587829d271a846cd4e918d021a446cd4e8f8f86046c0968dfa9d1b06a42af87c29d1735cc25f8d6d0f8e082c744c79b0fb5334e6458e7f19a60cb2652c7c302aa055c6528e879a2a3672742c4850c353a0e17c82f50f053a0601684710f7939fe197832d19c6339c6cc4e7d8f860de401b81549cf71c341ce87d29cf3346c69083ca9cef03fc27e87c09ceb0ccc420832e9ce71c4c38c83711ce30f2c42183c49cdf1a6c6cd4e6d806e1efa735c5910b061f2c10087c69cd3069c1e14e678f9606bc0828e65844e20dc1124e638e8e1d0c3e383e50fb5398617d82f50f82122c3e94e5f8252062272ec4010ed21f6a72dc1911cb305a40b78d9c9caf1f04346868701ae395602c87d29ca710bc3ed4e518a8a05ac6cf8db91b39393e15f82b31b31393621687da9c9731846384dab9b562e72724cdab1735391e6d58b989c8b36ac5cb4da99b52297a721cda914b939066d48a5a9c7f36a452c4e3d9b52295a71dcda914a937766ee89ea9bab37544eb4e399baa275271bcdd513a538d66ea89d09c6737544e74da79b4e26c2718cda7135d38be6d389ac9c5b369c4d54e2b9b4e26a26edcddb133d38a66ed899c9baf375c4c14e279bae26026e9cdd3129538966e989489bd737ac4974e239bd624b26e6cdcd123d38866e6891c98ff31fc4874e1f98fe24326e7cdcf11fd37966f288ec9c3b37944754da39b46236a70dcda311b136866d088ae9c3336844564dcb9b96227270bcdcb1135385663188869c271f542064e118faa0f9a707c7d507ad38363e682409c171f540de4e098aca3814703c3db0f8d38162b2856d1c0707643e34e01850a0e646ffc1ab078537f62c887d89bf705743e14df988d61ef26fbc5970fb137d63e1870906e614dc6f9c5270a5e367a6f8c7d10c4a18b43e98235048d37be34587829bdb1d743c34de78346062263cc3a9075a36726d5cb931b562e526d4ca511b52294a6edcdd7130e376c63c4dd79ba6375c6f34ddb9bae376c4a94dd39bd6374c4984dd79ba6375c49a4deb925224ac6f4cde90f8212ac25b87bf00fe1ef26f4c08100f61ef425787be9bcf253c4b389691a5225226e9cdd31b9a24826e9cdd318fe24426e9cdcf1ba624026e7cde51b9e23ba6f2c8e711d2377e02d87c1090e015c3de4ddd9baa37744ec4dd5939636bc4e64ddd9bba376c6eb89c7136a26dc6f18dd512d625444a9893f128224cc494892b012a) (ReplayFast.packedGroup 6 0x385444c4f399e723f8a880c2cb21ff40243e84fc59f8a1f626fac6fd1be9406e0e0901a9eef16447bb507588e641d2812d0250f8543f625387c4a02f129c80b4ffd84063ff272ac7031ca93d5e7ab87c49ee703f47b94eff9dfe1f2a6f8c6291be134b66ef805c9c03113c7004d4f9a9e34b287dc3f30fb13c8e79187d89a3b34743ed50f99b760e2a87bc1eb0f9143d60f387c8a1e710ac3ed50f18b621f22877c5d50f9543b62d487c8a1d716ac3e450e984be1f4a873c3f30fb143963cb87daa1c71e543ed50e189e21f0286fc0190f79437600b87bca1b7056c3e150d982aa1f0a86bc7570fb143562d787c8a1a713b43e04e119cc63842868c61f0fa5433e6da8678a19b36b424e4db99b721b7a865c1e90f91432621887daa18f18743e950c58bfe1f42861cdb70da5430605487be9b4b369403150bf844e1f2a85ec22d0f9542ee11587caa1730fdc3ec50b787f61f6285ac2250f9542ce11487caa16313bc3e050af89d61f02856c4630f7942ae23087bca153035c3e050a7814a1efa852c0a70f7d428e05587bea143132c3df509f8af61f1284ec5370f85426e06c87c0a133036c3e0509784ba1f4a84acdb10545424e13087d2a12300543de508f8bfa1f42846c5f90fa1422e2fd87d0a11317dc3e84e5182ee39426a3c1ab072a06226a2c7c91a8a351c2d750878896421613e83c2a10700e423687bea103186c3e9507f8056028a83ec6290e61397679c8e5d0f9141ee3d987330f0541e63e9825b04b20a0c6e550778dce1b8c6cf50758f7e3a042378f670f7941ce04180891b3141c66d8863ea0df080410587c90eba1f6a836c7d908760f6c8084f2f8afe1f0a731ce631e5d41ae3e1837102a941a62c987c4a0cf0bd4832c27d06593cae2b28f2a9b43368446250639b42230a7f8cff114c941867f88a66a0bf3fc4534505d957a2b0282dcabd1585416655e8abea0af2b94574505595ca2baa829cae515cd3fbe7f78af8a0a33fbc57d504f9fde2bda7f6cfed176d3fae7f58bde9fd33fa46014fe79fce304a7f2cfe5183541367f88a6aa0973fc45365049957a2b12823cabd158d411655e8ac8a0872b94576504195ca2bba81fcae515e140f67f78afca0773fbc57f50399fda2ee281bcfed177540d67f58be0a0673fac5f150319fd23012817cfe7182940b67f28c1ca0573fc453750299fde2c027f0cfe118a137566ea89e89f833f0461f4fb39f6631126eecddd1405409e2c987c2a04b0d9409c815a99b709f419b4ce58f7e339466d80a89cc70f7473187d8a04705b40258f88a043377c02c80530fa61ef42ed86870c35395638287011caa062280fc037007217da80ec0590746062280dc7c90112071c80ccf7b03d9405e3df8de909663c2c80ac0290f79397e28d85190f7a014c72f50138fb6358c6b3879aa0230fe43ec500f8a4a145c6cf500d80ee3c2a805c3f30fb1402633682cf0f7d401e2c88224a00b04143df4fff8d2a3ffa801cddf00b213aa800c5950f8936366c68d9e9fff1c043c64ffd840208143ed87c70e821e6a7fdc7010fa53fe6082832c9a6f135475b4d979b2e367a69acd351a6e3ada7fbc4cf09aa366a7fac45f0f793fce10685bf0f8d38a63ec837907e5376e39987d89c2f1a1c3d387869b97092412787dc9b4f03fc28187c09bc71f14438857a9b4713fc28182249bcb02fc6cc4de19f061f6a6e8cdd112c537766ee8dd59baa37846e98deb1b9a31fc6e78de51b46368446188bf1bc61f0c6d387bd006222f26d3cde11ba637ac6e68c7f1b9e37946d18da1118622fc6d387bf08da22f26f1cde11ba637ac6e68c7f1b9e37946d18da1118622fc45e8da708ea1efa6d3cde11ba637ac6e68c7f1b9e37946d18da1118622f46d389c3136a389404c893e9bc337846eb8da71386378c4b14de19b4e271471889c31bc226626e8cdd11a5238944b24dd19ba236844618da31bca373c63f8dcd1bd634a44a24da19b42372c70a88851106385c44a87e9112d369e6d38ddb1c4e25d44b98e29131a206c4c74ff194c23a345314fef9fde1f247f887cb15ea08145794fef9fde1f6c57a85bd15e53fc657a8f7115e53fbe57a8f6d15e53fb65d98db117693fae7f587c117ba0bf45ed4feb97ba1a645ed4fe997fe36dc6004fe798223e746074fe5982e36ec60c4fe1989a313c7f08fe38eca1f227f0cc4f1e7231327e0cc3b1d3630f27d9cc4118863ecc797cf2f0fb53ece7d98fc10fb13f7e6cc8f83060e3e1a7eec2fb05fa1e1a696cd2d1a561f7a7edc13d026a1f727eccb270bba2ca27ebcb3b167a17d42f587de9fab021404387dc9ccf165473387c29fa701d403e8f829fa31efc0148f7c9f9f3de47724e678b22165c73387be9f9b1f2426d856b1d6d3f2e3df80291e4e338c79d4fc98f9606bc7d44fc79b6a366a7e2c3fb07b63e527e1c56703761f1a7e0cc4107ba310a7dfc7bd1f7b04740938eb89f77316462d4fb987b60fea7dbc5650f8d3ed608585010f953ece6208e6318853ec634a87869f5f1f6416683f49f5b1f641ef83f69f5707bc3e44fa98f9611541124fa7825e04ac3ee4f2985023ca27d2c39f1b3934361e38d0d07853e8e22a87d89f43064c3ff81909f3f27b429589ee9f1b01647c64f9d86e60ddc3ec86f10fa13e6e17382f31b313e6616480371e153e5e22d87bc9f2b1f6c7978f909f27))) (q (ReplayFast.packedGroup 6 0x3a8c7a2513f9b5e3be289ecd131b393c763e980551e3944ee4ba80bd12e53f6e5b5860716d13c7678e87d29a833bf47ca4d439a86350486a51238096062a743cf791db942b63de8ff510be42b2656ccad1d0d34566ef8d14a25f0d7c1b38d9ca0672f9489c8be69d9730a477c8c26a20b367c2b4853921a938566cf8efd0e7a3e4289cc6a5227140be6148715184d36867f38da11c5e38dc4f2902f1c66283c74e8e3d1c2a38e44f389fb142a37547188a01142e38b45188feb220a3b2c5169035150a2a048198a9b152e2a4c7f790472092416c8259051207a415c884902b1b8a370459a8b3316622d2c5a38b4316c22d745ac8deb16f22dd48974cab8f86069c0c88cab21b5328665080ad22453e9e7d38fdb1b3944e63518d9aa26f1f2472890d4a2632dac3018b68a21b2d345a4910d226144d61428375078544ce6af87c6a2632d845ae8b7716e644be71d9111a0c22e9c5d2911118fe2fdc8184d619ac2366a896c3e11915357e6af87c2a25705846ce512987fa100c6bac7db0b6a1f2268ac551031132ae6558d9d06c634541e54d5f9ef2436a863d081218e357c6ba8d9aa24f00c484187bc999b333466587d91c9e44961f09010a247393c199512186ea436288fc2bb217144763e5844d2169373e169866b0fb1444e73c838f03213f965ab8b709c6b2d5c5b64dbf965a2cfa6e1cb2d1689413e8278dc2a07740ec6df4ed5a09e36fa82dca8f20b5416654790589fe33fc453b5033a06629f2767ca0b14493a765058a2a9c3f27844f94e3393c227e26e8cdd11c6538ae7158e32a09b413470f9053a0a640ee81d8ed79dae3a74765cecb206740cc7678ed51fcf3f9c71a902fa05e37466e88fe49b4336848895063a0c6373a712d0631c49374e8318dd2a237418c889504da0c6413270fd0631c3d414e8319052a077418c81d4ed7a0c63b5a74ed0631d393b2e8318ecaa067418c8194ecfa0c63b3a76ad0631da93f9e8318fe69c6b418c71a502fa0c640ba7f2d0631fc93e4e8318f92a05b418c8164dd1a0c6374288cc3bb00bd445e1dd8242a22b0fac1f44dd787d605126e9cdd31bad444e6e9897c9c4b38948894f939f2625e2816d02d12f1373e6e78978a227373c4bf4dd19b9e37427f0cfe118a93ece6178fb29b9b30bc6e64e1d985a3732818d031184940de81b8e1c9c47388c70e5111a06e2fba887ce2317dd36ae5be8daa9bd72df46f5510d96f637aa885cb5116c944265a78b64a20f2d445b34dbd9b7a2ce281fcdbd166d412e8258b36a08b411481f4fefa08a3fba814d0291fdd44165448a9ea2072a1c54f4fe3950e2a826d4ca351b5138b651b8da89d9328dc7644ddd9bba2872718cddd1435389e7138e309baf375c7164e159c4e38b27c9cf9312bd373e6e7895ea05b373c8164e1b98ae316a70cc8951c31388644b8e189b93225c6e44fe99fd2308a81cd0391c41387681c8bf098ff40e45f54fed9fda2fa2710cfed17d9373e6e789449ba7373c6e94f939b9e3e4a7f0cc4b1fc13ece61a8fb29b9b30cc7d9503197f240c281bcbab206d388e5d490369b572e446d54deb971e36aa724cb8d1c9138ee5c58e489c8f2e247235061970e391a722cb851c89417e5c18e44a09b41345a04e1f9c3e2cba826ce1f165536f658b8dbca0972c546de4dc79626371a815cb111b8d37165878dc49b872c346e14dc19616370a829d0531b8136fe5838dc09c3f387c6df50539c3e2c2281fcae3207d3fbe570903ea0832b7c820505195ba4102821cadb208540f656c9042a0ab2b5c82a505795aa415281dd03b20ad413e56890569c3f387c827503b9c3e2b4a822cabb208940a655c9044a08f2adc8234ed1956a411a824cab320913b665589048a0b72abc82d505d955a416a76bced720b94166554905c9c3f387c82c4ed79556387e70f8a8c9d3b2a4470fce1f14e93b2e70f8a789b5329346d44ec9949e36a2721ca4b1c853fae5248e429c83291c7205035948a390271fca431c7d38f65208e3ea06740cc71e4ff1947a38f270fce1f1fe140ce51f8e1f9c3e288a767ca271c3f387c5044ed5941a387e70f89f09fcf27d470fce1f13bd38d670f89e29c73270471c4e37937e38da817d02f1c6938ce4dd8e349c3f387c719502f9c3e26f2718c99b1c6138b64cc8e309c5f265c7174fe59fca38b2715c9931c59387e70f8e2a9fcb265470fce1f12ed374670f897a9ba7374c6e84e259c4a374270fce1f12b940b64b08e1f9c3e250a7c9ce1f128d36866d08f92a0c7418c7c94e4b98ba392a7e0cc5f1c9538664418e189b93221470c4fb39f6637247e05031a06240b27f4cfe91fc940c6818902e9fd33fa47f35031a0623b527f4cfe91d9d40c65fe90309fd32fec7f45037a06e40ca81cd03920693fb67f68feaa06f40dc7645039a0723b2a7f6cfed1d3940de81b8bcea07340e45e64fed9fda2f2a81bd0371dad40e681c8ed89fdb3fb47685037976240da81ccbaf20713fb65d68fec9b7f2c146df503fa07e40a2820d0412075410e821903ca0ab41548285057a0ae3fba827d04f159e414a82ccaa720b136a66d4902a9c87390c8254e419c82413271fce3f20bd38f671e90609fe33fc451d8e3a9c6726e47194e2b932238aa6e7cdcf1bd5387e70f8e229b9f373c6e64e1f9c3e38826e7cdcf18fd387e70f88fd1c3a230470d4e199c32) (q (ReplayFast.packedGroup 6 0x13047e39140a4c71ae419652618b6616d43e383db0fb53e961c88fa49c7339ec1e14da99d2242c2843c397210d36863df802b1ef947963158629065944463ed873f0d4a1d74744525d832649740c4523386060cca918d23124664442886d231246644328a4d149246647949188da0a07348cc81c504da29247948265053a29247948294ed7a292479476b4fe7a29247947f34e319c6236a2716ce311c593b267188ec8a0c747948314e25a3ca38927c9d1e51f2540b68f2902c9c6745247194dd1a3ca37426e9cdd31c71446e8f2911a9c4748cc7115037a46640da70fd1491c3d40c691890309fd348c47f4510fa466443a63fd23318fd3fb69198feca07747948a4903aa4bf45244f2525ba292279a6eacdd514013fee17b8ffb24b5497668d8caf1b39468e31491a2a4b70bf417d8782a4b3068c3e151a38c56188c8d1832ca4af16342c991790f7d49562bf87c4a4a715d42d08788a4a31f4c2429080a49f1c0c38281889d033a0489387c2a0170dbc805524d8b7a16d485f524b8f823fdc87052498b1a1f2a923c7330e761f642298371201547763e090a923ba470a890c7c3005e4482922c0551bcd3ca613b8f2921113a2e7f9820b20de3a2c921c7a50fb5490613e8e26a2db45b43e0523f8e6646aa91ecddf0916062291dc0290f7d44ae0b2912aa4732dac3028b68a46f04640908d9ca46b175c8384e35a3d638d2713c371078537663418ddd8ec61e1a718cdd51c62281c5028ddd13da20944f74dd3a3ca374c4c7898d1bb2389a8f5cb7f23d62e02919cbc722022f22918cc211cf6307a6eacdd52293276c77489dca3cb22fc8f287d122921f0c23c88bca3cb22fc8f287bf007622f28f2c8bf117a452423a87c29bbb27fc6ee4e27a236389a8acd15923ca1f42917c2d11915487e166921e9b233d3c6c887c8990b021c042907319aa3212916c93f22822502915cb2704762ca280cd0190f9148a604680911b31489e6498f24a44b1d743e44d339e6220e484b50aba15634cc7cb4d219a1a34841e3522398ea1f72910cf050f91487e17b9064a43b0dbc90dc285078542b61e3883d0795352e6a590ac9a7b34e469e8eb6a4331f643df8ce50576322a90bc2bb1b313fce7b68ff2a42b0f7c70151e186da4782909c393242305bc0c651df8f8a048c8ef520f86da0d9472d5161a2c21f1a698d0af1a6242c2906c86d213d482e3e08483096642ba89ec3c3078a0e541c7913ca413078c86a4ebb8f96114c75d515d8f9206dc8ae520784f20e6c1e14eed86de3bb2902ce1d240730a489f8c269a8b41bc1008d44a4032e841468b9e9e1311547844cd399a6429a89fd13f18f146a617791a89e131a5478487d2a3ff05bc7d551fd967a20ec59d51fb964e08fc59451f982da1f728fbc7cb087647d610590b2a3e72d645d28b7520c147c64ba84d712e546864f791a113d936465108e51143d43e612690f89e1309dc8f74d459b1a35147848d911b3d47be8d2868b065947b649f808b1281369601a8da4a3d72dac41f8b68a3d305b4026818ca3cf1f4c2449080a3cb2c9c2f18b28a3c71b942f090c2a3b746ec8ed51e186ca36728dec7bf006e46f28efc86f213d36266c48f6aa20b44143e44d899b123a228eec0bf1e1d476e7bd80dea3b30f8479251d793de37cc4f651d58f921c4c77e91550ad243528e9c20b0f8d47463a48f86a39f46ec7bd90a8a38b377c8d291c4a39b15fc3e151cba0de1e228e4d057174a37048308b3116ea471e5a18b58a38b13a47894d219a4236728e1cf131036037a8e0cf2d0ffa426a8dfcf7b21953da68d286870d163da43e951bd85a23c2a8ddc2eb060236626c6cd451b1946e6166832c9b4b09ec6d251b78c46468a8dacddf215d46ce5b5825516d146c683990c0a35f33447bd4ecda0e63b328cfca93233d46b66498ce91b3146ae3ae8788a3530b946cc51a794fe2a5a840c7d30c4242028d2c6990d2e1f048d1c2f70fa546866f98dbb1e89467e82e90571b8144466e18b5f16f238ec6df8b5b16ea44428cec87321ad466e1ba8eeca333177c83851978f7e00dc7538f0aa32b013402887dca3273c5c3de51919cde3a228c7cf5b1e4142f63e590bd106242ca8c6c27d0fa5462e37e87091b3d3fce7f987daa2ff14cc8bf51898f7e009c8538c771bf5461e5b5825116d146166ef805921a5460e24f84b51b3545ce3e99173197220e47984e158fb63adc8758d491c2945de8bb8d9aa3032f945f38307061636628bfc5311b3d3e667cc87bea103176c840517d8d2a1f4a8bdc7bf22f31f2c0829164a2ef39bc39f8e889ec71f6432c8f6299731f4c84b8f4d046245ca642cf311e9a321465c87dca2eb1d743c45173810e02146e59072a2e3347c84b516d8d061a4c8b6516f89661ef28b6c7c11b363fdc24f8f42a2d71a1c3e95169a0de1e228b3c43f0fb545963e581ab08ae42d28b1c7bf21821fd4851516184021f228afc4d909a2366a8aec1691f55456e70e8fe0a2b32c9c11b8b289e9f28840b88a1e9c0b38147a787c8a2af1f047bd909aa2ab15142a08d9ea2a706ac226822e9dd33ba43e25151894a42ba8a7c7db1eda43ca8a6c7d104f23c0a7e7c7ed024a3f3a8a5d12708d23b928a4c8bd224e22fa8a3ca711f8629ca8a2cc2918f2309a8a1c9ef027627b2891c16d224539be34f8e6ea283024c0478d989e8b) (ReplayFast.packedGroup 6 0xf2c7718fbd0f861ef443084b31ddd4ad63e986890e521bb492887c324f7047c3de508588a242127ecd1fb1fb21f4a95cc4b30fb248743e8837124821f4c95c87db0f5221bc2b8858d0b1e3d2c2ba87c721ce322c1f0841d24f645d479c87c91f8607dc41490af21a6140495a8ef121b6420c3f68eeea56b1f240e481cf21ea430466b8f5aa5731f641b88f769dc7069c08c812103063b8a6c3cd871b0a3e5a959cf151a0a062295dc6290ff64aea7b6cf6d25663a3495c8e9b256a0c9c19291530fb245ac2c787c4a5773954810516b8f963bfc85f90b503f641bc3e0868b0f11454e2cb87c49edb1efc16687d925663a347b685910f893db616692b5064a1f2c7b68e98a33b3a6c20892b79e721e2a95cce9b256a4acc8808323064a1f1c95c92b70f7e0b3416487d9233a1f4437786e90f8606c48a9916aa56f4adc3e352b99f3a0fc48ce52b78b021f128b5c3c31d3610641cd916b0f054ad619387a70f661eec3ec82cd0f7e4ad495b87c6a5670c9c95987a70f661eec3ec82cd256a1f1c3df92b78b021f126ffce7b1bfd4ad63e587db23ee20b47b252b3a5661f2c7a587c4a2a73e743748e38a5674acc3ec8327064a3db48a990070f89454e95987d903461f0c2ca87c49edb1f6439a841d105a3db27e4cf390f113db619383250f8a16442c190bf0f8e472c34581fb0f814abe7b287c6a5670b343df92b3255e1f2c28290ef0b0a3db43e387db042e16f43e452af8f8a0b343df92af0b261f0a957d2af0f821f1416687bf0b1e07ec1938fc8a55f1f1495982cd0f7e3a6c193868b255e1f1c8e592b10f86068c2c78efea563164c3df52af859a1efc2c087c4a5674acc9578e9b064e0c94958868b22a645d43e481f3035608ba8a9c41d22a54ac69578327064a4ac43e052b3a55e3a6c1f7832706320c9472684111e721e2434587c1256307ec0d5822ea55f0b343df87cb0b1e1f12956c7db1eda39328f3c7d30d0e479a955c055031d33767858cdd21454aa695483c29d0f3a1c3e352a990aa0f2294dd29b0f814a9e5a991fd1b7d4a8e5ba8e49253a4a8a952c30d0fb9489e64b9226a54749bc9008ba5206d4a8633f8786a48311449204de5816a379294fce49206e2e9494ed0611c8e47ac5b74ddd8cfe377294dd09910323c4a94cc82b0aa54a5e1858307227236b46cc52958f921d7486a4e69873639a2949c7d9059a439a742c7d30bb63a12948d2730fb14a3e8db91e4a51b324c6cc528b850a0b24196522fa45e1f626fecd8b1b1e3e42805c7d905a2402a6faca0f142228148a18e1e9d831a2c3c34e159c2a1eac3ed4cbf8f8213fc65f4da78f7e41cc75390a6a4d31efc74090a69b1b3a6c39990b6a20b1a2c3e04cbf8d1642ba944cfe918554a1e71b925ea3e747cc81b4ea98e061c2c37e87090e1e49fc75484530ed61de43e987c510da164c2bf87bf0f8e4a1c7ce837106de0d9c3e89289197e3fcc1058201220a1f6c3e487a704fa0b340828ff9065e487c17287c120e6430479390a71bd21ef474084831f2e434c2ef8ff70e921a94871913f1b1a0f1c0da909c997f06ac75485d10f8a49fc2c987bf08a6041485f52898e161f4c13e927f0f8a15fc3e38ea90b261efc16287030e161c3c3aa87d308a64a243d387db20da335466b8cd1041617443bc8c7d197e0f1c93490bf075e0ec40808da701de3f5490587dd214a008c3de4cbf8e1e1c2c93f87c50afe1f1c75485930f7e0b143aa87d308a64a243d387db20da334466a8c7d2126335c10583db250e0dc443681b5034206cc1df90f3197e3f548528ec11d0237d2944c27d05de3fe2943c7030e161c3c75487d308a609f40d583c2a31708fc3de522f86de48ba93eca210a7a287a81bcba7206e31fc93e5225a44a2cf2754c1ab1d5136be6698f0a9d531f643da87a30fb649fc75481050b3a1efa754c7d91eca16243e3519b8f7e1f1c0828f64a4ff1c0c38787c324fe389c3ec919b0f461ed43ed87d90f8606bc7548f65020a1efc2cb87c4a44b17cc59d4ea98f8e160c3e2519b88ae466a6fbc6550cc2366a8cdd19b0f861c0c93f870f1c4e1f146fb81050f7d466e381927f0e1e1f0c0d786fd0e12466c71387d91d521f6c39e92850f8a399c91291049d53466c3e18703035e49fc38783c306d63aa471387d91d7236bc8c587450f8e082c85f85910f89466e3e18703035e49fc38783c306d63e7438587d323361f4475492871c4e1f6438490d7250a402433486590cca21ac833832d065e1efc8d282e50f124a2421390bf1bfa1f12944c7db227e1d6c8728d9b061636b494152878e061c3c3e1927f1c4e1f6439987c4a50b3fcc2e290bea5073664752928185de0cb293fc70b04fa1f4a8acc869214147ee8fd91590f7949f65fb90309baf13fc85f517f93de45fc4f651898fb61d748c84d0b8a46148480a90d8a01b00a48064cf98f8e1f0c67b8cf91a160edc86d9189077245fc6eb8142a4f7107474d8788a4f340243348c8aa28f29c453991470ada1f228ced19d0fb1389e0d784531c4d49de7c290972126377c7cb85e30f79365e6c48d971ed549d610587a70fb549ce1b890e6a4e32fdc6e68bf51fd149be6188ec51c39430e3738737218549b659e85f1167549ae1638e289e8b3d144f65269a176207485f4fc7897a3f1a932d2651e59499e26784d51ebd49961798f7a9f8f)))) (q (q (ReplayFast.packedGroup 6 0x497c565903318a61f140bf8ee9247e174c3d187a70fb22fcc8f987bf059a42fc7b7811f1e4e1f0c86191a10afe1f1a8d0c18302fe1f6490e8b531fb21f148a38a8b030a28e40bc8a1f1c62440c4da8dd324b637544fe8a1914623fac5418a9b1fde2c0c825811f140a284c516903514fe2a5c823905120562cd48858127023a45147b281cd1c362a948d04f6f8fb21f1477487bd257e12cc3e18eef248e0dc48ef92691916072c3e351f38fa63a4c93987c4a34330c46248fe11c3a060c0bf87d9243a2d4c9008fd90f8a451c0c28a3902f2287c5458b7f0fa6049c08f87c3140a468450989f7145a283c81a8a2914fe38f454b8a7b1db22a4c81e905d1b8a415c5998dc1169a2cc45b08b49221a37ac5ae913116f2366c71d926d168647ca939c8651dd2164c26487c3023e3bba91fc69503e61f243e2817f1dd248fc8d5927310ca3dbc08f87bd08d63bba7b7c7c50b261f0a939ce9b0fb2115c7da87bf059a4af493987c31bba4afc79381cb0b9e42fa7dec7d30d2a3a4c7da87c50f9613e43d48fbd0e021e0c3998e9b1ede188c74287bd023e16343e14f6f8f7e1f6416687cb0f8a05fc3e8858d0afa1f0c3e3803706f2429c7e9d0b9039e3b92924c3db25793ef63e58fbd0b221f127dec7cb1d2613e43df87d31f6a1f147de92b90b1a1f0a95cc7d9059a114434a87c502fe060c774811f202e1ef484f848525713ef674987cb09f21efc3ec82cd08a23a6c7de92730f853ef63e2858d0f953a4e3e287d31d261f2c7de87c903ee1a548b587bd023e16343e151f398621f64624921d1fc22d4c8f98e1c9f7b3a4c3e58fbd0fb61f140bf81831dd21f4c924811f023204843de84b31fa645ac0ff80cf01a21d743d48d791ede36cc7a58f0b0fa2420c7774fd38d2a1f4a924ce930f8a49243e151c9a23638bc71b925f0f8e2a948f68ed920c640f47158dc51c6637d45998a29168e38f45ae8a7b16f22a4c71d905d239240da749cfbd0fb63a4c5f98185147205e450f87c502fe060c77487d303fa07ec0f987c90d2a45ac3de8127023e04747e992318f4648fa7e9c7d30fb61a543e4875d1af245146188a050f861f148b587bd23e22b2c6299033136e2a2c3ec8c4908aa392c70d8fe1243a38743e88b532402430c7e987a9228e374c92d8dd5142e28c47f58a831536263488d8e2f1c6e497c4fe8a13145a40d453f8a97208e414471891031fde3f6481f8b0320562cd4885845516fe1f4c2c9857f0f7e256c3e38aa5020a0b348f691a11db242fc793906313ee40f40e58e2b141e371495e8e1f14522ccc3c28ecf1c7a2d347f88a7b16c22a5482d90591bd6415c8278ed516622d24886923116d62da459e8b3b0c1a180c2f88ebc9fa711543e1869522d61ef43ed87c9235616342c9857f0f7e1f1c08282cd217e4af40e58f269af31c043d28786a56b1f6422a92929f7b1f140bf87d31f7a07ec34a916b0f7a047c3e192518b1a164c2bf919a9f7b1f4c3e58fbd087a49426b2d08b1aca42226eec57f0f8d4af63998e9b202149463e2858d0b221f0c3ec8ee386e23b8a7dec7cb0f8a1a5438087b921a21f0c08f87bd22d607fc06780d10f061ccc74d8f6f0fb23d2c785843902a2439a95fc7bd096611bc7774e939d261f1495f87c30fa61a240bf81830f761ecc3db87a70f961f643ed81fb087645ac3de8fbd078e0ca47b2857f0f8d3a4e95f87c31d261f4c34487c524a2189495e90d10d8e07ec0f991010e0245ac3e487bd1bba37b46cd92b50fb6195c3e88d790f7e00ac7e9831d1e15494695f87c31d261f4c9288d9b0f8a35f40fe858d0f9535f63e28d7d0f921d8c26a86891d821e24867860d0af213d26bec7c503e616343e552518fa61a243e2817f0306356495a87d1243a16543ec521d88a2487295fce930fa61a243e2817f0306047c08c81210f7a45ac95f81ff03ee033c06881fb0f921f2c26a8ff70f7649446d987d1256b188478c86c69b671f2c6d987db247e163c8de87d8a4a31f4c34486250e021b1c92886571f321f42749c7d30d121f140bf81831cde1f6c74992b50fa24af46be87c3023e046409087bd22d607ec3e587bb1b661c0483d87830fb23a6c21c8379058e439a6d9c3751d720a141e44d7d8fb64af434487c51af21f143448fbf0b1a1f2a7dfc7c502fe060c21f81fb215a45ac7df4d798fb61c043db907b0f0e1f6479c843921a23c6c2bf87c6a1a316343e552bf8966121427a52b58fa61a243e292b503fa07fc3e5916b0f7a047c2c687c2a56b39bc3ed92b50fa6188434487c502fe060c77492bf0f7a12cc2ed9251090a3bbc38090d108de35e43e18d9b1e3204640908d691d7210f485690c4a57f39bc3ed92b50fa61f140bf8183024e047c08e8fbd0d664afa861c7070bb2430a951cb4716862d745ac8b7925454afe73787db087a1f0c95f86211d2639bc3ed90ad078e0f2c6be8d9b1e3236cc6b492b106460ca4783908d005a0d7c2398d9d1af643242038f3a9af71f6c1ed857f0f8d35f63e187db0d1235f46bd87890e661f641af8d9d229e0f6c2bf87c6a29f1f6c864914f081215d475b4e938d3a3a4a95fce6f0fb61a2438087b720f63b043ec8f391af610dc6cd86a121920f6c2bf87c6a57b1a243e281fd03fe1f2c8b587bd023e16343e1516b8966454e24290aea56b1f4c95a843d1f3a1f140bf81831dd2) (q (ReplayFast.packedGroup 6 0x4b8677487c3035e39f296fc7c5020a16542c185910f861f1c0d78f64a5bb17b46cf52dba32a425a96cc28d1c4d4b068398ce325814b5e3e390731d0d364e3c18d930f114b563c488770f154b4e688818919fe3c52968ce8108ee1efa967c47321114b365a1906116be2dca965cf9d0e9e439a76fc1a7074a0f2a804d0091dbd4b263dd8782a58f1f641688e10a58b0fbc0e590c0a01b40343df52c38f821a2488a4cbf997e1efa960c4051e41453e32e9004a23b1f2c0d5911c9dc3377c2458ee0a46b1f0486992351fed432674892349af71f1c75988351df53c1e8b587bca0f709cc3ee528da2260e6465550ad873242b2671ccef19c64a326bec277065939de3e1802f1ced3af63df82cd201932fe0148f0a9d2b469417b82fb1d2a1f4a91dc4b3094e48ec3de516f9bbe016402a87c122de32fa841c4390fb536f65528dd313f637545098a331fd62a0c54d8ed120a238b48819029205636f459a911b1c5e4a1c4fb8a0f145e40d453f8a971db240f46e28b33169a441c8318e2b1c3e3a7471e8a7b1526417482b8dc116622d245b18deb239136ce3dd86870f0d46862589234a12b0b0484a5115891642ba708c7d906f2322a699c7bf006e429268dc7d31a36349c6994ca38846328c708821b222a0872788c1ab1e2147ce3ed8e8910fa438a924c7c3035e41aa714c68324953cbe74890ae9fa739640c94e619cc20bec8574f5396aa47f45a951a7a34e1f2269cc2eb060234e26f1d06f1d6d34de3e487631a6d45263ec87c306e242dc0e490da9a733dec6cc87c9016a469e3ae85b51d6d37d62da91889edf1f0c235846d0fa239de1bc90d89943328473b87be99cb339415d90109f1700dc7c587d0a4e74a5c7b54d7587fe10146ba4f8b9d0200a47c58f96a40300a492fcf8b203d3a9e0d7911ca3eb10d48fa4cdda14633749464f679ece3a9a7d9c7c10d32492a67ccdb719f13fa67f48fb29b9b3fa46e64dd59baa286292dcdd5142d374e6e9925aa57306ec84f4ca181f61f0428081070f9539de2838e770f95473e8e787c09a8b3fcc6a24fcf9f9e1f0a64ccc99194148fe014923ea2d745ac3e04dff90f637fa718c5810f89430e28e90c2a38347043e04d159dd23452749cfc31f55459e2b4909e9f6b1f4c7df87cb03561a4422b87c524ae42d43e18fb501fa047c8b587bca3971f2c8e5917522ce42fa7dfcfbf0fa63a4c3e284b902fe3ba47da8e310b1e16342c8857d0b9a3d2c3df87c30fb21f1c08f923f214e4ae42238ee2a5731a443e28739257238de38087829c633efc7da89b51ba6496c6ea87d31d261a443e284b91b62451c5458185147205e450f8e31220605fc0c18ee916fe1f2c58181fd03f607cc629898d0f922b2c39c91f1213e446c43785691c5e1f1c5528e371eca40a492f87db13fa1d748d587a514321e143d387a3186228c437d870717e61f6462484511fd6367c765921d1c9642fc54187d116a6386c54d8fd9240249cc9128fe11da2412c3df895b2212387482891ed059a418c8158f6f1c562cd47938e331bea2d2c0418a15145e2d848c090351bd6469c8e44fbf8fa63a4c34887c5097236c40c28a3902f2287c545817f03063ba45bf89b71f7e2fcc69c87cb160607f40fd81f318a6263478090af22d61f2456587390f7a47c484f811f10de16842b487c3140a1f1c3c285930b2a494437d87070e02185430887bf12b61f6462487db23ae367c618921d16522e848f682cd020a115476587d116a63c9c72590bf244a020c70d82071cfe46047f08275051638747ea91491c42003c6e44d398f8a3ba42c7858d1e961efc3e1811f0f7a48fc8b580cf01a23c2a7dfc6910f8a12e47748fbf0f96163c2c687bf0f86047c3de923f22d6179406780d11e161ce433190709f7f1a443e284b91dd207f40fd81f31e0242bc3e48739213e494c2d087b70f4e1e143ed86151f7e41c432f87d09d271f4c74987c50942356c34a8d390f9215ac2678de3019e3ed49254de39dd2378c3ec87c90d2a1f140bf8f530f8616343e5925108aa1f6c942875d1d6d3d4e3e28ee9023e1ef424290d301a207ec3e5858f1e961efc91f8f0a9a731a543e284a102fe3ba40f981f70f96163c2c685910afa3d2c3df87c30fb21f1c08f923f0f7a12148b590d31f6a34ec69c90a7213e3d4c74d87d106f23f4a7dec1cf21713a4e74987c502fe3ba43e98fb51f7a07f43e584f90f7e16342c8857d1e961f0c3ec87c7023e405c223923f214e3b8e3ec87c31de20dc40e78c8aa54f2d645ad92a716a94abe2da92aca47f3a0401b8eef0fa13ef67498fb50f8a05fc7de87db247e16442c192aea47f48fc7de87db0fb210e477187c302fe3cbc3e287db08723b8c2c687c29e5f1f1492887ca9dc71f4c34a811f1dc61ef4918c7010c463a1291fcfbd0fb63a4c7da87c502fe060c3e987d1247e1f6490e8439058e48c43dc8f650f8e3cbc3e18e290e76405c8ef4f2f82fe1f1492887caa4631f4c0c1817f0fa23ef43ed923f0fb2487438082c708721a543e287831d3648c479792490f8d48c63ec837921cd48fe34a87c50e6648fc38087b10f0548fe0bf8183087a0a141e1837520021f0a7dec7d30d2a1f140bf81831f7a07cc3e4875d1af248fc3e8921d24621f6291fcfbd0fa61a540f987c90eba35e422b8e4b1d263ed44da81fb131a47c488d8e2f1c6e) (ReplayFast.packedGroup 6 0x48ac3ed5375945238f29b9c68523314dc624184f4a0fb41f43e85309a2164c226e0c7c915964c7482b8dc0a6df4144815536da47240da9b5cc311c394da637d87071b3d426684d87fb213148ae3d487a324554cf6715933ca6cf1d8c3c44ce799ce33bc84d5341a6821f129b2c75d0f194a1e74690ee9c5f38bc943507d8c5241f46c590c5a18a216c8465187a30e40da9b1cca121dd4b2638092c8a3cf1f4c38591e6a6c34b243e952e3a53e4b8c6cd535f8e8247ca9aec05325a54d5e20191fea5a71f0c08f802925de4b4c6fd52ef8f8600a49774fbd9f7a429265cc7c31dca208c75653598fa6021c3ec87c306f20b4401b9359033e208c75681cf21724d6c8b98cb904620f541378f3126ae3de29adc3a107263de29acc7d3010e1f0c01b8ee526aa04cc1c99173197208c41378f3126af094c3ee53558f863b9486c81211ef14d4e1b2836d1fa748dc7e953518bda42329a7ce51031d4d366b787a0a6971f4c3809020a6931efc8b18083232d4d1e76e88331df54d160e790a4a23f0f8488f53438f86009c09b8ee4a683115c22887cb0b221f6279bc4530fb14cfe3ec933f1e6e3dea651ccb71a26328a923c7d30946491a8a6c7c30fa2453401b823319494cfe15d82c51ef545363e88037229948ce1739232a6774cec76a533d9c3e4cee8819058a67347c4831525f8f7e32fc92f8f0aa0c3418497a53379c56387a99ac7d906e24a4a999d1b10f7d3ac611e8eb09d273a4c3e44f338ec23cca998c75b0f11333e85b8ccf19154cbe6608f58a65b0e4c1d08d5e9c4328840b58a1ea5c31f4c1c992e09b833b3c6e08ff1260641645a48ed51c41467e8cf9302a6570f8415b8c8aa3131f6c3d39188a4e331fc7f69270a65337049818b49264d38865b193269b931ef46e48e21001a003c3ee53279b862d7c953932596f24c92973d2e70f794c966d5929ea6470dbc3ec53219b6e367282fd05f260149be9378fbaa63f0e6c84252f9a07a37166e292f89cd309f4734531d9442455450f4f8f8fa22d4c7eb8f8ea6371ccc3ec83db1b193e3e5ae8f8ea54b0c3c95252c98d0e4b2271ece3d26094c2e6e28dc125f24c2a98cc7a90eba4b5298bc93f09822502956ccef19e64ab298ac3db19154c4e012815e993302c464c53119b824c0a987ce59261a04747c4530d9cb236741c7818ca6174c0c81b513ba27625ca984ce9d1c7a4c14549905d2086371497c903726063704983d05720aa2b2c82c8f4f22073b3c7f84dbd835638e27ecc3db1b1948ae3ec84530f9549ae93587d8a28f1f641638e109d8b1d8c33f8784a53b370c5af92a716e64a745b792f520be31fc9808bf71fda2fd47f48ec525114a46948914724563f646de52a79fb24a9a943d22b250d47268a3922b1fb24a448e4504da28e48ac7ec904ca0a7451c91590529daf451c9158ed69fcf48ac7f34dd1a4563742715d22b1c5540fe7ec903e9b7f3f646df4e23a522388a6e1cfd91b85443e948910ea077451c915903aa0973f648254ff1a28e3fc2764cec9228e440a7f1d1471d923f8a982d14714f54c0e7ec8b30a6034a445d14dd59baa28c26e9cdd313f94bfe6ea8a32a5fb451c53f52fba28e2a0a97ccfd916654bde7ec8b34a5eb4a445d252f3a5222e9a978cdd313f54b8e93691c6a27725d489d92e2a4cb499478952ef823e4362966ce590f9136ce3808db2a21b160c3e25037a5222d345a48b6316ee38ec6d59037221a2e947a992cca5db0dc40d7845307953a9e1ed8e029b4b03d46d24f459e8a27ba7c7cb4316b24a7e948929ea4b701640c65263851a4694931529f96ea4a7a716c7c10916434a8fdc13b0a521f0a974c5c725d13b266ea8ec923f61f24716927d147147ee6ea8f4f1d9137566e98dd513f647ec3e3925b228628128fdcdd31baa27ec92d8f9f140d451e8a387c49fb33f643e891fb1f1e1f4a764ca311d91346686c8e8f23c13a0e138827f0fb9329e0c4818d194e34826e9cdd3245726dc65089b49f1f3e3c91587bc9e230154788526fa4de3f827d4c695231a47ba95fc7bd0a364afa7b5c7c90aca3fdc75b52e79c4200446e452e389ba1f228fecb4d16c22d8c5a991fd168d37c67af90c91b35341e1d08e589a4b06346929236a3c71cdc29291e2a48f176c86352e1a12e349c0c7518b8bc6462a67bc13b1b7144563e08695222933f667e8cf71c363f848a28e1ca5232e841468b9ea5bf1f1436186b925be1f6c94892e10fb20b3492352e18b22165c972917aa48f1f1492387c325224b7c3ed86c30d724b9492b524788aa4a4496f87db0f8a1ac436186b9020a0dc492387d1050e4b8401b8f031a0e18946f887d30f7a08c4971909f10de1f1c973871f03464a147b592e520de3ea2973c1050f1a1e0c9738e830eba41bc19b87c921664ae42c792c1214d341e96c81af1cf6341c1e2878325ce3464753858d1949491e1b886c30d7218a492392d91cf61e0a948d2df0f8a1ac436181051d361ccc3ec8455059a4a443e1858d0afe1f1c95e8e6325d642fc41690b2a5d73fcc8378e88a5d33fcc85f52e78f1a1e0c3ae81f50f914b960fe81f323561f22971cde9095a3e62970c86d25c13ea6859822f0b1a4962923c6210c521f4c0d79086a5bf4b7c3e286c30d720a340d587d9059a110c08292510f864a4492383711eee322c7d490bf083a10843c18e7b079d))) (q (q (ReplayFast.packedGroup 6 0x41c474d92cb257a439c7948e6306da49a497a81c5237d41c63e887010fa639ec02c92fd215640746f487bf00f201dc3de91a30f8a33742be87c724be3c3c1668cf11eaa336c1998ceb1e62462c91987db19da0c1c1968db50b1a1be43dc907120363e7437092931f5e403c6848e6325ea3f563e492b9237d406e3ed87bf059a1c043e986f91cf61f143e88cdd23c61ee48628f2924d235bc97a87c920363f548f48823224535be6b78d8f193d336e38087d30f7213fc363830719b5327e6cd90ffa01e367c2b7909ea18b43143e84cf18f7e407497e90ab0f8a1f4466e857d0f8e497c787858d059a01e48d187010fa6016473d8f7b017202c467887c91e62425c8c5827104fe3d647ea8f9d0e3a3ebc98a8e631e093f5613f82710f7e0b34794901f24d232e47ea836506da067c895925aa5bb4b746cd51a38e020bdc3e94cdd8b1a1f0a92fc7bf057602241f090a719163fee0a981511ca940763e887c5203a16343e1501d8f7e4bf480e8ffb00b21f4c31182cd2596497a7fdd01d1d363fec66e81a70f7e4bf485580df1e260b348d18ebd252643fc8608f0b25961ef41b2836d02a2327c80f92230326462c641912b212a3a0c6718336a03b3fec66e87bf25fa42ac3dc87c5203a01640258053009e42043e987bd0c46488c166909921fe4304196833324be32646498ce719763e743ee92931f5e46741e983d50afa3ddc3e387db258a0f7c0e2931922563eaa80ecffb19ba069c3df92fd21561ee43e280df1e260b348d18ebd21fe430478590170f7a327c01991e3244640747748121023205448ef909f24324a4c7d78f770f8e467473187db258a0f7c0e28d9d1b2a484c77e9220a03b4bf416687c50312064c80e83930742320c3c191ef04e23a0c7d38cb102c24c048f090d121b53fee3df92fd21563fec74d8ce5059a46dc86092cb24be1f4c8dd8c9325ad3fee3dc8ffa99bb069c3df92fd21561f1473d8e550e021bfc0908119023e1f4c3de805924b64b5c6418cdd1e2612cc16690ff21823c2c64f815125263ebc74d91df0f8e4b141ef81c5242a44ac6938c979d06425a66ec1210f8a33a41808cdd02a2051c90c91bb1ef637946498c970f923b0c72890f121d615943ae8d7b0fb54e0e3e29017213d36563e285690f92406474983d51cb142ae2c887c49f1b4984957508b8fa61f443df90090f8a32fc78587bd25a2488c2ed8f132116377c7c690ab1b16365287fd0ff0f7d479616691e4a7031a3c8d052599f861f2297ec7c50fb24bf43e581fb24b14bf63e285910fb14bee10a87da9f9b3f3484c5259a00e165492c52f7a34a106c3c1508180a61ef46ef8f69210136566ca900ea26b069c89a4fdd85ee1f4c3dc87011fb9456e8ad8e1a9c971f448fe8deb16a62d2481b8b5d1fb62de47c74ce18fb20acc6458ce1066546fe3e483df07c239648df4df19b3612a46f85309a0564c22946c1a7251949be9378e4a99fb33f47254fbb9f76392a70dce1b1c953ae61e28eb907854bd63ae85b51d113ae61ca8eb8a5af0bdc02c80dea4471f4c34a8e84a18f4a5c1994caba22632aa855d0ab218d32d686d90d9196a488a990d32122a93f065ad8b751c89392e725922b1f8135d651692fe99b327dc6e94ce799ce338c66c8d989b871d843c2533b8ec61e12722cfe51c8943e687c87d2a2b3345c1ef914b22b21f1a672c7bf19ca1f626e8cdd12676370a9bcd3791df544a68948d7525ad4a9e6e192a6a0fb1f44370907ca4df49bc3ed52f3940a1f0c5148e9d26fa3d1499b5303a28a367468c8e1c9a371f4c68d83930319390e27f90eea603068c07b822ea29b02bc1098f209ddb39c43e882d11dda0e348a650ff804e3c2a722ce471c462fdc81c8e35a0be38d47224dcf9b9e43fa96fd2df0d8d40c675c90311b3946be79691af253540c61b083c49f1339647c44cd999b24302711ce232061443e88790309c8b39149804dd59baa390a97fd2ff1c853fae6ea8fea9c3f4bfc7f54dd39ba62852719cdd314254bc69788a129c5738ac7194dd19ba2387a827d04f2605392672492f29c8f391c97a4dc79b8e4bda721ce4325f53fae7f592fa9c83390497e5035a06a4bf2864c7c11bca426a67cccf519f14b0696087c89fb310ec7ec4d539aa643227e8cca11fa14dfe2c087c4a6574cac3ec4ca399c2328a98ad3150fb136f63808dbca5d7082c97551a18cce46828d8c58d0f9547d68fa87ca9edf11a47b75347a68e1f1a84cd0990f81478e37f91e2a5d348ac97452cb9d364b2a6ffd22b1bfd383e74d8e0e9d4b1efc75291b09c6f1a5471b537d944205dc50f537b99aa3d329baca93141e4dd269ccd7323e54c165b091fd16a938fe71f9304a38301648e08d391e25352e3e4875d252a385c6a59368a5431d6c950536d9d96367c9b68e1c9c7738ec979502ba0564bda8f5cff1263a3b3a6a5cd431a95497602c8189074249727e7c189073e4972992cb59264945668ac87be9a3346cc81b4e8f9d1e34648f08fcea42b1f1c7bc92151b3936ae2608d9aa05b24fc4a09317097a366a694d3371d9d3e4e7c98d2920594dbe9b792f6a3b302248ec4da79d3e4d929a4d1970f7e00dc9a480731b4d4dce32f93729bd737ac6d591eb16ed461e3e98b81230d4de67e390a0a5c740cc97153779bbe3d327dec80d1f79465e3df8cc7199201e48cb522b8882) (ReplayFast.packedGroup 6 0x1f0c2c787bf006e46dc6994fc39cc646229a2cf7b03c207948ec52fd906643da960c451258147668ec87c6a5831f142c7858d0b2215f43df87c30f8e0dc49608ee90a421ef401480771d5a4bf49a28c8aa5fb3d2c3e252c18f8a163c3df80f90f8a16343e187b90e064b041b8857d0f8e163c3df859125fa3f0c94c8de900e601dc03c87bd1e26439c6459315233a4bdc73183e10fb63c3c6f791e70fa200dc85381c5039640647ab92f50d3e369a8f3cc8b07c21f149b991e700b2477485491cf1f1937be8ce8def0d160f449b28fd49e273d2c3e252999f861f142c687c30f721c0c96083710b1e164497e91bd0fa24a6480690e70f7a4bdc8f380591e26470c7b4901709fe4dc294ccf4b0f893f0e3e2858d0f860dc42c787bf0b223a6c94952c18f8a16343e1858f0f7e164497e87030ab61ee47a580f9201a40243de8e9b233a4bdc290833306e233847d78f771cc64b046f48f0f246633bc84f87c91f86432c94c8ddf09064a3a960c7db1cc61f142c687c30b1e40343de85210e061ee48ce857d0f8e1efc97e855b237a430496287d1038a478c96091c50aa64a647d5853920394b0674d87030f723d749b283d325814a3e9478f0f24c94a3e17380bb215140261b89292a3474bbc3df52fda5fa3d2c3e252b788264ada97ec7c525fa16443ec52fd8f8a4bf42c687c2a5fb11443dc870306e21f1485581ff03ee1e2c3e4875d0afa1f6c3e38591262946e68938cb8a1573a6c39990e699bb1f1466e858d0f85337666e90ab23724bf266ec7c525fa33741b891a2a4b71f1402c83932426496c3e48e5124c215a494a51a38f8a15f43e292fd0f7e468c80487d1251e4b446f4807719ba42ac873858d1d36322c92f80790f721f1c1f08cdb19963c3a66dc7c519ba4c543ed87b921ce467474d8de90f1a1e0c3ae81a719b5497e3e28cdd25fa0dc43e2925f0afa1f1a92fc7c523461f443df9009251e4b446f480770f7a478c37c92fd19ba42ac8738e9b1916398c38087d300b239ec039925f262a0f7c78791bb0fb6353466e87bf201243fc89391b724d1353678287c90e021f4c02c8e7b034e395492d816902424c3287fcdb50f7a3bf4389851721fe427c78c8d4d06663fd467585e31e614b463e887bf2346402485587c525fa4b447ce86ed0dca1b843e18ffb259632fc2be87c6997f1efc80487c31916398c3dc87c521ce4bdc8ce8cbf0f7a48648609315039e0f7c0e581c5034e1f6c86d8ee9246e36ec6cf8d95213e4e0c8e08f131bbe05ec9238fab1ac64bd2968c7c50b1a1f142be87c30f7e468c80492fd21561f1c968837121cd4b463df91a320124bf43e187d10f8a32fc3de91e31ff642ac1b887b9233a1f0c0d387bf2012430464593151cc6073c0e581c507be1f6c86d92371dd24b4478291ff0f914b461ef87bf201243040e281cb1d361ee43e292f7233a02243e88cbf0f7a478c78592d11dfa36549c191c10fa6422c2ed8d649ff71f147fd857d0f8d3fee85587bf234640247858ffb1916398c38087d300b248648738e7b006643043e2931501061f6c8dd80df238632143e491a70ad2407677e8f04990b1f4c02c80bb190a067c0b1925aa3474bf48d190ab0f8a46e42c687c2a3731efc16887c5258e0de401b90a7236f16342be8cb9039e1f1a8d1c7bf25fa1f448d1828d0c5246dc8dc51a38f7e4bf416691a31d364bf43e28cdd21560dc48735233a4660b9c3ed8333060e4bd28d1d1a30f7e4bf43e287d1203a337485587b924ba47947ce86ed0dc233cc166807700f237a43e2857d19974bf4873919d234a1ef43e38ccb065a0ccc65d8cef060a33b47aa8ddf00b2012c02787d31eb232e40138f8b0fba3ba40cf90da99db4bf4873919d1996487c9114ccba34a332c3e2868b20424dcc72b91dd1ef63e3667787c91f1a33c2679c0770f7a01e43dc82cd0f8a1e343c18de921ce322c1e88cf30afa1f1a679cf390f8a4c543ed875d0eb21f248df900f257147963df92fd059a47943df901d00ee1ef403c925d23461f143e88cdd1bd216342be87c719e64694199830519de0cb465d81a725fa33b47aa80590096013c3e98f5924023bc2676d21f244533ce3e28cdd0afa1f1c66591a50f7e4bf4855868b20424dcc72b91dd1ef633cc67787c91f1a0dc4678c7c919164c5473187db231215ac8d351e58f7e407492e91a30f8a1f4466e90ab0f724bf416680791bd2069c3e2878305da1e3479c92fd0afa1f1c8f28333246633bc3ed875d0f92336c1b2836d1cb243dc41990ca99b71f248738c8b08320f441ef8e5b237e3ba495c51e58f8a15f43e387830f1a40841b892cda1ce322c98a841907a20f7c3ed818d0eba4b3292ec7bf25fa1f1480e90ab1e1e0aec92e8f9d19160f842be87c6a4bb1efc97e901d1e1e1f143e88cdd00f242ac0d3857d0f7e0aec3e383e120e6322c85383652402053c0a887d324ba3bea8d1c7bf0fa24bf48d191e525fa42ac3e8901d1bd21efc039807900ee1ef48d187010fa6016473d87c519ba1ee41668cdb0efa1dcc2c6857d19e21f1c7aa8e5724be1a0c8f7869306663c3c183830319d633b4798918b20363e7438e8faf1cc63f7a838c4ff0d8d336e97e87bf2156407416687d100f2468c38087d300b239ec3e28cdd0f7215f43e3925f1e1e33c47aa8cdb065a0ccc919830719d633b43ed8f312316)) (q (ReplayFast.packedGroup 6 0x40843e481f71ee64d2c08c88230b223a6c7a58fad261940867b987c50b1a1f0c804811f0f7a3ba48108f571d3e38342da93410b1e1efc2c88f771f863eba706c7c50b221f643ed84371eee1f129a5c62900b24d2a810d2c10f8a16343e1857d0f8e4024090811f0f7a478c8108e9b1ee6383441185910fb21ee49b385b50eba36cc3e9911f1e663d2c85c8fad1f2a48dc3908efd24b607ec8774f3388721f6288fc7b91ee61f142c88e9b20424d9c3ae8787223e1f6442586af1e65447e21b87d8a6cf1f142c887d9086e1f6a810c7c50b1e1efc2c88e9b252538367b987c51c1a01643e987010c4a4b248108e9b26ce1f42706c7c525823dcc2c687c32012208c27f8ca1024215f43e385910fb2163c3df8e0d0f9207dc88f92c90fa63cb490983e101123de49a3511f8f8a15f43e3858f0f7e3dcc27f8e0d0f9232840fb85910fb23a6c88f928e9c1b4d047064f2d83ee3cb2706c7c50afa1f1c7b985c30b221ee4706907d0eba4aec35d91aaa5773a6c3918fc4a0fb1f147bb87da9c1b1f142be87c71ee61ee4706875d1bda1e2c356931b20fa3632706c7c51eee1f6a804c7c50b221f642c687c306e240243e285910fb216343e1858f0f7e1ee470692bb1cfa0b447de8e8d0346215c87b90eea5774b0470687c50afa1f1c2c887d90b1a1f0c7b987d1034e4aea87bcf7103fe1f142be87c70b221f642c787bf191643ec1ef83e124c210441e887c91cb24cfc87b52bba04a436c95d8fdc9c1b1f142be87c70b221f642c687c30b1e1efc7b98e0d1cfa0b4401b81a5033e32e47de8e9b25921f4c02c935b232e0bac180934920e620348524fbd8f8a16343e1858f0f7e00dc65c85910fb20b442be87c71f7a3c4a8cbc7d90f7e0b443e19197101a03b49ac8d32a32f1efc01b919722e6429a706d0090f8a15f43e3858d0f863dcc9608e0d25921f4c02c8dcf034e473a913cf710fb249842da8c8b199e489c95692169b9f4d043e2858d0f86069c80487c51ee638343e8858d0b1e1efc96092ef0f7a478c96487d30afa1f1c2c887d9204a07dc3e487b91b9e4d743ae91e71caa4c547ca8c8a9cab3d2c3e2535d8f8a3ddc3ed4dcf8f8a16443ec858f0f7e49847d74e0d8fa238343e2858f0f7e03e46e787c50afa1f1c2c787bf0b221f6474d911f1ee616343e192c10f72069c314935d1caa4aec8e787bd0fa6488c841928f0f91373e74d87c50b22163c94987be9c1b3a6c3e285910fb23dcc3dc81fb03ee1f247068dcf215642e4731885924c23c143ed90ef0e4237b435592f49c1b1f140fb87c90b221f647b987b91c1a420c3e987c50b1a1f0c0d38e0d258207dc3e487fb0f8a15d439b8f730fa218a42be87c70b1e1efc2c687b925de4cb43de818f203e17046c587db0eba4a548aa86e11bfa43126c5c7c50b2210e43ec501f83ee1f240fd87c50b221f643dc90ef0b6a10e43ed50838e021a1c6f690829c1b1f1474d85910b1e4a4c3df5009a012328496087c50b1e4d0466e51cfa65a0622796cf2d239d40263e2858d0f86069c8045117a22e38329b3cca10b221f641638f129e6742e483ece6325e940267b986c1268240228b3d00f22cd40263e2858d0b221f643e1837125821fec3e287b91ee616342c8858f0f7e15f43e38ca10b92170c27f900903fe4b243e9907d1cf6063c3ec8e7d03ee1f243e192ef21b643649a187bd02663ccc2b5856926cd3cce3e28f730dfe39ec0fb87c903fe170c3dc8f3309464d9c2a092951eee1f6a799c7c51ee61f4474f858d0f86449c0ff92c90fa61ee40fb87c91e6618a43fd84ff194215f43e385910fb2163c3df909f0a2e403c9b386e11aba36b480f908d0bc6362c6b78f0507b64c5466782bb013e46ec6cc9099016241e283ec1f70f9207fc79987d91cfa1f443fd87c30f8a0dc43c1878b25de436499691a50eba1ef40c787db23c641f41ed93151b3e455466782bb013e15a48788de5213140267b987c50b1a163c3df85910fb239f43e88629258207dc3e487fb0b8617242be87c70f861ee474d87370af215d48048d4b1cf61c043b6818f1d421f4a6a5c7c50e6e1f0c3df81f70fb239f43e481ff0ff60dc497790d90f7a449c83e8d4b0fa64cb40c79155252a10dc3ed4d4b9a9610e43ed4ea1a1aa44dc8aa817706da3a8437093552316407a804c7c51d3616342c787bf0b221f6480487c2a6cf3ccc3e8862923c64d9c74f8d9f1b261b848624e9f89764dca9b3c6b726ce3c626c9cd930bda3a7a6c9c7891b261d8c96e4f2d80f20c0494d4d0783ee016490992371a0d3e260c483951f11473e8e78f7b00e63cb2666c11d024e36728cec3790fa13dce3e28f730f8a46742c887d8a33b1f147a5919c9fbb07fc0c4839f1e2946763e2858d0f8611448ce83711eed467696087c50b1e114466e81ff0f7e46743ed8fdd2632487c3e94fdd88a21f148ce87db0eba3f7419985b52582163c66e81f70afa1f1c3df85910f723a6c39c8575257a33348d38e6324663a2478786a522723fdc7e64da78f7e0c1c1858f0f2665479e02c87c51a0e4cb48ea818e9bdf05348f08173031d39de3e1811f1ced341e0fb8d06a5ef07dc02580b701bd341e02c81931a0e06228ced2c10f9207dc3e2858f0b221efc3ec80f908a23372789c5910fb216343e1858f0f7e0de401b90b9236e429a960c7c5258216443ec52998b1a) (ReplayFast.packedGroup 6 0xf7c6d350398f860dc40d393549a5349ac3e84e5ba46e396a781c7d1057a09dc1188f029c472dcc76790611fe2388c82c8bf71daa34a481c51fd9d9638748fe8b4916ba2de46f5936d238e4a7a887cfeb1fc640a48258a9b1da24144815910b223638bc66c8a2d206a2a5c76c903d1b8a2d345b08deb13ee2dfc3e989590f7e2d1c5ae8b791c764a7c8878b5917ee2d0c63f931120c2415c5b9905d22622a4c8168e3d20c628a499b8a10a5831f142c787bf01f21f142c687c3034e1f14960858f0b1a16442be87c70fb23a542228e970f8640343de837121ce107420c83d120123e2c84387d29f171f0c80b84851f1540263e285910fb215f43e392c10b1a1f0c1b88e95088a3a5c64583e10b1e1efc8048fbd204640343de90e708320f448ab933f083610741e991bd1bd23d546ef8f8b1e5a1f4a7c5c7c3034e1f643e183710f7e3b8c7c58ee9202a32aa8abc7d90f860dc46458e631eea1eec3e4875d1e0a455c3e981a70fb21f0c1b88c8b1cc63dd478287bb1ce239cc7768717201e3a7c7ab8df4a2af1a1c3c68707034e44fc1e551bd8fb21f1c64583e10f7e46f48ab909b21921f443e492271d3e33c274bcf4b0f893a563e2858d0f86069c3e2858d0b221f6496087c306e240243dd8fbd1d2a3a5c98f87d29d2b40243dd87c50afa163c3df85910fb23ef48118e951cae07dc2c687c306e24d843e392d5058a01e47b490c10f123ce476d81f70f860dc41ef81cb038a073c7cd921ea5ab3a540fb87c50b221f642c687c306e215f43e3858f0f7e4b54683805919f60f7c09c9355268e025c044808323b54b563e290090b1a163c3df85910fb21f0c1b88fbd0f7615f48118e951cae1f1c3e992d51e724d1476d81f70f860f847bd91bf0242436c0e181c91e413b6e3ec845119154d167a587c49caf07dc8d58f691cae01e49a24e958f8a16342c887d925821f0c1b890231f7a1f2498c87d320121eec3ae878b1cf64212811c7c50b1a1f0c2c887d90fb610dc1b88f769f7b1f142c8858f0f7e1f642c687c306e23a6c81051c7a44a471a810c7d908a24a4a908c437263541ee144907a9a17342c3e14f2d80b23cb290fd21f03ee4842694d05f254e2dba90fd237243d4bf61e58d131cf1369e91b8d5e9cf306240c68e79246d41fe168907ea6c339ec1cd839926c14c3e093930e99c3398c2b585651c0e462298dc7330fb20dc498d50098f8a40242c887d8a013402422587c519c21ea43ed858d0f860dc47bb4ce1a0120bec22587c50b1e16342c8857d1e961efc3e187c701f20dc499a8f7719c20ccc7d783d308220f4420e87db1cc6369c97a87c9267e46fe3e483df237e396497e50098f8a402422885910fb1338e67190c0a0131f148048d290f860dc42c887d89a5316343e2505ba0ba416c5528ff11f3e34a2804c7c5201216443ec5009a0121ed43d487db0f8a40841668f750afa1f1a810c7c50b1e1efa99ecfeb15363b448288e33145a40d454b8ed9207a371c7649029207e37145a691071c56283c5148e3d1526417482b9311169240dc5b1932724723b548bf933ca43f07dc7c45009a01203e490f87d3059a40843e28fbd20463a5476d92f70f86163c2c8857d1d7a1f1c3de85210912069c3e18c8b0f923b8c7c58de9253643040e7818721b53b8e77190a6a02b1f0c7748521202a41aa97bc58d0f89408e3e292c1201203e490f87d320423ef496a8f39059a1f240fb858f0b1a16442be87c319164a4c3e381a707c24d0c81192f71bd2405c86092c5235e07140e78f9b9f5605ec86d52f78f9207dc16680f9213e4ae497b807300f23e6c7bd9019065a432c1088213051609d48fc502387be1f0c0d387c903ee3ba486d8f8903861f0c0d387c903ee3ba488990231abe0e540c8914d1cbd4bde3e481f7059a03e43e28f0b218231cc042808901063e6c19692f7051609d43ee816304223a4a7dec2cd21561f12804c7c50b1e1efa72fcee90f8a013c0be8e5f07960f0c13a8cb4a0434b043e290211cd21f4c80482cd21564c647bb87daa0131f142c787bea0431f142c687c2a5831f142c887d90b1a1f0c1b887c50b221f642c687c30b1e1efc960902103fe40243e882d11f7a215c9638cdd101a4a62804d2c1204207fc3e2858d0f86402409088230afa1f1c2c887d90b1e1efc7b9934b25921f249a08417082a3eb40c65341a58207fc3e2858f19ba1f142c780f90f7d4b263e28f730b1a1f0c804811f0f7a40849648e9f1dd23d5c9a08f730f8a15f43e385910f723d2c6fa52c9a5823dcc9a587c50b1a1f0c08f87bd23c607fc09088230afa1f1c2c887d90b1e1efc74d85750ee24b2421984170fb6063490487c91f5b05bc72c93551ef20f7c7d6809d268d482608c81210b6a394489b81df241205bc90a52c98f8a3d2c85550218f8a16343e192c12012047c3de88231dd215f43e3858f0f7e16443ec8f730f7240843e882d1006e3ef465c8e9b027204cc96487d300b2341c9ad87c91eae46ec98691ab234a36948cb51bba62a37d43ed868523554c363ec84390fb537d698a8c8b0fb6398c6fa5021a5823dcc9a587c50b1a1f0c80488230afa1f1c2c887d90b1e1efc3dc90210f9207dc98692c90fa6341c909813907be4d549a380330132025c04e808301123da485c91bb0f06037c73d8c84a61b1f142be92c10b1a1f0c3e390090242))))) (q (q (q (ReplayFast.packedGroup 6 0x1f142be87c70b1e1efc2c687c30fb2215c90582cd07a23a6c96087c11d7e03c497e936d0f021c0c38087d324c23a342e08f1f0f7a12cc85790031a2a4b340c4818d213e0fb491b8149225605cc693856d212e3bec0438e82a4c34bf47c587c90f8a163c3df87d9059a489c1e983d110ae16343e1857d0f8e33c48778e571ee2498489487db19223ebc0418eeb029e42929b6c7c50b1a1f0c3ec837126d93ffe68a909e9e3f015478f536da5fa3e2c913841d08361f243e2857d0f8e163c3df858d0f861f6442b920b07a63a6c96087c119e23ddc7d787db1cc6498472b875d23e63c149b68e8d0ab215847ff878d0e4e1c943e991050d26432494b87bd265212cc13b8fa0a5fb3e2c91384190f921f641e888571d361f142c687c30b1e1efc96087c119e20dc47bb8faf0fb6398c930875d1e0a43bc746908707961f4c89f86950e0e1e3275fcf8b244e106420e87c90f8a163c3df87d9059a215c74d858d0f864b043e08cf1202e3afc1b8933f1eee3ebc85787db24c2377c3ae90ef0f1a3a342a592fc9d7f1f143ec858d0f860dc475f4fa18fa21f243e087db0eba3ffc3c687d30d263e8469a8ddf00aa404c7a18f610f793afe75f922708361f243e2858f0f7e1f6416683d310ae3a6c96087c11eee3ebc3ed8e6324c21d748f9878d0d5e1a4c8634ebfa5821f043e2858f0f7e1f64166858d0f86405c7c59227083a1f2442b857d0f8e33c43c087030e0242bc3e98ddf1d7e3ddc7d787db24c2395c74692cc9d7f1f147c592c10f82163c3df87d9059a16343e190170f0242bc6ef8703244e106420e83ed1d7e05440a981889d7f1f147c592c10f82163c3df87d9059a16343e190170f0242bc6ef922710ae107420d87010fa61c0c20c87c90afa1f1c90583d307a233c4853808701060214839912921de3a3475f818d049a05cc8958c969f171f142c687c30fb20dc47c54de18ad2350c84f4f8ba44e106c96087c109fe1f6442b87c50b1e1efc1668ca1066616343e185cd083210743e483d307a23a6c2be87c71eee3ebc3ed8e630eba4bd494b83070d263f2c3c687bd1f1641943e94f8b8e023e2a894c5b52252378495750c98f8a16342c787bf0fb233c47d790c925de4984943536d99e243249b64f518f7e020c7a8520b8fb20d941ef8faea31b1d9c75b4e578b6a1ebc87752278fb2111c91387c50b1e1efc16687d8a44f1f142c687c30fb20dc487351c7a3c63bf2678ccf10f8944963ec82bb224933c62c8858d0fb21f0c1b88cf09f431f0c96987bd23c647547d0818d072648da69ac7c91a7a492c3418d9a9a7b1f2469e8d35238d33c6678858f0f7e164491387d899e316342c7857d0f8e16442e785c50b9617446788e572319471e7fb91c6a31b439c3ec8c8b262a1f6c8c683d31cc61efc96087c12416441434a86930eea1f4c74481051bcf4a5c73a520ba5821f043ec90e719161f0c98a87db231a104420c83d307be3a6c3df912d020a405c8578ddf2416379c0d18e78a4171f043e1901721c2482c93f93650f7a1e34793906f038a463a6f3d0af1bbe439c20c87c31bce068c3de92cd22a61f4a966d0e708321f641e887c3262a1f6c74d8c8b1b4e484c0c692cd0f1a3e5437f91d4a31b3a6c3e187bf035e46348b49156a31b4b043e08695231a47ba72bc59108a61f62678c58f0f7e164416687d8a20b4b0488252278afa1f1c2c885d1059a088411192c10f8242ac98a87db267e4b92739ce731dc948f693d923ca1931ebc7bb87daa2533dc49309128a13700a408f815e9f330b2413b8f989d3f1f1c915902f1f721ed474f527b890a49ea6fac5970f893a7e3e3902f24563ee43e5820b035e42fc3e281050b2e1efa944c5970f7d40be81783710fb140be43a87cb03461f1c43a87cb041648ac85f87c5020a165c3df4e5b83f2396a7dccfb90fb14a8e3e88b53244a4a8a7f4c28505923e62994c335102a0cc28cfca21143e49f429f8a39233d3f2674d84111f91415676a9055265137366e68fe9186240bc9444da99b521f029abd3570f9138a66aa8e289ac337643c58d610f0d36a67fb8da89e5b3dc40e58f2c9ddb1f048699199a3323fda739c1cf214d32ae1729064a0430dc48105307a0ae4c1c5669339266d454e3e0869522a540569be8e2123c13cb68778ca1214d3d561b88e68a4631f4c34a92309af31a546bc51bd8fa61a548574d0b8a32342a769c7c10d063b4a9b9c4b526e54cfe8d2868b0d2a41943e9518fa31e1f228abc455020a08ba8c9cf5b2325334e746828d0e560dc471c4ce384fa0f3a6b4c30f1ad146b686091ad19c5419622890649f331efc7cc803719a545463e0848522a1408e6ef818e9dbf0e3c76f4dc38df6370a8ebc5ed211d45fe8bf91d70f8e450c3e14ea382623a8c3e1534d873649026b4c30d232947be34591a5059a47bc7fc9362a18b45b43de4ce399c60cca6b1cd63218a35a49a64f618fa23d848624fbd8f923fdc6cd876321d5358e6b18d670f41402626784e71ebe4282725d2c10f821ee471b519f9c7a467c7254e43a5821f043dd8e42a60b2d349824ea79d4e1f1a790cf21105243d2984d04b2611403689c8e6f066535b66b18d6d214138262b287c70416382274bc0a119153a563e1839f0722369a896c7d9057644b275fc55d1d7e1f0a8e3c56b21993afe7bc92371d7d4db62ad90ee9b4f) (q (ReplayFast.packedGroup 6 0x9dc1188f4c9c871f142c787bf0fb20b34913857d0f8e16347215105a44e1f142c6857d0f8e163c3df87bb220a3d2c9a68e438f921f0c90787db23563a6c810520f8fb20dc421b9314a69b1f142c787bf059a1f627a5d2c10f8213fc3e2858d0f86163c3df87d91e960dc40d392ef0f7a12cc8a9934d0fa546d6414818e9e971f142be87c70fb23d2c8da920f0fb610dc98a520fa5821f043e2857d0b1e16343df87c70f86489c882920f1d36390c2da8e4b0fa645bc3dd87890f261d6c3c18e7b1f9246d47a58f7109fe1f647ad8f5119a233547a68329202e41c48704f5187c21f0c3e98f511b320b9413e81a7212e3d341268d091b4d3d463e081b91ea2464c7904f5b8fb211446454f0396be2d747a98b42a0e31f0c1f090710fa200dc65c8f0303863d6c79050718f8618a48388f191a76134484f8ee91e42070c0d390daa41f1f142c687c30b1e40843df51b58f8a16343e183710fb1390e67887c50afa16343e187c72582163c3df9227220a1eec3e084ff0fb2390c8da83db042a483c414921125713d2e7a587c4a5733a3488287bb0f8213fc3e187c50fb21e0c3c48f39257212cc3de837125dd4ae62a78e7b0f8e08543ec83db1d1a1f0485790e11bbe169c0c78ee925723a9c87a91d902923d6c21c8ccea41f3a343e187c70f821f6490790af21c24b4c6ef854d1d363f243c187891cf6169c0c4818d1a2a4574090816f25724852907ce8d0f8615e425987830f7a39ec2a792ef023e483a969ce8d0f861f1c3ec90af1bbe153496987bd22a61f4c9099353239e4d5485c8121013a3a1a8daccf10f8a16343e1858f0f7e390c8da8e9b204340843ec52fd871e0e546af51b5a44e1f6c74687c50afa16343e187c72582163c3df91050f761f043ec87830f1239ec2a7875b236a20a497e87d106f239f47df872f263d4bf688287bb0f8213fc3e187c525fa377c0c78ee9023e3efc3de84b31e2e4dcc84f8d3b1f16490297ec7c109fe1f0c85784b30f7a0dc497751b58a9e39ec74691050f761f0427f87c30f8a46d43e882cd25fa42bc69884b9202e3c64737832b19a641c297ec7c109fe1eec88287c30f8a377c68a92d3031206343de811924f605bc2598f1726e61f4c8f0909f210a34ec7c5c6291e3239bc83851b58f861f041bc80371cee4d543de816f096646d40c652278fb2489c1e983d110ae3a6c3e2858d0f86163c3df857d0f8e4b043e082cd24163e2c97e92611eee3ebc8968e931d1a17242e091e91cb643647728ee9025a070c0e78f79214a37a484f8de9080639640fc8e951d7e07c42d285a3191a3e547808d9918f243e272dc7c50f8e1efc1e891e91d1a398c3ed88571d361f0c01487bd1cb6436c6af81c3247e149428b93571df23a5477e83caa47f00a43de80370fa21f1491d8e8d213e48fc3e983a3238e421272dc0290f7a00dc3e887c524763a341e88e9b0f8e3ba495c909f247e1f4c1d190850ab6471c72d51e99d1a4d0c3e182110426072486d8ee51dd2449c01b923b247e1f443e982f5074642142ad8e5b03f2484c8f491951d06092c93b4e938f8a16343e1858f0f7e1f64913885724c23ebc97e82cd0afa1f1c6788e9300523cb43e287d9244e0f442c787bf059a15f43e3858d0f86215c9058f8b25fa49847d78f770fb63c7c7498029225a0f4c7a88d99080a163c6788e5903f246dc7d590a70b6a4d8a749cf1f0f8a16343e187d9244e215c9308f770fb6163c3df857d0f8e44b47d792fd1f16482c16683d307a24b043e08cf11d2639640fc8823246e100c9468fab03e216d48778ca109fe39cc8d68147012e3aca946c7c50b1a1f0c2be87c70b1e1efc3ec922710ae49843de928d25821f042598faf25fa0b346788f71039243bc65c8ca109fe48fc83387d29d271ef43e28f1f0b1a1f0c3ec922710ae49847bb87db0b1e1efc2be87c71f5e4bf47c582cd07a233c47498ead03923de478290a7194243bc2da8ebe9e0b1f143de928d0afa1f1c2c687c30fb2489c1e88f7907223e2c2c787bf10ae49847d781c925821f042598e9b213e3c7c7318f77006e052c91f87d10fa642148e3c7db1d7e15a48e38f049d5b1f1496087c10966489c9468f1f19e215f42c687c30b1e1efc3ec885724c24bf41668ead1d6648fc7b887d321de328427f90669d271f1496087c10f7a12cc9138e9b251a427c2c787bf0afa1f1c3ec885724c216347d78f8b07a641cc0e781cb080a3ab404c80971e3e1f142c687c30b1e1efc3ec922710ae49847d78e631eee1f6c2be87c7225a4bf47c5920b059a0f4c1e892c10f8233c472c81f91eea3a4c0f892f51cae1ad48d6528d8f8a3c7c2c687c30b1e1efc3ec922710ae49847d78f770fb63e2c2be87c707a23ba429085250a2e07e49468efd259a4d5e0fc8e6303923de47829356a59b1f142c687c324c23ba40d390da9e3f1f142c687c30b1e1efc3ec922710ae49847d7857d0f8e3e2c1668e9b25821f040e181c51e3e48ec95c8ee9034e436a78fcead214a3ba46f492b8a4c31f142c687c306e21f629b6c7c1202e0ccc19b84ff1d063c043e952fd8fb21f142c687c306e21f143ec922710ae3ddc3d487da9d7f07e49ab4f758f863d540d38cb90fa6436c91d8ee9247d3e2e3e2858f0f7e1f64166922710ae16343e1857d0f8e3e2c3d487db06e23dd27c5cf8b244e106420e841b0f92) (ReplayFast.packedGroup 6 0x38d6017815e9c8f08047c44d999bd2219c8604d418f4a35028cecd21233945862c08f5722c146463ed87a72321459639987d906de0b1c8554c79a14236ae25e8daa9f8b3fcc3e184531cf645247e2811902421c8c63c92eca5834b043e580fd25821f2c0fd9164a67f0414166933e9f3334843e54e41a06a390451c927d14514d467af9350a36b46d40c4519d9eca38c43e34d3da54e34f2688d0d91a2237ea82ac7c90aca16ec75b4e07941e28445038f9f266d3cae79585651c0d36de2b5920c9d1b3a346db90bea15b06ac856504990ce1f12766cecd0f8d483690687c49fcf165c3e24feb9fd6446c71790631c56374c5169035153a3f9c5088a291c7a2a64823905120563f8c7f7904b1d9e3fc454a9049207a37145a69107260a4dd482a8fe71d9e3fc482c8ed71f3e2a92735c7b11cd61e0a8a7d101229e196c98a919d0fb13c963c2887b0f1132b676e8cad1e4938563e581a3200f07f485d4e238b2e1efc6e087cb020a16546e087cb0df21bfc3e181a30b061f1c7118457217e401c9428837041641bc0fe87c91c2a1e242738f9899d734843df517d9cf60e6c8be8782a02f047c0d187bd217607248a54f8999e242ca730d1a51cc149662b692589afb0b246be4d3d96ea3f9294ece3b25393a163df85810f8d3a8e4f68ea313dd36066bf8d8122fd3c0e5a48f02a0131f0c0d18e7c9dff068c77f4ded8f4a37b2687cd0f0f7d34d669a87c09aef138c6bb4d578942355a8accdc10f8944ee6aa913a99f33ce43c44e0b8f8a1f242b68e0a9c273ce47094d019a0233e2687cd0f22b135de6bb90089ce339c47424d579aae34f28c1c4d5230537be0a48dee9eff3dfc3df530fa61e3e22848d0910f793a3e74787c29aa7355c6a953818e724e0289dcd59227544162cc91049cdb160473690d8a00b219c80290169e97425c7a58ceb1b314aa67f985b52175457e3e48ca109c6493475b4f63994213e47b24e6b8f8a33fe67f81050b2e1efa67fccff0f9239ac67890be99ff388c6788583250a401c85f87c703ba41bc7cc84e70ae63ada7ccce230d2a1f4c2cb868b0f7e16543e18f990fa21ba42c187c704161f6c83786930d061ec467f8f6322bd33fe2c187c704161f6c83785970f7e1a2c34991a5059a1d3419992eb222234f4806532182ee4c828afcd3d1b35388e3e080fd0f821f1422b92c103f642d40d185950f85474e2b291d2a6fb4df48d98e22a5e31f4c5bf913125e144ee89d915f0f813ae602980550f8238dc3e950318df21bfc6cf507fa0fe1efa6a3c1271a8d416e3e5845721694dd6715937520b5338e1cd8ce29f1f2b2c82b931116923c0c5bc8deb0f921f6c7638fbb24de3f849938ed520b23fc47678a21143e4df4710853f0a863e3c14290311d7233fc9544fe59fca391c71a9270a64305ac99052a389661f129bbcf431e024dda6dbcdc10f8934862cd91049e5f1f042458f2e9d0b0f141e5828d1cf63a12954cacb20ae4c445a493271daa41647f88ecf143e37ac9548d211b6e0da49514ee38f9607f474c4dc18b2244128ccc7c325c23de46fd5177a2ee1f6a68cc7d3170234628b4c68b22d1457e4ba915f12e5460e8c19198a6631a0c99852a3a5463702882c7c50b1a1f0c2be87c72582163c3df87c10fb244141668ee3204245ba848c23d00fa4242712ce251c5e27dc5078a291d3a3d3c99b93390f914c965a58b4316c24c92978d2f11c4a38bc4fb8a0f145e4bfc54d8ed11c822a5c76c9041205638f4549905d20864c1c98550218d2a1f4c8d287d9059a1f0c1b881a72042114499f839b04fa338c64593432416040c078932919864b6c6d392371a1231f465a52db8fa60e6c68f83a725b53b8e3d4920f0fb545be3e2858f0f7e1f6488282cd0b1a1f0c2be87c725821f048b78ca11dc6331c7e887bd06e240842288fe91916334466b87d120ca430491881cf1ee93b8e3e2858f0f7e16343e18ee31c863a6c8104ee38f8a163c3df858d0f863b8c74d90209dc71f142c687c30afa1f1c960858f0f7e3b8c8b785c319421f6488282cd244e1f043c187891e72324472691ab06e2069c2288fe925de322c89687d10f7a398c64681c91eea1c8c9188de721c93b8e96087c10f8a163c3df87d9220a0b342c687c322de328480b92270afa1f1c39c87830f1239ec79c8e431c9a46ac1b881a7204211447718fe925de322c905912d224e1f443de85df191a07247ba90db1c9648c47748121246e09f46718f971c1e347c6ef83d9222e43a2646c7c306e21efc0d392ef0f7a11447f487d126860b343e08c8d1e423dd465592309e431f0409981c31e423aac06280c119d233bc9b64c8da666366464681b91e4132463ec87bf059a483c3e34e4d8f7e0b343e387db07b6085421c8e4d06063e0c64893329c871f1491387890b1e1efc3ec82cd0b1a1f0c2be87c70f921d7490787daa2df489c3e2916f0afa16343e1858f0f7e1f641668e430f8e4b043c18e7b210a392c7ae87c11ee21f4c87790af096648ec3de811f00aa069c9a690389ee31f1c90787daa1df377c913916f0fb24b043e2858d0b1e1efc3c18e7b210a392c678857d0f861f1c72187d30f123ce416691ab06e24084228872f04fa322c8778f711ea20bbc9bd50858f860dc40d3908525de3c1c3e9516f8f8a16343e1858f0f7e3a6c810534d82de063a7a5c7d305de))) (q (ReplayFast.packedGroup 6 0x363473187390d16068c65084ff217e3fcc82083db08421f1c73891a30f7941066c087c90fb646243ae90409a8f0dc40d1931ea4f7360434587a725c948f61b881a3247a4c7c3e9523da582360422981a30d2a48f493d90af194233c485a523d88a6068c91e8ca119e242d2661c275065e330c1e2523d9b024b0467d869506e2114c0d19153222a42bc3de8ddf247a351c73d91130f7e426c78a8d17020a416c82487830f6a3eba824cd8d0f89444e3e28d812582068c34a90af222a377c8a987bd1a8e0dc42299113226533ee6c081a319e207f477f8ca119f61efc82491610732421c3e98695258248f4857508786e2421a8b0d1611d3a33fa687c5930f7d33fe9608d8119fe1f141e883d31d3633c477f8ca122c23c046878cfb0f7e39742248e151fe607f40d190af22a2377c93d923d09161ef41c88fcf25663f4c3e48e310f8e082c71a87d11bf2499c8d085a11fb648341f6934326f138d61bc8e3499ff4b046c08cf11dfe32848b08f011a1e33ec3df8e5d089238547f981fd034633fc8578ddf24f648f42458fd71ffe0e7c1c88fa51e2a3f4c0b587c50f9243542b28e090f8e37e41bc91329bf31efc3e892671fb63e746fc85d7211211cc9a14df99b021efc6508ff71ace164c9a14cff9b021a548b0c7c51b021f4c1d18cfb1cba33c477f8ca1089238540fe81a322c233fc8018fff1bf21f1c10587db05ea1e9420f8d250f1a1ce43998e8b1a5134963818d25249d37e62c087be99ff360467d87bf0892068c3ba877f0d261dec67f926b0fa23a2c2c087c69d174b0467d87bf19e2112470a8ff31dfe328410582011d1634d408f8df91acd45868b08d149acf359c6b68d392141359e6b68d6723e545866c08e9b19f61efc22481a30d261a0c3bd877519fe458474585810f8d3a2e9608cfb0f7e33c42248e151fe63bfc650820b040234d474590132142449c2c99248a2c33a6c67d87bf19e2112470a8ff31dfe32840fe8ee9023e477c3de87c722c2082c6cd8e8b2026428423587d106f20b1c80b8e109a2b4b046c08e9b0fa60e8c67d87bf1cba33c42248e151fe63bfc65081fd034642bc87090031a2a160484f87c71a76082c10087db0f9213542b485a105ea1e949b2878d023e48dc38186ff20621ef468d818d23aa36243e88f911ebe35ac8c14d0f8f8a0a346788eff0212343c3e883990c461f4c17a87d319f61efc4338e5d19e2112470a8ff31dfe32740fe85810f8e082c103820120de3e143ed87c91dd2047c91b87bd08d6478c93b8d230496094c126841f0fba3d6474d83d32452427c92c85691a823bea687d2c11b02343c67d87bf10ce33c42248e151fe63bfc65081a3058e42ac2c085930b2e1f1c73b9147041608040e4906f0f7a398c3ed914b23e61e946b68f951a6a1c7c349878ca26716042c991329a1f11240fe8cf11c2a3bfc64e8e5d19f61efc146810906f21f441cc86230fa60bd468787c7040e3e143e387d306f21f444338ee9023e48dc0a487bd08d649dc691824b04a6093420f87dd1d360f4c1f6922924e2427a7c2cd81258233ec3df859319e2112470a906f04161f6c10087d310ce3fcc77f8ca103fa068c9b286931a6a196c74590a108d64d0c3de80551f0a349c0ca53659b021e943e4900303120654927853d26ca15d486a4d0f99f616043df4cfb99e211240fe81a31d3139760fe8cf10892068c74c8e5d06ca11243df8cfb220221ac8734cfb9cba1efc824836519e23bfc650844903461f1467d811f0f7a343c2cb90b699f71efc1b28cfb1a2e3f6a67dc7bf06ca165c85b4e5d9b021f1472e87bd09660f4c74d836519f633d467884491c2a3bfc64e8ca1034646d477491df213e1f1c92c8f79040e0f7c77d90010f7e164c8a585971972322c6448c73220242848a08fc71f6a0e8c1748dcb25460b1c3e852a399163ba4951832124ed400604c809b1972400464551b58f8a0d9467d8cf5236a345c7bc87c71c6249543df8d110b063a5a8dac7c506ca057c86d92552002164c3e387bf07be3a5a72ec7c506ca33ec67a81a3023e468c3e38f7921363f6c3df5267a4ce36028d1c5810afe468a7ebcd811bbe122c0c94fff87323ffc7eb8cf103fa068c72e8eff194211248da8e61083d3f5e67884491c2a08043e3877123bd3ffe9608cf11dfe32840fe81a30f9242bc87085a107321dc47ff4fdb8b26436a922c1fd07464912803ccf1200d38fe71e8e3f147249f47675239a27239d26e9cd8122de2a948f8911b1c5e256c3df87c723da418c7158dd3141e28bc7208a971db240f46e28b531472387c7f1902920962a6c76890512056442c3e8903724723f6c8bf8fd71c4a467c948517d9b020e648be52df9b021a2c96f520ba5821f24925876f1a6946f69608d811bbe01548de53439ede449c74787bca617440474d83710ea2439a91ed23d1b0136be019828b1b5d4c1e6c082cd2009410e9608d810f92492c7fb85771d6d41066ad8d56a25f05dc0b5912ea6434c848755339889e04147c44f4f9a421efa675c10519d53a7634a8d809ddf04147c44cb98f8637ec65c8365246d3bfe77f87caa547360408f87bd25463bba8b7d2c11319360696087c0a06f38cc70f8fe315363fbc8258e2b141e28bc7208a97208e4144815910b1db240f49848dc5266e40dc6c09311263a4dd482b50219a8e329a938d2591df5) (q (ReplayFast.packedGroup 6 0x3a629bfd37f08aa4cd40f981a30f7e348485d82010f8e1f142c087bea66b4dfc22a81a303e633c474c537f88aa4dfc3df8e9b0ea64cd29bfc7c526fe16043e3537f8e661f2474d8455034633c49bf8f3920de1d7485f87db1e360c5c836537fa582360467887c90b2611549bf87391fb2068c90590bf021203cc97f924b1fee3ecc34a86831e86366c6ef8dad06e2363485583df0642393c1cd8ce3212e347c124824f246e32d297fd16f1b02115467881a3241642fc082895916062b2c2c08aa50f9247c488d8e2f228633644fb8593140e283c51792ff1c822a74768905120562a2c54b8ed9207a37149828e9b19f61ccc9358b531d9240a4825910b26fe1f4462487391fb248f46298d5b24da4c5c5a390631c4a2d7499b8e3f16f22a4c82e905726222d0c5ac8b751c9248443ed8e1b1af21e948198fe11702418463f83711b1a42ac731832717e64c945fb8dcd19c62fd438a8fed1f0e417c6b68b6f224e46cc9aa520b88aa164c9bf8739247a3fcc105920b06e21ccc74d8d8d252607248dc8d66a6ff360474d845519f61ccc3e4923d0346328427c90bf26fe3d8c83787db0f4a35048af8ded0b260dc47e24d419b0213e439b84551942068c85f937f1ec61f6c91e906f1fe61f242b48d4106e236329bfd37f0f8d3f666c087c91d3648f467d87d30d2a1c047ec87c51bda1ccc9bf8d810fb6115467d81a30f8e40bc8368d211f623d9479c83171e353f6691e8cfb0f8a360438086950f9237b43ed85811fb21f1a91ecd810346114c1b8923d0f8a3d547df8d471d3636348558733266a1efc2c087c71a424524190913d025a3f6a8a4c4530f8a3a6c39985810f8e42fc2c991489a8f36048b792c119f6114c6a38f550fa61a5491e8fbf16fe2fcc0f987c923e2446c7178acb15161f141b88c3118a6068c6e192590aca4564718909f241a2c0c3df85832346281c86d8e6d020a0b3499a8daf1a1631247d787bd03a21f4485f9285198628e47388525201e2a8c65b8ca308423c345f2832f06661f6c70d8c291a020ef4668875d1fc2387489b8d911c1e4cf40c783d91f26446470c8c7b1a5949666c0923d08a63d547df837103461f1c92c8dc725fa44d26e3d16f1b0248f40f98acb154a1f248f8911b1c5e1f1c8a18cd913ee49645038a0f145e4bfc7208a9d1da241445458a971db240f46e38ec9205240fc1b881a308a6351c7aa8fbf21b2436c67d87d30d2a2dfc5f987c51862314c3e88b532216445467891cb16063d9485f92e91b8a1f6c70d906f0392071c3d18785127e31247d78c8b1d5238e43838fe112b20c5451c8e2517ca38f4549905d20ae4c446f091fca22b4b046c0916f03e62b2c3e491f1223638bc66c89f7141e28bc97f8e41153a3b448288a8b152e3b6481e8dc71d9240a481f8b5322161f4489386950f8a314c0d18ca10442041485790e1222a2c0c3df89590902133426784d5147237149338df1262e4c145a690a120c638942cb8d71266e38f46248a9320ba3e3c3ae87850c22185484752598f8a068c9288d81258233ec2298d471eaa1f4c34a923d0f8a483492c917d25da07cc3e485691b8644d43e890c31b3e3c346149077257e2d4c713828b197a4b642b587c71f7e2dfc5f98acb15160dc46188c5303461f6c70d875d26324b943c28b030f463aa46248a391fc2387496790bf25d2081c10491531b92434c8758ddf031e05d47ac93130fb937266c092c122de48943e39143154a1f4c8f884e10b3e28846e48d53246a40cc88785ed0e9233dc84d4dc9a202499c79381cb1915454e960916f1b0215a434a8dc31b3e48947648aa520524c64581904b221247c488d8e2f0f8e450c66c8e1f15363b44828902b16962d846f5875d0f0a15ac4fb90af21c2454c30684d50b3e37245b58a211f262ddc5169337206a284454b8a291db238f481e8a931b8a41745a3905716ba4c4497191fd2702354c5f28be722020c1c7e552cfa5821f446508105215e43843df861524ce4b3a8bec7c719f639ec1c7839522fa1e147bc906f11023a9c3ed4d47a582360491e81f30f921f141b8845319f6068c3458d470fa2481c3e98fbf214e42bc87092c322a6377c3de9121005e38d4742916524f6483467887db1e5615942d090bf1dbe326c63b87c70f0a3de40998e7b1c7208e40c7907b1902437a742d2c11b02068c91e845306e2351c3e892071f7e1f4c0f987c9214e454c3de8e3522421f148e98d8d215607241688e84a3a707cc3e487c524f648348e987daa14f36043e28ca109f6375c3df8e7d05a200dc855815f214e48340e38fb69a8f3604960868b247a07cc3e4837108a6068c6a3865f0ca649e4985924b24f6375c35e87db084245f49764d479b024b04345923d03e61f243e2837108a6068c6a387d31f7e1884889927b0fb63b7c80487c707b6082c6eb90e122a61ef4702920d25de357c9448f231eda42da702cd810f8e082c1ed837108a63b7c67d868b1c0a494c7bc87b31d3e3db47914dd79b0232846eb50099b024b0491e81f30f9233ec6e187c506e2068c2b28e31213e48343df91a3201243643de9127090a176c80791d71dd9444e9608d811a8e1f4c91e868b03e61f243e2837108a6068c74d8d8d21561ccc39c8e63222643848a984cf0f7a3c547dc87db23120c9c9264f158f8a0dc40d191a30f8d444e6c0845306e2) (ReplayFast.packedGroup 6 0x1efc98387c4a47b360491e8cfb08aa4dfc99a87c923be1efc74c919d0f4a3cd4998875d22ea38dc3c591a50fa639ec37f87c51c621f1c6a287d106f20b1c13b8f1d1e120cd43de8ca122da1a948b3909f0ad240c43a48f870b2e4c5284fc7c5213e3f9c807931523a1459e3e2871322ce3bf28b6cd8125821f4c13b8e310f8e1a4c8d28d9b22da36b46ef8f4b1fce4caa6a2cd8125824cd43e491df0f7e4dfc3e2923d19f646743d2875d0f161bfc3818e7b1c6e1f4c8ba8693234a4cc469084550346351485f8ca1021203cc8938d9b1fee36b42b58f4321da427c9068fe71bbe3ba40c7816702ee05d4728816b23c2436486d8c751d064ddc84b8d091b96393c87351279b02068c67d91df0f7e4dfc91e919d0f4a38dc99a87c922ea46943ae878b1cf61c0c71887c708aa34846a290bf1942042407991270f8a196c8508d6d0b2e35cc6b891bd07b6451c394872d211946f63918f86a24f1f4c893846b08e61ef408f91bd1d1e37bc6fd92e104e23d626a2cd81266a1f248ef87bf26fe38c43e387c5247a33ec8ce87a50eba1e2c37f91750d264cc479a845503463fcc1058d451a6a457c2b585691b3640c477e86e11bfa1d246dc4d35a582360499a87c923be1efc9bf8e310f8e082c7f987c519f648f48ce87a522ea1a4c3ae8d351ace449c23584730f7a047c924519d9b021f6c8ef87bf26fe115491e8cfb03461f14718919d0f8e0424079820b07b633e43d88e9f1bea3eec1b68d051e4634241908317063e3c6c8798f391e4a1a54687909318fa4cbc86d4fbb834648f48ef87bf0fb6467471887c719f21ec47dd8317241d38a66c092c11ab238a27ddcd81258245bc6fa87db266a1f248ef87bf26fe38c43e383db08aa33ec91e8cf90f62451c5a987d11f76314c6248fe11d3e47c488d8e2f228633644fb820b154a2b2c5458ec92052068c8ce8ca10f8a3b1c74c8bf31a422c0c4ac8d1d1e3643cc6568f791e7238247018f25213e48348d286950d261a0c8998a0726861f4c5c0902d1b563e0c80a91e107e2283c71290631aee3d7c6ba8a2d195e0cd472093371e86433454d8a971c7e377c2a884591da23b645498a39031e4b9c828903d20ba095c8298ed72056371482b8b69209e4c145bb930916924a726fad3350f92477c3df937f1c621f6c67c8e9f0f8e0f6c10581a308aa46743e28ee9024237d484f8593062e0fc47048d1d21e6051c6524cf99b0233ec9bf923d23be1efc69081a308aa1f6c99a87c91c621f1c10590bb07b61f1467c91a50d261a0c6598d1d1e3643cc79c92b722023ba4090909f1ef23822880cd81247a33ec37f87031cf64dfc71b87d3266a477c3df8e310f8e0f6c10581a308aa467407987c52202453c19085931c463e0c1b690b721b6342409b813321263d346609194a29f477c3df8e310f8a11540d18f830b2e3c8a880cd81258232843e48e310f8e1f140d19101229e366c7fb856b1e8643b47f38ddf1e464d3a659d2c11b0233ec0d1923d26fe4cd43e491df0f7e33e43418693234a38dc69084550fb638c43e3820b21760f6c8ce80f30212328418b831b061a0c0c6fa8cb31ca64adc73d87031c26377c7b78f43229e3fda709c7c725c2425c0c78e13190e103c7ac8eaf1dba380c64a8caf1c153dbe6c08e370fa61f1c7b787be9967360467d845526fe4cd43e491df0f7e068c91e919d062e37d4181831b0d061a4c8d28e370fa638c43e383db041632843e28cb31cd6384483693151e461f441b292671f060e4c68f83b522e2424c6b48cd5026e48a476e51718fa60e4c8b84f8399421f1c3df8cad1b56164c9a190a0a4cf4b043e28f5f24ce36b42b58f431f06427c2638ddf19aa335c2a890cd25c211646ce87bd00224372659cd81258233ec22a937f266a1f248ef87bf034648f48ce83171bea1a0c34991a51c6e328471887c7196631e46ef8eb9229e43126face310f8e1f14774909f1bea38240a4931498f336041868cfb26fe48f471b87d323be1efc71887c707b6082c0d1919d01e604246508cb31edf3ae402687bd1eb23dbc63c8edc996748f43818e7b061a068c8ef87bf26fe467418d93350f9238c43e383db041603cc08487c5212e063c6438cb31eb24a947048edd241a31cc6fd4cf9a582360471b87d30fb638c43e383db041611548ce810919423c943c18cf921c2400c2d08e7b0e063c6c729909f241a3f9c18b831306363ba48128f23212e4b840c7912b233232b46438c7325493a666c0845519f6068c34587b719f245d471887db0f8e467418e8f1aa3bf33c46c091df0f8e0b34082933526fe115491e8cfb03463a6485f8f651fe641bc3ed87c51e4a35e43d2927b234a3c2434992630fa61e2c1998e7b0e061bfc7ab87bd023e00a475c92ab212247549394f579b021f6c3d2878b0dfe1f447928693234a3cd43e287c91eae350c8078efd0dc236246b18d5720193d5e6c087db0f4a1e2c79286930f8a427c7ab8569227236248184defa1b237ec0968deea3bf360408293350f924dfc22a923d0346477c3e291590aca42fc90685831cfa1f447d787a50fb6338c91887bd00524922671c4550346338a7d7cd81267e360467d8e370fa61f240d1858308aa45d43ed8ce386e2338c2108faea66b4cd40d184551e9e1f1c3df85810f893d3e0f98e47040204147a790baa66b07cc22a81a319e2)))) (q (q (ReplayFast.packedGroup 6 0x34843e2873308a21f6274cce990f8945a667d91689d334cec6ac8d5d1d22219c7f18cfb24963a648698ca10f96186477a922b089e376277ac7cb1dea3e227f1cdc10f963f8c915844d08a6376c6904fe39b821f2c0d587c91b821f2c0f990baa2eb4a0c3df533b8f8a4cec3df85970f8a4cec3df91750f961f6491e85930f85492e6aa8d5924954cee99d91750f9607f47f187d9089244c40828e46a26345d43e58fe30fb248f43e1933b089207f43e28db50f924cc43de9131194242cc7a48f3f0b263c9a898c7d9089235646ae8e911b6a35549258f49020a4ce46cc8f3f83963cfa7f1d17526761f147f185950f854cc66ac8d5d1d2233ec9984fe38f96068c3e5844f1dc545d66e087c49e031efc433924aa6634cc49bf90d2a6771f1499d8f0119e22c0c8ba8d591aba3a4489d911b1c5e35547638d611d6e1f245658cfb0ec643ec3ec923d140a38cc70f8fe32262219c3df895b23da418c7159143145e390454e8fef209606ac9748ec51b861c1c8bf8e251c7a2a6482390512056441c88690550f4e2a945f98a8b25e144367808cf12262219c3df81ab221a1f6a974c8670f7e15dc69b810525d144c6780933b19e2358475b87c921f61f6491e8a050f8648ac8ba8b7f226235646ae8e91227636d46aa924b1e5e328499887bd22161efc4ad91ed20c634bc7628e9b15161cdc8928f3d20fe2d4c0d587c90ec62b2c9158b032276446c7178d5d1aaa3b1c6ac90bf25d2082c7b587db154a1e9c5f9916e9a5f1f247978d591aaa3574748924b1a5e377c650923d140a1f0c3b18cfb159648ac5818b7f1d8e39ec0d587070eee1c0430690bf216a4ba48678a8b23a63efc8758f6b1a7e2fcc0c7921d0a7e374a885d33b1e0233c46b08eb70f9243ec3ec923d0b261f0a87dc7a30fb606ac8868f650f7e32847a9c8671c513ade0f98201245606ac85d4d6199e23d2c39987d91ac208040f98eba9ac33d2c39987d9247a1f0c74d8cf11ab2357474887c919f61d8c6b084551cf606ac75b87bf10ce38a48698ca11ea6377c85f8fbf031e3fcc7a490eb225e43ea75bc7330fb235646ae8e910f9211543b18cfb020a1ccc3ec90b5217e3efc7f98eb721d615dc885912f2046434a780c7c51b821f2a74cce991e013bf63e481f5089a08047c453758f8628149ba5143941e28445029143266d4cee99d87c4a2d3459c6ac8d5d1d2235548b48efca677370499d90370f9145d63e28dc114721f1481b87c926771f2c100933b1ab235748ba92c1194242f28bac7cb2676219c3df81050f96080485e533f88921f6281bc7cb267640dc10087cb267635646ae8e9122ce33ec869903704161f6c3b38ff31aaa3bf4650918d0aee43ac2a4911d1d894cee8b38d591aba3a446aa81f303fa06043e48efd0e163cbc650933b1bb215dc9748d36a06f35646ae8d551dfa328485e5169a3be434a7a9cca11d3242d2940c2bf2501442e16690aa9d533aa43c24ec18f4e3b0287ec7a51e9545ee5078a2e9e03219c78051f78f963d9441691f69e9316542c98f489a433d2c3e58dc10f893d2e7a587c91a4207cc678917a9a433d2c3e48d210f96115c0f990fd0f8e080485d81a30f86164c3e250fd8b0e162c3e190fd0fb1441e883910b1ea62d2a7a5c7c51e961f2c8b4923d0f8640dc2c987bea06f40dc7a587cb22d248f43e187c5267e45d492887daa67f3d2c3e5933f22d140de7a581ab0f9545a67a587cb03563d2c3ec9169206e45d43ed919b0f8944363e581051ec9466e3e585970b06466a8b4c7cb08ae1f148b493350ad644347f3920d0f8e1efc3e18105034639949428de3217d40de71887d322da38dc8d287d91e961f2c22b87c5206e366c0d5827d0b2e160c3df87c7020a4ca47b2928522213d2e6e087c49b5b115c7fc4efda2ce36a2882c7cb034e44143e151d1a20a1f2a807c2cd21814c7e0d5931e9f231f6c7c8887921c54c563c2887f0f0d3cbe6a28cfb21a540ce5f3830717c93b1e76390330fb547ae91291eb20b1456e618926f1d9610a48ad528380523dfa752cea5198a4a0a881d337220540de6a29036a61f07cc9874d819b821f12758c08920e63cf416282ff1d6140de3b18788a31b1f2467d918ca2df45bc81b4fa99f52360299fd33f1b013fae8b78fea9c0f45bc70352c1a5823cba9bad16f26e93e1e9608f2ea5e336048b792f0a00b40146c04d799af236026abcd571b0135866b08d809b534b046d44ed3a5823b4a712cd8122de38927decfbd1b014bce8b792f2a66f45bc99b4e2ba2de38aa717d16f1c5d3b067608d809bb337646c052bfa57e36027b5cf6b1b0137c66f88d809c5b4b047164ee19dc23602948d16f252148ee91d8d809f7f3efc6c051c9a2de47228b5d2c122d534de69b8d80a4974b0492551f1a3e23602826d16f209940ee8b7903a9b47368c6c04ef39de63602780d2c11e013ad69608eb49def3bdc6c0503188fa360284fc47f1b01438696090e09d233a446c050d3a582434a8b3c48b1b0145b63498d809e1319f46c04f1d8d1236026a2c6831b0138c634a8d809c6f1a2c6c05331890a360279ac4831b01467627d8d809d3313e46c051df90ca360299ac4a11b014dfe2598d8099f713546c05169899e3602858d2c1216142be96090aea60f38ec7f2523d8f8a48f443393070f7d49d66c0927522d143f66c0923d21fa) (q (ReplayFast.packedGroup 6 0x1f6c1008ff3257a46347318ce124724baa67dcdc10f8938a63e28dc11c521b145f98ca124561d8c67d8d4518a6399c3e28e9917021f4c6ae8d551d8e44ec6da8d590f962c0c91e87c323ee3bd47a487db1c3608047f987a50f462b2c82a8fbd263e3124552912f04fa06ac1b7836706be3f849408b53245a366483985930f7d366650f87db0f4a0e6c6188a8b0f8628e46cc9185031e164c828d11b1c5e28147198e1f15363b44828902b145a40d454b8ed9207a37149828ec91fde412c88387c312b63c9c831937520ae4c449818f031d4632a45bc8e191c7641347f5903b1a7938a66a287c51d321f4c6da8e291bd2219c3df82cd1e121f2c78091f726661f6c17787a720c93c266e087c49ccf1f147338dc10f95399e7338f0919421f147cc88671c513e6678481050f7d3c267848f991e121f1479a87d9247a409a79ac5970f893c266a287bf1e12399c3e28e990fa636d479a87bd25061f0c7a48dc11e4e1f2c83982ef0f8a3d243df8e990fa609f46d64f099cce33ec3e28db51e12467479a87bd1ece45d43e84f679ece1efa8bac7c522ea14647338cfb1e1246743df8f350f7a36d488287631d6214e429d907723623aa474d87330e6e1f6422a91251d02434c76087db20da082c1ed931b058a3a348e6909d1be63b32869c7631e123aa42a3857921a53ac688287c522ea3ac469087330fb2491422a91d0a48b35546ac8d5d248a43841008ff31f793a063df8e8120ea3d047be50e18f8a370477a4eb1a4561eec3d387cb0fb6082c77a51058f8a45d47338f091e6a1ef467d919d0f7e3a643e98db5220a1f647588f491e4d44168ba85950f8945d63e28e671e123cd43de8cfb233a36d48ba87c29e6b4dfc79a53398e661ed46904e679cce1f2c6e087c49ccf1f241008e6703ea4ce43e291050fb2165c3df519d90ce46748704e67a20a1f643e487c50e6634849158e66a20b1f2488291670402115474881f321753a466e087c4a2cf1f146e087caa48b1f2c6e087c4a20b06ac8824ea99d5234829afc7db0b764d7a79acf3521a733ec8694e999d321f2c22b924522ce35646ae8e910e1642c47c38de923be1f24769916903fa1f2c3df8ca10f921d8c6da8eef23ea1f6c80787a30f1a1ccc3e2500f8f7e1f6479f900ea3bf08040fa8eef23be1efa7c3d0b11d321f2c92291671ab235747c38f2f19423bf2858ce990f9642c467d87c904023f8c3e251df90ce1f12858d2450e163a643e5845722ce35646ae8e912162434c6508de923be1efc898906f262a1e143ec8e9b059a43040e590109d3337043e25245a48a1f2c6e087c4a48b1f1492284571d321f2410081ab200d3a660fe8cf108ae35646ae8e911e0206ac85a4f019aaa356465081051e0149160d592451d3233c462987c51ac23adc3e490fb18923d9470d8fe124861f246298c3124de38746148c270f221c6469b85691df24da439b8ec49ecb115c7b2820b19423d4c8985245a48a115c8595245a48a4a843e55245a48a1ef498782010f924cc43e2530f8f8a4cc47f15245a48a33c498787c5204236f47f15021841641bc6bc87daa61f491467880551b6a09f40d5839b1a1a1f1498787c9204236f41058ff3043e1f6c92587bf1f0245d43f587c31e923c9c04181cb1d4a4af493a524b8f921d8c67d8d591aba3a44433924b21a6467430c93150f0a3d543ec4dbd8f8a35646ae8e912262219c9258ca11de940860d59020a48b49143e28dbd0f9208047f14dbd9ab235747488dbd1bb6219c8ce924a9bb707f467887bf020a44726dec7c31e9236f443387bf020a419a6decf491ab23574748924b1942419a74cce991b7a376c10587db0f4a3a646ed82010f921f1499887bd1b7a48ac6ec933b072e09f486781fd03563b9c02a8f111a06329a867ce991bb608043e487c526621ef499d8dd9219e0bd467d8dbd245635646ae8e911b6a459c8b490d30f7e3e047fc923b1f39433e6ac8d5d1d223a646ed82010f9233ec10587db0ece355473790cf0c024cec30586090c1e36f43d68ff31bb248ac6da918d21d636a48698d491942477c35e8de90f7e3cfc8b190a30fa23a0484490770f8648ec3e24dbd9d3236f410087cb1b821f126decdbd0f9637043e24f6780563d9c6d04dbd8f923a6410587db0ece3fcc6ec933b1ab235747488dbd0f1a1f146ae8d591aaa3ef469b8d490f921f6c3b38cfb1d224cc43de87370e6615dc8218d970fb238b4650869b2272115492292fa9f3b3d243e14dbd9bb233c499d8d551ab2357430c81ab1b5207f42268ca12169376674c933b1bb218646de8d211f3a1f2479790b31fe634dc2bb87c49f3b3a6410090b29b7b3a646de87c9042a08043ed87a90f9536f66ec87c524564cec30b86130c3235646ae8db51aaa36a479793311942219c3de90b304fa45d46de87c31f3a3d247bf4dd99d324cec6ac8d5d1d22376491592a10f96082c1008ff320de1f6c98a87850f4a385c3ec87c51eab1f2467d8d371ab235747488d55208615dc6508f2f0c1e433c7aa913925f71f0c7a48e74a54337043e24dd99bb24a8497d87c89d333a647c491310f9637043e250b38f9637043e250958e6634827bfc7bf1efe3c9c6d08e810fd6020c044907321123a948d4823d0d7e425474d8d20a26333c43df81051de9376e3e58dc10f893e267c4844f0f9637043e24f89a456) (ReplayFast.packedGroup 6 0x47c4718875d218642fc99a8ec721ae3aa479d90c126fa1f1c0158b7f19e247b45a98d9b24da355c6298d791cca370c7658fe1186228e48bf91cd1b063bd4565931d03964a4479192049aaf355466382f11aae3cfc95a832ca17f35547cf91430f86439c3ed52b5a56a0f0485f4ecb9f3e1f6c8a187c31c6e430c7658db1266a3b1c3ae8e3125623d2c67e895b257e01f46aa8f4917e6332466291f1223628147198e1b18a640d46bc8e650f0a370c7f0937d1e1630c451c9369267245fc8608b7f0056387477a8e1f1da248948cd89f716a63cdc5658a0f1d924dbc5178e4122122d2c89c8b611bba37ac0e681cb23923c8c6c84cfd9f3e450c7a387c29e973e7c8a187c31e8e1efa71bcf9f22861f0c9588f490fa60bbc13e8ff91e8e1efa958cf9f22861f0c9588e371e963b8a71bcf9f0fb61e9c71b91430f864ac46d88cfd1a42429474d90111cc635743e38cf12322356c6508ef51fe644fc82051919f3e450c3e187db0eba1e9c95891911cde3c647f992df1bae3bbc7794d5d9f3e450c75487c29ab7356c6ae8eb49f3f3e7c8718ea90f8d438e8718e7b1e8e1efa73dcdbf1aaa3bd2823ca8b208d439e87387c4a64b1ccc3e24cfd99fa1f1281ad0350f8947368e687c4a08b439c3e24d599ab21f12768ca8b1da140a654590289bd337a43e24ec99d9241128c3ca8b230d45ee8bd87c4a0a32a2c8284f499e921f12820d0410f894ac695887c4a57f4afc3e2529195164a428e4ca8b2391430e86187c49bbb37743e2516ba2d61f1295ed2bd0f89495e92b87c4a09b2a2c8264dd19516374282cca8b20b13ad675a87c49cd315a43e250058a361f12855c7390f894dfe9bf87c49b6f2a2c549513995162a5a79bca8b15353d1e2c987c49d5315fc3e250d78b2a1f128f5ca8b254e2d6476a91eb1685450e8a190d71ed61f2286bc7c521ae1f1c2bf8f9ea1af435c7cf50698f8a40d48348ea91e8e1efa86bc7c50fb6435c3ae90350a6a3cdc89c8db71e9242ac87e90050f0a38c473487d2a00b1f1486b8f49215640149068569266a34849928cf11cf61de46ff921b051a09f43e887d31b864afc9b4907726a21efc6aa909aa6a31f449a88df09b6f1f1486b90351e6e44e47a48c8aa12b1e9c69050d7a60e450a915c7c524563cdc86b9094a66b1f1499a8db69b7f1f149158dbf212a3e8a8a1d2570f893b265458ec89c0f381c8a187c6a60730c468693029bef1eb46fb8d9b0e7e3a62823d1f12236411c7688a9b147249f46ea537d84fa46a49be4f479f4635547a38fa89ccb34844408ea89b831f142c98f9ea40f409c9919206a51735549454e01a646380291ed23d1f3d4df67a38ff8a47b164c3e24f0b9aaa3d1c7855187a30e48f49be519ba336370473250b59b8242d277acdc11de9414691e90509d533aa48cd50fda1fa466a8add18722b542ee6e090baa4f749ec8cd52dfa5be466a856d0ad23353d2e0d5919a9dc737047715005a00a466a954d2a923354c4691e9310a5d74bac8cd4ee19dc2466a88ecdc122394a4691e9290a56b4ad48cd4dff9bfe466a8e4d23d23913fce7f9919aa09b48f48264fe1a30e3f826e8d23d1ba13b5691e8ed49ff33fe48cd4ffd9ffa466a6d1cda323354ce60d5919a9de73bcc8cd50278356466a777c82d23353dae0f9919a9aab04148cd513f8402466a871c20b233542fe6e090bea1af11348cd4e019c02466a983c1fd233536fe227919aa64b06bc8cd5029a47a2d1c5ae8b4316b22dd47649029221228143e18ed11fe24dbc82c9305264a3b545bc8dbf260d3a6674c90d69e6f3cdc8cd513986e21f627d1cfa32335355e1e987d8a67f4cfc8cd50a5858a1f62717c2d10fb1412e1b387d8a2f345e43e25257a4ae3e7a822d23d208a412a814d23d2052412a88dd11b1c5d4dbe91e936ea5f348f497c4de99bd2219c85251798afe3e7a8e6d19b03e64732873cdc123363d2474d87332022398c3ec90e706de0d9c3e891791dea07cc7f984250f921cdc39c917b0eba072c6ab87d3257e164c7934d579b82466c13e9179035607cc1cd90411aae0cbc89c90e323e644fc1e34d599ab235546788f6b0f8d47ee4f791fb13d9461e6238e99189140ce8199186a2f715fc3e34f6b8f9216ec7b54cfd8f66425291ecdc11605466e6e087caa1371efc79381cf213537066e087c4a6bf1f6c678869b0ece4d7c3e34f9f8f863e7c3e581af2336113477187c5247a1f642cb87bea3371f1491e87d90f863e7c3e581af206a466c3ed537da6fa33f281ac7a3212948f63e18f9f247a1f2a6abcd5b1aad3e7e6e087c49da338cc70f8a9b1da2411c5528a971f3e40d44fb917aa39b47343e382011dde409c3df51fb8a5a47ec3ef4e999d324ce43e587550ea63d2a74cc7c51d3236043e18dc11dfd36062ca87c49d333a643df81051b021f2a74cc5970f894ce699c87c499e31f146788d810f9648f43e18e990b261efa74cce991b021f2c0fe917899e31f146788dc10f9533c674c8cf10fb21f142278d450f86068c77185970f7d35163ec85950f893a663e28e991b821f2a74cce990fb2114c6a287c91d321f640f98e47040233ac75d4e998f8a4ce484a87cb0f461f6c0d5919a9a8b1f146a287d9267242543e587a30fb606ac8cd4d459a8a1f1474c87d31aaa35747148d2119f61f2c91e8f0108aa1f0c8fb8ef51e92))) (q (q (ReplayFast.packedGroup 5 0x1efc7cf90ab22da36fc3ed8f47204e3b8c142903526471e149918e389e8f3e7c85587db21fa4c1c92b50d79f3e450c3e190d71e8e1efa86bcd5521ad35667cf87db0ece356286bcf9f22861f0c7a38f9f22861f0c3ed90d72456439a86bd0d720d24c1c88e50d79f3e450c3e190d7208a3e7c3ed91f10f4e49ec88e8d20a3e33e7c51c904522861f0c50291f1223638cc4ad8ea923da418c7158e07145e390489c9047227e2b2c9b78e1f1e6e3b2488392b117e636fc7a48e7b257e3c9c044808320e607340e381cb230239fc55289ed1e46322c1228ed91c4a4cdc5a992f91c7a36dc82e905726224c14861937d0fa5430e8a187c30fb6430c9018e1b260e447270dce1b0fb6314c87e936b1fc14c169828f0316f237ac7cf9143140a1f0c819929f218647aa95fcea91cf63fcc7cf91430f863d246df8bf30fb628e43ae9045266a28148f8911b1c66256c8f690631c56381c5178e412272411c89f8acb26de387c79b8ec9220e4ac470d87bd257e4dfc92a87d3170248345528e751cd23b6497c93051bd6409c13e90671f520e6c7fc8c5321fa34843c282e51fc230c49038d0d078641cc5a9904b21824bcc71e8db720ba415c9888f0316f238ec80289ef266e461c6ce8e211d9e3fc482c8ed5254e2dd49938be723021e3c6478c291c3238748268e44a64f47c488d8f9f2286281471990631c56381c5178e4122721f0c92a8aa51db24be478193371d9e3fc482c8ed5254e2dd4823936f260a2de471d8b4917e6387c79b8ec9220e4c9c8148fe51676413466f8e19191e46a2802cf9f22861f0c7a490c1257e1f4c13e839b204e36fc1e38d0d1862386c8338c531fc239d43de9255154a2e04237900526fe2fcc51c8acb12b61f6c8f88cf11c3a456c61491451afe36146c3878f1aa21c6c7108ff51bbe427c5f390511a56063c77b932099e33e7c8a187c3257e2e0450291f1223638cc8318e2b1c0e28bc7209139208e4dbc3de9255154a3b6497c930525e638f46db905d20ae4c447818b791c762d243e9839b04fa409c70f8f371d92441c6f5846f200a4dfc6df8bf319e24ac43ed92e30bbe3e5c7fa909f206247ec9938d1926063b547a28e21220641628fdd1f122363e7c8a18a051c66418c7158e07145e390489c87c324aa2a9476c92f91e06411c9b78e1f1e6e3b2488393051bd62fcc3ed8be723021a9c3548c8f23f6353c70c8a21209a37447e050459f3e450c3e187db1b7e411289fcea9227e39ea834cf9f22861f0c3ed875d20d13aa67cf91430f863aa43e352b19b7e4ac471b8f4b19fa256c7cf91430f864afc03e8d551e922fcc6648cc7198a36c45028e1b0fb6) (ReplayFast.packedGroup 3 0x3a6e86b87d11d363e7c8a187c325161f6c87e923d21564cd473793250f7e4cfc9838f9f2516435c3e887db245e409c73192a923e54c9694590ab1f3e450c3e187db264a4d7c37593351bed4a2e7cf87db21ae1f4474d928b212a48ac6e087bf204e4c1c85690bb1fe63ff47179207245e368c3e98e631a263c747c8916b07521ef4666802b1dc242bc6f481cb22f21f1a7fecff31f3e450c3e190d70fa23a6c99a87db21564a2c73787ad1ffa35648bb528ba1ae1f449158dc10f7e3e7c3ed928b1aaa46948138e01206a4c1c85a4e01a04e0a1474d922b1c024c8a74dd22b1b821efc74d9325201542ae86b87d11b82)) (q (ReplayFast.packedGroup 1 0x435c3e88dbf1b821efc6aa8f9f2516450c3e18f4921561f6c8138d211af24af43e9917b1cc639d46be82ef1dea4a5c97550279b7e37043df90271dc5) (ReplayFast.packedGroup 0 0x1f3e3dac92b4f9f8f923e7c3ed875d1f3e1f6c94587a51d36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000120000000000000000020002000000000110200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000120000000000000000020002000000000110200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000120000000000000000020002000000000110200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 56, 97, 113, 185, 188, 253] 0x2000000000000000120000000000000000020002000000000110200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
