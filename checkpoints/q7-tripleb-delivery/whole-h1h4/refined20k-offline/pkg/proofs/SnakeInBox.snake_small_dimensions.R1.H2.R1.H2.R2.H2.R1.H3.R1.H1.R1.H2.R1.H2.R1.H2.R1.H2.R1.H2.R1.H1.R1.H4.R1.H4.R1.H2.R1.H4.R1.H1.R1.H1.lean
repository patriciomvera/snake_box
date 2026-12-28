import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x87)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234467851)) (.fork (leaf 0x15224444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x107607262))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xba16c2a853)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762cc5589b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea35462895)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc59893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1622bc568ab)) (.fork (leaf 0x1aa334628c3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0xf21d439855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239462865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de33c5788f)) (.fork (leaf 0x2023045e8a1) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625c49883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722dc53837) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ae33c648c7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x73066)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec5789f) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc5588f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62ec5583b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16228448889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c53867)) (.fork (leaf 0x15629c51883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1aa33462845) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc5582b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b22e44c889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x19222424809)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e2444788b) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844f89d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c631461883) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0x20220438841) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x20230440841)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2744a893) (leaf 0x129822))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1131a5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xb0d5a2b2)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 2 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xea1cc32863)) (.fork (leaf 0x1822fc5789f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1762744d81b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce19431823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2cc51833) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23346288d)) (.fork (leaf 0xea1cc32855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1762b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644a889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x18620c21803)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c4f897)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3783f) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2bc558a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13a2644a893) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2cc53837) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3345686d)) (.fork (leaf 0x1722c454889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6985b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b839) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc54831) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a472865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2dc5789f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6388f)) (.fork (leaf 0x104177) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62ec4d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b897)) (.fork (leaf 0x12e25449883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d44a835) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1be35c678c7)) (.fork (leaf 0x10f1c5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2c45688d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10815f) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1822844f891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c634c61883) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344678c9)) (.fork (leaf 0x14624c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2744a81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d45689d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xb2d5e2ba)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5b036)) (.fork (leaf 0x1722dc5a899) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x20238440861)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39837) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x14224447889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762dc59833) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844e891) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ca354628c3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfa1d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b22644b889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba3544e895)) (.fork (leaf 0x2023045c8a1) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45782f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1a62cc49883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ce35c648c7) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3945686d)) (.fork (leaf 0x1722a452889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be27c4d897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5783f) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe619431823) (leaf 0x15a29416825)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629c51883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca35462845) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xf21d42a835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844f899) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1a632c61883) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x14622c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2544681d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023e460881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xb1d5c2b6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1622a453889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x6b056)) (.fork (leaf 0x1822e45b899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x13623445883) (leaf 0x124818))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc33837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc718d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b627c4d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1422741081d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224446889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ce38c63867)) (.fork (leaf 0x14e29451883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354648c5) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ea1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2744680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ca31452865)) (.fork (leaf 0x14227c4e891) (leaf 0x134838))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14227c4e89b)) (.fork (leaf 0x19631461883) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043f871) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1722d41c835)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1aa2644a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f478881)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2b452825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da334658c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22e454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x111197) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e22c457891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b859) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744d895) (leaf 0x130830))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625449883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ea2d452835) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ae324638c3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1942a835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2c45682d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d81b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b23544a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62d459893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1de39c578a7)) (.fork (leaf 0x19a324628c3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x18628c41803) (leaf 0x123816))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xde1ac2784b)) (.fork (leaf 0x1fa2f45689d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x85)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11a804)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437869) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x104159) (leaf 0x4f01e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c48851)) (.fork (leaf 0x19224444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822fc5d8af) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x1762744d88b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0x12223c46889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c71867)) (.fork (leaf 0x1822844e891) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346584d)) (.fork (leaf 0xf21d439835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1722644b889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae34c61853)) (.fork (leaf 0x15a2744888d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x17a2d44e895)) (.fork (leaf 0x2023045c8b1) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104a07) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x720dc1a833)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a626c49883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2dc59897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce33c648c7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3946686d)) (.fork (leaf 0x1622a452889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7506a)) (.fork (leaf 0x1722dc54839) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635469893)) (.fork (leaf 0x15626c45883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1141f5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x2023f44087d)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c678cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a228448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10f1b3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee39c63867)) (.fork (leaf 0x16629c51883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca33462845) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374668c5)) (.fork (leaf 0xf21d432835) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622b45588d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c4e821) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1c631c61883) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x131832))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xda19426845)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e470881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xb155b2b4)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15229c52889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x6a054)) (.fork (leaf 0x1822e45b8a9) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x11e23445883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1dc39837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x17627c4d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224446889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844e821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da374688cd)) (.fork (leaf 0xea1cc32835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762b45588b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12222408809)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea39462865)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x18e31461883) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1422744a81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16a2644a893) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1d239c728e3)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22c454889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63746d85b)) (.fork (leaf 0x110197) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c457891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3345688d)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021e43b869) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0x13625449883) (leaf 0x128820))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d44a835) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1de39c678c7)) (.fork (leaf 0x19e324638c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1d42a835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea1541a815)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2cc51833) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c22844f891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0x18624c41803) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xb355f2bc)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x16e2bc53827) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x5d03a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x19226444809) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd219c32863)) (.fork (leaf 0x1822fc5b8af) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xf21dc33837) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16224447889) (leaf 0x12789e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc598a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de39c71867)) (.fork (leaf 0x14227448821) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1d439835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14620c11803)) (.fork (leaf 0x17e2f45d89b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da39452865)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3545a895)) (.fork (leaf 0x202304588a1) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2744d81d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea19431845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822f45d89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3746d85b)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133836))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1de33c6588f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea1941a825)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x110a1f)) (.fork (leaf 0x1722d452835) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c62ac51883) (leaf 0x115623444))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3883906a0c818a30842044) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 98 [97, 100, 106, 114, 66, 34] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1d432855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d88b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d459833) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844f899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1da394568a5)) (.fork (leaf 0x1c632c61883) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x18622c41803) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846c8a1)) (.fork (leaf 0x17a2744a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xba16c2684b)) (.fork (leaf 0x1822f45689d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x138840))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xb255d2b8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12b826))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x72064)) (.fork (leaf 0x1822e45b839) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623c45883) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da39471865)) (.fork (leaf 0x17e2844f81f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2023c440871)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17627c4d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c1081f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec59893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c629451883) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ca354668c5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762bc5588b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15222414809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844f89d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1a631461883) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x20220438861) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121df)) (.fork (leaf 0x1422744681d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2744a893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f460881)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1ee3cc738e3)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13225c4a889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc48831) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d2394628a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1622b41882d)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c69897)) (.fork (leaf 0x13625c49883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba15422815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ce324638c3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c718c7)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa324628c3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x13224444809) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44e83d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10416f) (leaf 0xb4561234)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6e584883b17be20e214ccfb302663ed2147c28f16050a5e58184bf05190a5636786cd02210a1e452828685271d645e8875e85232c244398a0d10790a3e2ce8bad0b3d0a3658187910a721672145c5410b010a26583819304190a1e4508110850b21c44398b2085072c2414085df0bca044408b88130f7a20ea140c6451782190a06ccb0900ee08f408b80d9107109fe54b8aa1164109f63f3886084f30e045ba838284e3036408b426d961a23b45f388e684d703a408b426990c62f7c430426784222c1a132cbb716121784088880b0f8620ea131cb11047e0692106c20d160d042e08585ed161d01860308b0484c30d2c1a881a51629097e08b823d0fc221a2010cb0f06fa0e1401083af02250896151822484bb129c347864c84b304a435c85df0bb10456582811503c109565838223030e084a129c6010cf909465648a75142e2b7a125c71b047909164328bdb10d1090658a8a6517d2298211fc9871312044211ec87510de045a11dcaa5162908de58484a710ea20fa119c357045b1134209422b88a22c12113c2cb059a043a112c29b021d087e30089890bb108763438bbd0d01086e06780d10225085e5528b0c84070b0c15f810e84030b24163810e83ff3f547f2417382e638420fec1731c1d07ee0b98e0c83f305cc70541f782e638220a8c1511a5107d60a88d2683e7054469241ef82a2348a0f1c1511a41056e0ad8d1a83bb056c68c41d982b6345a0eac15b1a29074e0ad8d1282bf057c67e41d182be33ea0e7c15f19f107360af8cf68397057c67a41c9801633b20e3c171192d070e0b88c94838305c464941bf82e232420dcc04518e9059e0b38c648357059c631416b82d6315a0c4c16b18a90576623818902ba30e20d4c1891869069e5808518834b2c4455287ed13ad068e3438ba10d0906862fd8684833f1a2c2f2864a833b16e42dd8b208337031c58141739c0a0004703416d809601020b2cc6d18de015e02b8b0a82c7144c586415f99e204a4679415b9a1e3444091c609160a048c588415999fe2d5468041539a56189c69641519a3a04b468f409b8a92026c58340b599ba336c5a68cb0808f331405a8cc68017002c66b8cc5198e02e4005816102e2335c0238c87192e32a40058171008a335c0238cd9197a32fc6588ca5192a066c64240b999362d2c64e4047998e331463e8b3f18fd002e0ce804702e232640b08c8b02da31ec0b38c6b0172054c0ac815b02be05440058fe31fc22fea005c00b181105460a88c1682bf058c610415b82be30ba0acc15b187d054e0a98c4e8173059462e404782e20584022816702d632b46578c9b193a325c6438c8918fa31fc63b8c6518ae02e40ae8159186e30e46198c27008e309205ccc471882310c05c8172833b05c40b080451982330c65881991952325c644819b98ea31b459c8c6e833332c464d8b47193906260c48c23024a30920c4c159184d05ce2c98b0282e332340958c8e82c301140b68c78808b05c40b9816102ba05646248c4b188630dc61c8c33184e0114612417382d631620b8c16718cd05b60b6816b02ca316a0b6c16718d105ae628800318a5059e62f812718c105960a981611899054e0ad81531879056e0af815b1859057e0b1815f183d058e0b181651fc23f7c5fc41658016301a0b1c151182905860a9815d1875054e0ad81531855056e0af815b1839057e0af81611fbe3f745fb4161801630120afc151182505760a981591851054e0ad81531835056e0ad815d1fba3f6c5fa415d8016300a0adc151182105660a98c1902b2056c7ec8fd717e1056e0058bfe82b30544606415382a605647ed8fd917e505660058c0082a7303c0a8caff1815002e57d8bfc801300245ca800a829700245c9800a826700245c8800a826300245c7800a825f00245c2800a800f00245b8800a800b00145988006825b00145978006825700145968006800700145958006800300045948002825300045938002824f00045928002824b00045918002822f2c0457e8b1c82272bfc57d8b1a82232bf45808b18821f2bec57f8b16821b002c57c800881f7002c57b800881f3002c57a800881eb002c579800881e7002c577800881e3002c575800881df2b9400540ed9582002a075ca2b001503a6403800681cf201400340df9006001a06ec801000d03663ff800681af1ff400340c58ff6001a060c7f9000d02fe3fb8006817b1fd400340b78f5e000a057c7ad000502b63d0800a8157185c00340a98c26001a053c611000d029630680068147182c003408f8ba6000a03cc531000d01de297800680eb14ac00340738a4e001a038c525000d01be291800680db1484003406b8a3e001a034c4e50005019e270800280cb137c001406389aa001a02ec4d3000d016e268800680b313240034055898a001a027c4c3000d011e2468002808b122c0014043800e1224002403f800e121c002403d800e1214002403b800e120c0024039800e12040024037800e11fc0024035800611f40004033800611ec0004031800611e4000402d800611dc000402b800611d40004025800611cc000402388d20022010c12d0009007e0028023000d00760028021000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x104e2098b148837106c58a439d873a2c42003c0070f510b9e1738b0a891300043dd448793662c3a242c9d91621120e4f08b108903276c588413382662b1a002c005101111fe4eb8b1088fb277c58844658296119223dc757160d11e64738b0c88ef23bc58641a780c2069a23ac00309ad11ce4218b0888e32104584437d86fa2c3a237c12901ed0bae1758b0a88db04b430f446b824e01021c2c385161d0dfe1bf8b0e87070e0c58743a7874e2c421d2c3a516210e8e1d18b1087a70f4c5894469825217620edc1db1609077e0ef8b0488cf26d45874463936e2c3a230c9b9161d117e41d8b0888bb052c56f445b907e2c2222cc8eb1619115e4728b0c88a3298458a444f94ca2c52224c00915cd110e52e8b1488771d745834435935e2c3a219ca67162910c65318b14885b297c58a40c381862c0a20ac4151629109e1098b06842b085458344258b462c0a211c12709cd10862d38b02883f167458144178b4a2c0a200c59f16050ee63af8b06876b168458141cf8eb22c1a0e0c755160d05ae004846a81730ed41dc8b1e8107073c0418ce5016a336c66e8ce70b662c0c6638ccb196a05ac64d809b1939020e20081c1198e331405c81c1198a1004041816b196e327c0df83cf02ca06ac0c483fb035230c45998c32817332c465a80b902d5020e64d8083193910460bc840f84920862196cec7065a3b22206cb070eae2f143ad4097812e024c087440b9aba1a4c6af4409869e043a064c0c91605101e092880f097a125a0d0c68b034110161e98b1287f70fec62241c18382333a153c2a71f51100e1538fa688030704668416582ca31c21e7c3cf19010ffe41e8b0887fb02740c283c687eb06cc5ab81b6856b39d415a8e76878f049c16183c687432c4c1ee81b906860f4a0bbc69f02ee045c17cc005022509366f5815b1bd108b66de8da11b31072673a88771ced070e3c88754837328941fa8b1083330fcc5bc83d282e32c3c13a843d06f905861168b1482bf2c1c0a082210429056e3ca8b07049a2c120acc141041d054617c8b0a81670e845884047824a125a022cb0f075a09e2005c15907fa05440ad81671a1a057c0e181b9001601140b0817119da336c6778c9b0332011c64e8cdd0aba31ba023cc751912011c64e8c9b19ba336c63e8c7f016616345814047992e321464a8cab197a011c66941b9837232940e480b51971070e0e480b5038632f466a800b19dd0ff60a98d3682b335246a383fd02b234e21fec1671a1207740fa81d182a634d20b3c1d107fa070466a8167038632fa1fecceb0382333c6628cc719d233745a78cda8383059c65d8cb9033205ae0ae8ca082cf05740dc8ca682bb07041fe83ff02ce05ac1fd815c87ff059463943fd879e320a1fdcc410982310a1fccdf7000e37e21fbce31000a38ca1f6c3ed054238fa1f6cb09102238fa16fc2df16063c0419a8f0285bf3c0416f8f0287d30fa45878f79142a3dea1f4cf7906763dea153c2a71f4a0e647d142a7961e0a9a1f1cfc502963f1a0e3cfcd00123f3a0e1c1b91956071c1e78161190d06e60e183e302ca06e21f1c3cf19090f7e5868e230fde38920ebc1d716090f46587834300410f3e63e806118fd0f2666d8cdd0b8e170408b43c7809a01021e2cb09095224f414d43c3894619321e0c5fb0d050ebe58183970a6a14dc08840638d020294031811687530af438e8284814b19f40528680857b1c7c391823c856f0af415b811283c30784582439f87322c3a1cdc41716290e6653d843116290e5e58185a106da0e562d68116872705ec0be810e87232cec0da438783ce040c0db4381823e075a1bdc17d00810dde0408b0286eb2c3c1ee834d06f90dce1d783b1022502260428089021d0dc61b28363021d0dbe16f8b0286db2c0c2d0806d0b390d9e214834b08390d7e4d88b0e86a72c34477826b11c90d1e0f481128683170c2e28b20867f27ac4f389e513d2045c2de85bf16410cf67ac89ed1eb506c60d88b3703690cee1ef8b12820b041413c433990260442193cb070ede0c9a153c2a716150cde3b78756865b242c4828116864f2c1c31185390f220a4a192c9ef13ea2c82190c8e916190c7611e883c8633358c6bc430d9b5a07b46d7430b92c62c32183c8ef175223a2065c0cb16050c1658386230ebd0c0e3f68a2304d1036603a80d90afd083e1078b068603276c5ed89de85fb18a417dc5e10bb10bde5888aa5047e276a098cf8d02623e3a17acb69041d09ae038826a85e73d647ad89fb13fa045a15dcb0d0fda2a9415d40cd9606095c06642f1819a2c0a063cb03167a031a0b1ca6117a2299a030c06102c62c0a177ce991d5904be787812f1e210b8e7d782e285db0d5c20942e997061062172c34b08290a6614c8fb885c70a647db42e193ce279459042df92ce2c3212cc6210c02096216eca9f152a2c8216dc9dd16210b5616a85a285b3195c333864684232c1c1088b6504190b565ce85a484f709ec16a42d795a22a7c3cb8ae685ab1f4c58742cf8c8e02a4322429f853e2c22138cb1113b22fbc4ee407580ea09c408b42a3954a0a8a165c96b097e0a3a163c53509cd0aee14388e484e32c2413880df10710ae635885d8856710bc20b427180ea09c2156c68d0d222c82155cf5907663d6a153cfa3087e3e92152c86b174221a2151c7ed11c90a7e42488511079)) (q (ReplayFast.packedGroup 6 0x11c22ccc4bf1605165e23481108b2b3afc76a45939c2609dc70a4591829208322c7cb0d0fc211dc06f886a85130924144458d847a045c3f0886a8af71f2c22d4579976a191a2bbcf3b0aeb3d447b1415182a2044a2b9c4c506ba0a6426381d105c607d21d5c3ab163d15c61248b028adf2dec18a456d8c42189408845699b1636822b3c4bf0605158e27784228ac3023418f83148abb2c1c1068b5b084d156e2108ba90769152625285ad0b0d14d658185ab0a0e1092299cb15030e14c621784148a532c242548a1108bd11063b78528873f11041cf4511961e1024288408b8ed20c12043c0870116043a13bc2771615122e3e3848a8a5f044429280468a5b065c0ca84b08a571da4294c6230ec10fc60dc83f110c1149e0c6818b0961127e24f80468a4b18bc31681108a4704f40874521943a1a44340430186022c4228fc2470431018e4308865017e018a28ec62b0c52044228dc4a1008d145608783930a29146607e8517823a11ba28ac0fd026a11ba289c117047a1f8c4354511961e118423187cb0bd2045a287c46301ba0d7a285c7c3091114260a487690c4e0ee21ccc399085210c2282c18f01ed1406111808d02f20862204c9e913d6045a1a6c34d081113fe3c28765052513f60cb8195021d046e08d846e899b014c173435586aa130e214841c887f012419f4399873210fc58744b1855e0ac408744af93062614088425193061f9c244414b9276052c3bd8250895b3ccc7a7449b9e663d220fccf231dee07e224ccecd1dc1125e7508ebc892b3a8475b44939cf63a421fdce511cc90fb67288e6a849b09341f643f99b6637221fbcdb31b9d074e0e98d9c87d3361c6ce43e39b0e368a0bbc1771af10f7e69e8d54810b02146a741f79a7a353a0eac1ab09863b3a0d5c1ab09623ae20d5c1ab095e3a8a0d5c1ab095a3a4a0d5c1ab07f239f20d5c1ab07ee399a0d5c3df035607540fb8e1a87bf0f7c72941ab87c606ac24d8de087c7078c24c8dca83c7078c24b8db483c7074c24a8d9e83a7074c2498d8883a705dc1fd8d7a82ef05b40f18d6482db02140e98d5082a7049c008820102d902160e581531a7d010609380850096064402041758d3205d40bb42b98c5a25fc09486010bc60ae2163c8a509de049c35e850d058d0bf609489850d9a0bf2153cad70a3505760ae84cc83130574665818907d2338a0e5c15d03960f8c666413182620a9a264c1310991131626284c889f73d547b444f99eae3d9a27bcf551ecd13ce7958f4089e33cac79f44ed9dda07f2273cec31db513967628ed889c73b0c76c44e19d323aba26fce711d0d13767398e8689b739cc74444d983e639720b9cdd502e5135e6eb817289ab36a46df44d39b563702268cd811b25002e0058d70899f002c6b744cd9996072a0aec4cd02ba328a266cc9f196d071e7de81c683eb3eec0e341dd9f7a3f020e8cfbb1f81020e0418d588353020c6ab400b8106002c6ad416783523502041c4cd03a207d40ee808302ce342a266c1a91a89132e0d48d42838f3efc0e342999f620a62153cfa1054d13267cf82a688073e7420144c79f36100a098cf77026113167ba8130879f3dcc1e7435d9ee20f3a16fcf6d06b907f677f81fc83f73bf40fd412f9df604bc16f8f08825f04bc78b44c39d6a12c674f84af9d1e12b673c83f99cc60fde1ef8e4e83e738840f941ef9c3e07ba0ecce1d03b10fb670c81d487bf07dc1f683f71c2e0f7c71343f787ee38d21f6c3ed1c8105ce6f38172839b37940e641bf9bc606fa126cddf035507de24d81f707f237741268dec87f30fe46fd449b9b8e12666d884979b3612566c284939aee0fee6b081e39a9a074e0a98d3a839733840c4415387d2054c0f181d31a06337c0e5415382a634ba1f4ccc907c7327c6594165986605920ffcc3102c9071e0ff81c707c63f2a0e3c1c71fa507fe0ff83e907c63f221f4c1c71fa104c60988f8b07d23e02098c1311f290f3e1e78f8907d23dfa1e7c1311f250d761ae8f8707d23df21aec1311f2107f60fe82df1e1907f60978f1a83f707ec16f8f0a83f704bc78c41f983f20b7c78341f9825e3c520f9c1f303f20f7c71741f987ee38f20f9c3ed1c9107be0f781f307be38b20f9c3f71c7507be1f68e4683b307640f783df1c5507be1fb8e3883b30fb472241d583aa07641ef8e2883b30fdc71b41d587da390a0b9c17303aa09346fa41d587f2380a0e6c1fd039a09346f941cd87f238020dfc1fb037e09346f841bf87f237fa0d5c1f9035609346f741ab87f237f20d4c1a903e6020c68381d88353054c6994189831207bc0ea81cd1a0906260a98d3082cb06fc1e78165035606240d483fa86a30d74588835113022c3a248cf8303723e12247c9850bc61ae4234448d92ca2c321bdc12700be0dea07bc129028e046c07b41b5844204240da448b8002205c3f487ba87831a2c1e0436f824e0124020433589160cd41b7448b922e0c521e1c129069203fc07b43918d1e0f0a1c3c12700f6017c020410383ce040c1c88386868302640c78249029a086217dc12905f50cfe093837a820b2c3c1d8810485af27944f38341067d05160948145023a03da130c34304c10b2e1658b028013002416b421f8252087a119c2331629084e583820f16ba084a063c0c7019509e613c8b0e84b3262412c429385262c1a20cc4191629) (q (ReplayFast.packedGroup 6 0xbd675f8f511daa1b0c34a4267960e0bd4133428985122c1a28fc1790a3d022658382230112083a376c68b0bce192a375c7ef16191ba63f68b0c8dcf229c58646e5960e088c046820e8a532c243e185288dc70d641ad86c0849f2c1c04c824e8dc32c1c1078b4904291b76541813289a7134c6d28d9889e30dc420943ab961e29e41af40738b0601cc2c0414582020512199c3ab066507f60fe833283b307f427841bf837e07620d4c1a91ad513ce0418d6c86670ccc27941f386663cf20f7c1ef075a07cc72f46db83de396a36cc1ef1cb107ee77581fa8d830274360453d813614f4581445588aa2c122abc09b0aae2c0a2aac09b0aaa2c0a35fc0390d7d0c061808b108c1b183458746d7844602340a4851e899b2c2c21e84cc89572c1c3c884aa8aa318942a846198072186236ac5390f0a16bc1da448b92fa122a045c08b160d094645082508a3304d428c44ff89fe2c1a365c29d1625054e006815280fb128403e451786b6145a1efc4cb07bd10ce55284328d9312344b189551606026418a46c786b20d6c08746c5962a0dc420a4471894a11c2361cee903f51afe35f8b0e8d83027c08746bf881217a42434481962227a43f2848088d3056c2ae40cb8be611a204ac1930bc502460488095021d032658180c9166a032a35dc3ab09e11ac67268e548d5f0cf458842ff85fe2c2a229ced1025f114c772812e8d5b28047ad45878b0a2e5c2c345d58d1e175217fcec705fe3b2206dccdd19b6036c2d98b028d570aac1798b108d53072458446a79cea2dfc73b4499893207e219cc81506711a964ae84bf10c91a8e581895d083d10ee58381c1175e10ea350cb030492032209fc13b027e043a150c2a110222c2234fc4a90efe191234ecda11b6d182625486088d330274258457786ba0ccc2bb434783ce0d1a1e8c2c1085e107206ac899113a0442069cb0f087a09cc1e840b981a6035405c821a8bb30f642ec42d585aa2c0a203c4bd0c4a1274023407d8c4a101a03dc07b00fa043a34ac3331e7511763b68a0f08b90e7658883f307390e9658883f307490ef61de89ed1621115e03084568a2f051c28b4693821610d213bc12308dd096e13b825b16110cde583851d066d1a465888483177a12022fac5f50006044a344c46f071a0e0a343c7eb0911077e4aa830283b72c140ef8b3d03b51a1607e8231035d19fe080837c8cfb2c1c35a8769081919ae51181a48be32c3c08884af0be119a64bd8aa514d119967308e7f1d02072472683fa8cbb0c7c162856e872b16ac1ca4643897e0ed2320c0d301aa2c7a295c7910a550b9658a842905c905c658783db02e118fe21585e28c7b153c31584bb0a3518ee21782e68c73250c4a68b208c6f096c2c984888ae7287443985a489db2c1c2a38ad5081912ae29c83b883ff07fc2b943ab875613b20fcc4ab075607e216fc1ff05bd04be1d5812e89971244265424d875a09320ecc3ad03b107be1d681ee89b30eb426c41a9892206a20b3c49102cd020e248808283a712440b281d2835705941d68491035502160b284910109078e0b2849103c637220bbc49102ca05da0b6c49102ca05b20e5c49102ca072a05ac49102ca02d2268c00b09a113160ff84c4826307fc09844c983fe13221e7c1ff079d0d760ff835c89e712ac27944f1895613c20fdc3ab03f507f61d58eef03f9114e2558f26866712ac794427b8a7e150c088425b84f62c2a0b5c45307de0ccc12d816a8c6b047c23741c383862c1a319c29d1625187e1a18b108c3b05340a7810e8c370c346dd4619960600ec25983968c270e44251868f0c25185e5818081019118563268613976e191a308c4bf14462182109cb070446084a2d9ccdd0b66336a307cc9b0a7a3272180c40912f60c02306c97b0812118a305cb070292091c10a46098ef21912303cf590bea3d6a302cb07049201fc213460382ca12440b6840b063117fe4aa892e8bfb0ad47348e4b1ca917e658883010fda0b8450f847e8b27202c4078110899f27b41df8b10816710f458a82c102fe0b92005c491099e164c6a5816f0166002a2c9c1a9001505be0b78d3889572c4c78e83511e3d124667f810b1a0107fe2488b1282cb059425581fe875b2c2c2c983ad16110eae77983291de102ce0b3808280472c441ce80b300460eaa2a8c5510972146a2fbca57149211fa2faca09140e045a062c0c508f917c63e1835e8a9b15342a881108a9316b425285491746160a2d8c5af0b622c822f7cb03022e12d41cb45ed8fda278a127cb070292093c108433b94260cea22fca110bd60a0219dc33b161d035e1ff80d708bd0ca6585894f06522c22062c0c508fd16de2db85b5164115ee584823d0af6045a2f2cb09047a045c3e584728b37166c23945e3889a10722edc05f0081067e34585e5033e2e6c32645d987aa2c7a2c8cb07048e16422ebc29d1611175634581168b1f115c2c7847700e2045a21bcf631eca0aac7a18f4c83133d347af415d886e119205ac15d016a06222e9ce551cd117467ac8a091eb505be6ae816f1abd173e2868110860f0c1c58645cd9e6e3d322ddc1d103e916e6215841c832304241c1418f831e064408745a78306061408745a590ca2f6443345a3896a21922d0ce9d1d49167e6ae86991abd0eb6709827b1c290eae1d683aa8b3b11dc038845688d3176c234459b9736) (ReplayFast.packedGroup 6 0x1dcc3b382e08f1b27cc7ad4449955a112239dcdb707ed03766cc80dc8e233ac475d44f3960600ec2794421960e088438843f982f215721cbcb03072a10841cb43e389c63afc35d8ed50d8607fe7a18b11161e3cb419e81fe86330c641f1438583a60c341fc41d586ba0b7c0ea437f9d021cea070ccdd01c2336a09acb0f070a2d4c1bf411b826a046a380c701049904fe09f820e8f172c444f487e309051bfe37f8b048f0f07cc7a8470188060fe20fcce751cee1c040fc46a78fd21842332c73b0d4e19923c2ce690ebd1e06013810e8ef737440e643bd9eb20ef47ad47759ace1cca09dc13b07851dc607e863482eb05d46af475f9cfe1cea3aec19d08111d6e0c5818d021d1d667528eba8eaf0c646c641b582f206d2201c31907d10b8e20182e28eab395c734474f9d761d3673f873b1d490b6e20482da837f37340df4575863236346d041ff89ee1a542ba81fe8cff12941ff42bd8d16179c324424b857a092a208c07f04461042232cb0f085619fa15ac2b51c950c8e191846489270fec2494747962a0b040d344498f261122237c10108dd1d0e12480990419031606285d48e832a6c590473d81320a22340c68f0946191a30cc09f0b4d180e58381790c150756098840303a916ee5878039007a17a4306458581fa1ada298cb030f2217ba279c3950c3212cc210cba90841016e02a805b0d01131e58a82c10a6112464f989f916410eb625d849e85cb27ec08b41f990f6045a0eac29905c616ea0b2c4c705c5026e2c2809b05ca13cc0fc83ad02ca12440ea8ee08b370b9404d860283ff166c0ff44938b0a124a270c58509c10bbe2c282ee83a7026c17281d283571614172809b09e606aa042c09b0109078e04d82e503c505de04d82e502ed05b604d816c816b026c05a431985ca0c62268c2e509a1002e172800b1b02365214cc59b05310b8e2cd82e28e77161474a473785ca35fa399c2e51af91cbe2c28e9687531fb4241424b8752092c142441b962a106c5b584148b1714e41ca858a8e5b2c442fd89eb08f91cae07f846e8bdf2c0c29c89630a6a17ba391c0531615018e25f836d00c50fde1fb81be8e130404384465596062574321461b8d4e39822cdcb0d0b362c447d58ab31f59166e7d584551f5916167458b0b058a3a32116cda7045915de2c28b990b11046e07f811a85cb35cc0598d7483032c146cc8da50c35050e58a842905821052059c1811609023e58a82c105c901a65858b1316222c343f28691017a01a458a8143016501a605e80bf00d22c3458887e516220a842cd8a23034a023c08882870911031632a865f018901a606080691621148e76a857687b71a547a84143807e00ec20489fb161e0f6c3914091960e092404884268207050c291405182060142034cb0d0fca01a2394c3f904991c9e07f82788e4b151440c8406868f125424c41b7897a219a028c347022601440db40e78fc6219a05fc0bf01ce1a42391c42904ea0d2c1c2455d960e092404c855c81d309240a0822900fe0862060c0c101d21a42183cb11161a1f9434880e9060d1c7e08080f68da72c1c04c85908c1f026c5818cc50b6605b20e5c1cb0137326c64e860f01362c0a06ecd8d1b421bfa05ec0bd01ba1a42059c0b316250a9e25f896310d902ce059871f160a0a9c58546d18db239b22cdc2a914460a8425e85a4854f00fc588803b0d22102458780e701d22c241538691161a00fc588803b08122c3c2cd8a5b113e069a2cdc69101d22c344aa8476854f0b040d38a5b0d6a0c1c23b8b071606123404c831506520a842cd41a788520d2c1728b6b083502ce38f869116222c1458980b3011e288c06240b3807e00ec2048b0901d22c2c034818101662c2c0348b0f161a06040d38a5b11460b920d3c593091102ce08881a7007e00ec2048b0f14b602ca0d3c3070642069c15386d30da2150c03e8b088aef1b0c2bb4191961e0f740c84721863e020418a406980d2019c190471f96221f9458641cb839602d42d98cc68aa320542a8451f8292147a23ec2db17ba11f238dcb0704422c1c0c381588e3312f438c4021961e044c13980208e33151424f4717960e1dac2064715960e1ad420642b79cea0adc73b4713837e36dc6e6471182f208521e1c11f078506fe27981be849b13cc12641cd89e6073226bc4f309ad05ce27981728e1f29ac2d8470d8a7624f4497470b960e091c10641af821208842d3804d035d0e0e587810707620e0a384c43d035d0ef61de84cf02250d461a88b128e0f12e43784705845611342424703960e182c5a18590814b12fc3c880a48e0339d44418e768dff0c346db45f5899e17d237ec819097a21821f2c3e506762c2223fcb1108fe2fac242464b8c9a2e6c32546fb8eca1dc459046f9896e1a3c340452b95aa1ad429545f5877a17d217dc5870afe155c17d46bd8a1a107a1cec77f02b6085217dc77f084d07ae4c282fa83cb2c44090839c83b707ac0f28b1e82332c140f3811903b51ae635c86bd02211bde2b8855c8deb16f42e182f289e7376c3bf8dd8810713cc04186f31aa5020e0418d6a8de735746af8b611a951bc62a1849e886b10d45f5835e8ddf088404c814108211ade0bd835b0c6906b60298231035e2d8c0d6454f9612116c5cc847285db1ad435b8b05162a113416082ec890f2c3c2438bd508c5152e2a5854f0221)))) (q (q (ReplayFast.packedGroup 6 0xdce22d84f5047904d658a84150735044e587811306e604d23fbc6f5092111ce58983f306ae0f4a129c4bf1446094a004ca1f12d2002222dcb0908b611ca3b9c7731629115622a8b1115662c3224fc80f093d15c61868b0480e301dc038840080f301e420440c3898212fc2b880c2835306a46ae808302ce34e45af8d5e8f831f0458a451b8672146a1bac02b06e91ba6198848d0dd209a231fc17f0c7d05de1ab881081bb05dc06e47d182ee1fda0edc1db160d1ec601c87b0828f00cc0a347b98f722c0a2ccc599160d1ea63b7881284e7255413940bd817a2c3a026c18d009908064be82008d0f25f4343447188e22c223d2c53904691e3e3e88b06823b0d8408e46f18c5e1bc2255c4ab160d0ea61d48b1485670acc58a47238f4a2c52224c7a9162910b61578b128827288422442e986c2065431a42c9962a0ba42094239962a113c5f3842c839f073c583416382c62c520cbc2c9032d087e316821e82bb08e40ae447b869e11ea200c40116051b5e0be878e866b0ca419a415182a23b1a219c43316291a161cf8a790e461a121d0ca2307422c42274c6d7022217cc24743e789d20f9a40dc5dd090d1446587897b14f21442115cb1114461fe4138822b09e11cbe3978b08902b1dbc40045878b56161a387c12d065911de538870e834717540d1443188622c5210bc21708ed105e58185ab00d6105a404cb150eb6131a402c77f0ede109a1d9c39510110cae587843d161e09bc19543a7876620121d1cb11074e2d641d148138efe180a1bbc87508e909ce246896306ee0c5209ac2730269204622687be82a33b2417f8150901323744708416900f2c0c1ca81170a0e105a173cb0b063e012c173445b9732116a402c10b04f1200e585842f05820b9a0e7c1cf17920702309c76f0c46184a400c6230dd9143e58785eb14f2143a3ffc6b514f211420cbc04b032d118e5868955154a1fb444d859c817b17ac53c8462800b02f400243ef8b12160c02b832905cd0fae1f583ef0c811ff6480890916411a1e3e186868ff724f42a442a794460a9a04dc09b1d391fe65888a2308fd087e366821e8fef03740df445788ae0bc213ec95504f919a6769812e8b2f07b409943ab8bd60eaa2a6ca79113619a21bac6010b2d0cae587810906e90576195815c8a3704442a6851a81bb072c2658d530eea03723fac35b06b2021a3f9c2af16251fc604b837a8fdf188c0cf47eb8952284432744238d66108a3f1c58509611f7e58184090d3a12d41da447190ea11c20f1cd9903c512462488f588fbb2c3c1a1837303211f6e589814509610e961a683a48fb32c4c1a183f307a5169e72585a687cf140c21142018fd2142a026c00d040201342354213960e0614109415d87ce0572302cb07044605e430247d78c3a1042220c4a70c290f6631e8110846b1e4422041dd87b208d40ee45d9888e17623eac10103611f4e17784e28e3f2c3c2f0897f06bd1926347864888f705ec38f4401882e2ec420043a5821e0e4c38f41db8ede076a117cb1102420e920edc27b08f506ce58f81db045e06ca3e8c76f0a720a4a0c4cb111e8a0aac0c44519831614623e7cf6b06b91ab63568f588f9b06341b7475d961e179c4f584668d3b27944f3875c88df362c34e81be828f08fc343411d828e062c08e846e83cf079c3e6478d8f1a3d623e6c107036110c62188bef085907366db81cc8f431b643d0473183961cc20dcc1b916251f2674184e08f8f0724726473187be1dd22d3ce610392124a2ccc27b0e2d02262d380888873166435143238e620db20eec4390645071e0ee81c68f8b11645ec83208f6308f43d8471b86ca0d8c38d47c19f32106c21581fe8f7f05fc1e8456792c6159a308c7ed12c618423ddc4bf06d91ee63c8862d0a4a152c35e46f1897a1bc23dbc7ed16191c6e58386c10e3513ce01c84f283f73b440fd4247960e091c21047b58db639b23d9c07705a90e1e76981fa832f065c1c347b1896e219a3d7c23d0b1a12dc2d247ad857204422cbc5250b2d1eae552822b056502a620481170152121a2c2c13d0b090f8e177873307c51ea60ca82328753065c11941f596222a941d441d183a207d23d3c5fb0909016e02d81168f4b131c5c682b2882b2e3420a44ab8ed612aa3d1c0b503ed1e86736879d9d061cca3cdceb109291e660ad828e85c7089c0b042b385820aca16fcf391e9a3d941ae813103a207d417182df1ebe3d841558f2d09351cbe725872e8ee33b0476a472f87da07243af45f580c20a5a0bac1751ab914de7ac85f51eb511b62f4846c835f004c00681ae875b203c29b83ac89af2c1c0c386e4828b0d240c1814483df135c0f7417382e607ba26cc4d709b10a660b984d883bb0a640ee41d185320742270c72f09c11cde3978eaa8e671cbc75441a983521cda041c0830e6d07366e981cc8e3335a439944f189e22c52383c17b0ee103a60c980e8834f069c58a46d7902a1c622a9c62f0e0d14ae2a9852a8dab0aa458946bf807a1afa069c01d0036034a31bc033006a18da310c1790dad11f623e8b1081971884065463d901e18f21c2c6d51605037606e8b04849b0e1412645239d7e148a3cbcb0312c612fc15380a506da08f23cac2c10e41185e58186410c2d1e3e02483868adf0b0418f856e892312447ad4773885610521bdc04d06f5078e0f1824c8ecf) (ReplayFast.packedGroup 6 0x44431b8b050a5a178c2a9810108ca0f3413b866a8cff2c1458982af056204a408785391606017c33f468d850a2c8450d886a8cff2c4c2aa8b0b055e0ac4094804d021d19ee29685e28ccb180417e40078f06001a327c0a7034919162fd858f823e163a22bca230df2068408b419b8336123422b42f981b6038417c83c88207040c409406f80de1022321cb070a4a12aa079c0f305c1051e01a8287028d09762ea86230ed2067c08b84a704ba18c6323810b07ca0df2054c0a9162918361ee81390809105674e8497082914465878a7912f6144408b8bd50d7d047e08f88608bf320343d745f5895201ca2f2c6650ebd155e0888127096110761f9883c87f718c4202437f8dce2c52086c5570a8e083207dc42f06ae107207cc75f06fe186c1fd40f18ba20cb2003c10d01f603e4078868d0df6001a2eecaa50ffd16d65848a110af516a615082a9053a144c5844597873e10a40b14513847a091451184b70a2511ce589813908e5154e15787f1096114664f5881a8a1708fc58a44dd84b201f408844db85420aa430842c988aa2a9416444b9853a2c4a0f6c1ed160907fe7b58b13162a05fc7cc823303fe0d2c3e040a986ae02a21c0cb05089a0e02014c0d1005202c224ec4b308e9106625f841889030a74584447d8282099a23bcd4b08160e5a238c1810ef504fe110813e82c313f40b044618e1e0542227c7ed14461bf221ac8451d8d0d861b085188867136c26e861b1cd910963218b02854f1fb415341f7839607da20cc9630b510ed61da8b0887c70abc158875a876b08f433f85e486732c3c3e589e906710ece37f81be875b11c443a84a507690e5e6a9877486731184587404b809611aa052cb03014a0322187c435161d0c06583879106090bde39e8b0685c736946dd42539cc207243c24235800a2c32105c20b161d08765848e4b0db20872115c39503ad08767968e61039239b426f83e281e703cc2da869c8417042c3498bed08cd08264f585fb04e1081625a8818800b081458480050aaa0264581879109e603d42988963097e00fc150825e840b0a7458941e190222c520ebc76b1085047e02c886a81eb0aa458940a3821603f43224005960a028c0028641161e047c07a829d162503d6584809d01322c0c4b182970a1a075a002c641161e00141cf8b110fda27ac2fd8a2301ea09c420c40a38146047c320809d01322c0c4b182970a1a07840eb8b0e83c32c2414e8b12814700143208b0f0416082458889eb0fda028c58a809f013a2c4c2fd830f0455075e58982a10962154c0948111095e0a1c285411f962a11340028209040a027c04c80691606047c4b185f503ad028e5878b1113d600f401c8aa512f60c040fa80a3162620c430640f5962217ec3fc40a9962a1134164406985c62c52002cb13000a0d8c1b286c08057044419c8822800b0264589800506a219045878209040a155458a802b0e961cfc5658ad10dc62c545888aa51606258c034853501f203d44f38a6b0fbe17e422881230cf6107c582806111aa165c0f0402b962a02645818b13000a0d443208b0f0aaa02a458486e3162208745388a6b00d21cd4015421d962a127411c8433075a1b3414340c18bce1faa05fc67b0cea11f2054c29d162501a65888b0312c6002429a87df143616c433d855a805708d45814005800a2c443718b12800b2c4c0028b1506c60d94360400580561cfc3a88b130dc60d443208b0f0aaa2a945658ad1013e027404c8371160601a405485fb000a058c25f847681532c4c37183510cd500165818aa5050e12e42ad839707660b5c05f80c1000901a601580990e7e2c0c3a8825280572c4c37183510c822c3c2aa8069005600c4300809f013a02641b88b03162a1e44552821f0d9a12042ee823908860e544ce842505ed01a63278b0916261b8c1a88641161e155404f809d01320dc45818b150f222a9434b8b030f2213cc58a8aa5161e228445282870a4a12e42ad821d08ee16ac227806901511a5e21984430e8a12fc23b464f853a2c4a23bc4f3154a2c0c2ad821d0b56102434887e5022e1cb434b8a2108ed11862308bb908cd0fde2f5864e87672c0c3f283b283a7074c18683f68ab7156c581442591c2237421247df96222c0c4b187df03e90f8e74183e2908b1ff47644641813a190404f834d162519063208b09053a2c4a320c84501322c0c3208567161921161548b128c6f261c3f48636908713d42bb484189ea045a304ca110bd61822320cb131622082c1048699076e2c1231ac23f10210eee2548644876f040431a40b98ed2117a052c0b9076e0eec320405b814a016a41fc1110b261bc21dacbd507fd01761b683b500ba045a41ec343080903ae43080eb10d120ee589814107411a0e08b85d500b21a0a261c2c1098520e6254845e906f12cc347821c8f4f27f43d34419962a115420c819316091f163e28b0c906b0cb400181508e1b2574406870c90630f940dc83d28227044c58a450b8fce142a411c0d50d0d208629c8b030dde2c1240fc7cb0535044e2578a79047104160828112875728441d5481d87ba1f6218bc32f062e0c5240cc8750489204e087834d0e55168e43a85a28c4b0aa4589449d8ea21d1411c4047897a20642a28625093a011a385c70b16090eae1d58b0e90232a942198bcb08851e6e09784158f363b4a1cdc4bd0605)) (q (ReplayFast.packedGroup 6 0x2fc33c8b0d16221ef419c85ef05822c4c1b983650aa50dce160837316222c4c01687ac86e710bc20d40bf85522c4a037c1a516222c344f580be80ab2c44589805512f61d1c582405596261f7c33c87bd16222c4c1a587150daa1f64365842905822c343f6876b04ee29e43e18999134627a44d082a1144617bc1b9845b00aa1b7c426852707a201bc58247df8e8e2c123eccb11162627ac3e1874716091f0e5888b0d144607d238ac0b30d6a050a115c03f045513765068646834b137458a87bd1622288c58681a51312261c41f41a58cea069226ecb1116162c3c58982c108520d2c26e827708362c1226ecb0516262c3c3de8b0b0daa1d1c0e084dd162108063de8715161a2c443d6889904011c563de8547161a2c2c587871516261d1c58247c18d6a2c523dec6cb16110fb66cc83ed16091eb625e87ac8e831ad456a854c87df1d5c3994069962a0d5c03440ef81de1d0213ac261074901667ac8f5b0d5a281431c405580aa0164252811f04ea123439083ee812b0b0404a47b19d3a1e7204ac429012909d612d827508b51ebe3af86fc87ff250c43883fe8eeb0ca418f80ae8eb7151c38acad50d4d11063da84408dff395437f4701853a2c221f6c75707d901e63ab831880df01bc03c404f80aa013a37fc6d90ee90666589835703311bee2f583ba843b3e645828181034e1dec10e45898bd2121a027c04f0b111bd601c803d00861442379c80b04a11a9e44d80908c8b352c39880850de518ee6a58cc5196216cc04286f285b70d2c1ab82db161d17de5828d99061a1c022e2c715160d13f63ad8f36899b1bd435585c5092112263d1846f8f22331a220c79d0bfa1bfa20ac30d08dd0fb66d08383861a1c4a097c415025d0c7650886ed0baa110408b402187060082187c0530c750c1672a86fa854719042aa830484d7170427a857e838300b45888b0b02ee2c1207bc4cd1615030e3b487ee816f0f943ec400f801e13f407b40af961217d418e4091927a17fa035ce5707d900d651f830e805b00b45858177160900b6016803501221a9c03581c0812302441438b0c81231fa44c382a1091101ae05b80af0fd2261c5118b05032600042fb80910efe0a74584869d16162c34151826b154a19ac24685fb01320bdc3ca806b0c3a219c02f80c28bef0a7413b80b7015e1fa44c38a2316121a743de8b0b05822c3413586c90cd60ca418f85fb022e1dbc2fa41c19446261c3f48b0704ee070458688a1154a19ac2fd85f7015e0a743b7806b10ce199c33882928bef2c34150814680d72c24412806a8547288c5868aa50cd6255432241c18d4e070424682a312aa2c32151c79516150706583827714461fa415184b70382261c338866b161907063d78a5314b617dc33381c08f5f261c3f4826a8547288c3f48269053a2c22135ca23161a085c151866b03ea17ec13546a796061a9c4b18b0c8d4f2c0c15086a681172c1c35a808a81232c1c048814d0dc106de51181b684a31f0c128405b960612fc02d842487030e0458346a99eb228147ad42b7856e1aa23d3c7c90e3213823c2c40b0f46100a3bac79d0dfe1c6630d8e688de7102c3ab43bb94220eea30cc4b11625076e2588b12806700c401986cf03b5120e58382150c320842172cb11090a1bc417241cb83961dd438c86f303ed11e614e8b1280f31154241807908f101be037848388aa1134241471584ee1c523b2c7290816100a3b0c3190e2606fc186873c8eb704bc41a8ed0899b0c7c2664247960633142d9808482df1dd40b780b483c30a1c0f04137826e091a0d6c43d03591d4605a8327198d0e063b78304832b06541c0474b8996060207dc44d02fe03ea3a2cb1305620abc4bd835110122c2a39fc779107117e64aa85f88e7b365c2014737961212a449e83fe8e672c146cc830d1b42073235fc455089a1afa14dc9a7135a0a6a05ac0b50eea1c6437987a28e63169c23b470f9a72102c398447189a211c20b9c3e90996134c0c081728dff3a1439946fd9d0a1cda270ce8509c11b6e74187368db31b6c73744338db210ca37dc6d91cdd06fe6dc81be835306a46c7459b83523642005c1a90015020e0418d8e8997020c6c843e98106002a1efc59b07d1072e0e583de83a7072c26540b5816a0f7a06ec0dd03a50dce1b98b0881b30d4406c416182c22c5231ac635162904fe09f8b0686eb00d41ba46f98c461e0c3b28760879b26241e6460d8c1a2c4a28cc97f0a31107620e8b128413082458843b782f60eda22eca8908b90eae1d58b0e8de31e9c588466b8cd62c4235fc7ff162918fe1a2863e8d3b00dc3d84697853a2c4a130c09304c1051e01681468403202c100455b901e1bc2259c4b30ab5016e1b6805a87ef188c2ea83f68bff20342ff46938a72331a151c2a316191a1e17e811088e3134c238447d845211f20b9c77b02e511c623881728cff2c146cc830d09a9169e05a84ca85c72c146cc830d05c5119610d80b086f72c343f682168643169c584426185860dea06cc34308ca0982035c82710522c241ff8875047a0364190806d00d615fa026c0110099119605381f4879b18043354277961a150c13b8b130a7e14e45818b0b05820f3414381290aa62c121e6c2a116160a745848687022204a42a98b0484ef2c2c1608b0f08522c4c1a5829d161214fc2a1823f0a722c0c586867f050e) (q (ReplayFast.packedGroup 6 0x1e9c1fbc1c90d610fa67258eb11cc2102c04d43bf9e8a2c447b18f651eb23d6c2e88f4d077e13f21f2ce9d0cd212543b28320874720d41d143e39d620dca1f0c4e50ee20dba1c3c2ed092a07641c3835e87af258c2e782ba879b13ec1ad430f9e6e07cc187843706b30b141ac43b78a4605921d6c16503a104c609883ab89f60c6c1558f428747114c1ae8f37086d0e5679b830e801f003c58543859cc2137c3e3843286eb2c2472584cc86e70bb475d86bb05d213dc36182c507b6071c7b1834886e316541b7c6bb0d860d7e27b83db06b70b147b1835983a20d261ae8164867f126c7b041f383e613e2194c1f31ea50c6e34a84f8861f1a547a943099d823b5a176cebf09cd0ba675f8ed685cf134426a42db87d2134a005c00b09a50b167cb84c484db3e5c26441659f2e0592128cf99098909167cc816484730ca448d8314845f2b5458a420586361dd20f2c35105b507863b483f6833b078458a419586ae19ea0aac1391039054e1ff8b08826f0eb45844121861e2c2a079c743160d00ce0198b06806300c41ba40eb8c762c0a05ec137160d02ee1e68b10814f0d241db409788820802007cb13001e1884582400f812e0c9c0078b0f16062c14589847b04c212c2052c3e504f1025e5858b13001e2c3c0478b1507c62c4a03ac2c30bb500be017819a801f003c589407186721d7a027cb091c960e52012c5a30b19003e01282a9001d009603a8b0b004a2c14586834b0e8e0ba437382b105cd003e586800f1606258c03a8b0b004a2c1414e8b0900e2013c25d86790a722c54066853514f214642d440719606258c150829d161208143f6835102c209140758a1f10e221bc038829d16120a8412288711606081415782b106a20d942968371010e054c0308401070a133c2d5841a80e32c5435a8a79154a144411c850700e22b2c200824b01e61b742db40758552003c58184bf017600945888357053a0a841ad84b106a20d0c00780750bd62c343f08127162a2c241288b0312c629e4243835f014a029c33b88650b4620a44128096814b2c540aa8b0280eb2c345858b1105da00941ab8b15053a2c241508251160a0d64158800f16060d441ad83430fea12c405d80a514f208e45688acb04962c2443a81271616080c4b18a790ed217ac1d5863d06e602f436f8829104a044424780a707260dbc03a812082ab18f4343412180c209b205dc29d14222c22012c2a9001e009405d8b030ace2c32012c769160a055458882b102722c2c2f580250e0e080a012cb0502aa2c445868195001e2c0c1548963034a0a841f98b1514f202ec58582ed045e009437583a303ca0b1411c84870d7e2b445658a0114122814470819d080100965868b0312c60abc15882a116222c5453c8b0b05da2c140908139014a0c24586825116062c445828121130a152c19f8025094214ba19fc4af024e1452184c23915a22b2c383851500a6092c043833f0dbe01842b58400858b09445818963130a152c162850d0f22107a162c63d095d08be00784bf160506565888b05161611343df416192c609a20aac0bb0c461da437d40bb853a2c22052c96310d1003e0408b0d1616003c58880550176029458a82e90e821b9c32e8721091a0c0a05dc29d1611029618f82c1055209cc181400f96162c14158800f04c21b1a007c509161a003c58a829d16122c14158813916160bb40b583f304ae02041e982a107ae0f8412880bb058a080c18482e9025220fc13d82c70ac6018430b80a5088e08ba05dcb0b0a1204e42758b04801f2c2c1ab8b05032e142414e8b090242095c23986190892005400781950f2a055405d81608a130a74584876908bf12a422f42e785ce0d32281c2c70c8513ae383855288930b045828197161a18643ad8448899f2a0c544868c833b06742db825e899b39541298ea4876b24f41da445d9606256435e445b879a20fa211c7f70b7e133220dcb0f0812162411e43d1801619fa1d4c365001d05a635686a9033a05a21cfce4b161239840e487a0872b39541294199959a06621b9cb0f142218a431585f0845714e401e822a86d71b6c38c86fc86d333742e38cda81cf08f40738116840339843da82008677395c73485e483db36bc0f68dac867300dc01c81f8802f005c00c82b685cf0dac1b482e685d32c544bd85dc84031e743e386fe834b2c4c1f983430c19066649d845c82df140c275842282d33d647ad86ad0c0e28142db416187e604e40b440f99eb23d6c2e884cf1069013e5868b051616015402782ed1625013e02a82c1009e09dc589844907521862027c05502420b0433c876b09822c4c07c83f306ae1424584867b080a0abc158852d073e10a419d8161161e16ec3a283390bde095c0278169107205541744095868a025207ccb130a120662066cb1512f60a1c2ee40bf895216d204bc76b1082162a02bc0f91d4901565868b1100aa025c02b8b0516162c3402a80970a7e19e43598b1116261fb4093876b05620dc45118b110cea19bc23f83b903260b2204bc055024e2c3c58287f316260ac41d2406f9aa605ba02bcb1514f22a94452897b02c5015658681a500aa2c54588897b154a29e40b188a10f59013e04b82c10ed61304258819700be11ac02b804f0aee045c2e08395019901560d28b1100aa25f43d640558f7a06945088b0504020694585806f00aa) (ReplayFast.packedGroup 6 0x1ce0398b0f015602cc585808f162501ce039829d162501ce09f8b0900e61d6c5864073815604fc3678b0516121b3441f8593162601cc0c48b111616051c0d38b0f04c212120d3cb030c222c320a3cb11161e0f740848b0b087a0df412d8147161906265878b0b0b0a11245818327087a06bc0ed40739612360c65884411b16074c0418181015604fc3998e9d05b607bc1c282ef0d9e2f447b5839f0d9a164c589883f0382392c582830d1b3236846a58d3903ee102c201873b1dba013c752818914461fa434e8f2f00e62c246c18cb10882362c0e98083030202ac09f87331d3a0b6c0f7838505de1b3c5e88f6b073e1b342c98b13107e2c3c0e08e4b160a0c346cc8da11a9634e40fb840b08061cec76e804f1d4a062451187e90d3a2c2c15581a70d9e1b34584883f0fd2288c311859316262c3c58287490e6a2c343cb84bb04c2029c25841a79b860c9c2fb8b03198e0c8424b83090d8607b458640739e860ce47ad82f3034e288c584855b0d9e12a43b786cd0b2620fc3a48b0d00e6098c0a3882510660b642d241a79b860c9c2fb8b03198e0c841f48b0c827f2c4c14e813f162506267978b0f16223d141558338827f2c1c65881d31b06020c22081811b8a1dec74e8471070a0bbc09f83131dba362c2058d4b0132331458185b3010a1d840278ea5073e2c347b58188827f02ac059813f02b32c1c1108158827f3a746c18cb10882362c6a58d3903ee3714205876103a6020c0c0877b161211c41c282ef015602cc5858b0509920e1c09f8b030ace2c3209fcb0708e603ca055c0ab162a2c2c1608b13161e069c58240ab96260a745868e9d1b0632c42208d8b161e02ac1ae86410a7a1dbc6cc8da11b862c141868713009e3a9458484a90ab6074c04181810ef608042768edd1ed62c4c2068acb07021e0c3c98471070a0bbc79784171d3a360c65884411b162c3c055835d0c8214f43b78d991b42370c582830d0e26013c7528b0903a6020c0c0877b04022c4c1808b03161613b476e8f6b198e102c238838505de3cbc6a582ab063204fc69c844703ee3d142fb8a230fda0c8424b83090d8607b4150869c882f2c447a180bb14460a1c20b84470382294422d866b07ce17ec338823d0542169220bc4910846250c2c1435d86ba0a74589435d81560c4c6a58cb101562c1c04c8cc5160616cc0428edd03a6360c0418441030237143bd8e9d073e11c41c282ef1b16102c3b0804f1d4a3dac0c48b0c83ab02645818567162205dc58241319e5e04c458741919606105c2c341319e6e0ca421b835d02ca04c40e8418981322c0c5848567162236640c440ab81560a74589413f858218fa00bc2ed1d3a111c1b78ea50b2a1d7c00b846081572c3c58980ab16161d1c58240ab96122c2c5878b0501562c4c195813f03aa2c34588832b161e10f42628567160609840c88485869e12c20c8c55b01760a1c58887ed154a288c587810907ba06441be8637056209ec22d839302060f9c091c12305c9075658581d5063111262c2832b04c20ac408743198b0a0c9c581826109610756587843d035e112209fc43d160e05e40d7813e81572c347978b0916262c1424d84c90eb63b7474e81c91cc2392c65881d31b06020c16d84410302136426f82ef061a352c69c81f71b16102c18c81cd073e2c4426284a914461dbc3118aa50fda02ac19684e50d763dac7a18d9908061cec0278ea50ee21b0c1ed81d51d623aea055cb110bf61a2c24280ab0c9907567a184fb065a156c05d82870eb63b745888f2f161e114c1b98f37005a09dc21b8f4d08b607541f382f31ebd13265848b0b161a08465838b110ace2c0c1248211097705342b38b0304c212c224dcb0d1d3a352c6588d3903ee360c2208d8b08160c64582830d161207247308e4b03a6020c16d818109b2137c1778b13039a126c25d8dc30e26013c7528b0b0ede13b40bb832716063b746638b0f05560e7c7978d990bee0c8424b83090d863dac2238f4503da13163f68a2305421a72192c5cb064912ee5868e9d073e2c2c58481770eb62c3c7b584bb1e8a159c581847304c2029c25844bb9dba2c3c155840b061a3cbc74e8d83088e3a94027873b0806366224dce9d1a9632c469c81f71b0611046c5840b06322c141868dc50e262c4c0e980830302073458481c91cc2392c16d84d909be0bbc585838716122c345838567160609241088473829a053c1018552870f3a740278ea51b8a0e7c2058d830bee0c8474e849706123d1458782ab1e5e2c2c7b581771d620e1a224cb0f02120f740a0834303b60f4c0c1868887d33a7424b83090d863cbc1ed8b0f1d6207b41768f590d7627f41b9430f89ca114c35d830e83db2c240e48f2f161e3ac417684950d7619a418d8f37065210dc0ea8f5f095a126423081ed01c20fa20c4cb0f05563ac47a28f2f161e360c1768ebb0d760c2427b86c307b63d8c0ea81891e6e0f940f643399d3a0ce2223ceb105da3aec184836e8883074c23b43498d8607f40f98787058a3d8c1a481d0879f166c0c043cb809e1d62012c96300490ede13683cf074705940e843399cc23ac419c8b0c86e713ec1e682c51eb23d6c0e883cb07460592020c06100810ce672a82011cd20bb41b986bb1d4a13dc3af82c5002e0ce40e38461076d0b7e27d82de8837242c29b43f78db60fdc1b543ff8f92))))) (q (q (q (ReplayFast.packedGroup 6 0x78c5858b151626047416083450ee6063430c4145828a078c13281a5161d051613281e3161e0614166832716262c2c58486d50fb60b0c1fe8b0d00c2052405b82a1028a1dbc2548963160a12fc2a98401051e16ac2d68739059e097a16cc53b0d4d06160f1818504c90b56797830f161d06165878b0716261f6c0a4809d030a1c2a166cb131616078c5818b0f055e0ac413a8b04853f16b414d4265961a09945848b110daa159a14dc4b506ed01c674e8ea5162a01c41f08ad51db909965898b0516062c2c0f18b0f08f6098425840719d3a3a94586875b1dba0f8a00bc1ff00e2005a131c5ad0d1e1272123c08305b5090666e8cdb07921724192421d8206165210ac6310c95084628382d483ff0dac0f6c4470b41078e03382a91625075615684dd1641035e65881f703aa035c69c41d59962091a0ddc79d06e106d64b08412835f18fc1668b130b0a12c20d5c33b1d4906465818117100e141c29e8469051d051e5888a2312f61cb206bc3f9160d02be3618f2f09ca114c0ec813080e72c3c1a1843d03ee021469c80db01c20f74010406796260a740338b0900e6035c2a3893d101a02ba06bce9d1962074c6c18083028e370c2388eb1161a035c58a8b0b16120b040398edd03221fb4582817f01f61eac3fc85fb098a0cb47b5821c8323035c58a8b0b1622149c391414781ae2c2c0a3819116062c540c3842f058204d458885671619064614e8b08828f2c2c06b8b15058214cc1b285531609035e0a38b12818314e43c88190815f2c243b78623095228442fa80af01ae1754060414780ce01cc0a38b0d034e0a7458441a79622288c4bd872d03ea27a42988b050fda02ec2ad86f3050e0a5422d827b07ce045c11e8613096e129443186ef12c2254c3b3840d15960b5c170869b08e9064628385ab0831027e79c8329013e0cf40f9835a8313114c0c441539612156c37982950c261dbc31184a914220eec40a85e104f620fc14383e7054215ea0a3c1530322051c5828585161609842584191864e2c0a0c4c0ab0f0e3cb405983cc828f01cc033829d028d057e79c832881573cdc194809b01560d620a9cb0d00ce2c2c0a98b03097e1e444b18b05051e01841fe815f0b0a12c20afc06700e60a740a3415382a61bbc582415380ce01cc14e81478c461dbc3098b0d1612156c3798a1109520eec14a88010bc20a1c088827b07ce0a842da40679626019c74e8cb100e62c2c0a3815303122c2c033815f160906260c486971611062658184bf1622077c586415f960e2c540c384c705ee09841b1861c82a72c2c0338b07162a061c3914147960e2c540c381d31b06020c2208dc508e206043bd838505de362c6a584c70e3634e420581f7053a1d841cf804f1d4a2c1c58a8187098e0a7458487231622288c1a8808f1e5a0b0476e8b0d1d621cb426282ed1d762c1419686bb061207ec0ff410381c20da423040ab9ec60cf41df406780ce2c4a04fc09f1621018e0318b0280cf0a740338b1281370c6c27d833d1e89019e0338f2d1962074c6c18083088206046e2877b1d3a0e7c5848471070a0bbc58380731b16352c04d893d101a04dc582830d02f202ac5818cc5097e16cc29d895d010a040c0af815902b619541b685af0c0e3dac6cc8da10e26013c7528b0d1612257429d84bf101a3a745858d830d4e075412f85670ae62b24567859f1e8a10d42fb84e50ee20c840ec815282072c1c58480ab1606026c29d8b0502f2203449e8073020628442548529028e1dfc1da82bd0c4e15b410a815b087214345864153892e07ec1af40ab960e2c143778b05160e05e404d80730e4a2c242548a11160e0924406893d013203cc21388050c4e1a7c37680aa82071c9458484a91422203449e82810bce02ae1328541015d026e0338f2d1962074c6c18083088206046e2877b1d3a0e7c5848471070a0bbc58380731616362c76e8b05061a05e4055809b028210840ac815b1b323684389804f1d4a2c3429e8b030ace258c0ea84f31e8a14d43038f6b088d026e6a58cb10156331458185b3010a2c141868edd00ce3cb458481c91d3a074c6c18083088206046e2877b073e392c238838505de01cc5858e611b1634e420581e30ec20c8472b872f1d4a125c18486c31b3206ac3348f3706520c340e48e611b06352c5868eb10ace026c1df82ed16223d14256833f0d7605dc27d83b681572c1c5828179161603cc130814d0961027e7a282de80cf2c4c583806702822c2c21e81af044210b42418b0502f206d413381bb013e040a053c5ab0aed019e0398b091616284425480ab127a20341e287370a520a4414d89a1132626ac140877f0eee1df40c482bd0ada019c09f8b0480cf049c3138b09101a054c49e8b07160a05e40538a2305ba17ec12089e300ce0a7c42386e10f320852053c6271622029c2584189961212a40398a11015624f414d82810efe203458383b5160a05e40a382490132109a0a3cb03097e14ec4ae819081572c2c58480ab160a04fe5838177161a075410840ab81562c245858b05027e2c245818567161902ae7b580aa827f2c1c0bc80f309762c32055c0731e8a02ac059c2ab0d5d02ae76e8e9d1b0632c42208d8b1b8a352c69c81f708161d840278ea503a6020c0c0877b073e11c41c282ef160a0c346cc84031d3a1ca4190849706123ac417683e50691) (ReplayFast.packedGroup 6 0x3b7402c8dc5004a392c5848cb103a6029c73081c916263dac0758d390e1e1de420584cb05b60a6426f8b0d160a035c3bd86d10f9204fc58480a7039239846e28e4b1962074c075870f09960b6c14c84df162634e42058b0501ae1dec36887c9161a3dac0478f2f1dba0164012856716223d1474e82ab073e111c752804f02261b4c6a581f707d904fe5818cc701e61b4c3138d4b033e07dc758813f098a0cb474e839f0b2a02bc75d8ea5009e0fb209fcd3919621de4584819f0392398472581d30e1e132c16d829909be1b443e4840b1e5e2c447a282ab026e1f4466e8cdb02060da42e084e3030a3a7209bce4b1cc21b4472a804f03fd044e658860f07d9035e65881d3099608b406b875681d72c4c58480a700b22c1c5868b050aba2c0c2b38b1102761a640ac40178da23a7472a86ff002d029e1548b12811f01645838b09161a1cfc5898141085a2c140478b03014e0aa458940a78ace2c441e186c102b1024608d81da80b32c245878025162a02445828059161a023c58182c70aa212ba048cb05004a2c5402c8b0d16122c3c39f893d14f22c1c589814101d603d440689550de6024409b8ac9159e023c58182c7097e029c2b9825f0bd213a42438a030b6219543c4866d050a1a92053c0a7073a0db2075cb070a7a14ec37b4091962a1bcc44d80910a8a150435c811280b32c145878b09011e2c0c58680591622159c1548b1280b32c24587873f162605645848025161e2c140478b0d01ea3dac6cc8b030ace3d140e48e610e7e04fc76e8f2d1b8a392c65881d30a7a050c6a5844101d60f3c0b98da10ef6137c1d986d11caa013c1ff8e6907ee01642e884471d4a3a7202ccf6b161e2c0c25f89630e7e3b740c88e9d161e2c0c79681f90ebe3a94223860709e615243cf878900b1050e5898b070282182c1f98699080a055c282413f961e2c1c5848b13160a023c581813f161a1cfc2b38b110dc6056209fc2a9162502ae7968b0f1d4e093c75d86c301563a74159408f8aba03cc3138608802f39a400b4025836e023c0a98025027e2c240618b0d160a050c52881af162217ec3354143836e07040a18b0a838306dc1a58b12836f2c245878153161a2c2c0478b05162607040db80a883830b24588408f82a600943b5813f16122c4c119834b161a023c5e88a5314a20b3c0e082d716160b042618b05089a2c44335845b144613bc1f3823d05ba0a8428985a5066a19c415142dd8952160216bc08f04662c4c012834b04ee2c4458582c10852178c58242cf85522c4a047cb130466023c58542339626054c012876b027e2c245878b05161a08cc5688a51148a2b2c37982cf05ae2c4c5828b0b058203ea16bcb1108b61fb427782d70d210b3e58582c104ee03ec58842339616131c58682cf160a2c4c5848b0b058208cc16e83650aa62c2a16ecb110ace2c0a167c2a916250a6e49489210a25009609f815316120b3c5828025162629440db8b07161602545868b111446193c0fa41b78dea2c2c58882c101f500960128b090952054c3bc8b13160a04fc1678a4514a2294c5838b0d036e0aa458941b783820b740a6814f044e2c2c04a8b1101760a6c3f68b030d2202642628353091a0cd415084b1036e017c13586a085bb2c1c17b8b031616025414d8b10804b2c240a980250e7e2c3a012cb0d1612054c1678b050aba2c0c16e856716221134150802485bb0aa458940a789ea029a167cb13059e023c58542cf859e2c3c584873f02a50b3e58982cf16150b5e16b8576827f0b8416e8153161204fc3b583090952156c39f80c316262c3c1a581c106320c240a98b0916261cfc587834b1616130c2268b0486332c442e2827704b2190441f8b0b09de0b042618581161a115419a87ed050e0a842ce8512816f052405b430f8a3a127c088430985c2054c09f876b05ba2c245868b0506122c442e28b130ace05041108b0286132c4c58582c101f62c1209fcb0905ba2c14589813f161506de3f6823d036e155a14dc5671619009658184bf12c606445898b0b05820d9c58786f3004a097c01d84a50b5a0a6c329865f0cb2123c1d74191806e00fc0c842f3894a0a7a170c2dd161a2c2458582e11626159c5818b05098e09841b284b08593288c3f6872d0bf60d4416487f885c32c2c3918b1082eb32c422086450eae337466d80db0b8205d216fc33d161d0b761548b12859f1c6c263428b89de0a2a166c0b31e590ace24b879a849f1c4418441e39d620bb20a9c1e302a62c4c312806706c20ac41138b0501f62c2a11ac2350a3d078e0f18b111612093c2b38b0c849f0aa458941e396162c0c58982c103c6131c1b285531609078e589824f1612078c58681a705522c4a132c68b0bce188c3f5422184420014207424f82a62c4c5838221049e019c3018b04849f0aa4589415382a6093c3918b0a849f093c589815316160acc22a8b110ede078c58484a90c46185415480671446196c23f87ed1619093e5858b1302a62c2413280670e46093c5888b030ace2c32132c2a91625054e1328b0d02a6078a132cb0b04ca2c4a06bccb101ae183c1278d4a84cb099458481e30552019c58281770b2214f45868b1100fa02ec37983d684cb2c4c581824f0552019a0f1c6cb023906ee24683310b1d063627181859e5e2c3c35581f90375051636788a5088504765878265028a)) (q (ReplayFast.packedGroup 6 0x1cc048809f0dde2c12039cdc30ef61b443e480b9198e01cc72a808481731ad41638963097e12ac32183fb0fce202c1f8409180ce2c3c0128b1500b2027c58482a9023a1ad43b58f2f1dba030c31180c11d622c2415481c91cc2392c65881d30e1e132c16d874b09b2137c033811d00b23a74177809f0c46102c0618d39160a00947b5876b1e5e2c3c76e80b916120aa40e48e611c9632c40e9870f09960b6c3a584d909be019c08e80591d3a0bbc311840b0952030c69c8b0f16220aac7a280251ed61dac7978edd0456258c25f8091054202dc340825e8123352c0fb87570e660e7c0f1836f0b2a024419640b9998e02e46a581f7019a1d5c39940c19b8612ac6638eb1161207247308e4b1962074c38784cb05b61d2c26c84df0ef61b443e4840b1a722c441558f451ed604dc1f681f71a963a7405ccb09039239847258cb103a61c3c26582db0e96136426f82ef160a2c447b580b901810246347829e8063024402c8025013e2c24033811d0552031458680eb162a2a9458587ed161e0f74511855b0d6a0d0c0188b0502820882018c7170a7e08fc0ce860101ae00c2075cb15154a2c2c3f68b0f07ba288c2ad86b5017606741438351130e08fc13d8599024e0f9c0a081db098a03fc395812304f1035e1d389e2818b024402c8b09004a019c08e8b0d0ab606d4062409181222c12055c261096102465858b09055207247308e4b1962074c048844109960b6c6a583cf09b2137c0128b1500b2019c08e809f1622035c35a86ef1b861dec36887c91ed61e946638b0f05563d147978edd015601ce6cc80731b420eca06bcb0501ad033604f8d99198e019c5878b1105563d141548e611e5e3b740128e4b0199035e58482a9039239847258cb103a6024422084cb05b6102c6a58d3903ee1d5c11684d909be0fbc36887c91b32009458a80591dba019c797811d013e3d145878b1105563dac35a87a5198e033674e839f002d024602c8b090ab6009458a8067023a2c3c58680cd154a06d4062809102722c3c1ee841c812302ec582819d012208fa066c067161e2c440d28b0516120aa40e48e611c9632c40e9870f09960b6c3a584d909be2c4404f8eb1004a2c5402c8067023a1ad43d28cc70c46030c586876b1e5e2c3c76e8b0b1ed602e436887c91d3a0302062cb150d6a1dac254862304b206741438987047e10c413d84ef14ea29bc37c858112860752060c39f081632c43878d3916220aac7a281e303da0dbc027859502060cb40b6868107da02dc6e140b981721dea05ec0bd023612c205ec34f0961024658a8127028a0d4404840b99b8609843ed40178816005a055ce4b1caa398436880851611027e033811d161201641548b0f004a2c5404f8b0d014f0f743b58b030a721e442b38b110686055405381b910760fec14940a7960612fc3c88539058e258c0b087e10fce149402d409f80b22c0c033811d0f222c2411585390552030c1508b0d160612fc279896304bd023e15c80cc810b094c0ff40179d620bb45868cb1002e0dbc10e80dc80cf2c141548e9d1616009458a8b0900b23dac58686f303923984758808f0c46102c3b78265142212a476e8cb103a6029c6e18327198e019c13d866505fa17847a287eb0d1e196c1968d4b08820f3c0b9877b09be0e7c17781e30b2a1b0c0fe81891d763a9402783ed010a33741e4855f103d019e5828b150c461dbc2548293013e019c13085850961019e05c86150cc2019a053cb0b00b22c240128b150dde28443b784a901720a04033810b034e098428b84b0813f2c545888aa512f6188c3b7855b0de60a5405d845b14460a1c1f381f502c603144ce87ea813b12a418a82a10409023e0128b1500b22c2458682a91606188c3b78265097e03042988963011e08f43f0886305fa178432c87ea811f2c0c29c84bf0de6258c146850d061d01de7b5809e80db11ec25840599626016403680f500ce2c14189859080db01b402c8e9d160a0c346e28d83196234e40e58d8b1b3236843898077009e3a9476e8b1300ce1b4c58185b3198a0f7c39483210566392c0e9808303021dec37f824f1caa1b64123829908661e9c0f18025011e3ac403b8059160a0c346e28d8300da34e46cc8b1300ce1b4c58185b3196233141ef87290642072c6c58da10e26392c0e9808303021dec74e86ff009e3a941278e550db2091c14c84330f4e078c76e86c303fa2c1c2c8809d161a00947b587db0155023e5888f431ed6029a03bc2a9162501b602c80f500ce02f45824059804a2c54584808f127a2c3444d8b0501ae03ac3bc84a905160164552804700da17d42b381131606189c079406d8fda24f43bc84a905162c1c29e853b160609240ef820d0982189c0cd826b02250166584808f127a03ac3bc84a90516035c4068b05161a01645888131160a2c1c047853b160609242a28b09127a03ac3bc84a90516035c4068291004a2c540a58b0d11360434313811309ea0bec2df85bd00ee01b413f87c4826317d45898343080e044c313856d01e61f9c58187fb097e0a0c418816082271de40cf8955101a08f42fc82a517421f9c12f81110bbe0e42075cb0d01ae2c1458481130aba03aa089cb0500b22c1c588813b162610b4360815881d7159c58140d785522c4a039ccb11a9601ca053c6c303fa0d2419e813080e701cc0ba408f811e) (q (ReplayFast.packedGroup 6 0x99a012cb1305522c140128605160502560a680750961009608980250ace2c32012ceb1161a3d145888113039237145828b13011a11f469c81670286352c205839702e60f3c3bd83851cc2053431380eb1dba2c2c74e829d1c960e7c25880af024e01d466281470ba61d3406c8ebb0d8607f40b6809502c204c450886f308a6034419681570049044e589829d161103ae58680eb05522c4a075c0eb160a096408986051605044e0798611102e0242075cb1305522c34582860516222c140b78b13068605ac4948921123624b4046847d160612fc0ba8b0900fa1de425482c701d6044c3138bc10ada0bcc13e88310505044e03e8b03058e03ac0894175853a2c4a0b7cb051626023423e816f0e7e2c3a0b7cb09053a2c4a0b5cb0d160a18140b5416d96122c14589808d08fa1cfc587416b82d62c2416c8b0282d70a74589407f80fe065c30e8288816f1b442e980b6828b2c0c0b482110c0d02de3d780d9016e05120b0c1611621055e4c1815682c33d1406541599a721e120a3cd99160a051c1c141078192033419e8f450b990416300868281a3129c3478579029501e63d18078814b2c3c311832d106a129c34781070c8e0ec405240cf81a2033c08240cb961e3cbc15580ca81532c540c980a882ab2c0c4ae87ba804b28440aa802482af284425781558ada128415e4025804a04420a9c0d502de00aa0a5c4a70c9105263028b02828f1cc46a58d3908161e8c2ba41458d86032e35d80ca82872c4c0a4800f011a084c3728183096104e61748138827f2c240e48e9d0e9e0f9209cc1fb027104ee30e826682730764065c3db0636032a099c6c30e9a04ca09bc0af1d76165435d845303f604761ca811c8197032406583a2823b04c408e8f4305560b7a091c78709f602f409181c682673aec22981fd026104760f9811c82631e1c27d80bd03a2048e0b2810d8192033408685cc823b02f406483ac82370bd406441198d8604561ed80c8821b0b34797400b8b36002a03cc07907061cf40df40d9849e0362081c4a304c503d64ab841281e7255422740ed9cc2027c05587c70ba503ae58185ab0421015e035805681cb3aec071ce61035503861558f430b9903761e08b9d0341036e3a687c700ad036674e874c816f3ac405b40319622051c018406f8e62169c03740cd9eca1f3a065cf6304d903267b187ce818b395c36c40c19ed6094205ecf6b058902e63e482ec816f138417640af85de0bb2055c7c909c5027e27084e2813b1d5c1164017802e2c4204cc6150429024e1648b1081230f5c58640858ede0992039c145162901c600a83a880cf07bc1c240598ef611c41c240558de60f62027c633000d009635c80ca804303b41424007960a2c4c003817d02f612c200bca230f6e0822003cb1300b2001c0128b1516121d6c586400796162c3400b8073004a2c540338021000e00c63f68aa5161e0f7451180d90de2042413c400780b22c241548025162a008405d8b051e8601cc00b80311ed62b2c568809f03923984033811d1e5e2c3c76e8cb103a612a474e804f1b8601546a58441079e05cc3bd84df073e0bbc0f184c5065a001c1b78eb10b29001e254876b1eb23d6c3c684230d5627e427a857f0c721c7400340558ace288c3b580550dd202f409380930586017c2c984c5019208e413580e6809f2c1400b86ef013d008600b809f01222c1200bcb0b161a2c240128b1500b2019c08e876b055201cc74e8cb103a61c3c26582db0c46102c0618d3900623dac5658ad1013e07247308f2f161e3b747258567010a331c5828d990e96008426c8f4309be0bbc00b8067161e2c1404c809e802f352c0fb83ef073e078c35d804f1612009458a8059023a1dac74e8cb10e1e074c3a5840b1a72352c0fb83ef073e07247308e4b09960b6c26c84df05de3d0c6cc8b050ace331c5688acb0186188c0428f6b0ea6131472586d11d3a04747978b0f00b200945848eb1002e063421181d6809f370c1f6804f00e23a947ad824f04821b0c12683db0642125c1b9409985620abc13a402180ce2c3c15582a900e62c2402c811d0ed6009458a803115a22b2c0618623010a3a7465881d30e1e132c16d840b1a723dac04f81c91cc23b74725874b01722c2415481c91cc2392c65881d30e1e132c16d874b09b2137c04f8b0502d636640338b0f068601cc2b38cc700b2156c0128b15023a0964143876b00622b4456580c30c4602143f68aa5081634e45118f6b1dba1d4c74e82ef0042026425482a1016e06ec14082b1013a042c05540219a9607dc75883ef073e16540578ebb1d4a013c06e843d19ba336c06d80e105f2039407180210bb2046205cc4d91b86137c3bd82ef073e02e45848025162a016408e876b04b23a74658870f03a61d2c3bd839f0392398472584cb05b6136426f82ef161e0aac2b38cc70ab60a1c0618623010a102c69c8eb101822c1412b8aa50952337466d83c904820be42e485cb03aa29bc48181330f8a07c40308114818316540b686c307da0f2c16a40b99a9607dc1f6804f1d4a093c36182d51d623aea055c517040502462c280aa810b12a47638ec9065a2404484868f096e21d423a85c303a901ce5858b0d013e2c440338b0f06860aac7a28025162a01647b58b0905520724730811d1e5e3b747258cb101220f740d28d4b08820f3c1e884d909be) (ReplayFast.packedGroup 6 0xd65838489019900b62aa80a1160d00260048b12804301ec2324009960a2c2c160804f063e03cc07b8b11005a25ec01c8b0704ee2c3455280090c46199415487ed04e6288c3c5872d006a0a740108b0907360a1a01acb030f22016a004c02d009e2c2c16082b1009a024c12d80f716222c34552831f12f61fb41398035009e2c2c18f8b0d058209cc01682b1009a024c12d803900a610bc17580f7162201c45868b0704ee1bcc004807d09fd00260048b0d0fda25ec508863d0122178438f8467147e29c44f287fd042d01c614e8b08806b2c0c14e810316120a840388a11046e042c105875d006a0d4a026c04f16160b040078093085e05fc23d80e106ce0de4043810f0362071402640f3961a226c07b8b1100722c1c56a804f005a09dc0238b0b063e014c401848b052a0cdc3118032807b1b3c1f3402d81e600f40168b0301ee2c4401c8b0704ee1e443d48292807b03dc5888039160e09dc0168b0301e603ec5868aa502260c1c3c88837022e00f422b41179606045c28389630f661162089ca5314b6070a079c0390c462c1a03ec6290c560242016c701161a001c03e889b00722c1c56a80f7162209dc154802d01e617fc14a857d0819040e0cb84b080fb040c0038081161e0774215817f01ee2c445868aa506962c2c3df856f063e0b0418b8053088a112c13982a10aa606cc3f68a23017601f408083d50de209e2081c0070552005a07dca5114b2070a07bc177161503d614a8b14817f02fc58240ef960e088c09d40eb82f61f5205fc5470a760522044c1090359021636b87e280c729ac58a404391362c52006c00d0026022201fc223046a1c0a01ccb13007e03ac58180370072040c11e8479161100fe01f82c1161500fe0758b03007e2c3c1a581870b722c341548b05089a2c442b38062807f2c3407580ef007e14c4042829d161100fe01f804305420a7405f8b0881df2c3402784d7029a053c11380eb160602340778963097e0a3c03087cd096103be0ad879104a903ae0278b1301d60abc58286d70fad03ae1608b0a81d302a439d40a3960a088c0a683410a022c0c0ad830b01d22c4435b858501d605340c186e50c46042c58184bf05420a7458484a90296028c15e83230b6903ae50885d681d3088c1a08b0309b62c3202cc18100b1003e007800680f302d46a5840b00f10386585826f01ed03560c187088097398472584df0095025604a8730819b1e8c04ac78f198d024e585831f0241003e012800f160d001e589829d000d005e5828b0d002e2c0c03a856716220d5c5858b0d160601d42b38b11089a1efa03fcb070c46370c0a384ab198d00863ca82a10375005e5828021161a01d40128b071616065c3ca82c109620a84296848d02520d9403f874708520d540ca84551622288c3f6807d0186005c37883dd0e4d01fe03a802116162c140cb84b106ca04a43ca848d0a5a0a845868b0f00fe2c44049807d098d01fe58282c101f500ae06480e1019900865828b13161a2c2c03a8025160e0aa44068955012a18bc31680eb00fe077c26287ed0056199c32882a500422b54566874704962c3c0a980e905350086583802b00fe035440685ff127620bc416882b049603bc583807f05821ad42e2854d154a1d8c5878399032a0082077c747161e054c074857a81d70b0407d8b10812b0aa44aa8075101a02540128b0701d603cc2628a230fda00ac0e78ad50e8e2c3c15c81530b1a10242fd870503ca1efa075c2c101f62c42074c40908d900ae13b85590e8e2c3c15c802a81a3025c30d879c812b0aa404a40cb9d8e3b241968901121203442538a1703a9027e05585fd013d025604a8b0c8153352c0ac409596160094583807501521e0c51187ed03be19c44068955054a21c4439809501962c3c3c9874700431fb44aa8a23160e2b542e2889b06f609c43b6802081970664077847e81532c445858357089a1efa04acb0b058203ea03fcad301e901d6584829d1625015e02b82b50e9901a658687ed10c212f412c8aa500d1018e14e8b088097174c58481c90fa60e7c2ca8132804b2c4c1548063160a012c0128b1301d22c0c04a8b090ace2c32012cb13055201fc012806300962c4c03a8b0a812b0a74589407594461da43118b0503260c7c054874705822c3c2f5829d1612192c1588b0d09b61fb436483031606195c03a80eb08fd01fe58982a900c6012c012807f053a2c4a03fcb091616030c12c831f05820a8458686c900f9018e5858b0516262c440bb804b96260aa45858b0d16262c1402580630ace2c0c03a82af0c3a104203ec7ed154a288c1cd8069850e163a031c29d1611012e034804b162a00945828b13011a050c31182a1055e0ac40c7807f04522084207821900fa2c0c0ad84bf12c6018c20f836d1076143458784af1422143c25481e080ff2c1402584111cc201a40e48025162a2c44758807f1c96050c6a583d11a72059c23b83cf09b2137c061876908163d145898b03198a14ac3d18edd07de1b4404a83430226029405580cb0d8616541cf8e9c82271da422f4095961e1da422f407f853a2c4a034cb13053a2c22025c31f004a2c14589808d029e053410382030d920254258804b00c20a5a012c025162a135c5858b13029e2c140128b15032605340348b11161a0abc26d807f160503ae22a84f0804b2c1404680250446)))) (q (q (ReplayFast.packedGroup 6 0xf61ca809b020e0022018c15f019100be5858b130562040c58182c1085e00bc26d8b0c805f2c4429381348057188c6a5806f08de0252014cb0702f2182c58940279e5e2c3c1ca83ab00560022011ceb100d1008600d8b0304ae020410d802e802f3cb436181d91e862c445878f2d067a0452003c0071615002e36183330309001e00b802100ea2c340128b07160a156c0478b111626002c00382c30b0a12c2003c017004201d45868159004a2c1c3e080ed16062c142ad808f16222c4c0038085001500865868b1300162c3c00b8025160e029c010813d096209845824021804e00945838b13161e002c00b83dd00ea156c010804d0222049c24282a1002e009458380750ab6009c589800b161e0f74010804d022200f4093827b0fda08ec1d080290ed61f041e984b101fe09e41c782e50062039c3338671077100860058b0f0742005c0128b071626029c1ee8b1106860f4c1508023004204a458282610961008600b8025160e01d40138b13161e002c053855b022200f4010823c80472c4c5878b110686005c0128b070f82009c07680070016029c04083dd02ba01d42ad85a50982022c258812901fe044407d827b008a09e42b183eb07160e341c48061160a031c178832f0486008a045c025002e2c1c5898b0f0016029c1308b0480532c3c0058075096e21d40148b1300162c3c0128b07002e029c09e84b104c22c12014c3a105421692013c01701ee00945838b13161e002c05383dd00ea10f4084808b0016005c5898025160e2c3c0538021000e014c18f8081046200a421e87e700ea202c1ee8343019e1f74058812b004e08f4152827304061614582408b96222c140a48261090a0df2010cb0f07ba001c0968031160a034c2c2802080ff1ebc06c4021863e014c118832b04c21e04010406981721ec2032c4f70235013658787ed0476288c0128b07017601340a186010686035a007c2730735002e5828b1300ca05840128b07001e188c3b4800b162601d40e48e611b86352c69c816708160e5c0b984df0e961dec3e08177011601fc117807d0f061ed476e8b0d1d6202f404f816f1e5e1aec034809900ea072473087af0ba60a7472540998b2a1b0c08e84531d763a743a685d3053a392a034c075039239840128dc3001e352c69c816708160e5c58386230ed2002c0b984df0e961dec3e0807f0f6a05dc03e808b0f0608bc5898b0d017a3ac404f8edd02de3cbc35d81850d8616543d785d3053a392a032c16f161d002e00b8007017e2c340038b13004a2c1c2aa831f01560c54032896102de002c0128b07001e34e46a5817f02ce102c1cb8dc307d9002e0058b0f004a2c1c3b4800f0c463b1c76480bd05a60b44482890b0f06115c30f817c801705bc7978b0f161a01940128b070aaa001c18f8075001e2c4c055831505860dfc7588edd1a9634e40b3840b072e002c265817f013a370c3bd8067039239843da809f0d7601a40128b070a8614fc003856512c2254c03a8b130f821da4311823b021618d4285827b010e11442cb8149056203cc1a682ad013101a60c286c30b2a1ebc2e9829d1c9501960b78b0d004a2c1c03a800f162601945888eb11dba370c6a58d3902ce102c1cb84cb02fe02743bd876901862c3c7978343014a01a435d81850d86165414e839f1d3902ae0b78b0d004a2c1c03a800f162612340328b111d623b746a58d3902fe1da40618b0f1e5e0d0c05280690d7606143618595001e2c4c0128dc31a9634e40b3840b072e132c583817f013a1dec74e829d073d01a67588075001e2c4c0128d4b1a72059c20583970016132c04e8dc30ef6019c0e48e6101561b4414e8e4a80cb009458380c300ea288c08580690b2601941cd811280d301a458a41859e5e2c3c5888f4505560452060c31b018102be74e8eb1015d017e02f8184806b34e43118034830b370c06acb051b32105202fcb13161a2c2c027805301aa12c4585804f063e0ff4161806104e60a5c02f8b0482ff1a4c3d140d584460352070cb0b057e03820bac77f04460c02098c5fb13d61d142f6411b8236002208cc6bb0231045627b8114823313dc08c4115822a0022081c04f161604c40818b0482330464004413180220b04217818b0261032e589829d161103060648008817b01d40ba80ca807b033429f803d16290036008800d160d01fe012800f00fd005e5898017000d002600480c10179029e03a80a7162905f612e8074819f033c00340ed804a140c58a403f82f200fa04fc09f01d9035601280d4811700940454177804a19f458a4175833e01d202bc05701c505be39f80748187030c03a40799a7201e2004c00903a105b658582bf07250596583861d0dc900960128006801305940048244806b00d458a4095812a2c52060c0090181015602a8b14806300c458a409181222c520b5c75b16290586004874682b31bcc58a408b81162c520abc751162900ce0198b1482a7199458a414b86f62c5205dc0bb1629052631b8b14826b002409a41478d0a2c520a1c21f162904ee3c78b14826707ac58a413180121b12090c4ff1629045e1938b1482270aec58a410b84b22c5207dc287162903de4508b1481e729bc58a40cd914a2c52050c97b1629024e5388b14810f2b2c58a407d95a22c5203dcbd1162901c65678b1480b72b2458a404d93122c5201cc6cd1629) (q (ReplayFast.packedGroup 6 0x2c140218b03161609845898013161e11ec2584013960a013c58680c90046010c06c87ed16160c7c00980190042029404c827300a5004e511801280472c1400080951616010c581826116262c340118125000a030c0198110802700045898b0d0192025406c87ed008e004c05280b90126018c02a8b0d00b225844a982ac80b300ec331826880ab001431180c30066044425080688027013c5868b0b063e09cc024804f160a015c02d803b161a1fb46cc82e7162618846e1806b0ef6019c74e80970542047c2308012808f012402b805b009e2c1401d800d00862c0c6cc82e7162618846e1806b0ef6019c74e8097015e1ed41588055160a00040278095161a03640238b0a80ab0a740428045002d014e000803b0192030c1cd811080872c140278b130c42027a019c00101b201ca016cb05009e2c4c58582af04c21f5a011cb051626010c1d2401180b6015c582804f1b3234e405a856901aa1cec6e186210151003e0008623006620fa002cb0d00ae2c140278007000201647a28011198a169c04180230e620604036800f097e1e4429082db1616014c74e807b00fa021c4b1829d1612392c26c8eb1000a0abc1588393005a000429c800e805b05d420f80610a1a0f1c25881290e1201545874005809e015c01d800d16120724046802d000a02843bd80d5086a012a02cc03b001e2c342b380ca8047013c5828001001e1e440368621015500465828001001e1e440368b0b04c20abc07480aa801f015c5828b0b1606331c13082af01d2370c007802300b2004403c405980ae2c14024800d0076008c5858b0304c20abc0748dc3198e169c041800f03021dec02c8e9d012e1ed4057829d1c9601142e986c303fa00446cc805700b600ec0068d391a961e8c5848eb1161a3a74054813f0e52009c03b8321068e00960008a110c2620541964023960a015c01d8b0b1606098415780e91b86331c2d38083001e34e406381810ef611c402c8e9d161e3cb40128f451b3203542b4829d004501c602683db08a603c406040238076012400687b51d622c345848e4b00fe07242e98ec71d920bfc20d8022804b2c1402b803b16162c0c5868b0f144603640988261055e03a46e18cc70b4e020c0078d39018e06043bd80591d3a035402e832d004901760008613161d003e0008007160a013c01d8b0b161a0c7c03d802900ba2c3c094858502f602ec588809501b2120404780a5001e0272036c623000101ae02b80e680bb2c1413084b0802301b4582400196260004582804f1616014c5838179011a088c00886050dca109c0a7820302b612c42b0846b00c20b2a02dc30d1609015e6c180078076001a024c03b1cc1011e052820302da02ec05c404381c2013a01dc2a9162500e63168039087500a60278089160900961008013801a3ac479680d7053a0dd2006cedd0003013c0668b071626023407684b1009e2c140668b07004a088c046800102f2109c02483f5037a0c4421f4001800224a40214001960a013c0668b070116010c589800101de05e4111842702b6020458184bf161602fc03083fc8003013c5828b0d0086033458381790446022c213815b005202040798b0f160612fc4ae8001001a00ec0278013162603345838b0f0146089201dcb091422153c437809102aa117402e81a30be6146a006c04f0002004c58980cd160e2c3c0518225009e2c14079800d008e3d140668b07004a010c0408b03044600a47588b0d097e05e4045842702b614846e28d831a9606a466281810ef601e469c87a3081617dc0628f2d161e2574238805b00e22c2472581c90f9601ac03a8e9d0f5e015c75d8091084a055401d831d019e02b421a4091925a010a045c04f019a02345834047809e2c1458680cd160e010c0408b0312ba088c014808b1446037405e80b1008e0a9c04880df020900360278b0f019a2c1c5898141001a028c25840f3960a013c0668b07044605e4313808d041d010e02184b91611010e582804f161a010c06686050e1a2c0a05fc04f017e1a8a076c04f0446060c0a6820e802b3cb40114011809e004400a818302c9036e06d8b0e80ff2c240e48b07019a3b746e1804b0ae21c4a011c02300fe0462074c7d7009d00c62058d831b8600d42fb400980ae04bc24a81f3093200c400440cd961a1b2c0668b0881b704041a781708103013c040860481a3036c06280d1049d00be3d780ae805700bc01540e7805e0b8c04185a7022e331a06cc02f0475035e017813681a700bc0914035805e00d2025c02f009502de01780b6819f00bc09c4055805e015203bc02f00ed01ce0178072812300bc04840cd805e05aa064c02f02b1031e0178156806700bc01940c3805e054a05ec02f029502ee0178146817300bc0b140b1805e118c58a40ab805e04ea053c02f02650296017837e814300bc090409f805e045a04ec02f01f5026e01780f4808700bc0214099805e0332031c02f00c5025601780a0812700bc049408f805e1142043c02f010d01f6017807c80f700bc03d4071805e01c202dc02f00b5022e0178be916290206017822e807300bc01c407588660c14011403f9a7202d46c18b051b320c3401f856901d100166e280051b8500ee581814502d212ca01bc037007501a63b786148077188c01d876f063901363c384fb021a0022022ce611612392c0e485d300fd) (ReplayFast.packedGroup 5 0x12a4508804b057a0cb2007cf2d161a004c0018b03097e258c0028b0906063d140e48e4b1b320b9c6a581a905c633140378569039a019c0f78eb11d3a02dc07c804a8013012401d805b00ae0004003800d161a004c0018b03097e258c0028b0906063d146cc82e71a9606a41718cc500de15a40e680671d3a0e7c0578e4b0da207247588b0b1b86035402283750ba61b0c75d81fd009a114c1f28ec71d920bfc01a890b0a6e00a400a4005853a2c4a001cb0516262c2c130800302f612c2001cb0516262c2c13084b10076016c003800100ae01240068b05009e366417380131a9606a4171802d1b861dec0338b0b16263a74001843d0052079c075801d006200d40f480d50eaa034415b87b50d8600bc0fe8017009e2c1402480070076016c006805700023a740168dc300262c2c014801d01aa352c0d482e30ef600c43aa80d10f6a36641738067087a03ac0f482b7005e1b0c0fe8035162604a47588019160a016c000800700ae003401d80490026288c58680d91d3a00b46e18b0b0052007406a8d4b03520b8c3bd80310eaa03443da8d9905ce019c0f482b7005e1b0c0fe8b13000a3ac40598131106a00242498e4d0192003a00cc0db0045005e7a2829d0031000e02d8057160a001c024803b001a00047968d9905ce004c6a581a905c600b46e1877b00ce2c4c7588b0d1d3a00ac06a8097015e1aec00d8003003e012402b805b160a0034003800100763cb46cc82e70026352c0d482e31b861dec0338e9d0056035404b80af0d762c3c5898eb1161a03645118131065a16543618017007a1614229803101c9007e5888f450b0a00c43aa80e301a23aec361802080370004024803b00ae016c006804f000e2c147968d9905ce004c6a581a905c600b46e1877b00ce3a7401580d5012e02bc35d8b0f16262c2c00f82310b0a03f47a1801b00a1006601d805b001a015c58980051d62366400c4023827e009a010c00d1e5a01c4587401f80ae016c00380490076003400080131e5a36641738d4b03520b8c6e1877b00ce3a7401580d5012e02bc35d8b0f1d622c34018875501c6034475d86c3007a114c02e84608027015c003804f160a2c4c3108dc3002603545868b0b000a00740148b0f003e2c2406480010c46156c007809b014e19cc01c401f853a2c4a00ecd39018d004e589829d0092013c582805700b600ec006800700263d146cc82e7162618846e1806b0ef6019c74e8097015e1ed47588b0d16162c2402283750d86002c75d81fd009a114c7638ec905fe242c29b81151e5a00a4012401b801a3ac400d801f003a05441de8064803304fc06940139626004c14e8b088027))) (q (ReplayFast.packedGroup 2 0x2c140278003160612fc3c88b0d12c633145898b0b0012028c1578005007e2084158841f04060104087400580ae016c024803b001a003c02d800700ae000401d800d161a004c0018b03097e258c0028b0906063d1406487b9039236641738d4b03520b8c662806f0ad207340f78eb11d3a2c2c014805f006e) (q (ReplayFast.packedGroup 1 0xb9c0098d4b03520b8c0018cc500de15a40e680671d3a2c4c5858001161e00a40088097015e1ed458184bf161a258c58480450606002a000c0070002) (ReplayFast.packedGroup 0 0x16260a74003804900ae016c006803b1b32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400001080000040a0002000000004000000084008000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400001080000040a0002000000004000000084008000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400001080000040a0002000000004000000084008000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 75, 86, 91, 122, 157, 173, 175, 182, 207, 212, 234] 0x400001080000040a0002000000004000000084008000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
