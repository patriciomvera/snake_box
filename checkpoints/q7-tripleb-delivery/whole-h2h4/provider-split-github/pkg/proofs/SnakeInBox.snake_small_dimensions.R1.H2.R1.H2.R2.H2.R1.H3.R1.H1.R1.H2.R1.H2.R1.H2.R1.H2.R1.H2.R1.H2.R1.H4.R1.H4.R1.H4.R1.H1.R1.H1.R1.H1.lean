import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x115623444)) (leaf 0x1622bc5382f)) (.fork (leaf 0xe615429813) (leaf 0x1fa3b4758cd))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x106a0b) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1468dc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x133e604be)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2d81f) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x150870)) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xff5f73ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x124e42274)) (leaf 0x1e22c456831)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14b866)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x102145) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e25c4781f) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x141e7c284)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16224446889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x15787e)) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 28 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 37 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x138840)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x157ea8290)) (leaf 0x118a2f)) (.fork (leaf 0xe21a432849) (leaf 0x6704e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c32863) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13e2444788b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1538f6)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12c651278)) (leaf 0x1e62dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63dc798b3))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x12622c41803) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x14d86a)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43284d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c48821) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x148689288)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d432835) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 47 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118e2a26c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3b4728cd))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x15369f28e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x5))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x10915f) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44688b) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x176ee65ca)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x128649276)) (leaf 0x1762d459833)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63d4798e3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043e879) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14c868)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x144e82286)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16625449883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2b9)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1762bc5588b) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 29 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 56 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 42 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(start h 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1398c2)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1a233448851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14a8e4)) (leaf 0x19631461883)) (.fork (leaf 0x1d61b435863) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1418d2)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1558fa)) (leaf 0x1a23346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1d239c54869)) (.fork (leaf 0x1722c454889) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13065927a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742681d) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19224444809) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x16bed029c)) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14be9028a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x111195) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 53 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 44 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11762726c)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1da3ac5686d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a869) (leaf 0x1f63ac6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x150e9a28c)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee19c23827) (leaf 0x2023fc7d8bf))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x134e624c2)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1962ac45883) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x173ee02a0)) (leaf 0x1d633c668cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x126645274)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b616c2981b) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x161ebc296)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d2394718a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x142e7e284)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea19431845) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23646a899)) (.fork (leaf 0x1a22c448889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x18ff1862e)) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d439865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 29 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 55 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11ee36270)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c855) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0xf61cc3585b) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15a6ad292)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d21a432849) (leaf 0x79072))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e26c4581b) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13b66f4dc)) (leaf 0x1822e45b899)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1548f8)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61ec39863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d22a453889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13d84a)) (leaf 0x10d1b3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1f63cc718b3))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18624c41803) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1696cb29a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16629451883) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x14968b514)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 48 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 39 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 52 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 43 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11ae2e26e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3945686d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1488e0)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x4e01c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee35c63897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1528f4)) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xda19426845))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12a64d276)) (leaf 0x1762dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043c841) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1656c3298)) (leaf 0x1ca35462845)) (.fork (leaf 0x1da1b43584d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x109147) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844f899) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x146685286)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1ca1a432845) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a626c49883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x63e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d432855) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 30 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 42 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(finish h)⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x122e3e272)) (leaf 0x1822c456891)) (.fork (leaf 0x1b61742d84b) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1181d1)) (.fork (leaf 0x102a03) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15e6b5294)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x15687c)) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13e8cc)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a81d) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x11e23445883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x14f8ee)) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x14ce92522)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1a433827) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc33837) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2c4578ab) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 44 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1368bc)) (leaf 0x1622bc4782f)) (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668ad))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b875) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x14fe9828c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce19c31827) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1346614c0)) (leaf 0x1722dc4b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x172ede2a0)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x125643484)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1616bb296)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x19222424809))) (.fork (.fork (leaf 0x105145) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be27c4781f) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x14267d284)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16228448889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x18bf102ae)) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d439855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 45 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 55 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 33 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 50 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 41 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 62 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11de34270)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1e23bc678af))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1498e2)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x6b056))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d88b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13ae6e4da)) (leaf 0x1722dc5a839)) (.fork (leaf 0xce19431843) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x104139) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x17e6f52a6)) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1622a453889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12d653278)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba35469855)) (.fork (leaf 0x18622c41803) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x168eca29a)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f821) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x148e8a512)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16a25449815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be3446784f)) (.fork (leaf 0xea1942a835) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2b44682d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(filled h 42 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 39 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 58 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 52 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 43 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1378be)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a845) (leaf 0x1da394668ad))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1546a128e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32849) (leaf 0x7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10c15f) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be35c63897)) (.fork (leaf 0x19a2b44888d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1776e75cc)) (leaf 0x1b63346588b)) (.fork (leaf 0xee1d439863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x12964b276)) (leaf 0x1e62d459893)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63d4798b3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b635c69853)) (.fork (leaf 0x2022043c871) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x164ec2298)) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1b43582d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x145e84286)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xda1a432825) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2bd)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 34 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 42 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(start h 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x121e3c272)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1101d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15deb4294)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c4d897) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e675282)) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1857032aa)) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e23a472869)) (.fork (leaf 0x1d22e454889) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3646a895)) (.fork (leaf 0x19226444809) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x16ced229c)) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2a4528a3) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14c691520)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 49 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 44 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x117e2826c)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0x1e23b4728ad))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e434839) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1478de)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13f8ce)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfe17c2781f) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2444688b) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1518f2)) (leaf 0x19e3346584b)) (.fork (leaf 0x10a16f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13b846)) (leaf 0x1762d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3d4798e3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e635469893)) (.fork (leaf 0x2022043f879) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1626bd296)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b435865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea394718a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x143856)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xca18c22825) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x12e25449883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2b5)) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 29 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11fe38270)) (leaf 0x1822c457831)) (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466891)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15b6af292)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3686b) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13be704de)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619431823) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x181efc2a8)) (leaf 0x1a2334658c5)) (.fork (leaf 0xe618c29833) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12f65727a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14e86c)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1662ac51883) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x149e8c516)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 48 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11be3026e)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c234467851)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x156ea6290)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x5b036))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x140850)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17aeee2a4)) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13c8c8)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x165ec4298)) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43282d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea39452865)) (.fork (leaf 0x1822844f891) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x144858)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda19422825) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b634c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1622b45282d) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 30 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13a844)) (leaf 0x1e22c456891)) (.fork (leaf 0xf617c2d853) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43d875) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15eeb6294)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d639c718a3)) (.fork (leaf 0x1be27c4d897) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1428d4)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1887092ac)) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1d239454869)) (.fork (leaf 0x15e2b45588b) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13365f4bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xfa1742681d) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x16fed829e)) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14d693524)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1a433847) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104177) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1622bc5388f) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 49 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 61 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13683c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4758ad))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x108177) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x14f69728c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13466127c)) (leaf 0x1722dc598a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1508f0)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x125643274)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d83f) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x160eba296)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x15222414809))) (.fork (.fork (leaf 0x103145) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x141e7c4f6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219431845) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1c23646a899)) (.fork (leaf 0x1a224446889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1578fe)) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762b4558a3) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 45 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 33 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 50 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 41 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1388c0)) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1e23bc738af))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x149862)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21a432829) (leaf 0x6a054))) (.fork (.fork (leaf 0xca12422843) (leaf 0x202384688a1)) (.fork (leaf 0x1b627c4d893) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x102139) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15e2444788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17def42a6)) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x15229c52889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12ce52278)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1686c929a)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x148e8a288)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xea19422825) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d42a835) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17a2b45282d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 58 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 52 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13783e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x1fa3b4728ad))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x153ea028e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0x85))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1376674cc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2344580d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1776e72a2)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021c428831) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x128e4a276)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63d4798d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043e841) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14c8e8)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x145683286)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xea1b434865) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2bb)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 38 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 56 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 34 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(start h 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12163b272)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1f61ec3585b) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x15d6b3294)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13de74282)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x184f022aa)) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22c454889) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235462895)) (.fork (leaf 0x15226444809) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x16c6d129c)) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14c69128a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x114195) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 49 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 40 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 53 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 44 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11762744c)) (leaf 0x15e29c4782f)) (.fork (leaf 0x101153) (leaf 0x1e23b4728cd))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43a859) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x14785e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13f84e)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x151872)) (leaf 0x19e3346588b)) (.fork (leaf 0x108a0f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1de39c53867)) (.fork (leaf 0x1131a5) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x126e46274)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63dc7a8f3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x161ebc576)) (leaf 0x1ca31461845)) (.fork (leaf 0xe21b43582d) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x142e7e4fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0x112a23))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2b3)) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1d62b45588b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 29 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 41 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x11f637270)) (leaf 0x1822c457891)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0xf61cc3583b) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15aeae292)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a432829) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13be70280)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619431843) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1816fb2a8)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61ec39853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x13d8ca)) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f63cc698b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18628c41803) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1696cb594)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16629c51883) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x149e8c288)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21dc39867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 52 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11b62f26e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4668ad))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1566a5290)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0x5602c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1386694d0)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f821) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10f18d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17a6ed2a4)) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13c848)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e635c69853)) (.fork (leaf 0x20220438861) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1656c3584)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43284d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14227c4c821) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x146685508)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d432835) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 30 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 51 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 42 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12363f272)) (leaf 0x1822c456831)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15e6b5568)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1568fc)) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1d239464869)) (.fork (leaf 0x1762bc568ab) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13365f27c)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x16f6d729e)) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d69328a)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x110a1f))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4784f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622bc5588f) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 44 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x116e2626c)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac6686d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b839) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x15069928c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x134e6227c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19626c45883) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1736df2a0)) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x125e44274)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c4748d1))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1616bb574)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b435865) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14267d4f8)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1b235464859)) (.fork (leaf 0x1a228448889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x18c7112ae)) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439835) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762b45588b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 29 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 45 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 55 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 50 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 41 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 62 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x11e635270)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642a849) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x159eac292)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21e434865) (leaf 0x72064))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x154878)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1722a453889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12de54278)) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1aa34c62895)) (.fork (leaf 0x14624c41803) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x168eca592)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14e29451883) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14968b288)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d432825) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1da2f45682d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 31 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 48 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 35 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 52 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11a62d26e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3946686d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x148860)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c32829) (leaf 0x87))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x137e684ce)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842f859) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19a2b44680d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x152874)) (leaf 0x1d63346588b)) (.fork (leaf 0xee1d439853) (leaf 0xba15426845))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x129e4c276)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043c861) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x164ec2582)) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2682d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x104147) (leaf 0x1d2394628a5)) (.fork (leaf 0x1822844f899) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x145e84506)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1b434865) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x16626c49883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2bf)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 30 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 51 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 42 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12263d272)) (leaf 0x1622b454831)) (.fork (leaf 0x1b61742d853) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1121d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15deb4566)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2844f89b) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x185703604)) (leaf 0x19a32c6284d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e84c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14f86e)) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc2782f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14ce9228a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622bc558a7) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 44 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11862926c)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1aa15429845) (leaf 0x1e23b4668ad))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x152e9e28e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644b889) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x136e6627e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2444688b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x176ee62a2)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c437851) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13b8c6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b635c698c3)) (.fork (leaf 0x2022043f861) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1626bd578)) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1438d6)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2b7)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 29 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 56 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 50 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x139842)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e234466851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14a864)) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac3182b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x141852)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619431843) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e23c4580f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15587a)) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22a452889) (leaf 0x1328b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12fe5827a)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21742a81d) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14e8ec)) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c71867)) (.fork (leaf 0x1c62cc51883) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1458da)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10e195) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de37c678cb)) (.fork (leaf 0xf21dc33837) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11c63126e)) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1e23bc758cf))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1576a7290)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x6604c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023846f8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1408d0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11718d) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x153876)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61d439863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12be50278)) (leaf 0x16e2cc51833)) (.fork (leaf 0xba16c2a84d) (leaf 0x1f63dc798d3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x165ec4586)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ca31452865)) (.fork (leaf 0x1c22844f891) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1448d8)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ca1b432845) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d432855) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da2c45688d) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 51 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a8c4)) (leaf 0x1622b448831)) (.fork (leaf 0x1b617c2d853) (leaf 0x114a27))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43d86d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x15eeb656a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d639c71863)) (.fork (leaf 0x1be27c4d88f) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14167b284)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe61ac31823) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x188f0a2ac)) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x133e6027c)) (leaf 0x16a2944a835)) (.fork (leaf 0xc217c2d84f) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1706d929e)) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2b4548a5) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x14685c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x105177) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de2c4578a7) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 49 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 61 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88415843c1901a377c4074305855e0c120bcc17903fd0ece694820f0765071e0e38d22876717442de43b1980a1efc61983a193122faa1cfcd21073a36741e1439d878e34821cdc4851a4105660ac8d2686df0dd41b781ea837f2a6c0df8aa087331e740f64397858a085415b43958f3620321c9c2350ef21f143b8438d9a4a25a454d4385954637fc5504379940237f4502436d9a32021416280f486d7284450581fe86d317d42da43678bee332468e435f95560d7a1b2caf115d634d21b1c467089e0d86201840503d5071e0e38a7f06bf2abc0ff435d902e376c408411f823a047c0fc435b995216f21acca3d148207b21aac48b1a4a2aac5524353940634820e3cd2314f6071c53f434f88020ffc0f5434d879a0f4c0fc434ba3924762156c2ad20750d1e1569038868b0ab481b4341855a40d212dc25b1ea50cf612d8f508677096c7a7433984b63d3219ac25b1e9509961328f44866709947a1432f84ca3d02194c2651e7d0c961328f3c84db09b4793432184da3c9218dc26d1e450c661368f20862f09b478f431585523b1a189c2a91d890c461548ec2861f0aa4760430d84ea3a92145c28b1d290c2e1458e92851b0a3474342ab851a3a12133ce770556099c734430785563992182cd1506a9056e688815a808734440214303866a349a17bc96b17210bce40b8dc710290b863ca8814859f1d743af8d34859701f40f542c7a09a413c157c96d1a490ab6817800120610a4e68e82f30f3e2242144c07b00e507460e887f280ab347c1d28055075909f63848d2484db3c6c11a8f1c84cb3ce43d08f3a84c73ca46b78f2a84bf3d547ab819d833a1f0468d425b9e8e08f47a440fd81fa3bc2005c00b1e023bc412f800b054e0aa4780825b1d6e3b1c76c800b1e063b84775425f9d963594766425b9de23ab46ac8eae80170ab413182a91d920a9c75d82931d560a2c74d828904be0994136827d04b6002c8eb91d51c55002e0058e3884b7096c723427d84fa3942136c26d1cbd09961328e6e84bf097c73f428985123a32131c2a9054e09d4145828d1dba3b7c7668ec71d6e3ae47578ea71d2a3a1c157826704c6399c7348e631cae04dc72a42af9cee1cec73942ad9dc23bba155c2ab1ca6087c72a42ab84c6395a154cebd04763afa153c27505263aa213ac2a7055209d413382631cf239ec7398e671cd2398c72b81351ca90aa61468e88854f0a2c74b429385260a341448e8a85270a2c74c428d9d02000c741428b9d1e088c748428984be09d473e425f84ca097c736426584da099472e426d84fa09b4727427d84fa0a248ea91d31c510a260058e3684fb096c722427584be099c735425f84ca097c72d426584da0994726426d84da09d48e991d11c4d09d60058e3484db096c721426784be098c72c425f84ca097c725426584ca099c8e891cf1c49099e0058e3284cb096c720426384be39241318265239a472c7104265801638ba131c25b1c79097e12f8263239e47347114263801638c212fce3f04b7345471d400b9a2238b2004c0091b7e002a12cc0091b7a002a122c0091b76002a121c0091b72002a11fc0091b5e002a003c0091b2a002a002c0051a8a001a11ec0051a86001a11dc0051a82001a001c0051a7e001a000c0011a7a000a11ac0011a76000a111c0011a72000a10fc0011a6e000a0ffcd171a2634c20fccd151a2234ba0f6cd131a2e34b20f5cd111a2a34aa0f4cd0b0015079e67f800a83cb335400541db99a6002a0e9cc490015073e620800a839b260400341cb92fe001a0e4c97d000d071e4bc8006838b25dc00341c192ea001a0dfc973000d06f64b88006836324e400141a9926a000a0cfc92b0015065e494800a83271ed400341898f66001a0c3c7b1000d06163d6800683071eac00341818f52001a0bfc7a7000d05f63d2800682f71d9c00141798e36001a0b9c719000d05ae38a800682cf1c4400341658e1e001a0b0c70d000d057e364800682af1b1c003414f8d8a001a0a2c6c3000d050e3608006827f1afc003413d8d7a001a09dc6bb000d04e635c8006826f19ec00141358cf2000a093c0070cee001208cc0070cea001208bc0070ce60012085c0070ce20012084c0070cde0012083c0070cda0012081c0030cd60002080c0030cce000207fc0030cca0002077c0030cc60002076c0030cc20002075c0090cb2002a074c0090cae002a073c64900110396322800881c7181c00440e1893a002206ec49b0011036e1b6800481b30dac00240d586ce0012064c3650009031e1b18004815b0d8400240ab86be0012054c35d0009029e1ad8004814b0c6400040a3860e0022050c3050011027e0c38004813b0614002409b83020012045c17f000902260be8004810705ec002408182f2001203ec13d000101de09d800080e304e4000406f826e0002036c0ad000901ae054800480d3029c0024067814a0012032c0a30009018e04f800480c30274002405f8136001202ec0670009016e032800480ab018c002404d80c20012025c05f000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x96612c864081eb03d468c460784761c7a302ca811a4517f65518d248bf32a7469245ef954a34922f4ca7d1a4505d63d08d1502e9024e13e8d1501250c76000831c8bcf29fc69145e3847e2c922efc9d91a3d17764eb8d1e86f30de469045d9940e34822ebc9ff1a41174e5008d2089db13b469345cb846a050220fc41f1a45108e2118d22893f08fc24f45c5844601ca07cc0f91a3103c60788d1881e703cc68c40f781ee34621d2c3a51a3d16ee10f802c87470e8c68f44f589ea349a277c4ef1a4d13ce2798d2683bf077c68d41d983b2346a0eac1d51a3507760ee8d1a8b6f08d43b8427784ee3472184c007061109ee13d8d1c875b0eb468f43ab8756347a1d3c3a71a3d16ce3f78d1a8b631fc468d45af939e347a2d6c7eb1a3516ae4e88d1e8b53096468245a793aa347a1dfc3bf1a4115e65508d24870b2a6c69240098012343218dc5b71a510c461c28d24851b088c36e40419a361efc60287ee807f010401f8d1f0d2e346a05cc31b01723c3c7888f071e0a3b8468c81251de23bd4772828d018b3b2c0628ecc81730c4477885791a323b84772828d1d9602e476645a38412168617382bc891b437424690de83af075c68d459f88da2bbc228459b9f12208c7c544ad895a07aa2ccc0090c4a192a2c9c21f13161ac434545919a3202dc09180f285c3206c170458f86ba0fd440f81fe8b1b2b0c5648d348b1301740fc4587985616165f78e0517cd14b62968e7486230c4477c451b8a3646722c1c51b233515e61888efa8a2b145475045078a0e3ac22bacc1d17dd15c64e98d1e849f092c6b8824e8adf45dc61691788adb054c04f824c87ab42741ea909e8acf3f644528fda8ab3437455890de8aab347c1d280c7074d154e48786a5102d152e418820503fe00140fc4549a02a0bac80945439fce3fa47ec8fdb1f9a36447e24541a13a284c84f453f911e347222bc44d1abe115a1d4cd1f075a35241d4453d86c2170227ec36b09fa07fa29dc0cf0c5a0af229cc4531b42113229bcaad155234d229aca4306d30da469445339a3203e46a480f48a6316040c885448a5f265c34889d0890f1f143e581ec85d70bac48d8d1c881f0b2415943c5845608a40f54313890a121c186c7070e910aa62078d28854f1e7c406427598560e52136c1590935099635986b5078a3482131c7d90fb607b212dc21f0d1503f63ea87cf03d9035e84e83e5213d002e131852f04b609941458f3704da0c4c186800b04ea0a9c1548f171e0a3c647658ee101fa3b2c7828e9d01ae346207ecea51d7203f47668f070e6a3aba07ecec71d6a3b1476d8eeb01fa3bf2186c30d1daa3b8477443139dc20c4c7758eff00163c62297c25f1ec1098e7ba8f730a5e3d8c1318f648a5f0a2c7998333067a0c8612f8f5e85170c8429783111dfe0a2c1898eec8a5f3c541888ef91de23c4c7838d691e090c461458ee11dd10a361338ed08517099c1868ed684cf0c44297853105160a3429682668a631454751452f8a0e3aca296ce730d6a39c2293d021000e408a292d05b000a4172290d0690a4241a41bf906a8a43347c2909069071641aa290cd21131a41aa28fd10b0822443228ecd2722da12648b7451ba33213248cb4519a37209648dd4315a38200248e14313861a3b6c18a8507054e3ada186c3130a32145418645198a0e3ad228ace9d1a32021c74f427384e63472284cfd9053e3f6a283cead04fa3aba282c23b03f114063ca881289fb25344ec44fb95f62be469a44f99142227c1b544f780020ddc27b44eb942a13aa27bc327063913c68a8852522a513ae50d81fe89d3132c26f44e78f4209f4445827287e70fcc5098d1e89cb3484619839509ca259c27044e5897a27f2270c39503d9137e4cf89a5089d136e40883f502be07fa26cca791a45081e1038d3287eb20340be881087d70fd41f581f889af16ec69444d1921e1d22267c7ed1a35132e4c484671a3d13262eb8d288987033c242845081b3082c10681ea80ab347c1d680551a4e13d427680d90985131e08f803901e5130e04d81f8898325ac552421d843a06b431882e7056112f64ce89a303d912de28a851703f102ee05d80bf03d50f266908411079112d65138a3103fd05863a681610e9112ce1a683a6894f0acc15e8d9311dd09e613982790106129614181f889432b1c56581fe893b20ac69a449b8492354412644998ace301c68f4497907a20e469a4491902a370c409448d957e2ae40ff448b97522eac69a402f805e346223ccb8508ef2a7c6924473967a2cec0f643c387863482237cf8f1f4911867ec82871fb5112637d8894888f25a4221caa51b9a2a7a220ca831a4510f625483b288772a946e78aa28873149c69944378f362e4221ad1810486460a219cd89056510c68a89153175e2ec40ff442f83fe2534541442d9a4a2c341c244298f7e2fb2213d0b92191108688b823f2231104e8d18412883b2c5c69244199b5616f220bc8991a39105625485b687bb0f748d6441387ba46aa208cb1b1a490ffe25183fe878f2454487891f078e3472207c5bf1b0e16d2206c74f1b861d4219bc3371a4d060e68d87ed03061faa205cd210b020f12204c5d50b750ffe69485f507650f6666183d882ef162c0bb43fb903a20521fbc81d104234d21f0d1510a32454a1eed1a7048a46a21ecc79f111d0f5e3cc81ec878f)) (q (ReplayFast.packedGroup 6 0x1d603a85c489b7042c083813d09b51c3e02b867086a30d4418e470d8186119c227837d06ee0f120e4cd211a4a257c2f781c90bb11c26384835f0af11c2e690836b03fe257c2ec47099a4a373c37f86c68df7118c22746f58b5a050c2d846f397f2300c69a46f1890e2fa2365c6cb1a411bbe02086ed9ba6133a375cc2b054d1b9e8a491588dcb121422b46e192d630a42ec46df886a0d1c1ee851f0642104c19e46dd98620022288c5111a65055e09e81570e951b6e45081fe8db30bbc69946d787120e0c1e246d5980a1efc6158bea8da7114c6d1844e8da31ee43de81ec8d9f3edc7e646cb8d9637ec36746cd9a3e1a5436646cf9a421aa461983528d9b30142d3c5711bea169a365cd210d5230cc2e941799a4a1c1c2bc81bf02f21d3a364c8a10dfe184a362cb170d891b1e692835f03fe257c2f746c58e0e1acc3a446c38186118c22946c1856235e415b46bf8d1e096a35ecd1d0f26227c30f46bb8326060430f442f8ea637343a641c79a46071c1af86e9085d1ae61af81ff129a181235bc5d5063514c62a885308d4715cc2a2469f8f7e1f5c2078d1a8d3b0b0416e82b68d37348c0ff835f0dd2181234ccd1d0f3e1c1c661853e8ceb19d468e4697817a03040f5469383da1a1412d468b8f2e187a344c2210cc11a1e47a87bb11dd04be68d81d91ada077a096c12f025a34ca342c7d10f9a07b2341c2e5057906f630485d3037a136a340c7c70f8607b233fc69104b519f63e98c3317cd19ee1d38d99075519e60ff836b12c2176233bc8f50f9223ba27ec4fd1a3d19d637d88a10ce7105c6ee86128cc3030c33140d983d603640a044ad8dea18f2255c37b0182198217ac4ab09590b8e17182f51a6519c601880c1031e16ea337c8ef0442242c68e4227844e08940f5466d9a52174410c831a8cd705b42e544b9897612e40f546699a3615940aa81d51aee075a0f7c1ef03e607e2333c0850835199668f83310aca0e92331c2e50592063415e4661806606ac2dd463b8e420a3223dc47b15fa348a1c7c38f072207aa181c30312aa347a31cd0bf21a1180685090b28bff41ec847432fa0f6424a187c30f065d162e7ef8ff28a973f7c7fc4525869e3f22290cfb31f9114767d98fce866b0cd47d2425f84be3e0228dcf691f01146612f8f7a8a2b3da47bd4507898e14947f044c7869e14847e5434f869e14747da434f866a14647d34335864a0cd47c8432584be0c947be42898446004c1a7828884bf0c5c12f8f6a8927007400d8d19016e131a016c00f001a087c029836f0059123e208848e860320a4100854a81330c0404c4133892604ca04bc493012d011624980448373162c0dc43578c0217fa183c63b06ad0a9631d82a4854718e4151415d8c720572133c2671dea0c1c28a8f0c862f099c18b85071ded10d621a851a8cbf45348af465da29e457232dd14d22b91966896913e8caf44b489e4655a1f60d12329d0d921d5194684c90aa8c9f426c855464da13642b2325c2c7210d0ab67ff82ac8c93400415646479fae3faa322cfd51fd5160e7eb8fec8a933eb47df400b80163e72296c00b1f35099e29682671da514b67678ee6862b46c418a433da35e0c52199d1b123690c868d791b4817302e47c2430b81723e0a005c0b900163e1a145c30b1ed902e62968321067a0ccc05c828b1e6914b61858f708a4f0c2c7b74315a3660c521eed1a507b9146e8c9851a8a3f463c2c14435a2d210d21a3d165068d0d1688483448683441c1a04421a20a108428f91108843108488e42c7a0960b1a19dd04906750ce68238338865f410c19742ada0220ab2194d00f06510c668068318861f402418745259f8e14867d8851d9f4614667c683359ef20c9612f8f66862f3c2c183425f8a2a097c19a83251e5a3c2418b425f84be3d6228acef30a0f3b3c77142ab9cc60aaa1a5ce6105550c561a583150a3246fa18ac315238d0d2e1a585070a3246f2283c315238910d621a917f0a3a45d221ac43523110d1e1a3917d0a3a45ca1a3c435230d0d161a2851f22290d16210912086830d0428f91128683108488f42c786820d141639058868b149483343418a4241d219dc33b06820b1c82b43418a4a419219dc52120e50ce619c833b058e415219dc52520c50ce62909070865f0cbc19c82c720a50ce62929060865f148483742ad855a0cbc2a4901e865f149c8164329868e0ca42a4901c8653149c8154319868a0c642a4901a8633149c814430f86820c3c2a49018861f149c813430b86160cec05c8f31065d0c2e12f8f5c860f0c1c19c832906323cba183c25f1eb50aae18785070a2a0c2c15583070a59190e01f8d188c83440423490fe88f32e1c23c449d955a2aa424e835e8737264c4cc8989073611322fbc5f7098109e613c8d1c828308d40d1816d028118fe1618155049918f611186e10db918d611186e70db9140640d850080e7088c03c8072874330141d040b188222b342294091844602c404880728c672fe460e8bec85270b9c14942f985d60be2312c82904023c1c782875b0a9604a468c45bd856635ec15b45b99a5216f46d685b8837f06fc69240af847602ba311c5bd1a5116d62da8d288b7f16fc694461f912e347230dc8931a39184e44a8d1c8c23224468e460f8fe6346a20dc41b1a451836000893e848b091466b460b800a260a304c9fd1a41) (q (ReplayFast.packedGroup 6 0x7aa439cd19018603d2438c75903fd06f6690878912ca06f2437c81f102516a665285a890db258c38e81fe8b8b0c6c2e2886890d70854162824a90d312bc25881ea90cf121422c47a9820203bc42287a88c83190c2d543e38c82195a1efc3df07c634ca432c3250f8211bc3b88f7680bf017c031824a8a67346403f853290c7438c40290f308410c26034806d04950196032806b049509e601080191a3a0b9c13c41c9903e07220fdc1fb06110eb668f89ab133e0eb41e78d2090c3216442b81ec87df008400f81291a310f8e84e83e3213d0f7e84f909d07be0fbc42fcd210a82347a1f9d09d1b4e427a1f1c3f307c6348242ed09f07aa26c468f485b8fb22cf45f347cf8f9e30ac59e8bee85ef30a417b438b832a06640f5437f87160dfc690898d1a3d12de25b8067848e019c12648559a3a3f0c2b38fcd1fc50c5e68c8ee1062d214e0f981e0894b0a04252480f8f2a30e44078de51025213e40d87931029212669485f5041e16e2420cd1d0f1a05fc0bc43d987b2347241eca4f14a607b21c0c1af001a0e0401980ba907700cc1d247818a9a1e022a1cfe90a863f0c7e640bb83d602ec2dd47bd89f21ce40ff45938f7a164a278c14903c110e68a8915309e210e23fdcfd90ff63f6a41cc54f1a3d20de19b913890672c241c2483190460d72416c90b0a7d021e0438d189057346c2ab803d03ad20a60a68246902f347c693833100a9202e4b4860c84ef347413d8d5704ed1f1e16982468f5b053427644c1961213023bec96308ed11ee23d80f68e9b03c403280f28d47241c3be42018a8e1a8a0eccf891f16080410281f88113075c04481d88117091c045824a8e5f1acc3a641218242048c6994687921e1a1a20acd290b9e1052394cd1b02aa1b7e01a86558332075a18bc267062e1eb477845198e4a1f1c356867e866b175420d42ab8e5e3ddc68c82ab1dc2146423787b5066915be2b786de8c83190432a44218c821082293c72f0a4d0c3e289830e8673144c19c45078e5e1ca42838ff88677144c19d464b8a26192a185c72f06150a2e397828a84bf1ca4397825e81731cbc05c45258e5e1ca429244c78e5e1ca426348098e521cbc28c48078e521cbc2838ff28f831cbc3948334864b1cbc3948324862f1cbc394831684cf1cbc3948266869f1cbc394834f1f9d15260058548886b15bc21a43478ade0d1a32cc7c10cb1195e3e08656868319041a043458c8243f41a248058f8244a219bc7c122550c0e18183371a45200e0b885ca809b075c02681dc900306840d281ea85770ae46b382ba8fff06b40d781ea8ffb11847f347fb917a22e40ff45e98bd237d42f347f9819207e2334cd1b007a0b4c33447f79a32119c3fac03301e11fce68f80330cf51fc669086b3187218223f7cfd9053a3f6a3f6c37706fa07aa3f5c6ff08ed1fa60ca840e818b031468c47e785ce02d415b47698e521cbc192859b08dd0f3e1e783d11a6503de68c80f31aa203da346c7691a49096e350868d04b51f960aa803d0aca07823f1c3d5212241dc83f47e18ba2085424d46f18c2237ac29f434b921621641a541d3980a1bc20e7c1cf03a62e623dcc85710be34a42dec0c3058a18b42de452d93122fb2005c72f0a5a1f847bb87c50f72002a3f0c30b00151f163b88f628f83448c59f91248e5f3ca40ac8f2a8e530aac68c45138a26348c39746419a3219043948d1e8f730a2c05c46b98d72348a030c06100be03d22b8c0b503321e9a297cd1f0d2214bc0e285708f6f346405f82c9006203c23dac59b1ec91ece3c9882910291ec60cc87a28f5f07b407e87278e4e1aac12d47ad9e0e049478247598eb22e623d5c46308b11c8e391872703d91b7667486dc8ddf346c40f87bf0ddd1ea60f684730f3a0e4a364c6c91a391e9e02987a28f4b346c0f684870ef21bd23d1c0310b751e3e09d814f0e9504de3bc85ac826b04dc09a87488f1b1d3c09c87488bbf347c5128bf70bbd06f66908c330d6603f40de4049805e01242dd457d8afa15123c5c4991a4d1e266908c330d6618223c3c571038a16aa3c2c1991a351d660e08b908b83170c2e047578eb21d5c69a478390361e4c40b409d813a07e2179c81b0f260bca38ccd1f06d61c622eec5dd0bbd02361ed81f880eb023403a47818a8e34ca0e4c81b03fd059e1c281c90bde059c0ff477d903a20423bdc9410c1913e67ec88ad1fb5112668e836b09f211221a5c7010a7d099e770826685570d2c01f82aa8eef41fc84847739f1220dc7c5404b81ea012c07847719f1207dc7c541ef9a3607e40f78037025d1b863708d208edf348450886ca8edb34941af84430622258c37e81fe8ed71e545cc81891029110e2218d248ed32abc37e85788ecf44d48a2475f916207fa19fcd230606344419f46ed8dda16ca38dc2a70f3e1c6a3aecfaf1f6d1cfe0aa82468e7b17442e0473b94221b3239ccfd911623f6a250d0dd0942437a399c15509e505fe309817f0a7d1cc66028be884270e241c181ea8423084410981ea8ba71a9c2e9472fa07a0cdc81f47098e123492394d0ff08f64402289d03d060640fa288c5130a211c7e2f7816707091c763cf8c2b054e1c6e09d88148e2b227438a471983fe13f44a685dd9b821772345cd1d113e1a2a094cf071e0a04a409581f88e2f16dc0f64715914634d2389d0d521cd1c460af813d102d) (ReplayFast.packedGroup 6 0x116c228497f92d625524bec2ed0a7525de404897692f70b7415e41bd837a34824bccd210ed234724b8c21912e125de23787b5018924fe58c80088383070449f49759fb20a647ed4973961a2ba20dec4bd037925c60a485ca827304e40a788108d6f34a41fc86b692af08ec0ff41bd9a421acc58b8161037917064ab81fe808f17b42e0402f805e011a46bc36b11ad24fe69083531b8a17623b4c7691a49219650c81fe8ed325ac6928b170a3f1c1c66185f88827147c20945c39a52170c2f686228c03170c2e48d32818b24fc06288648557031449f82aa8adf24fc06287688a87150c2b743fd87fa1802283c0c5127e141a213c3fd084d097e062825e8a4b031449f8524898f031449f84c6901303144044807818a24fc40347c1818a24fc3e04325818a0c92133c0c504cd11be49f846e869f24fc062834e8a9324fc2a4400b927e002c7d68fc087bb150c1ee44138a86104a4b7c3fd216925b649f8faa92bf24fc7d4495987fa42da4abcd2112c213546e283528d5b348458b86ad0c11011e02385ba8b7f34a42df8d8b0635224666285f88f1f243c355889083271e540c9878e8db7227c36d4035806a00b20a5c14b0b952556661885092a705542e884ec8f132c5c3c4495188c23f0a4a7cfe51f5e14824a5c2951a6525263598c3310211afe35086be8a97152c18c43ab9a3600f44a4431f9a3e07e41a6831f0755252668d814b128f15940eb40db81b6027c0fc49439216210c33b48a5869a19ea1d1cd1f0aca0e8a1f9d08b07e642322a1cd25233e33148d043fda15e0ff48578d25148642c21fecd2307fa42c214ecfd30a850a3e452828f1a390a6614e829903f125060a5866a927f3e7c10b8fa08ffb34747e28fd10ff924f669485cf07f20c6a49dc0c308ce113a20acd290c520fe420a490d9a5224342da405b80b607e218bc0c5062d24e62338454926f20dc8a4436586ca110249ac475107524ce6028428926333dc497c7d30b0d24b62c5830e92571744126473389521744399476592322fb23b1cf071e0a1d943b18d349253121405b84508dbb2c4c36e4455890a02dc22a460d83da20f43064927829a0502492cd210b020e1c1df4923818a0c5a463cfb91f9a231a490c6b3162e282248fc6672129246e2e784a9082a362c2df47339a4e154439949199322265c0f6490d9b66135a480c84b109a07b247fc1a70d0523ee5f78e0917d9196631686588fb31f642db478f972e37fc5cc42758d4a09d41ae81ed0e061e3a478c1a303560d82475c47f08ba114234ccd1d122a1a6232acd1b006219521f5d09d07d6427a211c3191fc63fda15dc20905750ee635a83b90c1110860a584ec80d3106c03484228633108418c430f88420c3a194c421065119262108648855b108415648df8fa6243c40842f585ea153c2a248db81863462066c9891a3e0fe422f84de80a3033402885ba91b30b0c34148d79a420de435384d48ebb3f9c2a185670eb913f668f836b09fa1a542d3449989322cfc276486f8d5221ba46acd2519861c142fc48258f2a209440a483f9f1220fc7c548d38d66243c1fa48cfa13a288484f48c788c23f8a362c9150d8917362e68258918b24543cf889a81af427484f80d7011916c63078dc10b611b1e34686c691871aa440f8810918300140ff453380ca14ca45fc07f01f51f5e692835f0d5e1bfc18846578e061d2213cc6ab0cad023e047827884ff0a1413f8d3285731f5c3df82b90586346a37cc6f90c7922ee84e84b5213d1b2e1758909072d136e26d86ca91731e742db486b850601fc4354421a00a0b6480140b9884202e44598f7e817302e47cb48b39f123e2c6c08f768df70fe437d475b8eb61d840ff48af85a6077a455cd19058a1d32454c9650d5a07b2453c7070f19228e6908c25143e175a21ec43d1a512276390872503d907d66908059090a0efa0f8c1f503e234ca2fccd25070a382c2fc489980ca0c2402f80ae912f0f1443485ca8ee33d9428d8d1b1f263e543b88f770a2922565c691409127030c16482b488670bac3598810856b10cc15a446988d2347a448c0fd1019223e35986568d070824341488d98560f02445cb0d10eb104422848518f3e30ac5c84805810a091a357cd2506be07fc4b185ee8cf31abc35683be8cb30b1406182b28caf245415346479fb20a647ed42b98566358415c45838c8e160c7ec8fdb1fa23f146c88fc28b8b0b1410a82bc8a2708843f341378f46346c10f85bb03da00fc09b43ad8b8a34a21a2c99307590cde1a2833686730d1432b431986320ce2185c30b1f2d108605c8f98866f0cdc32c433b8842438487a42c78676144c16390888cdf0cec84246678676420a210c42110090d0687c834081a3034443a41d18c86074216cc2d91a31135633c8d2089a721443e488f50cdd12de26984d5096d18c631882c50186069c34145e59a46179433347e585a61f923d3c0b30f4d1c366c6870c8d3f1f4c34f46898c5a1a22444c84d0dc618ea1b6cd1908c60db2144c00d05111ea608187a88b271a442c945e98bd2348a3d8c0bf0f610d2e1a58d1c8b4f169c68f47c390961de43e185b68cf719ec68f451b8a4e146a378c6f11a39221e4d489a703d9034e069844e887710ec6924883a1ee0d0243fc6b3101921f659f831a90f730ac1fa48799a4a2904381831090ef015c2dd487581a6)))) (q (q (ReplayFast.packedGroup 6 0x23a647488ed17cd252e01e846701e519ce3398d1c905724b42b3894a8a83150483c435386a6348238dcd1b05a620aa2f0cd1d0f3e1c6c24cc53f0c3e05942f0407180e212624d8c4a31a4d245e2e8821506351aee383857880132c2c6608917001117865cc87590d7607fa27ac5e113610cce77884f4862b0ccc18a49e3932633dc5f544778af237ec23b49dd99ee1cac4de43c5878a262a11cc65304710d4e1b5835293b313242df44179a3a242442184168fe334844b58b170fe12666374899889ab34841b584d50d4e0de21a0d0e30681275610a898b816a262a15dc2e50575273605b8866935f243c4f148d78cde42521a9c6a906a5105e68e8793113e105a38bc8d71a411af60cd8648854f24243e886ab054d1a16342871688130d9c204433d878a0b2415e432186420cf209cc13903fd105e20b8dcf0d791256783875b1e09123e6da831a8133123c04c849493170b240c689dc92db099c28a495fa14e24d2068c403080a03444ec436986c20da2204c3f90811256601e846701e1251e2ea8085049504b6783812d1e091e460c687908a3b3ebc7db851d128d080e7c482031f15212625185d11091252e7d784c7125a254440345eb9b9218122e3caaf0bf90fb62f585c70b710f9e13f83ed07cd25067ec8fdb0a12252a44bc9cd1f11204635288108f1f005c00988968eeb03fc076878e8cb32cf442587748c93085432c43818022003c1c042c78c920b1a156c2ad058d192e324864a87bb0ab4325433387ba0cca190c3dd064124d64ac90c486170c2c4b640b9817225b2194cffd0651246e7ca895e8b4302d42d047af93aa34a20e0c1c11a411cce44387ae8d631f6c35846dd935e34a2318c9351a3d185648d8d2888670b942194569841218c216dc4b112810b5630a82da816715a416a402d816600b231fc91d0db9162e3998d2683a305640e84519931614620adc15902b5141e283863e81b70404077847280db01b406d4035833200d2187c58b061d27fe23989ea8d631ac448486ea93fb2c5c359892111a605841b548b79a3a2164382890907b1168616485a0848b14dc45b8bad04891e763ce882c92c3086c03c8246812301e4048425184ba0942094cf071e0a258409449f78ba2349a4f9c3f908c61b4a416cd1d0e0e20b21a4c5d106350c761a4831c91b3063446c418f831e062c0f54807900e0c3a49cc37108ce24e46d6892893e32c1438a498199ee267c5f349119a3a330c484898091df242442188ee84f709cc031827a918f32f4488452b9fc6152a283c52b118d0f9e1f384a48633141c18c4239a1aa08e2065c4c9019527be2e8886906350aee16182ba8d5b34844b586ac937b2c344de477d99861b6c1af877c831306245c9473f8ba21cfa4f6c62d04521b5c1b0845686a30d442fc49eb923226ac0f649e990d216fa4f3c46f0a39130e1b884c29343045c4d049e585ce0884360458b8a4a11842c549e38d5620323c4cd21097a1e22428ccc312d22cec42849e18e0610323c4cd2112d61e224efcd1d19861c1c48a89818f3e1bc23b8c77112bd25be852896e8b430e2c2d046259a360b240ca83aa8ac71f4c4c0452b8c4a3f8a27ac46f0a563e2a065cd2709ea35b42774035819600d216dc5630b920b6a4eec2ed05790b6e23582db04b12226380888893b711cc2c248cf8cea1a2c0ff46258ace3f12295cf650c4a346a294c8cf061d14168a89153086214ac294850492c300143ad41c192c207045cd49d987160aca4a0c18b1281275e69482210c5a243215fc2bf05792756434893c919f25d42c544f790d213da1fed0791a3e348484683d507f9219684e909f119e21924e9c3711a41251e31f84611fc5072e68d803d128d07060e581c08ae30e242b8462588de03143128f8888cb3fec19442d58c2a119416a492b82aa24aa4e8cd1f007a263a4e7cf9312bd27361808f8a9397428c4b746f78dee18f24e2cfe313890f9e1f3827e9393145423749c78432086c0f549c5a1223fdc18c907e8a872fb46f48bf08473439c1f188830a8508b6116823909ad09261248d6b049527062378fb892eb11bc29044e181fa13824a7d0a312de430242ac975000a1ef231fcfb90c7d1ca668d82c30e511b7e36f8d1a8c7f3f0c42a8fcd129d176e7fb83188b9b11bc7dc8fcc850b08242ed82850c7d0b5616a85cc92fb21a439e48719a4e17440aa856510d213b23ecc76b10e11b9e693856512a5150e32d88370dce150a3c8c2c3042a25f2305cd2106be1c2c0ff836b1bf6253430547758eea1e443ec4941844a25020fdc1fb0b6500b6019802c937f00cc2dd45a3816a0b142d147ad9a4e17443d649bd95de264c57449bb994a327c69a49b983da26de38188888caf0f5483b41bd9a4206f43598b170cad254e4a98d2693671ae46e481c6936311ac12c49af8bda171c31143fd8bfe0ff24d5c9451015269634885ac908f330c4368850908b211442381ec9343041c692835f0dfa10b24cdc4110b3d266655785e8931f347c23383a48d5b12f4356495d9a520fe448d428f9fb20a3c7ed43938f360e4a488c9110011172e0a685ca8ef725743bd45b78f3216da363cd25162e1b1a4c6c411161a115a2c7c2e103fe1a942c7498792c228642eb498592c6110a3f5cd25155e1faa4c1ccb11a6920ee233883a930333dc48488ee92ef3ddc4bb44818902) (ReplayFast.packedGroup 6 0x21642c081a70c5215142a78d1f0f72246469287070f161f242ee840702ae24a4242846d04c20abc28c81f484c3110c2fc8b19067e14dc4308a2f052d055e68e82611a3a349c25485d1009e085c42c8581034e18a42a2854f0f721e2c2ee8403080a101c2088d1d1a3e34942f58157043e186a130c8f311f217c469384a90ba2013c10b85b906ce21642c081a70c5215142a78d1f0f7224643c58d250bba100c20287c9080e098458c833f10c2151c4a281eb0d2e015c2dd859f0c8109866928707121609841c281a3055e27d449242df8186171447582df05de1e04071826d134a17aa154cd250e0e16041e58d2508220c4c13082a907090f2e1e183cb162e284a14bc945052d146628c896510c10cfe68f8d250d2219fc33c85a7055e28bc19f461b829a07aa2f8cd270952013c42c8581034e18a42a2854f1a3e1ee469285dd080e1c944ff45eb86b227fa2eecd270ba2013c10b84a90c520c6a2d7ca3b12e510ae21584248a8f08d44ff404f809e18a469384a90b02069c2a38d24894f18a425488f10a8e3492027cd190b02349c2548629034e15143e4804f0b5e177447a89430cee134c0618d1d05d623ac25382c10b8616643c045dd8ad2177420385af042a18a469382c51a4a160425481a70a8a153c68f8d1d0f3a030c3838cc311d620b43d085cb06c2282c10f824f0c6a27fa2ccc4830be616622eec2150c52349c2e884a9063516be69381a70e4a18a42d787211a4a160425485450a9e347c4ff85690f3902a61e180a9077d16be2e88d25095218a420383590b7e1e721b3c3671a49151e51d854513ba20e228fc72b1285142e586830489bb34641698958896b109c329449787a20ea2205c46706c227321a8ccbd127d0c163c6817885c71a5c22742d185be1b62154c9f50815013e6948cf7009d086e28f8d2483f7349466187ea82f734941af898503fd013e02784a91a4d013e0278d1881b33474430882c809f013c47880d9141216045038405070e0bd4693404f81b228246928387140e013c15483671a4e174433685bf06a21c1c68e40d981b234620b7c159028103661c38a071a4e14c469285811a3e301406c87c90ba205bc20188f1080a2f8c5ed88d102f616041c388f10a8a100c60287c90416083c1d986dd0be60d8434b89ab043e23ac182878105a2037a0bdcd1d0436104458b8cc313560b8c10a817b10c21a4433f825b0306125a0bdcd1d19861c1c48580c3105a05fc3ce87a102f607ea10dc387140e33ac5ed8cdf0ba214c46928d1f180a1f2468e890b0e0e08542dc83670af22ab410d818302fe1a4442b885913d50b8e471879d113907ee2e581ea82f7347c10f80570b7627fc1e18643095a12d206fc581070e23c42a2854d0402100c2e885310416083c1d986dd0be60d8434b80570b7623ac321827f05c61e04125826d01be07ea0b7cd251a3e0e1c503816f08ae0aa42df831b08220d9c68e8217105a242c383817f02c616bc2bc87210e4a23344a2835f03da05ec37a40d99a4e101c06c435188ae0d8c20883510d2d133e252889903f1082e1058926893f1d446e8874a88170abc205421b95520d7c34a821a849734cc13f82d10495013e0278d28892f0d7c33c82af0885058e20884851081051e0a381630f1d0fb65fc8bf286871a5c2338458867f14dc2214307838e0d7c2f54305880e26dc14d823506c21a5c02b813685370d644dc42978bba347a14ac29b052e07e2091c123093d086e24b84ce8357184430d8def1a39010e321804280e7086c039416f870e1b9206cc5d1095218a410a831a818f1c1c1af896319862a9a053ccf7110e2ba2027cd190b02283c1c386291a4a349c25485d1035614c468f8a17080a100c20388f10a8a30143e484dd0a8e349c2c084a9141e18a41c38a1711e2151426e84050806101c0d58d1f1a4a013c06c80c7043e22243d489fe809f160450783870c52349469385d10356347c50b88f10952100c2a284dd12161da410a8cc30e0e301420383f9009e12a42e885b90b0218a41c388f10a8a1534100840302de142c1f685f106c21a5c02b88eb124a34cc2088295171e0e12027c1570822029c19f8343060e0c14492804f00ae0d842e587a10c221bc450f45479a3a083c493843d01b217cc34b821f00ae16ec47586430a8e23d44db85ad0ef227fa50fc2990935055e6928cc30ed21c1c4858385055e07d450f88571086055c24d876d0f2e22b43084a1f9a4a1c1c6618385121605fc3ce81570fad0a5630886f1052a126a50cc48308a1285e69385d1095218a410a831a82af347c34a81570f1a169c0d4889c8b5f15e468f8d25108205fc396835f0da61a540ab846d0b5d12d625a85a6913301fc44c4a0f941e12a46934a1584b607b2507cd251476349c2e88a150c520e1c2c08a09141e0854202831a942b277468f43c98e060e12130c6b500b21d22063c20f087a09842e884dd0935029e05380c70791086628d859b139d068e485830c82df068c10c816f0b95284e1578384941b0a045064a0f864e0bd40d181ea941b054c24d4a0980ae12aa0d5c629095236642a281ab03460c9c5044a0b9a3a1c1c4858673052a0a7c2e282ef0f01282634b83628a8f15342a384dd04fe126a503c62f1a5128167f1832893b7265c4ed4a03915a230414c49db84c6276a500cb3f17cd1e7668e8cc30f39)) (q (ReplayFast.packedGroup 6 0x3f9a44dc907123a34d244ccb090e110c3648a830c90ff30cc43f415f82be20622dec83f0b791356690898909a90de6353837891272654393489181863462047c08f1a3922260618d188bb304f42ec450b92161c1c28548778e0e2c340df487383fe1b6c37f889a82ff3474485870702fd214e3ca89ae8793294c1e4436986d234a22c2c8cb11a216122a5cd21211a035c32845258a4a11842a5474f95222a3c3a74849997a244c613893e849b36cc262855b049901360aa804c907330a44c041cb9a3605540e5482d8fa630ac5f345c1980a1702411c78b0a9e2fba332c7510c4516060618d188a8b347c23a803d0cc90c8e2a785810a890c76191831c900f1d4431148058232042c0938d25198605ea368ca4306910e4e4258b3d072500ee01d8852813b019c04e4301921e0fdc40a413991a604e2147cf8b1f123f647ed828f117a0c022dbc6d10b6d200e0a68017138e1744033461f8c3e059429f47978ea224322ccc6a5103e0d722bfc2e90afe166238bc21704421a62303c6e90c0d1bee59d85b48b83264c36444f59a521d44661862304423472224cd210cea1a2c22485c0817f02fc01984f48d931f2467b8506850734943838cc30505121e36484870d8626a428346c99676269c5f846c3890e11cc47d43c58a9e30ac1e244299a42186423984288b7b1dcc4ab81d88b1308542de44bf86e2286223bc4510822086a214cc29097a2fb21f8c74d0b1219ea12cc2cd04b10f162b2878b0852346a1c8c19911250bbe23b8d24845730cc46142299a361efc0e486ec829708a40a540998d920daa030c08507e100063968d290c56236469488e50e5a34746928cc30e561c94390882d0f3a1c1c68c81ed1006348458b80011a4a34a468e88e5198620b43d0819b097e25c2000c6fb12d2000468c82c91a3a1e5c661862b03360dfc1c7839106f608ac1e28d1f057a0bbc0308d2306b216d45538b83155e1c5a030c40504563464231828900f61b0c03088730126037404c46fb9a4a1cb46948d1d0e561c9439088e50f3a34644018d21162e07b44b4862b0df6086c691480383da25a431583870102348c10d841108a2119c2f58d1e86f328441bc45d39a4228442e9436d91b60db23f5cc2b05c1103e1c5840e8fcf1e2c283854f1a4d1f1e05b80f68f8330a45f341358e0e04d23c7c75b0261123e694848f09ad1e066148d208d03346c34085ac887b1d44661843d1a391df618189528eab013c68d46538d6630e41ca4049809207aa2b7c9230ca503162b780c51a350d261a48d288ea33314692474b86060e9224ac119022e125239cc4610e7234723a4c1ed0d561a4a185c30b1f1202e41458f651ec635fc7c541b3833a06ca2fdcd1d198e17ea1b2c3651a451cc63be8d248a2f03bc28b440b86e2102a183c3071a4515362a68d18869f1f041a744f5802213d238ac9ef1a510d4e084835281a336b4068470f947626f230cc0ed0c311bd62548b3f185624ca105c20b1a4d1bc64a58d18828f003c0a346e592b2346236cc9991a451aee4c38d208d5b30dc46345b5947a26aa25dc00f0f1d089625d82251005106669484190b691a161c4870e841b22c45014091841a024233cc8491a510b2e52089b681630cfc058421984321dc20eec03f01e10276279809d03b90296052802b059519b61fb84908ca725dc2604643895214c2320c26303da246444e867e8c5f11bc7c488231f151346355872509a106460c88d1a813b013404e45e59a460cc42f2461b9a46118c03d841a8c33348461486ac8be328ec4ee424d841e09fc12645078a0e2faa2eecb3f095230a4296445588c61152092c749024a1d522a6c6970fee07aa2a3cd1d0e2a210c339452f8f921cc228ec209034205343354519939e166c3b844c19eee346c7b1859b139110de16285d5042a20121f8c2150baa022a1f4c62f063509de59e8c2b086d020606189f2803f3474040801f099d020668e84a503f2126c040827687cf13046924283961a0e32140c28105060f9c1f483f103f110862108d2680ab01a402a43658a6e0d9228bc79b0d09141e70d8be886df07ac1b784f5900221da253cfb70ffa3f4c3ae446d8f421e7c13944699a422c244cf896b0c110f9657e8468869f248c2938f7f139e3ee41a7850704950f2e69485d109460c6a1b3cfc5100d037e03c80de867f11b468c43199286063468d42df9a4a2c3435d41d983b2166c68d40898a5e07fa02dc12f0112016a16bcd21131230a414b42a99a4a25ac44842979a4225ac58b860884c30b1410487e68497248c2938f7f139e1454237851d1f5e131c18c89510a95013e1c3804e8417054c28b84ee83eb1bcc25e8c2917e5013e0278d2882df283426741578a9a186416b84f481bf05543e3404f809e3462046c3e50119013e69385810bba129c2ee81a7009e085c69384a90b0218a43e484050806349429885450f16153c68f80df11ea210c425884d1a3a17ac10f869103d605bc2d640df9a4e160425481a70c5215142a6878b0402177420187c9009e085c2e8815704161a5c47580df0766170c6a885f30495055e69385d10b0212a40d386290a8a153c68f878b0a6234942ee8403080a1f24203804f042e347448587b910b216e448c83670be2055c35a80570cfe151c0f5415785520b7c47988f91a3a17c469384a90ba2013c10b85b906ce) (q (ReplayFast.packedGroup 6 0x160c32581f1094d014601981a506fa01420f8c9230a4e086428c89271ec6030c233803d05921b940c68ee11246149c26081f10d1234a20f8cfc31fa23f9c7ec84f90a12191c11b822f0252097c778898b0b221874313894103e2157c0f041e384ce149a087cd29041218b4491810e8227248c28f81130f9223d410c8f6311de0634396862d0b8a078c3f28d26822723b45038cf70226099c10c8f6313aa1b1469241138186119c77882ed0b8a06940d0836106c6114c3f6811300e5147e49389230a4d13c67de84f088df3ebc18b83dd1fde005c3e4888f067a030c1628d290c5a1a0c23781a506c20d8c3f6807304e2275c69344f19f720a7218bc2bb10160824694862d1246043e2938219124e19847b1403586c60d844a54017802e0a2c05c800b09e2005c690810f062e00d469444f19f5e3eec2c1864b094e248c10c44c19a3a3f1423088b0844b3bc41338ee1043214547dc862f066500d61b8846711220a2c05c8035127218b4778845113e60d8c69282670822348c11a821905763ef4325829d0ffa11c47dc8707058a11bc26084d1032a052414d822510a111be0d08682862f043c00b828b017213c46908017051602e401a82c508de005c14580b90016147c0878317067a346a28fcfaf1f76160c32584a712460862237cd1d1f8a0c34173820908c2192c7f38fd11f7a11bc69444f19de2099c10c82bb1f7a192c253829d0ffa3ebc7dc8ef104ce0cf477083330a2a3ddc3348d2688e334747e18567116111be316853b081606540d0893e87871c1c66188c4867b33dc28f43179a52348400b828b0172085423383710c5a273420284030b423f0c405864b0b6e248c10c42ab865a0ea2087c017051602e47f783dd0576248c10c40179a420dc47b28d21006a0c5c29380b900160aac00b89271f7a160c32587fd094e3ebc4488d29021e210c7b288f50e56158a087c93908ce18b4692836308a227cc38382350822348c268810f05350c367e28d1d0016118432242bb80163ef42c1410f92d211da00bcf63031a34841558891062e149c05c82c9007a00d4694830d1a3a3f0c405864b0b6e005c694852701723d9428c82bb1f5e3eec7e88fe709f2348432387ef069a14244488f63007a3b84094825f1de201644ea86210c2e043c69080590c8e1fbc1a68471128215dc24283c2821f03dc087846f0241005e233862d06c623ac25f8d25002e0cf40f185fd1f763f447f380b309e2157c4a045fd93be3eba2dbcfbd1fa21d72237c57707850c363448f62857723d4421872b0ac50aae18b85270172002c7b18f651fde0f7440585831f7a249c0c682ba806b00d44918526806b00341ba88c307ba02fc7bb8fef0c9600d418680c108ce00cc10f8f7f0fb215c43d88ef112461ad448785191f7a129c3fe829d1f5e210c7dc87f511560aac6918f07092a225c23785151eca1eec3c189130592119c378875b0ec2210c39087350e6e25442278d2506be290c23985fd12b616da489c913140e1a1a3ecc37512461f624a8c62d1a51244e22883131a49230e186800b06ea00342c18fbd11862544461830d0016160c7de8685124e244a4a8cd1b017e249a461c9230a4d0c3605c830b051625447bb403586ea248c46189230a4e02e400583750fb200347f780bf0f6200d47bb86b51efe1cac28c8fbd0b06192c3fe830d1a49230e1ee85270172002c00685831f7a1dc405f892690173f0c68e800b0c8a160c2b38faf1f751f6629380b9001600347b182191f7a160c325829d017e13047dc47cd9a460fe42f246539a42186425e8c2908e62f9a13fc5f304fd06460278190898f1f34487865286cf131c1b345b18b62346a1cac99d101504ee1ca879b102a04ec3ec4755841e2832298c5310ea9059e2ec8166905730e446182e103fd01566938d1f1a460cc41fc80548f5b12c43d6436790560d9a4bbc62d010125ce08b81070fad25c600a800d138e037a2bacbf90ae9027e04f849a92df013c69144a58042006416284a500fe0824127496586b2110a223cd25147a111a4acc03f007a16b23c9cd1d0e8e1e4c38386108c1334a410a85b88bb3176430446759a3a210c48586748f8f1f1c68c45b783da1de42db45ff939625bc1f985fe92af119c4e645e59a4611d42f249518d0a3d8a186cb0d0619244e49187708feb34640428475058a1fd2437c8c31bb221ba456c2d911ea0ada20cc75108311d1e45682871a3913fe203831a877f13fc1df4657a11a348432686510cae199a2f1cb050bc5140e19681f8877f140c1df4351986a244c67683508e8b1d143a3880c929702443f6445588aa348a4a1c5d11a4d24a659f83491a4d22fe23383711251047608e88be8fab1f544d48726856b066c15a493f9a36249e7bb859b11a524962538464923b1ff43ae8fd10b463f0a47cc303131d15be19f86d28a4315bc290460d92d21832419cd2512d620ca3e0cd2906362cfc25487c091e71744693464f8ba2128c311464d8c9a193c1f990948f331e6406c488f9872223a478c9230a29236e3ce883c84670e24690423186fe236a0ebc2310466075a46dc3890fe120b667b882c91a73dfc4e748cd936225fa465c90707f50fc6079855507e105960b281730819231e16e82e91a65016e079874d00b522f66918a3b088104d65ca8e1b172503fe07f89150e662c3409a48b19fa2) (ReplayFast.packedGroup 6 0x76223ac46706c20b8a1d1cd1f007a11d419885451b3e0e8a24cc8b50c0d11a63718a410bd10b8e2b382e288ab187c0ff405980b224ba210c5ff21810f4e68e8cc30d15085e47388e10a0d062610b893c82fb05f40c442f784422244331416b9f8a05ac68e418192d630a45cd818105ed0c5e68f837107a614ea0c8c191062d106e47088e717cd0fce59d890087db27042854335870e18a432141e983d2260a189c69713e50b6669485cf13d1065e1bd819685a71f241f6419f84fa0aa2034c3310b9e01a203dcd2308ea01ec0cf417391ae05ca0fbd07f03ed0ad62b3836280ab349c2548d1f0a9e015213bca3d056901561bd805482d727040b542719382279a136c2cb0bd5092632c81fe83ef13041f941e59852216a0e6c4b10841067e69183310b9e106a0cbc37f06e21e045f341938ef20aea05bcc2b0af602da0c7c81f0aa5062e68e8fc508c214a20c2c62912b905ce4af87e309f105ae7e6815f88c2108a0a7c6950ddd052651d81c6827b34844b385d8826b16640bd4125810a0cd2090cc2908d102de3e98be680b3242467b8d290fa62144615879f1986063c02c83c3016e04840c78059016e281c1e18473116e1c146938b3d167e330c3cf88511a3e34a43e9889d024a34a44b18135039a110c09e8d2504ee259209ec4070236348a092c2870db6083c35b85d11a461b4437b817b0c6a061c0c2824f04920b62090cb9109321d640c98885050e1b6c0ff816b02e6083c6938d190ba209b424d88b90afa053444e8223051a0894109840708aa1d3a08dc5cf0b7d02de5038ceb19ee347c0c783c319861e7c61589091a52337c3e981090236346405b89f31a461a9440c81970286053c417849d02422e640f28d3509f6178a090cbd91782169a05bc9090e5a02dc38386a50ea6053c40c411b827a057a02cc8511a3e34a410f8d1900b20d844cb80ed01de1e7c61589090fa61dd418686ab007e1a4440c8d1b03ee0b0c0a4818b03bd016668c8d1f132e03b4077818f19861e7c6158851121234a467b8cdf19d61f4c503819f1a32087c67b8d29090a27b43e9890918561e7c02c8a0719ee346469380b70da611ac24280ed01de063c6948cdf19d6243434c85ed04de09c42f9811b0e0e0f0c39286ab02420c4c092824313e1067e38383c30e4a1afc35584d1085e0b4c582819f0db6258c245813480b31ad402c418f90a233dc503884310b2215c47188610b622144430821f10b2347c42b891911c61e7c61589091a521f4c202840306c2063c42886ab10c1063e40c880d0cfe1a4c68c8d1b007e07dc0c745b19a320c4e68f89191856214469487d30d560b4e3cf8909062619fc22b8d1b0706349c2e8897105a5063e0c78149115d0b4e40c880d0cfe1a4c68c8d1b007e0b4c0fb818f025d0c5e25483168afb07b413188b888bf069c2be40559a3e349c69185cf08be01520a0c00f044e0502197d081065d0b6616c85b082cf34840b38d248c3715444a94619961a1cac2fec90b114d043e359810f0e5d0fae45d88651a3e0f5469040d781ae0fac42f45db9a3e07e41a6853a8b8f0dd44938f648a77119c29d45b786620df431845a18b3625b44ba45099eee14221f9c95f09f20fcc8484591817e07aa026cd1b05860132155cd1f079a0aaa2c6c90f0f76163a158c2eb121e0ac21bac375139e246c45988f08ad72434693456786e20dfc3f88d2482cf2c240b345639a460cc42e7861a8aaf1a342c745498bda17cc1e7453b807219ea293c4610a29149620f804b0ff1147e69286fd0b8d016602c880c8a371f444d745198b1a072228bc8f112e914567e1897481d7235468e40e981d603a43c744ef89e63664277450b9a3a3f142308fcd1409099e13389cf123622cc4b6450983c63dfc48d89271eca25b201ac549006902d61ca83c90b061ff405a425f83c6097a27cd0a9126913c6337864c898319bc84b44718cce1932194cfe5065111be7f285da86170c2c7dd43dd86163ef2005c30b001502e605c8fba879302e47de43958172002a062c0c51f710dd6491851a86e7248c293426784ce146a1a9c0ef0206040461584e0869f142c6924333869e1492191c89f0e610c5e1b98322861b22743a442bb8206145a15acb3b07290ab61b889568483193c694423790ee34920a5c4b1029502fe1ba80be845f041c1a9422594821be210cc70110b218ea104cd25161a0f220f8cceb1091075e007880282c3264437d414781de186209cc1a1028d043e0b08138821b0d6c0e340358b0600d207dc2c9056902d623282ac806b24941564017821e3d9414580b903e2192c10c810f03e2192c00b8d1b03361c6c1208557007a075c10482c9006a1dc41338ef1016a0af4086846701f500d668d819b059208247b2828b01723ef42788471123a248c77083330a2a3ddc44488fe802f005c08781f107ba192c1048fef1a5200d44cf8cf71a52085468d8c330fa62fac112856b1a4e1ca43128360844b24a433e4035806a248c3b8403581863d9414580b91a363ef414e84710d12089448e8199032a00d2112cf771eca089210ccfaf1f76129c4918770841318b469441f1821e3d9414580b90576248c3b841139a3a3f142308644821f043c05c89230a4d043e00581f1021e3ebc00b831707ba192c7f7846f1f8616dc0898d28821f3474186864b09823ef408741f19f76))))) (q (q (q (ReplayFast.packedGroup 6 0x65e0408d1b19ee1cac34341819a361f240348d250596020467b8d21133e34840f2865280f70cf4172827280b701a40408d250be2347c3958cf71a4e347419e83191a360b241bb805b02c501a60348d1b1a521a244ef8d2480e3099c3e2825e80d3349c691808100d2060419e8d1c80d302043958d231a520fe42318d270b9e17043e48cf71a3e134c198806900f601c40cb8d2105ae18b43d742d7817e347a0cbcd1f1852267c3f38a01102d01c61bf844b032e1fb4283807110f90aee32f829707c24502146d13505190a76871833a852f20dc32e428d906e452a13bc3950b05002e0058582844f463421a41eda31a104a0e6c087051902263e58088838318340f6419388e615f208dc11b1a4901a60348d22831311a469141858c36349a092c1251a45060e29d8d1e81ff10142b140ed81da03bc07f410182020aea0c0c1851a5105ce2778d26829706540a540bf801a02fa0a0c173093903161ba80c4810334a43168080826f26ec3ab849882372c5c1544081823602043448d1a810305040408d1f026e046c20184051a4e1644258851d1a4d04de0a080811a3e0dc449d408182361a240e08c051a4a02040b081410f9223d408d82cb030210142018183046a0d8434b8057100204da0c1cc051a4a058447a82cb1a4e09b410f869110d2089c0f5868102b2068433541818382020469281410596060c7b1828b072a05040e08457090a3bc413383c90b0610446028d250102013c3e488f5219a07348a0918d0236156487791311a4e125437e8ee1018a0a740c482350ef22cf43d487c30b5a142c163893b20ee11c40c984af0bba0c4c84690bb123e109c13b916117122dec2a0818084ef17e43a889d6832717442df41898282070422b84850102349437e841109a209b20c1c18310962cf40c94183980a1f2447a826d0d22060c165891912760622128cc290a59070669381c106fe1bd211cc07300f209420fac8b51375070608d868902820204692811b07060e241138c0502c223d416581c106c208d413686910d0205640d0866a83830504693811b07060e241138348831305843e4826d113a0224448856e8303257c8a9823882830204692811b0596349c6908b1712d6083c68f8467028212c425785670d2e11d4171800d00661fcc521851f031220042dd41419a4a349c040811b041e347c2338d2112d62c5c16581c11486101428f82d7028200f416d8671031219ea0a0c0811a42046c6938d250382290c58b896b0a3e0b5c1078d1f08ce073416581810a9e07d468f8d270a9e100c2338d21185234940a387c911ea2f8c5e382970d6a12ac1b0823502820a6c0ac827712b21d2a0fac13d046a0d843f98189095506060408d211a4e349416581470f92060411a842905361e2c13b83030f5906060408d210236349c69281c114862c5c4b5851f05ae100c202820f1a3e119c165869706c200cc3f98189100216ea09ec2cb028e11cc6908c29162e1f2447a81f1053612f413b813d0ef61b8418181ff131e0ea43bf8181007e2874658860f106a07d216bcd251a4e020408d820f0ace347a0e0c11b1a4e020469282d7041e347c165814708e634844b58c29162e073448687970552060437e81c106fe24ea0e0c5d9038207fa16bc2210235083e6908b17028e1f2416b8c0504da1a9c10785d10bba19641af84ff0bee16e2124c6891a35073608d86791a4d06266908c290d6a0ee42eb86bb097a288412441639a3a330c421879d12160b2c6908147162e30a44b584bd08e60d6414d85d90ef6233a08dcd250102030c3168d1d0ed234844218707121619cc661879d03e20b2c08d8d1d19861e74383890b08ce0dc4369847708a2290c4b4889d02c5046e68f816104da2464131889d0d7e233c1918963129a290c10d856f160a177c2a38cdf11ee30042d440c19866248205ecd1f131207fc1b586cc813308541e540819a4e348c1fc80810132347c2b180c11a361f2469185cf07f202f431680c31a4213a438687c08183349c68f83310b9e15142b28188813302644bb8d22817b030c31689f2813302046918d271a4a34844c48c29013202f43448d1a817b30a43e48185074102666908b1706f234744218cc3089102066938d230b9e0fe408d80990c6e02046914099839a046c1d586371a460fe46938d250132330c4218d21185202f406082d90cea05fc58b84d48133046c3448d211a4a262431b8d2308c60fe422984110dc2210c46e809887571a2468e41cd9a3e15142b28563066206260e687ec823718dc6938d23018627cc1d58d1b180a37a431b8d271a460fe42318d251a4226242ee811b0312030c22984110dc2237404c43ab8f9a347a16dcd1f05b60eac0f5425f84be273a2afcc2b0fa62fba2aac3cf0abe0e9a24fc707093d154e2e9870a87a700fc47c41218242348204ccd1d19860f4c04c42f78c560bda0e6c1cd1a4d150684f885d1386150a08dcd2907f2046a224c90b0891044e00581128a53227435f40899a3e301412d808883b31dcc41f81d880b7346468d8d1f007a159402d837108ce155227cc7c91806337c283437786ee0eaa24ed08b1a42235c24e43ab807a1594193898e8093084c024405b9a363464233803d0aca0eac34b805a8043008c01080d68037046409383ea8033006400d80d6893b257c2a081f6812f025c17f41d99182) (ReplayFast.packedGroup 6 0xdfc06184cb08a21044692896b000e30cc68d87bf19620714085822b0d52228c2eb807b1436300c44d41c5819a0f241e58d21133e0dfc06184cb08a2104469484e9080e268c0038d1b1a3a348c692835f062209f465e8cb10ea234844b58c330f7e1acc351851f0e060ca42eb84e503fe13ac3c4882103d2071437987cf1376079c22041078bde1c7c1af8aab15522ab4083882b0d52228c601889a879734841e4899f06fe030c2658451082234a40668d231a4a25ac5e58107133e0dfc06184cb08a213a420284030ffe10442038d25000e0c444ce89a318660f1c359870309c1041e6908c3306be2aac08343c98fe23492066cd291a42349406180cd0fe1041e35485d700f7041c03d43b5922e34a2058c9d90162071a09ac7bb121e04d20c8c90f03210e9e1da80ba83830ea41d38303007e1c9c0e043c18392163c24882eb09cd0cee04381dc846f30ac67b872b0d0e0cec42687d50d5608dc243438180a60e021dccd1b1ec6168219dc72b185633dc3438319134e0cea1d5c4a91a4d0e8635582378fbe237a09ec47d0ac2185c09e41218f7e2454615879f19861ea4090837b0b3209e4422883d046e21ca0afc9930da90526602814f029100867e28d1d0042057a0a4c1491a450b8e17182f6872b0f8c00c43838946349a00cd1311a4e050400c43478c0213d2161c915109e0b0a063ccc31476245458680c70aad0436170810c840f27ec103416992da0d1a062c1691eee20240624291852234ca0b5cfef02d5031606287b50b990526577814886fb2454179437b8f7e30ac1704379980a058461586c2821b1db43a884190219032e30280cb0bd10bde89883eb08620bda0a7c14f1a350dde48283fa86eb34a4360840f05121004135890c804314247bb8d1b1ec6166c4b685cc803719442388021003616f41f642b985721c72005c30b00150dce1ee800a86a31f4c447434784e2057c28a846e81fb30ac07e433d96161ab219dc3f308350cbe263829a862b131c25e412d866e04b469340d386fa034a15dc32f084104b6898812c851b0ff4869863906820a7419240198eee1c4c4418325126e218c15d90d3044e253c190801903da1414022412d851a0aec113812d06290c96693913106490ca6359843308da204a192c28d0576089c190812d83da011409683e122821d9a170c5011b860b8218cc90f120219da147c2eb121e1b02038c37300e20f243fe8fc5064a03141f6828f14090c4e48f895f0e260ce432d8227064207b4022893711060d0487790d319ee253c7f789c485ef257c32d8713044e220c1908937008a07b2063c10b024e031a008c011002a13da096d15b025901168ac812c8087011402142e3a1021302113d161044d07760ee8d18848b091469242db893634620c9c8610325097e12f8d2883bf077c68d42b98fa60ae2004cce9001101a6601806885af0ddc68f400998620022103c9f91019080e7c48f8b0406081a0c2c37108b60612169c81d10421462038c07102d108be6908d1f045e1c62065c3030195016602c8d1e857f1d4415f42cd88fe231a062c0c51f990b0e408835e857f30ac2f042999a46128c2fa853502190a0e46382bf1a6509ee3ed899717d102a6054829884e71d1c3af41d98fde076212ccd2702aa174403382590dcd0946602825084b718b412d425f8c5212a42df40d59a4e157427684f301aa148c0fc4099813234a20efc2c3031a077a0ecc73903b1096e2c088d880b311cc02c403b831a0b0c69381550aca00ec1618d2702aa174410a886910e2019c12cc5031a4e054c2b68172830b11fc228409d9a4e12a468d81850b1603542a881550ba208540cd82c3013909263a1882a848b1dac09d835902f5090e1ff8d2881fb03f413c407780ee143a0c0cf770301083e35a84e083cb25fc3588472832f281429383288323107408741819a363d8c2cd851682db1e7c61c86b3122a0f0204cc62d013105a61b985c682cf0f743fe41639a422c5c2a94007800e34a20a3c5b71a3d0516391870e827b172412c406999ba01a2063cb0d1476031a096d161068d04866928a4f050502fe09682430ec5029e68f89890e7502063918a1480f70514114406995e223f42d4405b9a4a28ec0b340078b1234a4693800700d2016c690804f066a346a02dcd29000e18a40408d2500d201ec693800700d2029c02d8248814f06440b18d2480f717c468f405b800e18a4040806900b6347c2f88d2480b7020469283511a4e001c2a784a9133e01a402d804f05962c343958a3b041e0dec67b8121028e30a423985af0d4e0b4c5758af1134201ec17b808119ee001c034804f0e56349451d867708be212c09e407b920607a4122876c80b70cf468e4007800e016c3448d28800f016c03480811a4a17c468f846705961cac67b8d271a360cf40c0831706e234a426981971096221c27c86c90f162fe4155800700d202046928d1b0596065c425872b14762c3405387c919ee34a4269805b047a05a40f2807b04fa096c216400783f202fc165872b14762c3442580a715d607c46948d1b0f9223d42f88d1f0ea207943bf8245000e20d43078581007e1d3433d82cd0a9102fe17280bf13ae09ec0b68360848b26ec1228d3484b7221c1af8a6904b611cc0e041e585961cac51d8b0d1096029c44387c90ea21a340bd825b120211cc2238a690381)) (q (ReplayFast.packedGroup 6 0x2fb45f7915307da173400d89ad096a427c1894077a26213c425a839480d3349465e8dff19621d44691835f180a30ac3df831110f2147c1e0894d060e2bec57c83f709221e6c5c2876480ab346c602814f1a5208846158d250f7e057c47d8d2715a22b6456f8b3f127a043469140218186346c03d8d25002e30140a780211a5227cc68e8d231a4e088425485c30da2030c4f98d231a4e12a41c388eb0afe088469280551a46349c254857f070e088469280c30ea21e5c1ad84050806071c4cd81e680ab1db420880b108a21014201846b0ffe041c1008d328043346c00b8c05029e34940108d1d1a52088420a8d268043348c0a48a3b15de37244d086b8802f34a40038d1b00f61efc0618d1f08ce0dc402a89f3127611446918407082201a469280c300f634a402a89f31a46156486690bb20f2347c00b80071a363d8c14589271eee059c2cd88bf1de225b41f68471096a34741b8893b080610142038467097e0614228841103ce43bc04087bf1bfe147c693913107c60084165890f062a1664846891f05ee090c8a04021a1de030c69489f3217641e468f8017000e346c7b1828b124e3ddc0b3859b117e3bc44b683ed08e212d489883e31a4e04f43a8846706e211440c284bf07aa34741108fef0d3a008421c81f70e26220c192829710c6089c8698321129e07b43bb8045211a24dc35983b7077a0eec8a08895111a1fcc2518511056201dc1b140698d1a1db409a859905d60e5a02ac0811a3a34a411080071856346c3df8e0915ba2b5c02a8d2701fe01ec00380551a4e347c83c801707aa02044cf908d0ca22b944d389a915ba382468e8d2904424334692879707f2348c85d8559096a346c69180691a4a32f465887511a3a34a41108c2b0f7e0c647f7813f0aea208416e413f827e0b9c167842d06be2aa444d8598827f346c89890cd1a4a348c2ac90bb20f242347b1828b124e3ddc0b38465123e257c38983391f8a347477880210eee04fc778859b1eee1d8c770830e827f253c14640ff81fe01a47048c2b1a4a1efc31f876d0b32207c48384910f36221c1048879170e15d429b40ff9a3e34a469180ff07f2173c3d7887d1046051a02ac08115ae2b944d389a915ba382468f8bcb02e2015468e8d290442349403d80071a361efc06189a106321db40f4810b0b3208a4175813f115a27843d240559a5201520b8cd1b00f6349468e81711a4601a4694857f01022b944d389a91c12347c1b884670442001c61587bf01860c6434e8d27027a153c25485c3079e0d143f981c482e334a411084151a4d020668f807b06e2119c68e8d29000e346c3df80c302e2001c68d81c1046e02020b8d0ef13e624ec45f84bf030a114469190bb080e10142018ef10822079c10e80071a3630ac6928559082243343a88dff0a3e05c4165858d04562e1428d847284570b2c1c98c2b0a861dec14d83a106190876346876d026a1664175839682e341e468f8017000e346c7b1828b124e3ddc0b3859b12da0fb423884b522620f8c6948d27027a0dc41ea84671a3a08840618fef0d3a008421c81f70e26220c192829710c6089c8698321129e07b43bb8045211a24dc1db83bd077645043f985110706143c0b8836883cf088469280070f7e030c3ff83c7020e16643b68d27095208041a340819a3a030c69482210d3a347c0038d1b0f7e30ac0e08d27027a01ec1158d2300d2349451d837108ce2c340408751196232f40f382e7059e0c441af8aab1552166444d82d305ba18ca0f3c0071a361efc61581c11a4a01ec68e822b1a46347c0618d2904421a74693813d00d228ec1b88751196232f40f38b3f170a170c1ad8491119620841fb8365047e0c0c10e8d2901860ba41cb41e79a4a001c3df8c2b1a4e08843cb8405197a32c43a88d231476268458680691a3e119c5f38633078a2b4457382c106be079c1ad8dc910d21814019874a83cf348c692835f1a3e079c45e8235060620ec1b041e79a4a348c51d89a1161a07fc1af877b10f222f41e98732810334945868a3b18561efc31f876d103e12443cd81e716762e1c104808083cf34945868a3b0eda207c248879b0b32241c6938d1f0c660f1429b887903cd0b765c28490859f1d0c3a084e711190b0608582cf078210320e0cd1b00f634741158d231a3e34a4110857f05820eac693813d0b8634940038cf7067a347c3df8c2b0fce0e4c0348a3b06e2119c58689a105961cac2c6813515d22aac3a88cb115d610b418084e7170a0b741e781c08583347403d8d290afe346c1158d2300d2349451d8d1f06e2119c110800718561efc061869d161a2684693813d0a9e12a42e183cf0fe619ec1d4803f064e07143b6810b0b32207c11482b109222f0c3ff879b044607020e2c32709520dc46588cbd0f2e13d4202836109c607143ff84bb0ae61e843008491047e0fda115cd2907f208ac30a8d268457030c68f846706e234a41fc8459090611fc11080070ad608dc69385ed0d3a0cc409e821d82da34ca0f4c0c30702087420541e79a3e349458689a103821db42a4810b01020f041c641c58ffe0bd20b6cd1f0ab6125a083c2c112f501ee6928d290e2e34840038d1b02da01ea066cd1f1a42182c0ff871915f6122a03dcd1b1a5203346918d211a4a25ac00387bf01860f241bf899f099613a422884070822041c69083c9133e) (q (ReplayFast.packedGroup 6 0xaf417481070102001c3e9801b1a3e119c01e83711a4e0b5433d8565079e27442e184b110d2133405d86df03c21ad441840458d4a011421740479a4a277c0238d2300d229046938015000e30ac00d80c300aa1b4c2338d1f01021f4c694822113ae1e5c2fa80b100e230ac3e98843078609e44508473048901c6038865910a60d62038c0171a52011c69180151a4e275c2f6801b01860154369846b08ba17cc10185f5000e02042338d1f03e24334110879700d2290470590770ade43bc85d80b5167e12c4254892f11da337c0628c9f017e034468f892f19be3ddc0898fc5228202c48668559185641dc3e98411090a3bc428481670c96036c0ff813b048a258c48c808913fa3b847b2908d00e2031a068c44d06fe084c37a8f6501223ddc089828b11a6059c3258c2b0a862fdc898892f19be450405885590fa63bc44b683ed08e212d41f180d1193e07c437e80db0eae2c140fa8606818b006c06180551a52349c4eb80b5018a113425882130b2a349c4eb8d290442005c16480c302aa08e206dc1f118561f4c37e84d1081a09b43ab879b039e2052068c1ff05ee258c48f89fd2119031600a80071a52349c05a84a90036030c02a86d308ce347c59f892f11da239c6158585008e348c4eb85951eee044c7e28081016217d4110879700d2382c83b856f0fa610442428ef10a12059c32580d1000e030c00d80471a4634a400a8d2713ae17d43e9808100aa1b4c2338d1f090a3bc420880170bda11ac22e85f30406450405890cd0ab230ac83b90ef21763ddc08c84950dd21bf40b287fb032213447708881211a09b40628779140a3d9406340d183fe09144a6821f09a2136413e80870759031e1998076816b0ed469340698036030c02a86d308ce347c2b780471a46020400380150fa601a469380471a46006c06180550da6119c68f8161002a001c615856f01021f4c6948221016202d432c8853053502d60f887971a46071c1af876d02f613246528c9f08223734582825f10fa11341bf854317ee04da058c1610fa60b2c352835d06a6050c03ac9190619015669280471a4601542f8801480d3347420b89110e3a1bfc4d94055802e34a469382d5002a006c16480c3000e347c16b8467007a0dc42b284590cf6349423f848307a2277c38b89d70bda01a4141819b071608dc03a805502a207f40ea4047802a1f4c694801b0186118c4f98cf7008e347442180b1132630ac69385cf016a0e1c36b8a01063502d643380b51a4a03b446d40c18e560d3a05acd29008e3474061801b13e6118c04080150f56219c69284110c32105c661872b02f102c600d80170746349a023cd2904420054061801b13e6005c16480b11a4e0b542e7887d12620e1c0cd84a904021eac15e8047059902c600d80170746349a040c90f002901ee68f82d708ce00f41a1838b074e19ea00ac01513be3492022c7610de1005600b8d291a4e0b5469280150ab243347f7801b0592030c0038f77044227941c880fb0d3e1fa415b80d10d3a243477882eb05d209bc2fa826b0bda078c2848167016a45041ef8465008a0a2416c4045a17601a489880451a4a0584615875114762c3431f89a100f62c3413a868f112501ee357879510f61dac41284910d562cfc23980db104e27640c4814519ba14da022d0ef0da60ad422e9077087211c425a83e30cb6089c19081ed008a24dc441871312be247c846896b10fe2c5c4c482a901821e5437e836a80d30b5468f8467007a0dc42a4867a802b005c6948d2513be348c1fc80c304420e4469382d9002a0dd202acd1f08ce00f41b888a4803734a402a83f91a463494003801b1a421fc44ce89a3065d015669080c309d21fc4692401b9a52005c061801b080a100c10a840e8037006c68e8d291a42349402a83b51a4d015659f88cc803734a46908017018608841c887e906c213a43f88d24802f005c003837b1a35005e03d80071a361efc692801718561ea400d8c05029e015469181611a4a330c13c8707108a0d6419188c480ab030c02a80070242349202ac9f31a51006e6928017198601ec0038d1b0f7e030c68f846706e2006c6918d2900aa349468d807b002e006c69180070f7e30ac06340558da611442038411122a086c346886c80432b5c56c85068037001c061801b0242349200dc9f31a51005e6928017018601ec69480071a3a008402a89f31a46346c6938c05029e42ec877848d04423d8c14589271eee059c86683730b36006c2038a410da615bc233829920ee4504478864b07da01a44c48919211a0e4c0b5807680d3346c6938d290dea0ed200dc0071a36005c602814f1a4a030c03d8d291a3a008402a89f31a460d7c693822118561efc00d837f12661bd40348b19160a0204691875119622e141ad84911196071c41084fa810305ec22186d9170e327c652866c80d3348c034876c8037030c68d807b1a4a005c0038c05029e347401080551a5227cc8988d2306be349c85d848d044230ac7b1828b124e3ddc0b38fc5219a0dcc3df859b0036005c68d80c300f634a40038d1d004201544f98d231a4e30140a782211a4a1efc3a88cb1197a01a42088b050b3e071c1838ca506b60fdc37a89b50dd9006e3b686c702f6110c2088b191b9a2c1484681190db211442cf869b0ff6327c652846705320fdc83b91410922192c23c8b7b11e2) (ReplayFast.packedGroup 6 0x2623380cf000e0b14013800900fa0d84012811d00521014052859d0b4a2cfc201838b1a36067440087ff1a4a0fe46918407042a18b4615801f0806101401387ff1856002403e8361004a02942ce8b3f08ce0e2c68d819d1a4a001c10a82c5019e18b41288d27094604f433d897f1a3a09844c0848108a21224140801d0ac2093200ec01d0935007e69084850986007c10f8d211a4e30ac2338d25065a0f341ce87f3075e0abc3c589e306f2008428980ea803f0efc47d8d270f1630141d283170bb613340b7801f047a1f84365879f19860ae410689550fae2a54308401d899a0e92004c0090ba2349a004cd250c5a13d400488bf08061014013880108ce0e2c68d819d019e00746928d2112d60fe4691840708220d542fc871f0e8620aa00ec45106fe1fc2004c403080a009c400838b1a36067469283f91a46101c3168d270ba213d400483e7155600ba004c007042a100c20280271002349c2e88017007a01fc0438d250c5a13d409e8445087e119c0ce80cf1a420f541a68045003a0014196803f0806101401387ff0716346c2e08008807f1fcc0b6836100de05cc3f080ad00da188c1ce812304fe1ad401f8d1c808b119c162849303f100fe36586ea802f349c038815302e50026222843f0806101401387ff100230ac1c58d1b033a34941fc8d23080e001c1628faf019e18b47f783970a260bac68e8fc30fd61c74004879f0f7a07fc3eb835f06ee005c37f8aff0042179c14981db0de500f60038403080a349c2e882c5019e1fdc04f402f9a4a2c244b588330e3e092200bcd2507f2348c2ac90cd211a3ddc1858f630516346c2cd88d3094e119485d86cf0846050438980350ca212d42cf8ad120f206043bb892d129e0ff486980150c72005a016cd2518660bcc4378898804f0854013802d0c5a00ba018c5a7007e1f1a017c405001e12e469382410a1a172a016c027001e18b400380cf0b8a0bb42d182f1080a085469388690ba205342e586090936038c2fd80830c0605dc0ba40278c5a033c2e282ed0b46347417586491a4a0fe4691840508060d8410f803d005a00f41b0862d019e171417685a31a3a0bac6928405080e0fe410a82c5005e084c1c787ed004e348468f8c330d3e1dbc0188d251a3e1dbc34f8d211866348c179893306be011437f82ef0ea201ea022cd231a3e1dbc6908c3316de182a018c0310f6604bc69340319a42347c6928d2306be028c0b1402f807a0d843168007019e17142d182eb1a4a0fe4691840508060854162802f1a3600c468f8c05011a00bc68d862d019e17141b080311a3e301417682150d3e00f42d18d1d05d634941fc8d23080a101c2018c3310de0bcc4d8835f015e1a7c1798c3310de0fe4691840700a6011440388f2815f02ec01f85a706d61bfc17787510482349a046cd21090a014c2cf80bb073e00fc2d385ab0f0e250c51883db1a4e0c0c251820b100e023408f823b00fe017c18480af0f2607fa016c79f116e330c016821303ca3482016c0b31a4215c42428053005a346c05d8d1f0f7600fc602859f0b4e1e1c2d58711128a30ac430884f08a902ce69281e50c91028e69286ff05de1d441208d2680f70904693403188ce00cc4df81050f8d00be31680cf0b8a0bb410a869f06c200bc01e82eb1a4a0fe46918407058a1e9c3d180311a421ad40828c3307ea136c1af807b000e0854162847b136202d404380f880f71bc468f40459a3e34941af8d210e120bbc2088dfb0dfe167c117403d86c2087c31680cf0b8a168c68e82eb0c92349401e8d1f132221841ec85a30e0e347201ec37f08ce00b44df8d21022a267c22840039a4a346400382150592030c691837f007a06640ca836109d2348469385d112561cfc0aa80df05aa1cf4043807f071601ec071831d132623ac2b784570822120c34686b90006035414881f8807b346400382150592348c05f8d251a46031401e8d19000e0854164804508d6117400380c30b8a0b2403f89f700060854693892b02aa03540588608808b1cfc693403d8d4a042c68c86490186171410a828f05920dfc01e8d190c920854061828f0d3e0dfc2f88997132211442088274807b347c01e80b3008a1bc457280a30eb623ac22884bf0822127c68e86dd0aaa231a062c37f1a32001c06185c5042a3494691835f018a348c692835f12c6110a062c1ff0d1a104456b88eb08a20f9423580c5010e18144fb877d1a4e15746b682db01621822062c007042a0b2439f8d26817f34844c486c71a3e000c12c40b58c0a1df469384b70195013e1598683009e25e2058c0a101c60394699409f842220a40f5409b84ce3ddc2cd816881130b1468d838b039500de01b81f303bd02067d78a0503b2065a03ac5d112e101c604d809e80d3348c231812480ab346c01b8205025d011e59f892e80373ddc1dc4017853a04b200ac341219a434a003c0070c5a34a2003cd2513be005c6948047080610141c583f91a4634940408007002a1f4c00d82c90186088415e82cb185601540b08d2700d20d84038822107f2348c202836110d2052c134835a80e308d403888530bd501c60038015010234a402383f91a46005c06182c91a4a0154058835f02c20b2c20381c70bd20cfc043833b0f6e0d8411a807480d30e24615821f041e1e8a02acd29008e005400b82c9080610141c580c30442)))) (q (q (ReplayFast.packedGroup 6 0x30ac27a82e10b321db2011c0231a3e41dc68c80071a4e174400890bb1fde3ebc0048ef103c602e42c48509094e119401a800101860854316869f072e0bac324802d121a0ed404c8751167e12bc8a08c2b0ed600ac68d8f63180a1664128809b11f6128484690ef219a01da015c00701be0e2a011cd19000e08541628023005624ac693402b8c5a346406184670ace113c01180070c92000410a8d1b0056349c3f083b50e2a2cfc26284cd004a263c6158993126500ae68c8023000e08541628079049e349a011cd271a32001c3248001042a0b1406180090c5a00bc03c802303321c52011c62d1a32030c233800700120b1410a8001005e01e4015844f0ba2346c011803901e601740c189930dea0c6a011cd19000e18b4061839708ce00241628215000200bc03c802b08b2039c2e880a10b1200f468c8467018618b400280231a36001c00482c5042a000401780790ba214cc2c480311a36346406182150c5a162434f839705d61662018c37b006100f60b7829505f20bf41ab803d0ba20854316848e807b17ec26b402b9a320854316864900561c52018c39708b2039c05085890c92002c01885d104ae135a018c2f905fe0bec09982a30542038c074897d004a03da017c5d10a660e5c05084670b121a7c1758649048e022c02580f503ba13743fb815900de07e468d81b3000a06ec099802f10361d6c09880dd0ace1162017c9490b660104690878b06e20aaa008cd19000e18b406183970b1219240008215058a00241fc85d5086e118c4a3808500c201bc050836d01e2012c0328025038607e40d98005037606dc0da813300860a940ae832b02b6109421580e1015604c400887610a9a002c0398255054100b668c8007042a0b140618d2307f21754231808500c201a420f83090192012c0fc40019a32001c10a82c5018600b40008d26805b348c1fc85d508c6251c042806106da01a4035852480433474383802109a20f5a013cd1d19860e6406c40219a3a1c1c26880d8800334940108d210c5a0e1c254802f0402346432480c30b8a0004013835f042a1b440168157087a30ac018810705d21db458688eb1a66170a018cd1d0d320a9c2238860805f000401384a90c5a346410a86d1004234842e88387035a06bc1b0853d131a1d443b6402d89520e1c2988588804f3464013862d1a32001c09381170952008469083870a6230ac2c6809c804f1af42c4837b1a3500860008d190c5a00843598d27004e100c20384051a4a1ffc58b8649005a34640138403080a1ffc32480091a4a2c5c2038d27000208543168243048234743a887090d8a23940bf402d987210f44b5876d02fa203a013cd27095208543168348804334642b487691a39000668c80210ad234740d385890216042410a82c5018600243168d250c32009c0048d19004216242b48d1d000217f458b8d21066a349a013cd1b004e27cc4b740279a421a9c58b849f0eb60db40278d228043346410a80c30c5a1a7c352802106ba3464003881f0139008668c80c30c5a0076175890f072d002e14382731a39002668c8d270012002c316821509520d22005c01d0015007e68f8007058a346c31281cb01be066416b81ea8017347400385d100120854067862d10fa009c2e8862d042a002443e8d1d019e002c00385d10c5a0854004887d1a3a0b14067839b00421e441768d1b0b8a06742e08c0504a214bc00f8d2111a2088c4b089f31a4a056469185b50b5a1a440c9400b9a3e119c1568d2109be002c004862d055a348406785e50ba2085443e805105da17140ce88390a72243438a8411033e01ca005c00b044602640f28d24804f19242c483971856009c3168007042a0bac61580cf0d3e1744004887d08ce0ab469084df005a34842f282eb00ea01cc68d8d2502220bcc3cb896b00b614e2016c02f019e0854316869f08ce00241568d2109be2f9c2f285d107d22b7c257890d01121d44016402f81a61c52013cd1f073624cc68d80df03321c52010c5d10c5a085443e8d1d0d3e161c3658099121a239c15f401d8ba2002410a80cf0c5a168c04880210012174400e825e8043347c01080090ba2097a010c87d073630ac38a89330f09007e0d28714803b002431682ad1a42119c04882610ba20854067887d09be002e41680d30e2900260038faf0c5a0fe420184051a4642ec69290cd0ab2009c1c587ff1002346c7b18f770b360a2c185800b11a6129c0048d1f20ee192c00e908d003e34747e2846104c21b3c5028657123e12d40108d270ba21d5406b895f0b821c4c8778883066e00a668d85c121de3ddc1858f630516166c46984a70d9e281448f895f0e26220c192886321a6253c3bb81810a55008668e8007042a023c2cb886a803f18b40678403080a009c40086cb042a0ae400f862d019e100c202802710021b2c1c58d1b033a0fe469184071a4a1fac661817a803f100c20280271002067469283f91a46101c615879f19861d144b9401d88061014013838b1a36002468f819d10020fe46918407019e18b461980a71312007c365801c803f002468f8403080a009c3ff838b1a3620041d88989033a3014619852d1a4a0fe469180070c5a347413088dd11ce23b42c987eb08e6349c11285d10eaa02f427e836b000a0f9408f8030803b3494427835f12d61e7c0fd843b06ee081c5818b150199) (ReplayFast.packedGroup 6 0x11e4473858680271a340df878d06f607fa007cd19000e349400887210e0600b4520800d1a4e08541628859039a093c14388c4801b00446928d1d1986004c10f800f116e00b4692800d1a3e004c10f85ea801f34740818798801b004c007800d080a101c3168d191a4a347466187070186002c00880050f9200b4233801b0fda005434681bf039230ac1614013801a101420384030c5a346400382151a4a349c68e8cc300121c1c061800b003a00142e88011005a0004162836110d2027c11a81d7010e086400988e711ca06f400f801b002e0dc41a685f90042068c1578851035206c405b8264803f347c6028919042d004e34c8d24801b18b468c8007042a349c00480c3001600042e882c5003e0034009807900e601d44b0824f00be024c04a81b90366171401180e50459007e3168d191a4a347466180090e0e030c00e8011005a007c012802714821c8442c8840804f34946938d1d19860024008802110a20262012cb170466263200fc62d042a349c38a400b9a4e346410a80c30c5a002c2e281a1034a0d8400f82230e29007e3168d19000e030c00585c5034206941b08d27042a0b1400f87150ba201e40398961049e0974116401f8c5a3464061800b0b8a06840d283611a4e085438a8d1d005a00ac6938d19000e0b1410a8079049e18b46928d1d1986002438380111216007c061800b0b8a06840d28361004e119c36980c10e8e009430840279a32001c69385d1058a25840ac82150c5a349400880c3001617140d081a506c206340008005005a347c60287c902c2009c43e8691006209ea015c7691a41007e3168d19000e030c00585c5034206941b0818d0002004400287c91a4e1744692802d042a0b1451d86d1148228f438a890d167e01e40398961049e09f412e81590236009c69080ef0da6119c01a8d1e8017000400880050f9234640038d270ba234940168215058a030c31682e51a3a002c00f840714761b445208a3d167e1da40138d2101de087c369886908ce258468f81590069007e3168d19000e08546928d2705ca347466180090e0e35ec17585d100220b14061801f04462164390861302fe073442080c1049e091c2088b17053e05346908213131a222c475840306c211ac168804900ae15dc054401f9a4a0b9468e870705d600040088005003e00ac29f802f180a246410b402f8022002469282e51a3a1c1c175802b0a7e239446481ab003e00143e48d271a32001c10a82c5018618b468f846700360e1418281a3047a1d1c0c388a90fc2093c690814d03a201fc03c831706e200ba01acc051232074c348803191a216b2017c31f06dd00ae17280258f3e347200dc4670035007e69282e51a3a004468c87b90f39002e1728d1d1a3200b400586850ed23482005c01f1a32001c1628d27042a24ac0aa85d101be34941728d1d0e0e35ec0028011005a18b411a800f097612c4332803b0f421b4468f8161100a06ac06c834b0c821a84005401f9a32001c10a8d270ba2037c31683610e29001668c80071a4e17446928011005a085416280c30c5a346c00f80df02aa1cfc16a892b0be2019c04380251a4200ac12d818d006e1a1468e85c510d21c1c368880701aa08640178235027212ec48c81ef0f4200140b085eb0356002c1318528805f084c29e88eb016100ae69380251a42346400382c5042a174468d815500ce00b46928011003e17c449582d501be030c316802b0b8a00bc174828504a6052c10988eb05061574026865510d20352017cd19042a349c2e8801f1a4a00440008031005e011a018c02d1a4a004468c8007042a349c2e8801f1a363474162862d0e7e021c36882190d32058407e8860805f239c34c402b8c5a346400382150ba2346c06f838b0332100c38a40259a32001c10a85d11a36037c3168025071606642018714804b000468c80c3000e085431680250d3e002400e89491866349458b85d1003e26241628d1b125600442e2805500560d44008402b9a3a1d542678257000a043c4748b3f0765009668d802d04b61da468e4023814209540318093012e0be200dcb1713a6222a00acd250e0e0b7c43a85788023004485d8023219a00b469285591fde34640038faf00123bc40f180b90b1214242538465006a100c3168215018610142078d1b1ec6026c27884b5080e3b84000869f072e0bac69391310ba2005468c80071a4e174489880112176008c866802d1a4a15647f78faf00123bc40f180b90b1214242538465006a100c3168215018610142078d1b1ec6026c27884b51eee25b420380010d3e0e5c175864908ce006c68c8467000e349c2e88023080618b410a80c3080a103c68d8d25080e00042c4869f072e0bac324802d058a11140158b3f094621a40128c2b05c2268447d88470f163474602875507e100ae0118d25161a346469385d1080618b410a80c3080a103c68d84070b121a7c1cb82eb005600b200dd0ef07c6006c8778d270b3634942ac90cd094602948a0845118560b842cc84110eda330c6ff818b0a3e0b8a00dc02b08222c5c4e98450802b347c83b81f70e260ce400d801521a60c9443190ef161a264c37a802a803717447bb8f6312da3ebc68d809b0b360aec0c583671e0e3c141f7876102562154496801b1f861d5406b8f7712da026c2cd894f05761ddc0c58367211a0df4094402b9a4a)) (q (ReplayFast.packedGroup 4 0x6468f85f121de301483b8c2b01ae1f2469385d12262156420386d110fa1bd42ee8997123242342a580590f36040425a8fc509221f741f18028803304d436381190dfa42342a58ee1096a20241f1827101020064295824b0a423d8c7e2892b04e6231200bcd21098e1e2200acd2508ce006c3b6840714761b4a009c34d0fe5003e04386b8800734640038d27001a11847d780091de2078c05c800b0a12129c31680c3003a000400880050f921744898802d1a4a15648668277042a290438187210006330c7e286cf140a0b1c20484f506f6166485d84a306be450443c842d162e006c877908d0cae347c83b891f096a011c1f188e70c7a0bda001d131005a349400880010012346400a84671a3e17c48778559000e3ebc77881e30172002c28484a704ee0034230800f1f8a1b3c50282c70c5a030c00e80050f92004c43f8657219a118c85d84b507c6301483b908d0e42290469385d10eaa129406b837b026a12b447382170052011c00140158016001400880010f92004c0c7862d1a32030c6928721005a29041bd81350eda12b400d888b11ce347c1bf86d4802718b40048d190186002c00e8d2500221c84381802d148200140098d19001618b4061801d000234940088005005a006c68f87211a4a1c0c52087c906f6166409a835f095a) (q (ReplayFast.packedGroup 3 0x1e5c27a8405167e12c402388690426157c68f80330f16119c259400f9a4a0d7c6158447002a347c4ed86d48013002468c80071a4e17440068755000a0004005837b025218b4061801d00221f242cc8003094a11847d78ef103c602e428484a70b363ddc898802d1a4a15648668277042a0b1400c800b0c5a34640618007003a000400880050f9216640018d270ba200343aa84a51a4a00b410a82c50f2e10246ff8cb109ea101c20288690462087c0098b3f185634940f8837b0f92174402385eb19be1e6c080830102b22be458282470a3e003a009cd1f08ce004a00cc0151a3e41dc2f8864b21de27cc33c90bb2282) (ReplayFast.packedGroup 1 0xd290006002c6928011002e002c3168d190186001c00e8001002200143e4859906f6000c69385d1001a1d542528d25005a085400488e7001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4089000000000000080009000000000000000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4089000000000000080009000000000000000084000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4089000000000000080009000000000000000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 156, 159, 175, 228, 231, 235, 242] 0x4089000000000000080009000000000000000084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
