import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xc21742a81d) (leaf 0x133836))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x20230440841)) (leaf 0x1722844c889))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21d439835) (leaf 0x148689288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61b435863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xba56d236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5)) (.fork (leaf 0x18624c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235464859)) (.fork (leaf 0xea1b432863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x149862))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128820)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xca58d240)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xde13c1780f)) (.fork (leaf 0x11018f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf825e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1be17c2b84f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e440879)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21dc39857) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b736c)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc357f23c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2444688b) (leaf 0x150870))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb255d2b8)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xeadce252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61dc39833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x15a29416825)) (.fork (leaf 0x16a25449815) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x105603262)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xc217c2b81f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb215c2a853)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d432835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdc5b1360)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d61ec35863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x5b036)) (.fork (leaf 0x13623445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d82a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1a432825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe75c738c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x102dfe260)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xd619431823) (leaf 0x114621440))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee39c5b8a7)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021e43b869) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe2dbe24e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc3584f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfcdf23e2)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21a432829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb6565234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10ea1b)) (.fork (leaf 0x2022043c871) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee5d53a8)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4246)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10960b264)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xa213c2684b)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xea1cc32835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1101df)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x4e01c)) (.fork (leaf 0x15226444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf45e1258)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xca18c22825) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c678cb)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe65c5388)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c436869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a224447889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021842c851) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be33c4f88f)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba24c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21b42682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3546685d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb4561234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2022043f879) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xecdd2254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61cc31853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca15426845) (leaf 0x123896)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2644b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x106e06262)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea35469855)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0xda1ac32863)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1d42a835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x79072)) (.fork (leaf 0x19623c45883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf85e925a)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1298a2)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x122894)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x103e00260)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0xe61ac31823) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17e2ec5b8b3)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e42c839) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc024e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc8589310)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4780f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfedf625e)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1d21e434865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb8569236)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x12622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf05d9256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x146685286))) (.fork (.fork (leaf 0xa212423809) (leaf 0x124898)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee1cc1b833)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d264)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0xba1542681d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1942a845)) (leaf 0x3605c0a01322584a018))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1d439855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12581a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61bc35863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbc5712e0)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7)) (.fork (leaf 0x13224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12c8a8)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1ca1b432863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c668cb)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe5dc4250)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021c437869) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba1540e815)) (.fork (leaf 0x12223c46889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc4087f)) (leaf 0x17e27c4d88f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe05b924c)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2344580d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfb5ef25c)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb355f2bc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12a824)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61ec39863) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd2d9e33a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44c895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x105e04406)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe17c2d857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf61cc2d853)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdcdb2362)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc05792f0)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x6a054)) (.fork (leaf 0x13623c45883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf75e725a)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728e3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe7dc838e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1a625449883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1035ff260)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43a869) (leaf 0x148860))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe35bf24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758730c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x19222424809)) (.fork (leaf 0x19e27c4888f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f8ae)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a432849) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11b806)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x20220438861) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12b826)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd65a5348)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x109e0c264)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xc217c2d84f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xde1ac2784b)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d80a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x5602c)) (.fork (leaf 0x1922a444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf55e3258)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ca19431825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a228448889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be3646b897)) (.fork (leaf 0xe61ac32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee35c5b897)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12789e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639c71863)) (.fork (leaf 0xda1942682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f88e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x18620c21803)) (.fork (leaf 0x10e18d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xfc5f13e0)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb5563234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2022043e879) (leaf 0x14c868))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeddd4254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1e61cc29833) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd4da2246)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1328b4)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x110619430))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xf61cc35863)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11e88c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x610a212422843084)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ca1b432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb155b2b4)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b866))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe9dcc252)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c72869)) (.fork (leaf 0xee1cc31833) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x131832)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b899)) (.fork (leaf 0xd219431845) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba354668c5)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe45c124e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120890)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xff5f725e)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb956b236)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x18622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf15db256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21d439865) (leaf 0x144858))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd85a9248)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1722dc1c837)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10ae0e264)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0xfa1742a84d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xba15426845)) (leaf 0x1b22e44c889))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1d439865) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61b43584b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xbbd702de)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x85)) (.fork (leaf 0x18628c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23646a859)) (.fork (leaf 0xda19431845) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1288a0)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021c43786d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x7a0d40e815)) (.fork (leaf 0x11718f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f44087d)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf21dc39837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdfdb824c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc357f2fc)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2b44688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xfadee25c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb2d5e2ba)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xeb5cf252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc31853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d338)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xea1941a825)) (.fork (leaf 0x1aa25449815) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x105e04262)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c69853)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc2b853)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21d42a835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbfd782ee)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x6704e)) (.fork (leaf 0x15623445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12d8aa)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ca1b434865) (leaf 0x138840))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe7dc8250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61d439863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16625449883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x102dfe3fa)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac568ab)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e638c69873)) (.fork (leaf 0x1021e43b839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe2dbe37a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758723e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x15222414809)) (.fork (leaf 0x19e2444788b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12f82e)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d21c434865) (leaf 0x126645274))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb6d66234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x110a1f)) (.fork (leaf 0x2022043c841) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10960b414)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c698c3)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe16c2784b)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1181df)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x4f01e)) (.fork (leaf 0x19226444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf4de2258)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca19431845) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac678cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe6dc6250)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c428831) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10210418821) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x17e2dc4f897)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c6786f)) (.fork (leaf 0xee1cc2b837) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12781e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f80e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x151872))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xfbdf03de)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a844))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb4d62234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2022043f871) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615429843) (leaf 0xed5d3254)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd45a1246)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e27c4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x107607262)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 1 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xbe16c2781f) (leaf 0x110619268))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xea1cc32863)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0xea1942a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e80c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2102202402803004)) (.fork (leaf 0x15626c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf8dea25a)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda19422825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb0d5a2b2)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021f43d86d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe95cb252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x142854))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2644a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x103e003fe)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23646b899)) (.fork (leaf 0xda1a432863) (leaf 0x13683c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc5b8b3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe3dc037e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xda1341680d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf63ea)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb8d6a236)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc778df)) (.fork (leaf 0x14622c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf0dda256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd7da8248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xf61cc1d833)) (leaf 0x110197)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10a60d418)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1742a81d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xbe15c27847)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1cc32855) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x87)) (.fork (leaf 0x15224444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf3de0258)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xea19431825) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac668cb)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe65c5250)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021c437851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcbd9031e)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xea1541a815)) (.fork (leaf 0x14224447889) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe17c2781f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3345688d)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1dc39857) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe05b9370)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21b43282d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc4581300)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x19a2b44888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11a804)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12a8a4)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x123816)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x106605262)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xbe16c2b81f) (leaf 0x134838))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20238440861)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfa1d432835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc0d7a2f2)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x73066)) (.fork (leaf 0x15623c45883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf7de825a)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xd219422825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac738e3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214427811) (leaf 0x129822)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xea1cc31833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x122814)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16626c49883) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1035ff3fc)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe61ac31843) (leaf 0x11562326a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e434839) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe35bf37c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da39471865)) (.fork (leaf 0xfe1bc3584f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x152874))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfe5f525e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a432829) (leaf 0x13b846))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb7d68236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12b8a6)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d638c658ab)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x124818)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x109e0c416)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c2884f)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdc5b124a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61ac3184b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11d88a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5702e)) (.fork (leaf 0x11e23445883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1a432845) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe75c7250)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61dc3a873) (leaf 0x141852))) (.fork (.fork (leaf 0x9611421803) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1a22c448889) (leaf 0x15587a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xd619431843) (leaf 0x11462126a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1be36c4f89b)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe25bd24e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc658523e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x10f18d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfcdf225c)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a432849) (leaf 0x125643274))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb5d64234)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043e871) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d5254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1622b41882d)) (.fork (leaf 0x16e27c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x108e0a264)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3746a855)) (.fork (leaf 0xbe15c2781f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023c440871)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2444688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ca19422825) (leaf 0x139842))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3d877) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xea5cd252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1318b2)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ca1a432863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3985b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe45c1380)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10d18f) (leaf 0x153876))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb9d6c236)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x14624c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf1ddc256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21d439855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd8daa248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17e2ec1f83b)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e41a)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2a26ac8a7120d134e40582ca839f073c4c744d190f62162267c7d10fa6269217ac2f5132d13362338a0508d1132e4cc880710e62172264c9910d62258c36444c7901e0b2a1a2c34513251316358899889870bf429d44bd85760a4225bc2e50d52193c32544b1929624da257c989053201f407e44a98cbe0b2a252c2e50c9e19bc325448d83ea0a42245c3c507820b3a244c92b090b07244c7447f928a24744bb4471801224a44af897c88bf26644a1895b0899115638787111349114e3e28a3f0f9111464a5894f0719113649d8998888b2624044829901f910fe45788b1059510f63ea87cf05a110e608f8121059d0dbe3e3899286d70dbc1b582c8886f0d2c1a682ce886b37a46fc437b86f631a2219c37b18cd10b61bd8c6488530dec631410d821a2e3a213c10d171910660868b8a881b04345c44403821a2e1a182c30517010ff61828b7e87eb0c145be43ed860a2dea1f1c30516f10c1e1838b6287bf0c1c5b043dd860e2d7a1edc30716b90f661838b5a87a70db458043cf86da2bfa1e5c36d15f90f261b68afa876307bc56f433386662b3a1d7c33315990d261a48ac086e70d2455f430995620dcc1848aa2875b0dcc54f43a793061d1a1d2c9870bf10e8e42b8a4910b50e7e4c5809d072f107c0884387900e21cc42a43858c1e1c021c1c37905910e0616a85df0ffa17621bfc11513150df663b8c7905eb1d6417a899286f7317c0008c6086ef1b5c36c86db0dba0b441b8c7e70fd626921b2c1c5131d00b64c58111005a045a197c925131e015c4c9432b85aa1fec409899500fe01da185c8b3116a0b2a050c5f701422642183cb5705ca2d62182cb7516ee05864c78161132219844cb430396ca27845b3430197222e4c0fdc195131d04365c182f71709041e59581071659002e0058b3d16562cb40fd800b06520db459e810d15e22c04589800b167e2c6c59241fb960a275c583410d965a2cac57389cd15d1002e1bb810d06da2c0c1948af506ca2b941998ad503f60c0c182830706160c040058df71bea2992005c00b14e50c061808a8086170cac545430786162a62182c30715510c0e1818ab883f70cbc563410d86da0ca40f7833306922c5c58c8b05160e2c045788af315ce2ba45708acf15820434184830515422a8c54e8a9103f62a3a086cab115562ab4086837086ef2c6c594437386e62a341698a8e86e70c1454843718c42262a1b6caf705da2be2194c1ef06ca2b8a0f7c36d06e20ca4184830515662ad45568aa115462a7454881ef151d0dc61a48ac286db0ccc568436586ca0d241978ac486cb0ccc56943499576000c55e433395920b54565432f86060ca455b4303860e0c0c553430786160c1c54b430b86560c2c544432b86560cbc6fa8df314c50cbe0058a7086570c0453f432986060c245524303860e0c0c54a430786160c1c543430b86160ca46f98df114c10ca60058a6e86170c0453e430986060c145494303860e0c0c5424307860e0c246f88def14bd0c260058a6c860f0c0453d430586062a0c18283071bda37ac52d4307801629a2182c30114ed0c0e18183051bde37b452e4305801629aa181ca790603261453a400b9302299a004c009144a002a17fc0091446002a17ec0091442002a17dc009143e002a17cc009142e002a003c0091402002a002c005136a001a17bc0051366001a176c0051362001a001c005135e001a000c001135a000a172c0011356000a16ac0011352000a169c001134e000a168c98713062682167c9851302267a165c983130e2672164c981130a266a163c97900150ade4ba800a85632234005429d8ece001a141c761000d09ae3ae8006846b1d6c003421f8cd2001a10ec603000d085e3008006842b17fc00342138ba6000a108c5cd000d08362e48006840f166400142058b2e000a100c593000507ee2c8800283df163c00141ed800e163400241c3800e162c00241c1800e161c00241bf800e161400241bd8006160c00041b98006160400041b5800615fc00041a3800615f4000419f800615ec0004175800615e40004173801215dc0054171801215d4005416f801215cc005416d801215c4005416b801215bc0054169801215b40054167801215ac0054165801215a400541638ac600220a4c55f0011051629980088287132c00441418612001209fc307000904f6182800482770c0c00241398602001209bc2ff000904d617d800482670be4002412f85ee0012094c2d300010426168800082070b3c00040eb85960022074c2c9001103960ba800481c305cc00240dd82e2001205ac16f000902ce0b68004816305ac00240af82ce0012056c165000902ae0b180048153051400040a782820002052c13f0001028e09c8000812f04dc000408d816a001203ac0b1000901ce057800480e302b4002406f81560012036c0a9000901ae053800480d3028c002406780e60002032c06f0009018e036800480c301ac002405f80d2001202ec0670009013603280048073018c002402f80c20012016c05f000900ae02e8004805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x157207ec0fd13111886412899488e321e423842d780020b5a1d2c09f0749174600185d088a7114c4c9461f8f96264a215c2e5028d0e2e1c58994871f0e3c4ca4391872226521cac39513290be617c842a87270e4c4ca461d85aa01da07bc0f713110406080898881f303e44c440fb81f6262207fc0ff131100c616980308397072c4c7417785ee05da0e3c1c7131d06be0d7898c8c3706a44c641a5834a263230cc1ab131906b60d6898c859b0b94325424384862642122c245132109061208990800f001c1664247848e264219fc33f13251816342898c868f0d1c4c9433d867a264a301c93b13311806004897c8bff24d44cc45fd927a26622fcc939133117de49b89988227044c4c541118222262a2f9c637131517c616a85d88b9f18ec4c545a98c62262a2b3c63913150f7631a898a869300242b34043808616a44c640c187ba03045a58b4d16862d0458d8989024e262c5958b31163e0d241e5cb050c262c1a060c3cb1656173c4c48b1b163e0d2458280c1160d17b61dc848b07860efc0f181e71345069e0d3898c8bd30c6c19082c881a726644b186b10aed034606980d1059117964c7818f02be0d922f1c855148a216a2f0c98f02ba074c0e745df93160b0c02881108bb710c416445d78012153c2b34117822e262a1a0c993067a0d041788063059d17564828a4711fd16962d28aae87970f2c59a44e389c636f22e9c4e31b75173e1e58b368b1f163c56d45858b0a2baa2e6c991013a0b0c11f45cb844e278c11545c99b2e249c6cc45c7997a0d3c65f45c5982e1b7c60c45c199fa20e467f402d805a0b3a2dfcc490572311a2decc23184a305c60c8c0b13fa300a2dcccbd0fae32fa2d7c09f013616b636489908b5700041b1857e8147028c04b836480b301642dc898a8b3b0fec20484c7074507360e6898e879f25144a189a48763062414b828e86db12ec0bf849686871de4194c5a30f3d0b06337867505950ae615c82c113221c844c543078686264a182c6770cf20b2a181c2d30b3907be4c8865d0db21b3208dc7fd0ff20b2a086c98b06fe272c08d410787860efc4d14105997a0d7c65f40db90b2293442a400b860616ac086830506662dcc18383cf0762002c0f7832906da2d4c5a08b55160a2c6c0828b0516822b5c06d8988820b2b7c5798107160e2c145a18b4115ce2ba4082861b1315041e5808aef15fe2c54592810716710ec61d88b0f16362c8a1e7cb1b079e2c9459d800b16a916ae1808b9c86072ec45d785ab173e0c0c5d045ab86662dbc1fe842707bf0c045cd433387be16ac1e58b3b06660f3c59345ab96a20f2c59a8b2b165a2d3c5a189db16810f2e1998b1b16450d261848b0a86670c241d88b1086130f2c2d585ad06660d242d283088b5b163c56e45ab8b0a2bb22d2c5ab0b4a262c55585b9155916ae4c9898f155a016c55545a595560164556459b98a6001c62a4599990600146424597991e1e2464845958b2a262c69584251a51165669484211a55164e6c689171b1d138e27189988b23376417f8dda87a737840048de2879f0ec458a83d30b0a0ca457843b1879e16442c783b08b231614577458f95ae26240458ad886fb0df44cb423f847e26422c6c4c705961dec42a458b982e09a460c45899332135c2c3c4c712691616573809f15d1160e04080768393266449d893d101e135a0e2c98f038a02b40e4446d885e0b8423645819332252434f893a8aff0bcc18d82d6862b1b6c36c843c85bf000418a82df05ad15f64828a4b120111ce6b684731add15ee4c8898b0bd618cc10b86ce8a9326442a48579812a0b3a2bbc999126a293c49d438386ea0e0a124c24913210896034806b044915d64cc8961114e24d209ac3b3026a0ee22b9c98b124a0cbc1cb89928ae31a1c4c6456f80a60cf22b6c1f703f20b222b5c947112e24f22b4c9c7045115964c6815103a606b22b1c24d02a208aa2b0c51304a2089a2afc1f900ed156e3be87830595016602c898e8aaf128421784628aab030c06382c88937126c25189a28aa7264c1a18347137e10844c5454d8fca1fbc168454b932a1d0c43187fb128e208c4ca4549847e09140578541849e0b3a29fc08901f114f66b688dd1add14ee420884505a114e611289c3045114de4368879134914d6408861510a914ce3488697134914c64c7899309e612ec272833d038a04cc295c0ad059d131e40884c68a531dc41654523901e148a293cdbf0a5e3702291c77110ad138e6db8db909c625344ca452193ca072a26fc92509bd00ce01989888a1b22ac45482ca8a170d044c94509979a2f8a283cc1704a63062282c5eb0d9d140e514863a823304644c5447988f2268a280c98b0576046a27fcda105f6368a27ec9f705110f1e67e83c719fd13ee6b68d6f11d223ac16840a18236262a04fc09f0142262a27cccd919d113de69a82f91a6d13c66e184f0822b262c15d811489eb1b4c4c844f3932612ec1a042fd85fa3732278c2fd1b95139e273899488432214210899289df257c4ad89a489db1dd43cf44eb851627cc14344e992be1c744be44d5931e121427284c1132e24543ba84d489cf0e44502839289cb263c25d848489c736dc28e8db885fb371c17e8dc889c31dc440787330e61137e48a876d09a9137635c86b70595136e21f893489b31dd442c44d3901a134a26bc6b50d66)) (q (ReplayFast.packedGroup 6 0x1412405c5ef0b590c2658d8308886b02143794373886a010c1b94805993e32c2346cbc70d1a2f223fbc98d02f61fba026c0fd009a03e23fac995010a0f1427341db978e076c5e443d799fa0f5c67f47ef931a0b3c379803b0eb91fae6a88d628fcf1bb416847e597da2fd23efc15704451f7615d828a8c9b0b0432647db91661f323eccc170dda306229dccfd0a7633fa3e9c15708d11f4648a89008f9b1cdc31847cb863e0c64164420b8412082c16447c983fa07fc16447c7853605ec14547c598d60bac63647c39a3a1b8c68f47c198d61d14636464d8c9a0b323dec9930842105c22985b513151b7636b86dc8f77289c3d2476393221b643b1412d96862d040968131059d1ece4c582bb02211b7636e89a48f6333d4683407980f218723d6c193050d1eae02a87248f330b0448047978db60b423c8c2bd13451e0e5fa8c0a8efb1e8451e87a28ecf24544c645a18b420c0a398c7311321031606280c905911d96383874b0e01090e12189e504891d8e32e86388ec3027c04c85a88ebf242c483475d931a186c4ef81ae8eb7265417383c107291d664c8824d02ba09220c2c18505911d5e20b80bf07ed1d4615982928e9719c433682ca8e8f168c181453f806a14fa3a1c8ad132d157e1bc80c50abd1d060a5817908551cfe4c8824f012a090a39ec2d1087a1d3c30f473b8e7218c2399c7070ce61c02398c5eb0db61cbe27a8a310c691cb629785fe8bcf07740f1848a8bb3179c2ec41a9929217da01fc03f035109264c88247139e0922290c98f0a42121228ec51d0bed176e21785da8a7f2624151853e8e57265c4b18990855f0abc16289a28e53265438786f3010a139a393c2dd05ad1c9601a80c902fa00c2391c15303591c8638c89908e230b8416b470f83a6075c245470b82be10aa384c98d095a055c37cc1a513ce069a379c1d303ae0b3a378c089071915f633989150af91bae159829b02f60a4a2afc09b00fa157a373c98d0546052c0d346e58c0e17c2371c40910d22652370c323064a0b2236fc9890086219c43180f90da702244ca46d191462294165447f84ce088217fc86505fe1c4423f46cf931204044e280fa8d9b021407e46cb9a9e3582214cd451a4210a2364cd011a211b1e66f8cf28d8b337c67746c39982334a35dcc9d195d0fd664e8cb287930f241fa46ad983630b2353cc1b1861163e2c78c068bf72fc460345c397e23032201c40317c50c061808bbe8b372e945df459986022ee22cbcba51771164e2c8859b183916462c785991811163e2c7859717e5163e201859317c9100e1f18403179d0f8e18083e317750c061ec8301174d0b56210888680ef0b54061807f041601da27fc7230b850eb64b985fa86130c2459883ad0b222d221ecc30907b2163c59944e389fe138a2e9c4ff0ba516962d285d28d4735a46be469d9ad635ea34bcd691af51a4e6a58d5a8d1f352c6ac468b9a3210ca344ccf91a191a1e67d8d0a8d0b33e4685467f99b233aa335ccb9199519a665d8cca8ccf32ec666466586fa329a1bdcc3706f5198e61c837a8cc3305461346579826309a32acc151851109e5f58bfc8017002c5ed43fd80162f62184c3fd06122c321fecb0916410f4e6e883d287bf37446ea40c181822f0a1d7c0c11781002e060800b17890cce1d78ba8818319541ef842707fa03041998b708cab0ebc5d64653875e2eaa1e9cdd307a50bf66e282fc89c736d427145d39b66138a2dfcdaf0ba513fe6c584fe8b4b362427f45859b0e16122cacd850b0910ce6938432885b349421644f79a4613dc2ca8d2e89ef13dc69d437d98ea0df220ccc7308311036638840c87eb31bc1fa437b988a0dea1f6cc4307d90f6e62083da879330fc1e4459b980a16665f7859797c2164e5e58403976e0f8e1808ba287b32d1c1d643018b220c0420183e316d22d141ec430186022e522c8cb2f0b1f2c2458e4373953a0dca21aca9b06e50f4e21a83d30b22377a1e9c3d31bcd10d621a858f0b2237722c7c3d31bc913fe27f8d9f0b26365227fc4ff1b5116162c28d9d0b26364a2c2c4ff1b4d10ce21985951a6510ce27b8d3e885b10b42ca8d30885b13dc69e442988521654696442989ee34e21bec429085a0df4640442d8b323232214c5971931106620c842906fa31fa214c599191510662cb8c96881b103420c837d18f910662cc8c88881b165c64a43f587ea10341be8c7a881b166464343f58b2e324a1bdc37b07ea16fc62843f58b3631721f6c43307da16fc62743ed8b36316a1edc42d07b616fc62643db8b3631621e4c429079216fc62543c98b36315a1d7c3af083203045b683f4875f0c045cc43ad875a10341f683db16d50eb61808b9686e70f242c2858f075e0dcc1d685a4884b010c4c44421884210944c5414785ca063c0af81468c970a5c0ab82288bbb00043bd87530e61176616a85dd0bb115fe16a807d00ed15a6000857e8ac709340a885690ac5157e16a855e8ad715ac4cc464985aa01fc1b3807689c3000427044e9801213a2320c2990919160e06782d501320d9c0ff85828703185435183808c7f215c517885c8c770a244f4828c835704dc09f8466835326340d489dd035502de17680b68c731b444c846378d9a264231ac6cf132118ce3658990871b0e344ca463180021cc2316c8d3132d18ae46489968c4b23444cb455d85fe) (q (ReplayFast.packedGroup 6 0x229c4cc49bd8532089a34dc4a5059503fe07f89d301ed14064c580510a01036606c861c894b06d40cf869b094919964c58117137a0462312c6650d1d14f605d817d0c490d7629e899686b30d641ae89a280b301644c740a19316045c4df80a091bf01a4035822689ef340c46f8d1309ed27265e38533179107ae5e381eb1791090e1218990938b01cc046822680df01bc03a822693871c6438049bb8842045a4dcc021003e04b44c449b58efe21ec42a435d997a0d7465f4359997e32f41ac89b38b72264a364ccbd141e32fa1aec7d706ba264a214c6c9085112d64d184b503b21212294c7770a5126c629e8d631a9a35424d7c057131d25c64c7819312e116a64c5887b0b5122ae33b88ab11fd26b63b68917120d26ae4c681af137606b20c3c98b056a045a0c1c183030e0b22467c8cf131126a609e82ce934f088c03882289343264460085c51816307a1ecc98916360f624cfc637145618e24cec03b03ae06c22a0c24d0a81266e4c483fb1312032429f4985819622b24c1c60f12fd206e24e881a8b7b30942de8c011815260643187fb1132148c165497f900e21dc2f1497d93260c1c503850a92ef0bcc1b1871091271fec4494815902a1f6416840cf819e25da23cc69f09b511ce6b68d6f08e611e24bdc98d0536186a4bcc05f00c603da0f9c9750d9d07c60f881f3134525de04c861c92eb02e405d82c892e71d146aa497189760d92369c8630da625624b7c52310ae1ddc26e496b8112152a4b3ca030721259630b8615059525764ca82e712a9044e08889d10225256643388630721255e1dc8a07076d25564ca8395138a0e3a4a9c995080a02241c8495190ce215a49ac98f126a253e4c9898f009e12ec285806509c9022e0458988929b1ac44b1893e9147000c1e882ce8eab053c111458d8eaa18c21c3c38710e61e042c6473b91461cea49dc98f039626f40e64939829624de1518222926b015c298473b8ee21cea499c35b134524c648a8908925f017401581ca925b219c431838c92570b2c21f87550ee218c2493c097028e1caa490c2b90c71247609180069237185c2634919932616e4661490d92c617fa47cc98b023e024c08b40fb81f201bc07d48238ab2032c41148ef86c2032c209882c91db0ba422843dd93160f7451585668167088c059822691d7048c09289a291d3263432c89110c0919263bf87c480b7026c324405980b601644c948e780ea01bc11048e5830e069a26dc99912c6136a204c3fb08121dac42e43d986120f644188b2a91c7182c33888e18b6e1d1a438c99510e20e2a442c995011222dc28d887194220e323e2c87b0c1e21521f0c86708420f8442e47c385ee0b42345c2eb110a18c2199c7c5176a263c4c68ba103b60ccc5de8bd08ccb1f0c345442990e21f0c21444f78f8613da329c7c50ca50f263e083c8881b1f0420644198f8210622e4c7c10cc90ebe3e283ae86e71f14199430186e61f1418040c18f8a03022c7c7c506e6163a2c8c7c506e616422ccc3730f8a16622c9c3730f8a164c61643e38f8a0dcc1f143d98f8a0dcc1ec43098f8a0dcc18444278016109a2d2c5c90b49138e2e484e28ba717242e945858b9216122cac5c90b291a4e43886928d1f21c4347442d8f8610b2219c7c31a3610ca46fc8711a8d1d164388d4885d71d14175899491bb0ad432048db8c12204442a48d9834e01740d648d7831a064416448d5851e276414841998332066c16448d38a0e308a468c98d053606240d348cf81fe26dc07e48cd8ea61f32465c80110060b2a464c139059d1c264c6804105461c22461c99506c2230624584e6917b305c1338c18916f2654044851b071522b614c863a914b26541fd84e69143064c159828e913f0ad405e828c88070dcc3e28bb50805226e439885e91331ddc449c86310ad2246041824f04551f7e28d87de841f1a7c3528991041e223e1598290911b171c6588c9b193d21b617e85bf09e221b2444c997124a18ac3a9888890171c64357880a91132214443c30511fd22163b4876f0595220648a87988db71b6c43fc5eb0c6d21e6210887b067921ae487890687fb02244c4400b8f8a0ff443c8bb310ea21ac0054879875e002a43ac1db173d21c66a087431a851f165b2815916cd17262e4899686e70dcc4c447c18f821f144ca47c38f862622436cdd707a521ae19980c090d318242f785f0909f02f415d87c690972624063829b006a03e2421c98d006a128441fc157034d01260248033006120f62008407134520ee0c9819512011c8e0e987228af7102c1fb44a9931626442f5857b0b5a16dc254483990ce0fec31f48378fea1d6c167483592c6229c49f4833884221dc1de48319686049c5a0482f80a201544c5887b132520b61fd83f69057033406588568cbb262c316c6090c1a0b2a252c2cb0a1a197c252405380a6189601a8030853b264c4cb88a7124a258c3a7862d053a187a023c033008e00c210fc991132e229c4b189250cba087c312482991f617fa413c193057613aa412c9170f410a0e3d082830f3d01e6047807890470a6c0c4828a81c3038416747bb8f761e9a40ec355059d206e24c89a28f5b0acc3d6421f843e18e240bcd791aba358a39ac7350c611f7e04487de83d32f1c0f48bc8902b305c3748c189027143c261480d8a2a1572282ccf11a050c564c8843d062a) (ReplayFast.packedGroup 6 0x3062514c2ed05a117ce2f982d0808b00cc02249e3829a2342361c159035916fe4c9836f1452187a145c2ab051513c62df84f0880728044cb40d793c6035c201467f94661b0a2ccca330cfd13e651984f88603035c180458f81ae278c2c7459181ae278c2c8459381ae1662293c0d713c6164a1f1c0d707c50c2606b83088a13278c284442793c6109a005c9e300162fac5ff42fd8a4e0bf2278c52709e12aee5198cd49573278c5f4479793c62f9a06cca3319ad01ee047807b01b11d3e28f85f685430a840ea81ac8be7264c3a7873d14520dba281c5030be518ae32f862a808b011401846d98db21e5a55bc14d085521b629385d310d92ad645389969567141c60049d3955e274a558c48b13292abe4a3808913292ab643d877f10b116c612f89a28b4316c42d04aab80860c0a353c6a7054d2aa645380d2954f26644a489ea954b12b40d34aa3829e296a1c9c7ff0ff60e4a550c90f113a240254fc14101ca0b3a54ec7190d321cca22ec41d0691116622c845d07192a6654c89f393321fec4f94a9b82ae296a54cc9990ff617e428f815704452a5e65586c91959149e29389971b7e25b46e045278a4e26422decc110b7928064cc88a70c05179e2f38a01020d14764cc851f0a3a29642fc426784ce098c1674a958302263a549c14d0e15278e5ee820317bd234e4c88c03181e234a233c46b13c6119a548c5410b951e064b98d6483171dec3c082ca807b101401e418583160612547c6bb0d8b1ab41e4407781360d9c03b403d807a0cb2214c6c5085108ae2a082cf010e08aa4e7c3bb139e0ef2546c15705462242472c40511c92a2e2ac87ac8c8f2d0c5a086470c8a26921ecc14f028d0f2e1ec80d7960a2c1c1e580d713152a26431811b0c7d292e04e8a4a950f197465a47d389421f4a542c7730ef20b2a541c1930ea123964ca82e9110921064c6803511c91f0e1e888410f851e9602180410f492a064c4812114d129fe1538c1f185d29f61b182c894f703741674a79814e08fa1dac62d13690ece1d98a110769123614b848c884b10943d24a7394e617fa53bc1f511a929d60a6846287b70e340398394854f0a9c1ed43c9854e0f221f6c2a707d9198e153866286f70a9c1bd4a73946e17f23e1c7c3059d0b5e17782d694e310144ca4a6f914e29b6492890694d702b405581ac886b032c4c4428785660a1a171c39507220b8c21a4a69931200ec36747ff86d21ffc4ca4833884220cc03689a894cf01641b2406d877a01b41d94a65852e1d42531c4c705ca249a258c9990ff612c2530c157052e1f24040822294bf266440385fe8b83170467647e5984616f42e287e494bb262c02b810c92430a2c27e892094b7146c11149d38a3e252411147ad9142274c3d64a53978e1a545e44a5190c61dac42e4105997a32fc082881c8e1b25bc35b89648e0b1c1438689a4870f067c0ba8617070d293e00282d0845309341144a4d816a11aa525c2b5047d092e128824b134502860b084b6812302440504a498eea218c31f46a98d521aac1654a47997a153465f4a43931602f44c44a418cbe0b3251fc775112528f648b8775120120d634f88349477266450385fe946b147c30142a7987a0a9c61d40c181822ed45de4a3399a2333c1b487ff132913062608643932624944cb463d8c7a190c16847d78fae0d544c94a318a3e180a517c0890546088c516c9f10441289e4c68043054606ba36fc7a30dbe1e9a4a8c3fb12a11c8615c829309d607d43904a2590c6219c4ac81390719014e0c580528c17181c30582ca944707640ea89a291bf0b3c2a0808700de271446f80b69443241c51988fe943f15640c9829292d3032c14d84fd89fa0a2a300c9690c01287614b87c90511286e39b811b0c6111e600081b90416266423c8990942f184c26388548ea307d43a84a1585720acc31a4a139a0634142e08ced0d89283e14c8555051128260448222940f0da43fd8994940b0a640658288940735cc2c240d581aa209a500c1df03ce122a4fecc1704c630624e3c9950726271c1ca45198a321572447c7850f0e135a3ccc9470d25198648887988cab198432a8c171832303c60189fd18011fb61b483610bc51f0643187fb10bd1d163c389008d2726642fb8a3b0bf91a3e0c9888e8acf32f43f68cbe826b08441068566805b262c1c18417026a00b2219c4330d251036219868e87b70f6c20643af875e2f52060c0c117ad1a4e3a2869288331d146ab437d88321f041be8ca8929f1064652465d8832328a216cd1708591306260898e8c27035c309898a854f0a9c4c4461181ae18444c540cd92ca033414582bb0cb91cf639e89928a63253c29849539332080c48649278bd20b242ed8976919b156414c80cb03261d42391c0c713111bc64ca851b0de11b6e28f8952821f0294493410b8e46263205dc6db13210096087802502161b3a029c0bb00a51da63b488cc8fb71dcc3ed47bd88261ef24ffc6a5133127ee4c483fb088912960de84a48a7b014429e473b901e1cea2b4c42f06c60b842b4480b901626424fcc4b9057a175a350c6a10c9e19b416643a785d60e9a2cdc6530b351b36366898893ef1e1c3c282ca93eb25842fe49f3929617e24f5c6a50bed27864a3899893bb345421649db8322275e02a803093ab26643c389d1861617fa4e6c89d128e17f24e5c577137f)))) (q (q (ReplayFast.packedGroup 6 0x17fa5b6c7ff06c218fa5b5c999100e15d252fc99912c2297a5b4ca07078225525b3c48b12a92d96160890896c707fc4564b61840622b240ac8151319210e4c682a310852d7e0eb804f0a412036255880c96bb151c2a889a296b71db448b84a114dd227e14c81f5113d1dee1d1885d0ef6259231ec9fd0c791f8e36e87e306ed2d663078b12903b26644a3881c9137137439645438ed6226a1e9c49d0a860a941e9493782ae24da2d8c5b106a2097a40ec6d10bed0d7e1af881c96af218c294863e96ab053c164446f88de11d44754a4d949a118a520c43f14812d4e32f89968a17055413182208267142c099833c88ff020c23f4b138e322c4a5a7c60f15390d2e1a58b4e8f3b1fec3ce4b5189f21a12499c15d059d162e2a083570495014e02982c884bf305c60c858b1466097c1ab89328f230aac3c84b4f85e20d1a5a6c9990d4a12c25a4c52d08b92d165a28b4909fe26225a5c9990d4a252c5984b4993322d243fd8a4896932d14466898887b307dc1ec4b47859215b41ec4b45933226444cb88a701a52d0e0c98559092d07860f082ce86531ddc19449cd939a26625a0c0b504412cfe130822087ef065c1fb426184ca09841674b3790ea2be227fc98b00ae0b0c59b42d589fe0b520c7c18f092d28e631986371472264259ec083020104be0978137060d2cee02a8364967304bc09b855286ff262c0e2837e8123262c08f8090966f262c20f8acc966b013c1a6897c87ef063c16441e388260fda0eec1dd03c60b3a3dec7d50f792cce4578768966317e452c85f6965f307c1f64b298dd2293c1334a1b8cba286a593c25b02ed1cbe3978990964b1f2450f4a0193321ac44b18a009647103c5114b218036006400e87ee963f331c06c458f8792163c2e286c4963b074c4d54af595ea263258cc7fb13310806100879e943b264c65585b9158d272e4c684a102ae234241fc9631395171e4c98cad0b8e2c0a40ac2a3107d145e4c6829b0312210c50e43ff8f92283a001c815000628ca1e9c51707fd0bf617e83d29617024c08c494d887e25321fcc3f90af52bf608587ee957300d44bd473d932610f439e85b508a52ace681842c94ef02f4559496d856629da4b4c18912d1222e4a78cb48f3b251c4b644ff89fe222a3b8c54d0f3902e64c580b90ee126864d082a695670a6c0bd8b0a94c30c242cb4a1b996a261e66388e28b23326c2c8496d912e25323b8c0990231177e20b809d0cc9034606885de8b230fd457b8abb0b7232b435d43c997da16443628ab3079116c660b8c190b1616c2171c995080a0b8a331c015001a29822e4c771037a286a1bec66306f90dee1bd837c8b33198c2e443df86f6172217ec2fd07bd036606c859891c7036467243af875e2ae2060c0c115710fb661a83ec8f2f2f4c3cb452f932e25b4297899090ef1dac57e483390ee20ca23cc1a308f1181e492860685430a844c6468b837206f434548cd83ea23323b7c76f11c5043e053810e8fb720043ed45bb80b2261c2dd4a9f811a2a7a532c47508ee10e244dc863113518f65a18b410c7a04b21bfc43906fd149e0bd8a6482f305f40bc82c88793149c1e44b17810e02da23dc47b1ad92c563bf88fe96271a643804247847e01ac12346a7983e1a9a53bc29714ed26de43b8aca8a1314242e145058a0a10b230cc1ad136e1862199c3330f2d2aee6628aba9623266418589ea961f1dd444e886a961b102c4d149df88d6277c2324b0b85760a4a549c17915251f3633b8305150a1f32584c7310ec60b42583c5f7129626620f7ca2b03dd0e7e1cf898a8d5b1ab41e4463d800a18f2089c11313152b36566898a822702741618112960b10646b246ad95ce1ab248cc2f507651b2655d86c912312c0e6588af69603288c3ae4abf957e262a57fc8630eea215a57ec87b0c5a1f02552c98d00822a9257dc361020e0ef20f8cc3307d900fe4c681f1007e2af24d4c06513512be65e887968f33266444e879895ef330c55d4af5808225ea1cfc2c3073d2bce3098a3e95e326644b184d70aed2bbe4318965074527c6035808d12ad0fae21083eb10b92376431863e87ab010c020879e879b02f446e41f199fa33fc55e83d5079a07c2120c9f1048117364c881f702be173223dc47b1add2bb62848bf695d721ac4838ae9922e118a573c5090bf52aa61b08579891615e23e1ccfd19fe0f5c3e14a8f9552266233fca8f0cfd21166508cb08f8721143e14ae599862aec6704ae389de24fa570c8d5040615da56fca33000a205256ecd6319c2354456dccf109ed15e61de83b905e215e2153cc2f054d2b6625e898a95af266435484b095ab02742ef425183ea1444128864a95a72254435447d922e241a23dc47b08fa0b3a568c0930cc9182e30582cb0b6e0c0a303c8a70c0d2b3e45487688c0f19cc49845d98c0e176241ac94b10692b3604e81129597218c3ba885e9593171c64d43ff87fe1572563c6bb0cfd163639b858c936b032c05e8613136a262a562c113131527ae4cc894b13d52b0e3ba890895831dfc4844a4b8eb215224a9c1f512a62642215c14f085518160ac86048e9b292c4c847358e9a1cd2498c76d12612afe475810c8513080c3588297051121b62c2886c914307d44504abd87ae0b3c1e8ccfd07a233fa451ccfd19fe0f5c451853a8ad714bc2b54a039ac6280a519cc1704ce) (q (ReplayFast.packedGroup 6 0x9c430886ff0312095408886151332185c21f8b4d132a2624307898b0c2227ec086811f024a061c3798a230e1e016c1b4850f12b9016e4ca8999087e25a426d8aa70bfe147c4c8810f00b60b9c4ae847506c611ac164848f0a79061e30a89990c2e10fc5a6899513f605844c4860f0d86246c4b284db132213fc56689930842122459f818b0ea6187c3bd411182222da44c44111932a1fec0698991013a13fc4c98189091a07d4250815713320a5c52884210222061c4c781b7132e10fc5a5874f126e039c0d842559312266421f898b0a9e15143a68b19132a2a045b489951332131c0c4878b1316074c361865f1322092449d809d04aa095c2598bca8f17122c4cc84c705ca262c4ca8369172626643c5897512aa10e45864bcb822e268a3a6c999087e136c3a685fe961b0b84295478b8a3e28d4208874d8a5e1d3230fc78b0c3d27ee0b086151332185c21f89890c1e262c3088051036e1b0c48d896509b617fc0008991021e016c16446c3859a12dc36145e1952a130458645b3931e05f416180510bc110d621a89fa8b3f167c2d98302978b229c49288fe848326541b08086847f090411f4bc3834605d4443c8a7124a221a5e0c2030bfd25864b089f5146e17fa5dfc2990f920a425ddc16112e12ee61b0882c93a7274c2fe4bb784061a945b44ba78ce21d1a58bc095162d227e30986fd05210f3644f89ed07992df64cc889d0b012de64c68a950eba1c3c4c74b7581be038c1c649ef827205042304929939e0eec4c8809f0e321322274c92909d1233e43d880c9107262421c88cf059d13a644184e891fb1cb447dc4c7133120a64ca8673131a20a41018b690d4a2662414c99511fa0da4414899911f60d9c1b18673131a263c54a89ef006a176c164810f156e2e9c4cb4b6985461f7a4f7c673131a2a54250881491fb19cc4c7898d152a12844f5899513de122c47d88f111fa19e433b8b5f106e255443382eb07aa20525afc51f03d12ac656882ce93df19cc4c78019003a2dca4f5c98d02a6074c30c48919332232c4f545759332134c2ba463383ea0a64448421d803e006450387fb1562255a10ac21d042a18ca3ecc5070fb226421d7c3af178e03041b98ba1173e27bc5e44b2581962c92499c933131d2cd62948b788ab70c142ad464d836a1932599c01116f929060cf8a4096531fec5b449b78fe226da043c08713292c365af898e86970d2c4c945438fe2150a3f9cb35132516363f9858c927b24f44cc47e3810a2dd2154c2a90fc521a6408886894eb29d44c643d988620f623d5c31f0f551bb63768b289003200459945c98346172257dcb0d15f527d64fa89989767007400c81e09757008c00f81e08ecf26644cb81f5131e0fc41f98789114e1d9c5d58789132e0fc41f98bb28ecf0a1c41d817b0ecd2ece45387d1131a149c4c74bb190fa248c274475f923e1d7a5d7c7430406147c0f44ad595aa262a42fc86f098e07a442f8861079d2eb6379861897570c94191898f1756004c30e4aaf8a3e252455789389137131c44d4bab8dc2157c4c44ba98a5a149451144698916273a070c46901c206b2571c3cf15c5133e4c984cf0a6e114a01cc34700720cf25b7c99912c6162237cc6f9131909ae135899494f302a453c4a1396de2662216ca1308592e9e2b68b90966310dc1a24a7b839a00bc53d434593260d144e0834692d32cc44cc45578a360b842ab486d9ae636ac43645198ab225a2251c4a30a312e9634a8570974709340e9817691b3055c28d8a2d1535038646c80e085bb265417486f084d70b741c64235846a09ac3d146cd823e1b32326c65b0c992c9614c8b24973b0b8423249338a42073402789329737179c2904b99914e2e32017c1cd005e0d924f3c87b01b506964c682a302ae20544f381a48fc31f844814b9793ce071a043c087172b0f141c84b9380fe033a4d4c4210826178a1edc3db13520e524a3c94716e1271e50387fb138d2e46486899085bf1d0c16f4b8f93221b7434c872e8fa319cc3e84573931602742b94b8d924a1dfc5104b8b8a3e180a2b1c1f5052e158a2a9c9930842154c4e083449713108420b885890d31ad4434441193321a7c4b1844c822f262c0928411022d2e1e0af8246970b120c0184b8382ba073406e8248970310e42954b7f809a122a4bac7fb132a0b9c5b4452b931625d4164805102190d46032852a84970d441254a098546282259fc6170c2a1772585c6490cee19e426345dd887e0b2c26385dc919f0214467492b900e24aa171c70f05c5014e2f4805294eb05fc59f4a57894229d24efc98b023e2c2a05ac9df0942118c05a848a93c7131c2f144718e3611c22abc1570aad20363b587c089db243c27647e3880e20323f0ca5712010dde4c684a113c501ce3f187e106ed01a6039806907712df646b89d696f71dd442c8989010a25624b3c99512ce0e3a3f2cbf511a630443f24071811a01c41c74b79859618b43a34b77832605ec440898c96eb0f14049811f016d2dce4c684a102ae1bcc0bf8618967f1284085460b922e24540d6455b8ab6182a288c511167d2dc64cc87fb0bed2d1e2af861c95a3262c08f8ad08c3318644c64a1d93162cb441885928c3b176c5a34237993628720f4c999098e17da040c0810c3907865e38bc9131e07a40f04233846e08cc088490d93321ac44864b6f8d62) (ReplayFast.packedGroup 6 0x1d340148743050209f4308826f018e030c2ed8775147e06dc4c78995131a2c840448157045a04a44ca8089131a038c37188150eba2db40ad4129910a04a417387ff0a822e420adc4430e1e0e3a0a3c98d02ae2a92094cb21131a04a406f875d03a620dc2208447034d04a64ca84e7091627ac220844310e104260b086a0815b1dfc0564103932a122c4b340ad96162f12014c0ad07e600a206dc8af0ea61a2a014c0ad0f12036c4c981030ffe00a44c441038f8a290a014c0db1326184405e898b10f6134443380bd1316030c13e8103132a266406d8993132e02b40148789050209bc044851b110a0b8416482e50856053c50b822d17861dbc057898d139600ec41b4103815a1e2430888931331036e05687890c22063414280db020602f44c441039316063437d8421132e02b40148789050209f413b861104de26644498989018619cc33c8677114e26344c784c7159a2d7c590895106ee02b43c486110cee09f40a389990cf2131c4a8867304de0a044c78b210df6265c4538b5f131a224c0b0810306d2056c41b41038aaa0424094810312522dd45bc4377956e07342aa81d3025220da142c99510c6215c3fc87fd0609063622d8989050a2654056818d063609f4137855507fa02b40c6831b0aaa0b94061827d1332265c308885f04fa0a144ca89990d4a02b40c6831b0aaa030c06d886f132e00a43c4861106d20ddc38382ff07150dde18d855506ee038c228445b931602f44c443fd81122a8a1b4c8a70d4a0da42ff872b131d0a1605687890c22224c4cc418d831a2624056878904fa26644cb88a70c2206dc4c687e11226242c06d886f10fa00a413780c30fbe1a941c58703134a117a0c6c99515e6266206dc997015a00a43c4827d04ee184413785e310b2036c3ff886710c221944ca8989017a030c4c583fd0f12036c4ca85e3036e26644938a63050a19c43c480db132a178c4cc8a0d124e298c30f8747031a26421fec98d0fbe27fc4cc8535101e114418283fd0e060e2a228c98d01862654014828104fa09bc18d8927094202d41bb8a6b01be00ec46043fd914e1d7c5d888a7134a117a1c5cb130e02264438a871d131e266454988a7124e117c3af89a4850b1c1c1fe8aa2836f2454361418d80b217920a3c147017a26220a3c98b13062662056c0ad131602f44c440ad9332262405689930c22032c556864916161dfc5038811101e265c45389251212264c3bf89c3132a1e6c3c7855b0b7e0b9417a87110aa902b64e18995050a0a0413e861104de262406380cb01861dd44cb88a7159a1a944bb82c905ca02b44cb88a70eea18440a38ab715ae26444cb89630e32058417286a51762229c3ba8611101618e436b818d0cf220a42638a170ebe28444a6418d8e321a944cb896302c218e430f86bd1401051e4c687d1153a263c25d8991028e116c24b40ad831a022c06f808510be053455b8ad702c2264454e896310d20ddc3ae8a3515d62224056898f09821fbc0db8b2905e226a419e418d9312030c06389c3132a032c4bb82c905ca09bc13e8775132e229c56686a50c220e2c0c680e30dc625442918811098e0c1422886051526263a228c991153a258c4c68377146a053430d8ae90fc1063617286a5114e26541c6845116be28044c88605029a063242fc6a51762229c3ba898d0ce6245417f8a9d0e6624244c88715123e181422f885e95af2a4c4c7485f90be2692508c86f079d181633c898d122a1c1c0c685a30c090e2e4ca8a071422254428e838a959b2da4044898d1546249c3e84aa78bce24ca395ca930e552a864ca83610eb513463b584d085b7074c3ae42d785b60b5a532c999114e27d24e1c9c3131128a6179855293f71c541c249c38196184451f89988f0f1e1c181493584c224d4130825b04a924d612a825d059d23ae4ca80851729239616786f3007625ea30dc77515410b8e171861a9187265428f82e910e122a61f388670c7d1e2e316852910b1128e20384a28ef723944ca4763931a1e943d389170df11d3e4cc8897154d1d3628f851b132a1fec4b44745926a264a398c8a90b191b0e3ba86c28be703bc0738870862b264c3988763062a17ca37bc0c7006e2cca0e6c98f039a27040e746c38ce61f820c6c2d30592263c0c6870a8d7f1a3451481e08c3f1ac44e145d7901e204426382c10e8916ce40389608abb1e143c38ad6896f07ec339898f05660a42246ca6511d50a7e14f855c87bb26340bd8af4874b0f741d24489932a0fec461446b931e016e02d899686db0c2c4cc410d80960432166c3250a79099e21185d684ab12cc25c89a2836317a41b641878faa114a088cb7f072102d616485db156d016e02d89990dfa184437b860f0c2a185c4c5843f13120a6c53b81b109421bf430a89990c2e10fc307898b00b6262453b86110dee1bfc5a680b50c2a266430b843f129210440fa8990816b254c4c4829b1316265454082bb133206243ff84c705ca02d44b181f5132102d63018a3512ea044432f899100ee061c170842f016906c6293895313221fec26389630cbe26545c5863902ae2a04044822112ea099a0c5c1d302a606c205ac0b512a9061e4c5852b059216cc21c4111932a0b3425b81590d7e042c42087f70c72082c3f1810f85c201c202dc4a10ab21bf430a89990c2e10fc4c4860f131609fc13c854f0a8a))) (q (ReplayFast.packedGroup 6 0x19bc51b836109821c9c4c98413131e229c1f884c70b6617f429788c5011a1f6c4ca822d003a013c0178351126517b645388cb0fb623142fe4469882600741788468863f263c159808d063d01a6121898f06ae0acc4ec85470aa219bc33a81fb09be264c453857515762654209839f06c217b42978069132a0d8448a898f0566229c04585f1132a0fec4c445f194e61dd4483406992d61dd451084c1118a29cc03484c716be2a8449985e707720e5404f82eb0c620b0431685f08bdb090c3378675114e131c357431f89820d84209898f05660c7c18c820b0e4e08b400e802f1266057c2f6809b0f9529ce4ca898f0982139c51ec3c507822a9a4b5c3fb13110d5e12186750b0e2642136c3cf09de180a125cae710ea166a121c8a71559001e4c881f5131e0acc3ac89930826151c2a88019003a013c01c897d06820bcc1ad806506ae092c499826d11ae001c04d8b5d0a4a090a4b0c17b12d90d2e4c9830f0695241626084bb1209253e28d8a2e91cb075c0e9822c91a726541b088369013263c15d89608a83092c1ad85408b1707c449e424b8496162a2b7c5fb11a5130e4c985e90ade0b2223bc59715cd0e5e02b839684af21cc404885482df300457341698842105c2f14165932a05b40b2816902de0f0c08382e10592011c41b847704ae130a108c2110f2e2ed453046c987962bb43648b9e8fbf109c3ef437b8b8617ec32a88d306f50c0654e830091c7332447140d999920362333c94f0ccd19764a78cb68ca7197433343ed98420fb2153cc21054d0ebe1d78bf880170ebc00540c181822fe22fdc0c117f5170e060800a81af035c2e1459b81ae17ea1e5c0d717ed0e961e5859a86130f2c32942118612166a106c17b11c904d610681bf04220e9409a4947894228f23fcc8070ff1230e18e896a913f1fec41a44e589ca263a3a9c8070ea51dbe00f876e8def251c4cc45e5900e1792366c94b1185128e366898884cf0afc13342a5854a128a326c203113d0c4e18986f68b6716cc4cc41bd837a1932536c36717250876403821c94831acc52046e594da266207fc0ff1311140e281898a8d5f29cc4cc438b8bde1abc37241f783ee0e2a561c74317811cc63b987309583218426c4abb91962c1a3efc6550fbd0dee0f8837a8fbf1f7c1bd4aad922a2aa63ba8900954b264460185070cad2a7618486528d33264460185070d7919b64c88c010b8a1af2327c699036a19b43278a4094e30bcc43c418b895a062a536c8a71219116e1b1845a94d70ebc5f6800b17f21952201c9f712110d3e1a78346862b14bc20141ef83de0c5252fc92515a5296e12a8b4294b3262437180fc8e3b1c744c94939811224e2518ca311329290e4f5843894630f044ae47a18442098c31c4557931a155c42182c88ec71eec3b144b98f461e84175892c869312e41a440e18276038205ac18501690e7e4c58057073d04ee09d846294532d144ca42b58042006414c8541010607d42e54091931602f415a80909423219442c496f8c1e233a0f9c9890042007c21c81f2904f1bf44b74703817a209a345c6990e061a2a364c1db131d171e2e386c915ed283612783c5162d28160448a5a93ff281c4cc46bb95ee2aec54b86ba93f7022405949cb8d8a2ecc5298ade85bb265420282dc84d729c413544e580ae13924e1c999169a29644f949af887e26624c1c55914091586044856092ef135c2ff496b8ab223ba4b3ca291325190e48f890b12110ef624582cf0c860ef2374c6e904a626424b0c98f00ae25c24a6cb9706c924f665689930cce19ac564865c92531dfc53648db83fe07f42aa88c1859217a401a8b3284932644124854111130d4c125457f8f9215fa42fc2bb1649202e0bd84bc81ab156406a47ff914e254a3a9c7ff0ff61d4c4e747f98ffe1fec1dd83c513291fce4c982f306360cf23efc7e503e111064c7817b088109de29785fe8347068c0ba82768f8b21ec46d458792c61a7c45384a50b0d1e6e210887b15891dbe00c802111bd1d4e1e08994811b264404a808d04891d1e220898e8e831d0c297893c8e570c1447f4727931e2e0c4c8466986221fca333c6670cd22a5c65a471d80ae12ec19e42d9932a0b6438945978796165a08fc44f08ae186208ec11f01260472389c023003a2d9c4ca4701977a2be2083c995020e25520d3c9930042008c0d3464385e2190a36bc08b12d51b0e4928ac0851f080c358828e8d7f288c0e846bd981e308a35bc993195616e45814327864e326a046c06b011a0ee2350c40f077e273a345c7130e01192652986be88d30d84234434b88260d2a0d3c413034d181635886028bcb025410e435186a225f22eec9250efe241a2dfc41d1345156e4878ac2892f1c0c4fd445b85e61c9a228c52f0c0511060ae81d3039910ae29a85dc830f16d40c343fd92c226621f9c9af17750e2e0af874086ef245c488856486d3147c4d3402f898200ba13bc30504ed0a160b081cc8503266435b8a5e84fb266435c8b6a84df0164260836482531dd448787e08053265c01480c3131100a601480cb131100a601481290e46176a094c12913321ae435b86a504fa09bc30881b7131a26044ca87df131108a60aa822884ef249458a422d88262aa20d3c993061e2cc20c6c52f146104a609480cb131104a6094898b017a26220adc77f178904a64cc89971312) (q (ReplayFast.packedGroup 6 0x229c4c6896313120fec1b087f5146a28c420487ef13d6251c4c886770cf2131c37241d3931a0a6c4ca836107f61fd459084690eea26340ae81d313d60b1c0e5446988d20b3a049c989013611f44ca83fb06c2265c45380930b6e24944d6876d11561fd424bc98d0eda16ec4f588a70d4a2d7c518820c88fb265c35289c285c726544c6804105c510ae4c687290eb910264c6829b1311026e04d81b7132d026e049809b040a265c35288a71762183c3ba8aa90ebe244c089826c840b1a9424b411390de2b0204dc98d0cee19e42638205132e229c352827701262c2c4c981811312026c33b8679098e1b9204dc991022626543ba883905362c84159844104fe122c04d85488227183c51f4093932e06dc4c589970226203c408830502b6264c20f898900b213fc15d8ac5012626344c88963114e1a9451a85d512ea1304379817b0909044e4cb88a71316016420484171312044c4c8890c8813265c453840902b6264c4c484ff13222432204c9890cf219dc4cb88a700b210244cb88a7121910264c884ff0226264c21085dd0efe10ac3c9885c870330643748c1683db008c0108104837f06fc0e08a468387070c0f68a4685ab006400d8104858f130423e42058d4a081430782c70e6618bc2f142c7932e229c1028bb1131a183c3ba85e30ebe18fc437862f0c5221945c780290a4d08164c48205132e056c37286ba840b262402c82050cee0b1c4ca89970dca264408984ff0842264c204877f08560bac44242c7840a262c352805912962dc44f98b1111ee185429a838110ae0ac4163809f05aa0aec3cd46bb932613fc4c846ad8b72261a354cb370429197652781e08853265466e83c7085108e611c823b026d095e30a82568c63131c42b45759332229c2ba8bc31121078e02c8161039503161fd80c5063a078a315c6bb19c102365de808c8c431bec3f043bd98060ef44c84601879621d457645f18df623fa103c20710b1133660583a488eb11d4266450d924a143448445ed91160fa2084cc9f02110ef657683bc8a132bb428445bb830205fc5e245b38ff620d2084c65d021110fe21f80d281d301dc07442d585aa16ea2bac9251155081e10387b907461edc408899712c6131c21f862a8ae71d9c0f144df805230aa269c86707f621720c2c98d0592061442144358ff624fa1fac9911806141c35643e9930e223447143bd98160e962838a7e86af2fb4034432d85d20cb21a7c421082e29421a5c98d094227aa1a0c67712010cf63c4842107d2215218fc66d17da1f92187c17f13390c1e4c582bb14b90a361a0899484b332841fa4245880a1b32121c36714f903960728b408453248c30041a9817a1f720a1c1a9133104ae14889ed0519041608289b28213261c4718a97196103f61838a0b067d03ae2b9899681d30c4c1644081810226545a2898e81030204014839f131d0206074830f04fe00a404080e9002615a430e898e8103020449340e993120c3c13f80e900520c8411682710a3608a446f898f05e20c8430784bb168a015451888790fd903a619082d30486183c187899904fe09e413889ed0a8a153c01489970d4a04244b48989131e12ec02a89d700720d9429081611352178c43d84f30a62050c04a808501d203ac12289630e32136c1c585ef0d821b52075c14301fa03ac09589a281d3021407780b701d2096441e4109932e0c3c4cc856904f227b44c482d3102210fc263800f001a00a44c784bb00aa23041b2810913190c3e014898905322a0c4c7409b85ce22da040c09b06ce0202122c0950a4a09641224243931223344c7422d833601220cec61311f22622086c98b0242043209fc6f3033a0b9c09f8460842b0e943cb8bb50b2d04de4a6898e81f3169c5d2408b8ab2001a01cca3d131d001e26f88a7122a090c0fd86750ce619bc4ec8039122a229c04582430cde19d426382430ce6229c33a8007026e26444c789d903f60acc320898881171dd44834039932a232c01c867303f6263c1598641131100e64c8896315e21dcc39b87db0e6a288417a88c70982262414c8ae10572218c4c4899308260c3c2d3804307e20f9c1a3803901f203ec11682cf01160bdc10a8620861f264c187879e842b0854168430f8f520c3c1a742258d8a0784573413792c625da034c50914fe0a9c017c50702dd001e1f88069000e080c26f89930826147c260898f044a1cc409b802f0a3e0d2c4c44137863e04da112c02f00d2001c101851f044a0d2c4c4422589be264c20984c1131e0c7c034800704060d8426f89930826147c000824311e613040178915131e122c09b87370fb6207c17a8347067a0eec02a822d059e08940478b5486a3263c02b82bb03890d2e14c89fa86830fec378431f8032013c1a08434845b0d2c3eb87a6826f0d844c98413045a0bc41a381370e262622116c361059e0f9c043400786c2137c4c984130372130412185470aa219bc33a81fb131e229c2ba8007048619bc33a84c6800f09dc26d8953000d01a6121866f0cea229c11681e909be080c121866f0cea07ec45384c700d108b626989f4811b2be443a821080d30d844c984130982151c2a8898f0bfa1a4c297800793220c7c15980070eb202341de402f848619bc33a88a700d21aa451b8773144217b44ca824303f601a434f898f06ae0acc45386750d521dcc510820309be) (ReplayFast.packedGroup 6 0x181c4c489990126014c0408993012e21ec406899508fa1fb43fa81230eea13a43528029032626341a584a1041a1d6c287851d1022203c093898d0dd6128409281930a1a1d9c20a840b05ae288c55c820a824f284408b4123932e262402980931332025c040899309d2156443d876b0bc628443e2880f022f1a944e18829114e08142674097932e26643528097132a270a04bc9971312048c02987751332045c04b4125893a1454203829e822f024c02980811326181c4cc409781261a944e1898b032601dc159809d0052045c086898d06961284375829b0552122c10481a10fee025c4ba8a070a3e143c0928ba903aa288c12a8266824b26344bd803505920bbc18a83b682472664091809300a6265c04086071325048e4c4809300a6262c1598029013a045c2a78545132e266435289c304fe09c403b80811326064c4c6834b09422a4c3b581a10fee0b9c04b8a071652143c511897b006a0b2424982d6812f0b9c4c5851d02d228c456a81a680a7265c02989991322193c352813f00a626445a780531332025c303899281f3293441b409793160aec029899905fe049404981230eea26444c4864f12c61c1c29a89950052064c25d856914ba0d4420f839700ae0fcc40484e5024e10e404f8099000a0bc42648a390dea1c6c03986d90d2a169c2e880970b3e1efc4f1409789860cfc04b80a5035629dc48b80f8824b14d44ca80931312230c4c980530c0e2662091c0531332264432786a5027e09e44c48029012626640298123131604940d887890326107c08e877f0e8906c63bf8992824b266409289930c0e014a09fc6150c2e246c26d41258126266402981231316264413f827904e2262432789630a6a26543528029032612ec52e812506a20e5c1f98439013e001417384c914721b6437a859f0b3a131c28e808910e1049625d8193131629740d08a6d06a2107c02b880908721d1417884830bd20cfc04b81aa8247264432789630e0e1a9438c8b590ce2131c26d85f9071617bc360872e80a7014c4cb411d883e015c08e4053933226441a48093131a1dd44c4805b0a6a014c09f812280a7024c0c9802913322634250805313160aec4c48a77024a0d244c8805b0a6a068a092c98b097606c402b80a506c9014e4cb8093133226441a480531312263402d85350eea04fc091c6a51052229c5008bb1040a190c4a2826c80a726644c880930a8a153c13f82790326262429a8995131a0d2402d8029131629b40d1898b131a12842b48a5d00ae014c09181251486053423a84b48343262c56881a10945068e4c9876b08e21a9441488a714021a2c321845f128a068c1e7853710c2081a0d8c98b036202641cb4349812614d44c88989132e064c1a5898d05362c841a44535932226642d989968a1b0d843b3882c89df2494414855a83d319e433b81e8899f1a943ba83050226190c13644cd80162a9224bc1cd080e1004511447d90ce0fec26844699936264c65585b914350d264ca83fb0692234a221cb1b1439108e64f86b688131f543b143a99636163a1b7c309177a1aa42c9860109990d2628f8a00858f14b41a441d38ce6245428641a7940e090c28e843114ad068e4c9876b1332117c2088945099d06864338b8883031a34529865c827f21bc430885881f711242218bac8127024c4cc40d19316027420b80d0815b32ac4c9888b0d59024e049898d036e265a049c99706de26240d18093058e02b41fd836109fe0a6c15981a7036e1fd40bd8b210e8e11a2056c1a3058e262427f89971762024c102860f114e1a9455481131226242c13640939312024c4cb86790cee19cc0c088a706de0fec1b081a3058e1a9426388fd11ca270c4b4851f1542074c3fa89c1056624ca049c1810cf219cc33b81a3058e262427f836f015a024c352860f098e1dd451f89a90226178c31f883910fa21944cb88a70ebe23f4571871505660a6c0148441164215e43a789690dca0d8c28f80fb027e0d8c22080270486082c0af82470fde0b9c442413f806a090c105815f152629e412381cd0752068409f834481f7262427f86cf01f619143f782f10766027c04e85ce86df1a944cb89951385069e45385d5123e1a944a584350ff6183c1028acb155221bc48984ee82b70bc40d340ad932e11f44cb88a70afa265c0ad82c7131210244cb8423015a0fec1b783610346060414d8b5b0fea27ac590846888fb2e644c6442383460b1c014839e881326541b7c9970eda15d20d1c993132e2e644c9876d1326265c3528093058e24944c48423034626541b08bc311560fec3fa898d16b6125a0d1c99513262494453815b0efe068c20485dd0cee2c2c47e898b013a0dbc3c6878f167e215a1b7c45306de108448c4423932e229c5a64341884620f2163c2c7036e265a163c991132e16cc4ca8989058e0fec4c686a5114e258c51d8a350fea28c4394817b05361dd43fb81530c161f841a08679098e264448642c788fa00a43528997114e26444b185b31476262451a8a310eea1d7c1638bb10c1e044c3728a011022203c1e7830504090b1e4c6817b13160c1c02b841f0576290c163837e88fb26444cb89930dca1026453815b034619dc263418b994232c42e3409b853601040c54093812606dc4cb4093931a05ec04d80931326262423e8997114e01640e9809b08fa26544cb86a51322))))) (q (q (q (ReplayFast.packedGroup 6 0x263402d8743132e264c4928a21092209bc4c881f50f5909be3a1891508050286173888480b7266402d899701421fec44f899104de292427f426f8846265c05089990012227c4c882b30ff6264c4da864084170b0449840a19332265c453805b084626344ca828b0416204440782c1122a1dd4440890902d20acc27f807703420b4c02a84c7014225c2105c28b132a0f1c66e805b132e0ff46768999114e343c2118b9f06e626340048c2b0d5e14bc4b1895f12b6264415984ff00ee1dec64d82ff0eea18fc5da8861099a27241ef82150b2e15bc1de81f10cce042427c86870f622774219820b132e00244cc88a70d5e258c4c882b3084626d4320420b8286071410587230c81082e2b489910566249c1058b868343203c4088a63124e067c0af826e82d326644538811131a203c1608775122a242449189050c860bfc4c8869f12c612940e9845f146a168c4ba80f9166a18b4089833d08aa269436e85710c721a440f140f993160d44143403d9332204440782c1140e26540b481a1080a0ba419684bb0622127c01e80f913220acc27f807701d2057c53185a314ce18343c3432d9332204440782c1114e2ab201ec34d007903e64cc88a70d3e258c5be8a3501f107160048999114e1abc4b1898d0eea343c1fe8ced078e30ac5cf8373132213fc31f82150ade07c464d895b12be0bfc43089c9176a165c1de81090f62277426683df0cce13e43438433028612ec2b481c5193e32b465889150566041457b8ce119e213dc1bf8909087e1c8c02a81a30642102c6ae847b12fa14c40218b050d2e0d7c21087a31aee0cb439c822d1a9a0e2c17e443f8ad2264403b861c87173544501820c86ff263448a899912b6257c453891f11ea22fc22a8d5d1ade2c1434b8d77045a0bf410685851ae6358c6a88d4d0cb2252445d879511d107164c882b30e4e071402a820a82871abc4cc8d7f1442231445f8d5d1ade1a5c11f82fd041a16546bb87811a9a050c39d86ab0cc10a2e4cc8997114e26344c989250516204440782c112610a2e4cb80091332264c4da8423114e1abc4b1899105661902143c98b017a10e4183405b931a266400480cb00b6265c453808b16c212c202dc0090196108c4c68999132a016c145899700ee022c143838a8517266414588a7132d0a2e4c8899500b6230c4c68aad0cea074c4cb405b9332016c453899680b7264c4ca836107f600240658423131a266421f80770ece0dfc2ac812516c20a2c143850d0af610544cb8925126219d43378b5f00b6206c52d443f9326263448a8991132e100e0e984a5124a05d433a8402884f19bc2eb441b9316105c568407981961f24164838300f10c066708cf109ee354416288170b2a0834180437f9732265a0c5c18b00a50a56065898b0576015c20d837e85170a54145428784120a1a1fec999100e229c1fe4423832a064c4c689150eea1f844cb44198c5a26da16bc68505ad0a1610682fc83df20cc2a940bb85da02ec3798284830f061c0f7873c8817031c19089da83df07bc4c843b7894a1a6c31683b6879f12fc1e7411d8576047217cc0e705f108a638f887d04510fce2e48880879f0af422e43cb817a12f21dbc5b70f0d0e5e314862f09e90e2e3e588ee869335fc2ca433f832606543f0433d8e2e1c7c4d2426f84de2cd2196c66f0c5a178a18ac60d11c10c4e021879e85af189416b40fb81f62632004c999132e00243528b6a86030c0417e430d99e206fc5724097842221d404b42d78f620b5a180c4e31aba1a8a154cd5105510bbe65589930b7219aa16bc69713ba08fc3c082fd1aee165410642c78d9635d2162c4191acd0ac64b9869c855325cc6b3429f99ee342213fccf50d1109e667a8d0884e3170c32b426d884e195a133c5c30ca9002e0058654847f36ac2d2422d9b56174a106cdab09e1081e42a82b110ad04460888994840b10fc4cc41d38b0e26620d8c20d1319034600880d0813705ec04d41ab858a0b1a0c3c18713250676307819c834f22242a041258a8a04920adc15b1325068e190822c827f08fc4c840d7827e035a0d0c30d08b505a6006831282cb06d452041458bda02b209fc2150795049e03c82c881f70b9c07d411785ce078204bc30115f1024e27c8686811f12b419640539936108a004c99713321a940048995138500264cc809300a602044c989970c0e002202dc52502c9014e4cb8999001226443278053012600a438386a50e862434408880f098e246c3a5876505a6187c15c85db131602641cb8607132500264cc86a5132e014c04989c3131200240478077131a0a6c02d819314320d2c0408b210bb6264c420887b08fa111c3f68836811f262400480771332024c4c6805b00a6262c05e82b3131a0a6c0c98a19085e10c42ed852b0a7a2b544208a43067a111c4ba4009931a262414d899713321a944e1809300b6014c3a18193132210444b1890d0a3e251451d8811101e28c40148a1906962c843f7848b106e02144aa840107f6101c22488d10c32210407781d903aa176c04780b703460c1c10e81451346002408b4053932e024c04b89990d4a270c02988970102264c2778988812f265c4cc80531292264444b841080a7265c04980530102264c3b5809700b6263430b861503a5025e04b8996824721ec406899508fa1fb43fa40978126014c04089931332) (ReplayFast.packedGroup 6 0x26444cc899712c6229c34f8039053602a430186af1476265428f880f0eea00f40208085078a1fd44ac895505d60b8403f805301c61554172814d16de1be448b8201128d014e4c8899700a600e44cc88a70152265405d803d0082021434f89631476180c28f83c512b22554175807f17420b844a18945001228c400f828704521fd4203840113720bb41fe8ced0eea0f1c5be8d4d19ba0a6c0ed8c2b1aba016c03981d501b6124c07c80f50cda07c408e8d0f1936002461589910b8a30045d0837304e20f7c32984f90d0a18945da80f31342327c08487b113ba1e046bb81870136358a06dc0090a2d01ce01c84a100a612ec4c889971332229c0548995017600f402080850d3e258c51d86030a3e0f144ac895505d601fc518801f050e08a43ba86af101e20444a2829b02f61d7430c80430f4a0f540ac807311e205945b7862d0f161e1c0f1839680b7357401e8c9b001230ac4c885c51802265c02980391332229c054899501760104042869f12c628ec301851f078a25644aa82eb00fe2e841b9827107be250c4a28a31003e0a1c11487f5080e1004176877507fa343c5be8d4d19ba0a6c0ed8d7f176a0ccc2fd866d03e2194c27c811303aa016c07c80db021226842cb8aec80b7002461589910b8a30045d0837304e20f7c32984f90f8e0af402d8473134203b2089c999132e229c4c880a919ba00f464d8009185617146008039132a02ec02080850d3e258c51d86030a3e0f144ac895505d601fc5d0837304e20f7c19985fb0cda07c432984f91afe0ff46878b7d1a9a05ec0ed811f1ada036c08480f3134103e617589911ada13ec239844f08ae10740a486f9084a0ee40398371013e1c5c31a40ed8212036a04dcd5109ee33c467081690b2101fe48a832903a5010601e8c9b00a600e44cc8997114e2644054899501761dd41fe8d0f0d3e258c51d86030a3e28c45be8d4d128a250c66e85c51802002414d817b18561bcc0208053007226644cb88a7132202a405d877512c61abc40788110d3e28ec301851f146225144a1817b094a245444082c10976190c48480f9124618b40898b350dba0cf40f1863880832e8459087f706e611ec0a989eb14ea09c43058b5b1afe0f7c4838cad066613042fd809b01f100f602980391332265c4538991015226543ba89630d5e203c408869f1476180c28f8a31053605ec0208405048a10ac03f803d1102176c16981d2817726644c8869f132e229c4b18a3b0152180c28f8a3100a600e44ca86af16fa0a6c0bd83fb118621443fa872901da20444078849109a214c440842b0fee010402182f702a627ac30584a70956209448383d50506130417583a706a20a541ca874907860efc1d68791026a02ec168409b8cda026c0f8866b150e13e44c38d5d01b503b61fe89968137264465e8cbf037e070c2b387e9067a2c22047c995010a20e43fa884b0485014e4cc8991132e227c4c9899101da265c047876d0b72326c4cc8963114e32ac34f85c51802002401c829b02f6076c615899519ba180c2c086af1476147c6a68b5b07fa25d467683c701362e8459089eb06e60b3c41b848b04e20bb443383fb12aa0f7c68782150cd617ec27c866d0d0a07c431284690f62277402989971326264404d8ba1176a165a029caed1342014c6708cf109ee3544162881703620bac6b684fb08ae10220d8c1871aba358a0c3c2b110d9026e4cc88a7122a100a047c999113e00e4020899912c6229c34f8995080a180c51d851f0db623b41c48b5b0136023c1ed83dd122a100a0b4cc0113222cac1d440f586e617ec1088b2b02f60aec29e8bbe81db264c4cc89910d3e002401c829b02f6076c3c48997114e258c49280a90c061abc51d89950a3e2d6c0768993007226644cb8991114e258c5ad869f0c06147c054899514760a6c0bd83fb01ea26644cb88a71326264448a840281eb2c844f5883681db343c1fe897519da0f1c0768999114e258c357880f102224943c480390012288420182c109261a0c42783b7131503b617189eb03620bb40768493109e262c43d818681db26444cc89630b0235340548cdd132616e46558c9b001230ac2e28c0117420dcc13883df0cd613e434286251afe0ccc2fd866d03e211a43d889dd01da03ce1998bb51742165c57640ed9342014c18040e999b611a206dcced078e0b5a02dc84f16562e8410881db15da2ed45304039933200244c6805b0e86265c01c80e909621fec2ae81f50d561abc06d8a21118a0fca074c9990072252c4cb805b0e8610444c840db89221eb2054c94b0d3e258c21a40398eea00244cc898d132e2654137816900ee13fc15983c719ba016c3a18b9f1856245441d828b05d2124424387ad169202a401c805b001230ac4c68b9f0e86265c66e8995078e09bc0b484ff13320a2c17484910f5a245441d86c310f61f1433a866f142e0b045d784c709fa11e406d8839081603cc4384039885e04942ed855501d200e402a840b09fa0d9407a80f301da08bc11d84e7016e27fc0e242e99a1e266417f8bb507fa33b41b98b9914422ab465689230cea19bc0e984c70d5e18fc4ad8861042a165c4e4837b0ade0ef40f88667028a13e413f81438f62277421981428517032c1fd8361011615ca0b4c99504de266402d8743132e26444b186af131a2044407888116ee230c0b4426f8012)) (q (ReplayFast.packedGroup 6 0x70658286a30422070417e41d78076075c06b42a5932a0fec438429780120a5a14fc009132a0a3414bcb6905c21f2214ac99505c20a32148c00903fa24e2093c7c9024d0a2e06e8220850f1514152428583ea1a3a138c3810c7907a60fe8aa2816b2fb459780b5005d033e19283230f921b841c1807d019d065e44e81e8808f0c940cb804684cf09c413385c517da030213cc98d09422052125c0cb049508fe54a8b21131d08be433883910562b620efc1e703bd026e0c5880519da026a004c009131d0896156891c83a721140e98ac915c9083648b8915108107061068225047e08ba04dc285038233b466d89950f6209e404d87c2850b336c084880519b626543d88279061a14ea141c60b144e1df213fca6102dd0386250815701c21f4a137c8730ed6218c3f8885c84b733b41e38ada84b3262c05e8306849702f430989e71315091e3fd88dc81db096c07641df83be0b3a10ec2a91aba0872116cae503da1b12114c9250415087610e86a3045a08a417e423f847e1faa114c20d045235cc11f82c6848b0acc1d880290a4d08fe1ae8d4c80170ebc0054239828a20141048ae519e20a7c559823882df14241d2816f054d07b60f682d5146508ee60189910a0e09c211cc4f708662c14351821105fa083411289b1045d074e12c862a81b3074c2e080d884631e04158823080b732ac02d423184220894142419f900a2bdc56e407b86f207fc03d408f9332067c047408d931e2a74046422d9af208b2117cd79069108a66bc8584844b35dc1a4421d9aa6358a108cd7f047d083e58f827e81b3036413f420989f209fa100cb1f0d09074e06c8686838b2bb42de41c395ee338a0d0c763131101a60d08068837f177c4c540d781ae26320d8c777062906be125898e81fb03f44c940d1801e03420d0c0970d9106363ef82ee812f025c4c74187931e2ed40c3418b99da0f1c3d8406986ae076c034418783b611da0c0cced0851054e4cc81530bfd05a64cc889d0bfd044e0ae811282a729542fc40ed83da03b20a6c1db1319050e67683c70a0904d63b68a5e82471db4537411f8cf21de4480411382a22e8a07dc6e90fcd02d645e80b481eb006407a40f997da2e7c600859b132226344e583c881b7194406d40f59322008439f89e5149503ce4c882b303ea1d62076c2d504c20d6206dc66f02c900b609f815d0059035e14b817b035d02ee44789d480d32fb45cf821517ea263406b83e300d102de02a87c880d329fc45e8bed00d229fc05ac7d9030102a648a84271559026e67882d515c9025614b880a812301bc167408f836a1acc26d40858b06249a03fc1a3059d01de4c383e903da0b545198a7e80e72acc5638bed07ae0f44112838113fa228a017cb2f005e0fb202dc18b19c1014e2978576808335dc0c3403992222d92004c9990012229c4cb4009808226640048039053605ec2588af3041d00f617985548013266400488a7132d002602d803d0012014c0488039132a0acc14d817b133201dc04a80730522031c0428a07043a01fc3fa852d0a4a100420380e316010216039803d00b600e40298091132e1dd41598999011e1abc0af852f12c6091a039c03d00a6265402d8039012202543ba82b302f62664104808f140e08743fa852d0a4a08f424b40539332014c453899680a7010402d8039132a00f4159829b02f6266403980bd018e030c309898b12fe014c03f84411642281c30987ef09160bc417389750ea61a8428785150842107426c8a2310ce1d7406f839280a700f402d804100e6184c01c89951332002405e898b12fe2cac06180c700a632b43ba8cdd1a1e0a6c0bd8c2b0d5e18fc41c89a90a5e219458d8085132e266435789631806256c4af852f078e33b454e8775056605ec0ed8bb50e8e1c04082856f06f607c433584f90d0a026c00b815f041202d43af864706de05140a1409b8eea090c4938579144217845564085964202140af8209156e03ec44240858566090c220857880ff203c4088775122a220416081a1121101ce01c8009007a05ec159864080a7010402d8039132a1dd4004803d05660a6c0bd8999132e229c49284ff0f8a014c04a8085078a048c30982910412023c503880f043a1fd4105852d0a4a08c42008407144602dc077875c80a7010402d803d132a265c1fe84ff10f6266401c87750f8a2d6c49288a7053605ec0298613136a1fb423e880f04162c844f587ef091620dc17882e70ea60e4c28785150d42107406f8b0080a72664020805b007226543ba803d132e0ff427f87c516b62494453800905660a6c0bd820f052201cc503880f04162c844f587ef09160bc44ba875300a6255c350850f0a2a107419c833b04761afa039c009007a00e414d817b05660a444cc820f132a265c1fe88a700b61cb428e8073006a01544eb833506620cdc11c83b280e700f410489990082016c01c89950eea265c27f87c516b62494453829b02f6090c23c8a3104162bf202dc039053605ec4cc8993132e229c02d87fb00e612c202dc05b1326266403f80bd0c26048c4c5407f807a0024159803902f61902039c9b5041d016e4cb8995007226644c98b5b124a229c14d817b00b602f430989b5131611f4408880f04162c844f587ef09160b9c4e3405b801200f401c82b302f61902029c277031a25d2020c03d001200e40bd896c807b) (q (ReplayFast.packedGroup 6 0x5a20c1c991114200a43a8416995fe04520afc15f132612ec13d829900ea064c0ed898d17922f1c0c180bd0c2600a44c589990d260b142ff8203111e0a3c42a8857040e06ec210887d056e1fcc2998a0f128205a44ca418380ea058a0b4c08903d1058e4cc82c50295057e03a815f00ea032c4cc82c50296229c4cb415f936a2664162814b00ea22d445983b513161c0c5778114829717fc0408b6081eb266445389530dca261203ac14b00e9020e4cc85fd0bee080c0414075931201d44c980f5083e262a07ac9990ab2036c08a40758926264c03a871d02be262a041c52f058a03d203ac1630ab2266417982f1132e078445389531312266413d829901060ad42e5899100ea0b1434982590bfe147c44789a70c7e053c2aa8a5882c726643fd81151311057e2ac87751332091c08a8988829726644c4814b101e04545678996829726640ed898d13120a644cb88a70452181c0da817510222dbc4da8285132104565d989951756122c004808905322f245e3851b03d22664244814b10e22554433836713fe0d8c12181990aaa263c0f581e502be264c3b5863f07460f844c58ad50576264432682c502d204520afc0090532265404481e90a362ecc5d5848b029625541b1898f0aaa090c4cc832113b617cc12c8bb3132a02245d584890a36122c4aa89ff0eea05320a5c995001202243bd829903d20bac17082e70aaa078417681270336210c0a5868d132a002414c808903d20b8417381e105da1554175877b0ed610f448a86de8297066c421868d131e264c25d832100aa25f42a682990296245452286de8297264c0cd88430d1a263c25d805513b624544be80430ee1049e2aa8243024d04561b383630332002414c808903d2155412181250a3620e4269895107c2262c41782bb022a1ecc32683ab147627e44cb8743116220f424688af12ca11944098219025504a64a888708213126c30c40fb872201344e288c881c304240708986816b2fb405a40e183da1a9a01bc0cb062e00dc0c8803081a7200444340a784a603ec4c8408193320b14509401785320832009c997002e004c131898d0306137c4cc8c2b0252098c4c689890102057c109852f00122634615808101a6266444b81fd155e03844c885630522144c143814b0536005c0098183014e263c12281d70566058c24784810456092430c82f116460d120afcc2b133226240408897131a07f455780e1132211ac0a5829b002e004c0c182e509be274c11c8603098e14a437d8213014e263c37584bb056612045338aab0dcd04a64c48775114e00244c781fd0296075c0af898903fa26646158129155e065a0afcb69132a1fec54789910c662a4c293815f0566073422086f304d6147c0f78989001226340a581fd0a72005c009800f05360a9c615898f0306057c15981cd03aa18cc37981d916d2265443187fb0eea137c29383eb04a2188441389170aa2151c1f38b5d0dce27bc0d382f883df09dc1cf82f10c1e036c3e083ef07e207ba135cc2b10c626643fd877507d62a3c4c8898f114e137c5b887410dfa209c2f8839f05e21f043b383ef098220cc1a341978df6065a109cc2b1332225c4c481fd155e03844c8814b002e004c0c1870b131d03861098998810300240fe898d0536005c0098183133230ac218808116d226444ca82c50d622a643a6808301c1098e4c78c2b04f607f44c4814f0532265c5028a29036d08e64cc88110d7217fa109c2c50c09036e3fd8a4881a7265c4cc8995112e036c4c580d313221fec2b585cd131d036e4ca8999112e0b943fd879d0dee036c4c888cd131d036e4ca854b04262d5a005c00905320224005851b0165002e11c889d058a080c06d8009131e002c0c8805504720a6404480b10156072c2608b0e81b7147c226400b932e056400482990a3602240aa822104c602ac05887c905c22ed411c889d131e036c0e683770015036e44e817b131a036c48885d70ffd08e65da898f02b2002414c808902aa146c50282210162039405582630472229c4cb42398472002414c8a0503ea080c4c782c500aa06440e781cb0c160ae415d8a15098218e44c589970cbe17bc542890684731f241708461132e245c00581cd032a2aa2005c00917da0ebc4fe81f518021af40058c2b03e20df4101829901120bdc16282bb142a262c595844d0bea17ac04687ff103233b45238783125209ac66e82a5078e29fc49e8c9b1a1e08e2126c6d11022054a0acc159131d02ae05780ab04410566162824d02b213044cb88a71426203c40883050ba905664c4829902b2262c02b827b0a36262404480b1051624ec4f481c6851702ac145426b811202cc3e48a3b0aee09aa145c27b015e146c110427b80122622126c4bb02b2262c0c9835082b3262400480890532265c28d80b10166229c0ac898d02a205ec11080af04ea07320acc6b10e320a6412680b101660b1413d895304ea203c408874b0516059432f815885172cd402c84d482b305643d0424d849a07d41134239824632b46ae8238816302c414542c592c6265a158c05f00c61b3a156c2eb11090aa63e48a04854f1f243aa82c882c70f3c0b189f884bf16c41a9825e829b18fc12386e3110902d605a814d005d051e14c898d0306051a0e0c985131d02b6056818b13ba016c12d8433038108460fa84b68047008c00f81dd164d) (ReplayFast.packedGroup 6 0x27420d802c800b23344cc813b004621ec0028361101a2652011c999058a262c05f80d5082e0aec35882990ab2287c0fe80cf1772265455a8576800b21ec4cc819304f60f4c162813b0532032c2ac872102e2008c0068b6303fe01f42bf807b0ec2217c59286b10b96027c02c85b5055616bc281863502c2029c3768269000a04c402380cb07ca12ba023c3f90f2209540ef81ca8047266413d813b00460c94370814f101a066a011c1710ab2032c13d829907a6266409d880d132a0a341fd80890a362ee417387f507220a9c20a83c3073a0e6c1cc8047132e0b3c0aa80b3015603940118afb019a1ffa0b8c99902760a543bf87c0827704ec0b8899102e61ac44cc41738276080c3098559115a263a0b8c13b040605c43078a8b131d05c64c583cd0c2e04ec4c780d1168e00040b6c4dd133104ee09d8991119a263a09dc13b058a26620b5c6c7085904ee429813b0c2a185c0a44167808613b20a4c9d1133104ee4cc88530bfe22d4459862d131603544c740c9819226240c4898303fa07fc37089990a322644162855901960a2441182b9132e1ffc4ff88510ff6203c408899507f620b446187570842264c4c88997053a087c25487bd05a104be097898e819304bc4c740478192011a097c999025e26444668988825f26240a4813b025e0a7a0a4c7fb0102229c4cb413b93120b34192813b1316183c39280590f56264c16982c50d621c642d485ef02920c2c2bb41499336265209dc8cd132104be4c489ff13322ad404088cd13210436250815702761f4a04bc98b165a20c404b40398efe249401c40cd832605b40b9816b02ce05c40668811101e02dc4cb8ab5045104264c580bd02190336084898c802f005c408880f04f61fec4ca8089053202dc5038a0505ba07a40fa81ff13220b14066829904f6265404481e9034d03363b5827b140a080c44e890f0c0622e436f87b5161e082c2b48184802f1fec4ca8089053202dc13d8a0703d2069c05b87fb140e0b743b5829904f62654044851b044228140ff897503d22044407812f016e1fec50382dd0ed6265413d8299140a07fc04481e91022203c17582e10f92235c00b8557122a033416089310f6a1b7a00bc2d30ed60a6400b830b0dbe1ed4483412f925a01c40a4812f0372204416981a3061602a20dcc9270152245416087430616240c23185a30f6a20920d3c0bd0c2615544c582e108fa1bc20a4c29904f602240f4851b059e069c14580b1029102de40380b6825f075c4c640b7932604bc0fe803d03fe02dc3fd899513120a64044828b04f606e428f80b1029106e64c9812f007a02dc07982c50ff626544c482990112080c408827b019a180a0a4c4bb0326249c02a81ca825f1fec4ca827b13120a6450240b784f61fec4ca898901120a640dc814904f61fec4ca8989007a0a6450287fb132a26340eb848b050e264c25d81930112281c0fe81ff0436236c2f4839105e60b6405b840104c20974035812f0ff106e628d8220825f1074084ca230211040e0d98102816f2654044899309160b3c1c782d9016e04ba0d9c993097619a20a4c27b1326262414c87fb132a0224408803d019a12ec4078a070ad2281416e851b03d225d42aa820303ea07fc3e489910bd20b4c0d1805513b61dd400b82c50b120b3c4be8043037a0bb42a684b8819b1fec4ca830b0a360b4c11185690f9100f601e88a7132d00f63ba8811101e262414c87fb132a281c01e851b01522ddc00b860b131a0a5c3878954807b2044407827b0ff626544c48993140e24041608305131a06cc3198991058a2da44ca83c5131a20ec4c48089053209ec10181fd171623ac110838f10ce101c200825d04ca01ac4f882eb07aa035c0ec8a23019a1e440a483bb007a13aa0d9c811101e2624160898d03ae1fec4ca89930366080c0fa8991058a002c5c58975059d06ce3fd899504f62da44c441a79312002c079419b8532265414a82a8832f0ccc3c1419185721c645df40e9932616e46558c9b19da2a1c100820f078e03a201bc037131d060e00481970bfa147c49b4163832e0da42fe415b9332229c4cb411b8ac220f208bc191133101d64cc820303ea06440a9403780ea26240ed898d04f62f244cb80370ef624543ba87e10cea19bc33d8117132e01d44c480370eea076c4c68915067e06dc4ca851b0532028451889ff13321ffc117411783c2192415a82351322266445384e116dd00de4cb803700ea076c4c680fd931224543ba87e10cea19bc08d8a89131605a403cc7ff133100de01b807503b626345568999114e265a01bc999006e229c4cb4037933201d413d89890532076c4c680cb04222644162866f0cea131c5e4867d0cf619cc5e381c902c616242ff851f07de06e400087850406288408b8183098203f413d807513120a6401b814f134e265c0f0892902b500de03a898903b6263401b807903c2056c5c6899681fb1df407e87af07e5065e4cc820303ea15dc0c8c2c5132103f63b9891513261f6c3be82f5046a03f41aa8648830706cc0dd88d4822f2654044851b114a0a344e2811682d319cc0fd811482bf201c4cc40a18142265207ac2c501e9045614c83ca81eb135c2fc407580ea03d43fd899881eb04544c440cd881e16fa03ac98900ea064c14c818300ea033407a8996819b26640af829900ea064c45a88b3019a)))) (q (q (ReplayFast.packedGroup 6 0x273407d88c50f9900864df827d029e27dc00a80210192263c023898916d6080c0af80811322299428f822902ae265429c858d03ae26dc39584211316130405f832f058608cc09b4021931a262406b8995002a26fc004899302be02044c881b70116263c1ec8021131e0f644ca899300220312010c36b052a031200ac98f002a008c4c681b7132d00564c4800913262d144ca851b002a03cc01080290012095400a899113262d144ca808909760b3c0d9804f005a0bac02f832109260c6c24a856d0a42077c0ee806110ce136421081ab0532046a030c05d00c22654044829901ed017e011898d122a1dd4004899312fa0d7c031805f0f4e219c07f402d8012264c0108029059e013c3ba8015132201ec5a28995011212ec43888670802101c26c8b6d084225541e1802d0976124c24a81ab173500b64be835b00ca0abc0c9848480531dd40048993168a265404480290012264c5a282e7132900a61008128802b0024011898d0042264c5a28995011212ec12284c5053205640c9851b005200b402c8055009e0b3c3ba8ba7010e020c18d8367002a03340338b53046900b60048993004626340108029168a265428d8159053212ec0168775122a0264004899309760084011898d168a26540ac807b0ce600a412a851b03260a64044832109260c6c3e48751044e0a4c15582bd051a1314122899501120d9c00a811100ce029c32f8996813325f41af82b10dbe0b3c1758133040226a2043c9950eea021c4ff8201144a2ce426c4087932a178c4a88b3910e1020e18d8321051901ee12a8993168a265404484bb1316015c20f82bb0fe62b1414c80990a360fdc041807b0bd1020e4c984bb1316015c20f87f3158a02641fb853080f70d9405180a5044500b64c9831100f50086011898d122a1dd400f800913262d144ca80890ce60f1401089910532146c01681b9037627fc369810312aa2dec175842106861e7c47d804305ca020c4c984bb00ae1fcc0f940839316083c3408999132e0b040b2402d804226443728996804300244c98b45132a0224127802d0012264c5a2899504aa28341e280890976084c01089ff132a022407884e68043008428f876f056615a40fc823d0ada0fdc59d402d932e26fc041851f03ea099a010c997137e008400c845104062a42011c023005a263a033c09900ce16bc0c8898a805b00240ab80b6804707844c4899504f6022415180230dca265a011c8d9132100264c4829d131a00244ca802d1322055c13d894e80130a744c6877f03aa04bc004818901a6265a004c77f03aa0024148820d005a26444cb89bf00a6263c2e682c300462622016c98f098a0914004829d131a26243bf827b0546055c4cb89bf0dca2a3c0fe822b04d628ec1038995019e0694521810b141202243f788370912122c13a822100d62dec071847d1375002614e898d1312262c004821b132a0a8c04482b50efe0a9c4c7898b10f6086c4ca87ed131211f40048089053a26341518245098a1c64378851b02f6021c1c881390e1e236401689950112263415181570ef61fbc51382f705510ad646c8990855310f425c42a7931621ec10d89950fda262423e829d131a0a8c0ab80a1131e1ca40bd860a853b079c4cb429b932a25440504291852226340f3899685230a444c482290a862652148cb6b132d029e37180a71331033643180cc850726ac1418988813f027c1c64163849209540b14015818600542bf414b848a052a01cc895007103161b080c4851f226c4cc423f8ce608fa06ac0d513110a3612a82a6851720fc4cc428985321fda143c2450b110a0629f89888177091405d406980d2263a13bc299131109ae3a68998839309140e440138026264a005c98900162662112c299044907a612a81e8829f053c140426984aa198a133c2551379074e12a864a816b09ec05a40098012262202dc1d300b5099612a85628477099c11d42638fca1f7c2c5425d976a09ec5354259976a09ec5f683ae84ab00244c4425380122622128c9990d72176206bc0d71331093606b8998802f005c4cc42498ff6266205bc0b7133100f601e899882b305644cc40d381a626620a6c14d1331091e126899881eb03d44cc40db81b6266205dc0bb1331091616289988247048c4cc40a98152266211cc7ff133108d63188998845716ec4cc408b81162662003c007133108a65db8998843f1b5c4cc421b92de266210bc61b1331084e2f28998841f187c4cc420d919e2662103c97513310806594899883ff21a44cc41fd96b626620fdc92b133107be400899883db2bcc4cc41eb90ee26620f3c607133107961c3899883c71c344cc41e1947e26620ebc7c1133107564498998839b26044cc41cb8a4626620dec8b3133106ee4078998837320444cc41a78d6626620cdc6b51331062635c899882e71fec4cc4171913a26620a7c8b1133104c645a899881f7266435c880312d1035e0db898f168a181c4c9402d9322262c2f5802d0c6903564738b3c81a3263437980d6819f263401d81a4814f26443588719070a183c29182c5019e20442f7885b0c6a21f443786ef04d2029c38240cf93222cd43c582cb0a5218a42d085ad0c6a078c13486ed03ce20f2066c8670221029e17d883c813f02cc07d407b886e25f2023c009131100b610b8502800b00144668990804726444c580d1017e) (q (ReplayFast.packedGroup 6 0x3a4234815d0c4a010c55e8bb513ba01dc3c0800d033e010200ec9890026264400e899300c213fa00ec98904f6004c4c880890a36018c4c681e7132d00264c4805f0276002200cc989132e017c00e801916e6079c4c480131322264c03084fe802726240248997007a264c02f8b45132a056428d80611316107c00986e50c22081c55840499312265c02f803d13262d144ca80611316107c25d80570fe6048405c83f700261b943088617010e0c84024403d807a079c4cb400f801e2622045c989132a146c044863f0536024452c403d80be002404584c5048a054c03d8617007a211c4c4898d02fe09e445c81668117262413d898d05460024307898b0c2202344ca8a810112017c0bf824514ea12840ab851b16d20a8411081ad011609840ec87ef0872220c03583410cc9023600486150c2e08144cb408b9312017c0868207158501ee03d8989132e1c24126408794c62662041c32b1331020610181f50b5900d601a898880f71dec4c4402181b20082006cbed1322300c283800c80ef110c4c4407180ee0822037ca8717da14240b78077013501b6076810480d32ed4046898d174201b202dcbed035e01a4402822d00b501b64c78bb503b609fa032cb2b13161b1413880f880bf008c4cb4047817a0472011c98f001626240118a8f03de26444c9806109fd010e6768abd0f6100fe676809b0f62326c1938043007d008e005802313222a3a011c98f04f6017c005898901ae03ec4c6851f00c601944c78989008e008c06f80e700c206fa032c1231326018427f406382ae0a8c516893680bf0c143ba89bf11fe002c547898f00120184309805f131501863078008808f002c30a87fd15fd010e4c68151163900f612282470391008666e8995078e024a006c7830041002e006898d0016264c48a8123132d003e4c582bb0211002e006898d132a263c01e8043132a2624006898d04a6022400780290532263c3ba89150a3609140058047137e265a023c0a9155a20ec2ff866f0cea080c143822f00021554222804d00de028416740439322010c4df8996808707d44c4808900520a643ba80a9155a08440b4855513160b840a6403d931200344c68299131e2654129851b01120fec065803d137e265a01ec0a9155a08444c88245029617fc1f78203013d003e3ba800f0fa100ee4c489bf000e254c0e04029853207a2008c785002202ea011c989122e0692007c1bd0262010a006c00d131200a414f8157132a146c0118217008e30ac12c8bb5131e343c0b8899500c20f1c6768989001e00ec12a8bed006e00340148cdd141228bc3e4807518020b64054803d002e28cc5d08333026a165c35e8783031a357c017816f15ce2d4436280ac80472624007803b04aa00341518995011200a40ab851b052e09a41468a3104420e3c01682cf153e008c2308b9d132e264c48b8743125101864c48255132a2da41018b6b132d011e37f8008805b01c41104011836a05d4143400f84aa00344c482a3132a022401481570a360a5c46c822104d20a344aa8071132209140078011131e055c068891500c500464ca898904aa055c28d800d0052022413482a3051a0a5c4aa88d91322091400786f1044201c40088001131200b43ba89891072057c0dc80a905820db40d8803d131d00b64c580bd13120b3c0908a68802303444c7400f96d2081c0a0804715862e72006c989132a031c03089951336263c4c480890546095446c8991048a2da4101851b001a262406382550eea146c0ab803505a60a8c31f81bb11f606e4103813111020354068400d93160aec00689bf132d00364c58989006a0044007800d0bfe02a4103802d1701018e01189930246265a030c8670501017e4c882c301d5011e5b480890546080c46c811702a5010e4b28008805b05f416d40299312265412a8b6913fe08e44cb402384ca002c4c840218d4e00dc57340098012265a00ac993009e25e42794013932e002600a80091326262400980c9131a035c46189948027262400a8009132606dc4c6898f04f609dc0ab802d004626244c781b704f61c2464d8009195a0ccc4c681db04b22e845da8597038a2fb428480b5150e09741be893d02ae26fc3ba8277132600543d58d4d004233b454781d71322300c283855f09fe253c0c38cdb0d4e0384402809b04121034021823f0026263454a86790cee1d9c0b981570eea264c209800106ea0bcc4b38305051e273c128806d106604f437982f70a9a0a0a009c2c90ada00a400981f7151a10ec6ae83f508f6044c118805b157a1412021c0231a9a06dc199898f131a076c12c8ba1176a165c0e2825d04f62fb428480b506fa002449e802119da26240ab8a8f1322253c66d8c03030e1c2464d8cad150e038410485070d4e026c206880502e61dd44c984ff002a157c3b381d7137e09dc3d585d5128e13040d280cf008600a4000837505e6259c5388059008e0c0c0b64047931e1cb41598441106500b64ca851b07f6253c1208aa1132205640bd87ee805309ec067898d02ae253c66d81790ada15945468105157a357423d8ae50a0a08c2011c989004626244df80150012264c064831d131a19cc06b89950a360fec04483610ad20a9422c808b0ab6112c4c780c50982063a011c27b137e1dd40db8217121e21ac08f821f04ee263433b88fb0102264446c899513c2) (ReplayFast.packedGroup 6 0x69c542801919da00dc12285fd11022ddc28f898d1742065c5908b6902ae074c6ae8a7f19b6058c0368805028a00fc038847b176a1034530823115ce19fc009401d931226440cd81a7001e2a144c9801d00020bcc1ba82df11021c244c7401d93122644007801b098a000c0a3803b132d006e4c48991098a003c0058003048a01f44cb89bf030600ec4c640199322069c007800b000a262c20c8731132d005e4c488ad131d003e0078193131d003e00489890006260c11c8996800b2624002800304aa264400481550eea265c4df82390d26147c29c80dd015e263c4c489bf017a0a6415d81150256065447f84c1065e071a002c9971312263c00b800f000a02f4001802300f202544c6800701f9005e3ba800f002e24544c78989131a00f442740179312263c14c80090352263c19f8996801f263c4c48009032604540018239132d00164c4801700160014004820313da04544c74005801600144ca801b1312003c00180171322091400585f90a3e17fc2ac89ed132a02f414c8089000a10e452c876b003218fc00e8045059e23e401289de803b26244ca8299011207a43a180bd0b060a34121801d0e22255424583a1023200ac080401b932600d44c7400f9312265414c80890006005c4c8824502a617fc3a1800b0bf2147c2ac89ed017a0024002843914b21e24241863f001e262414c80270d9d003e00e8463001e263a00bc98900160024381898e800b2624005899500120f042c1808900060a640028989001602f40048299000601d409582bb131d001628d81e9024a0284173895d06c6090c00b876b1072263c4c48199000a02f40018991048a0aec381811500a214ac56180ef08de2e1423340179312002c4ca8583053202240f48993083e0bc42f4871d131d00164c480bd0a9e0afc2754003931e262412a8173132a022414c8991048a146c00182f7132e142c0aa80b3002e02dc101876b000a016400d82d300a220bc47d898b08a6197c43f843c8037262412a89ff02e6000c0aa89950a360a6404480b301560394518801b0a2202c40bb800b003e04940c987c905c211b44428499080224d43c88a7a800b262414c825502e62654044800302aa146c4ff8a310036144405580b101ca05dc059800b024a064c002898902e6265412a851b0532022400180b3040605544ff8a310036144405580b10a16002c4cb8125032600244c8824505a6031c47d865f124218dc31c854f04e628ac0e884b3157d00163e482e108da221424c8401126a1e440e84003931227fc0b982dd132a0a6404481e90a3628c4020800b032600cc018898913fe00140b98033132a002c0c9851b053202240f48041037206ec4c88245163600b4001898b0ad221ec2aa878b034e00e44c489ff02e60b743b581b903760bac3dd87b502b6082a01cc9550916068c49387c90106019c32f899680072624001815702e6265428d89ff146204b4020802d008500c64c985690aaa00c44c48995053202240f4800b132615a42aa84bb0326002402782b1034625f424983fe8063122c1678955024e0bac19080550eea24541898030806b262414c808903d215a42aa8085008e01fa007c9891316003c08a82cf04321f8a019c989132a0a6404481e90a36219c496811105c21552016c989000627fc002817300162654092851b1462064c04480090532264412280bd0352045421c854f043204043f182cf001e00cc02e84d1003a08943118627020e02042598161125d000e4c48173132a095428d89ff146204b400581250082064c00482991322091400b80b7140a00d401682cf001e2c6c0248989000a09544ff817305ba02dc0af89950a3628c401682cf1636337400b800918562fb418480c1006a2e7c10a831f03e211a40c58ced078e32ac2dc8c9b180208ec1ef866b16a2343c4ee84330ed60a64502812d011207a402081b90376264417582e10aaa1f24026803310ce1b3c0d084390f9e2cac001859b07c61b1402d823704b600e2024c88512aa11f402182bb0352012c31186270a9e02042f38161039d010e4c4800502e626540af8cdd04aa27fc16e800918562fb418480c1173e085418f81f108d2062c67683c7195616e464d8c0104760f7c3358b511a1e277421981b903762cac2cd83e300b6096c0218bb500c9010e11b8039830208744cb80391a9900b64c4825502e6265414c8a05040627fc16e80b70ed6022428d822103d2264412282ed0fea00b4473847f00d6219c17582e1034215543e4843d05a6140447d865b133d00d64c48255132a146c14c8a3100161284187848b059e25544738297018e00d43674041931205cc005819304aa265404489ff053226340ab851b146207a4134834b030a08840878288800b00141248994800b0014124800a800b26240208993000a263a020c98902e6230c005403d8046265a00ec989053202242c182e105190066210841710b90026004898e8027070c0b5814319b500360598090801301844c480090026264402f84ff1326265c3b58005099607941378257029e219c15681fa8013262400c8013180609ec5f689910a0e09b403d8c9b19da0024687801d132a336c0b9886300c2262c59684ff0586027454e89931956265c6ae80c10b720e8c1a781ef0d322c6c30b8615033a078c2cc8097135e2074335878300a63534597813f08f6))) (q (ReplayFast.packedGroup 4 0x176c17085ab132611f412588848003000c00080051316036c0054003801a0004002898b0006004400789968023264c43d85e2801f262400080051316000c00685e310f610844c8808f131e095414c800f0112146c2b480290aaa00440068001000a262c001899110c6073444c81cb03fe208407a401182b6004411c814b12a202cc04584930029003e00080051316036c4ca400d800200144c580db1312263c00486130532003c31d800513161824001825513222654044851b017622a4222804d01420032007c0051316183430480031322091410181488003003c00589910002265c1454001801e00040098991034e002c002898b0006265c3b481ea802726fc4cb4001800226fc4cb40019312000400e8c9b195a264c00d801919da26442628c2b0406003c00580cb04aa2fb40028b2b153a03040018299006e09146008799002e1a4c6a685470aa2147c4cb8d5d0076263c5da898d17420ccc03488d716d2055c0e98a610f060c7c13188051642336c0b1806d005e01bc0a2847b15ca2a1c0108cf1081a08c4039816a8003263c000899306320bcc2098345002626fc4cb4013931232b400e8c9b13221314615825517da00145958a9d0182300410189850aa2151c4c9825f0d7a07c4543823b07be24f4007800b00060a643cc8d4d0336) (q (ReplayFast.packedGroup 2 0x26540f68989000200240fa8005131e25844c2898d000e265a002c98900020024001899503ea0a644c78285151607b2001c001131e0acc0018001131209540058299011207d40028a9b131a12dc4cb89bf155900164c480cb03d9000e000898900120a6404481e90eea07d41e6812b1316184c06380c30aaa) (ReplayFast.packedGroup 0 0x4c7898900021dd400482b3132e000c320817b067e24544c640038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008002000000040001000000000040060008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008002000000040001000000000040060008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008002000000040001000000000040060008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 102, 114, 156, 174, 205, 219, 235, 250] 0x400080008002000000040001000000000040060008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
