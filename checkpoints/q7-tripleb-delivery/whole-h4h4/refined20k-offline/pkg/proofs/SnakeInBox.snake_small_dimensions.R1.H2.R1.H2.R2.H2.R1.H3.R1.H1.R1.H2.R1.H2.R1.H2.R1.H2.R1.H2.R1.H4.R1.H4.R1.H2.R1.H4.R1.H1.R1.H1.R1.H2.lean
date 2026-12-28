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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15be4c886b112c61b222b6c80f05a915ae3b689028ad31dd44814345868a264a29dc3030a75159615d8290861b0c4c18682d28ac726444b286c88ac30a64100828c8abf0be4327866f0c95156e0fa82908a870a444fd828a8a730f141e082da8a6f07244c74535928a24744bb4533801224a44af897c8a631f1451f87c88a4b2624044829901f9147645788b105a914663ea87cf05b9145e28384f08a27047c09082da8a2314ac27744d786fa0dec16944cb8f8e264a264c37306e20b4a1d5c7f10755131e1a5834d05b513166f48df887070e0c63444c38706319a259c38318c912561c18c62821b04345c74491821a2e32247c10d171512360868b88891704345c34317862e2e02244c31716fd121e18b8b7c890b0c5c5bd4481862e2de2196c32d16c511fe1968b6088df0cb45af4459865a2d72223c32d16b511061ab8b0088770d5c57f442986ae2bf2211c35715f510561978ade866b0cd45674411866a2b3219bc33715810dbe19b8abe864f2ac41b7832715450fd61b78a9e87df261c2de43ed930616aa1f4c8571492216a1f3c75711910f964c5809d07c7107c08843af900e0eae43988548753183c38043a186f20b4a1cec63f0c822692052c0a505a50e6608a898a871331dc63c82f58eb20bd44c9438398be0004630436b8dae1b6436d86dd05ba1f9c3f589a4867307144c7402d931604440168116866701fc03b4331916622d416a40a18bee02844c8432d96ae0be45ac431796ea2ddc0b0c98f02c226443308996862b2d944f08b6686132e445c98307832a263a086cb8305fa2e12083cb2b020e2cb2005c00b167a2cac596830700160cec1ab8b3d021a2bc45808b1300162cfc58d8b24860f2c144eb8b06821b2cb45958ae7139a2ba2005c383021a0d5c581833b15ea0ce4572833515aa0c541848317065a0cc4183800b1bee37d4532400b801629ca183c30715010cc61988a8a865b0cb454c4317862e2aa2184c30915710c561998ac6821b0d5c19d832f066a0cdc58b8b19160a2c1c5808af115e62b9c5748ae1159e2b040868327062a2a845518a9d152206cc547410d95622aac556810d06d50e0e58d8b2886df0dbc54682ef151d0dbe18a8a9086d718844c5435795ee0bec57c433b865e0ce4571432f86760d5c1978327062a2acc55a8aad15422a8c54e8a9103422a3a1abc33715850cee19a8ad086730ce419b833315890ce619a8ad2866f2aec0018abc866b2b2417b8aca86670c241978ab686130c5c1848aa6862f0cb418b8a96865b0cc41968a8886630cc41998df51be6298a199c00b14e10cc61838a7e865f0c241938aa486130c5c1848a94862f0cb418b8a86865b0cb41978df31be22982197c00b14dd0cb61838a7c864f0c2418a8a9286130c5c1848a84862f0c5c1938df11bde297a193c00b14d90c5e1838a7a862b0c245418315062e37b46f58a5a862f002c5344315860e29da184c309062a37bc6f68a5c862b002c535430994f20c1e4c28a748017260453340098012289400543058012288c00543038012288400543018012287c00542ff8012285c0054007801228040054005800a26d400342fd800a26cc00342fb800a26c40034003800a26bc0034001800226b400142f9800226ac00142f7800226a400142ef8002269c00142dd930e260c4d042db930a26044cf42d59306261c4ce42d3930226144cd42d1801625fc00442cf92f6002a165c92f00150b26496800a857f224400542af911e002a156c88d00150a963b3800685431d94003427b8ec6001a139c761000d09b63af800684bf1d74003425b8e5e000a12cc72d0005095e395800284ab1c9c00542518e4a002a125c669000d09263338006848f199400342418cc6001a11ec649000508ee30180068473180400342358bae000a119c5d5000508c62e78006845f172c003422b8b92001a110c5c7000d086e2e280068433166c00142098b2e000a0e8c595000506fe2c980028367164400141a18b1e000a0c2c0070b1a00120bac0070b1600120b9c0070b1200120b8c0070b0e00120b7c0070b0a00120b6c0030b0600020b5c0030b0200020b4c0030afe00020b3c0030afa00020b2c0030af600020b1c0030af200020aac0090ae6002a0a2c0090ae2002a0a1c5390011050629b8008827f1324004413d898e002209dc429001104e61848004826f0c1c002412b86060012087c3010009042e17f800481ef0bf400240f585f60012079c2f9000903be17b800481db0b5400040e785a6000206cc2d10001034e167800081a305d400240b582e60012059c16f000902c60b68004815f05ac00240ad82d20012055c167000902a60b28004814f058c00240a582860002051c13f0001021e09d8000810304dc000407b816a001203ac0b3000901ce058800480df02bc002406d815a0012035c0ab000901a6054800480cf029c0024065814a0012031c0a30009018603a800080bf01bc002405d80da0012023c06b000901160338004807f0194002402f80c20012016c05f000900ae02e8004805300bc0004027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x26521c7c38f13290e461c88994872b0e544ca442b85fe10aa335c2fd0cd51f9e17b8076820304044c440f981f2262207dc0fb131103fe07f89888d130bbc01841cb8396263a185c005061505de17e8176899b0c0426641c7838e263a0d7c1af131906a60d4898c80e3000c03841a5834a26320d5c1ab131906b60d6898c8c970be4325424384862642122c24513210b3600382cc867f0cfc4c946858d12263231dc685131918de1828976868f0d1c4c9433d867a264a318c00912f9044e089898a822304444c545d98c6e262a2d4c2f70bb1159e31d898a88df18c44c543378012159a021c0430b522632060c46f01822d2c5a68b4316822c6c4c4812713162cac5988b1f066e10a65828613160d03062148b2b0fce262458d8b1f066e2c140608b06834f069c4c647f786360c8416947f5931e063c0af83388fdf2154522885a8fdb263c0ae81d3039d153e4c582c300a20442218c43105a50d06004854f0acd045e08b898a80bb264c19e834105e2017416d47eb920a291c47f47af8f5e2aba214c4291669142e2858dbc8fd3142c6dd47e788522cda3aec75d15b507260e48aea8fcb264404e82c3047d1f7e6cb89271b311f7665e834f197d179617d85e5108a18123edcc170dbe30623ecccfd107233fa3e8c87713151f263c4831d10ad1f1e62482b9188d1f0e6118c25182e306460589fd18051b2665e87d7197d16e63648990897b12f44c9892b132d016602c85b913151ee606a8557052507360e6898e8f6f25144a189a48f6b20d441989a48e4326442fa85628b5b12ec0bf84968b3b1de42d1879e887719bc33a82d4858325c42d642b985720b044c887211315105614d828886af0a6c1448343842e0854169433b8bea18c2197c34313250cb633b867905a90c5e177859c862b264432e86d90d99046e3fe87f905a904364c583991396046a083c3c3077e268a082ccbd06be32fa06dc859149a2152005c3150f6a043418b833516e60cb421d841500160cbc19d835716a62d045aa8b05163604145828b4115ae036c4c4410595be2bcc0838b07160a2d0c5a08ae715d2041430d898a820f2c045778aff162a2c940838b38882b10545878b1b164510ee58d843b164a2cec0058b548f6b0c245ce431597622ebc3da8b9f062a2e823dac33516de1224248847f86122e6a19ac47f0f6a10a459d833508762c9a3dacb5108522cd45958b2d169e2d0c4ed8b4088530cd458d8b22866f0c9c5854335864e1054588432788521ed43db8335066e1ebc19347b78eba2b723dac1c915d91ebe3da87af13162aac2dc8aac8f6b264c4c78aad00b62aaa3d7caab00b22ab23c1cc53000e31523b3cc83000a32123b2cc8f0f1232423b1c763131634ac2128d288ec734a42108d2a8ec3363448b8d8e8a1736e42858db68ebf37641828dda888337840048de28877105458a844103920cec578441588761d7c3ae84148ebf0724577475d95ae26240458ad887130e244cb423f847e26423adc56d05aa1dec42a4759931e075c025853683932b9c04f8ae8838b263c0e280a903911d2617d82da8e8f0bcc18d82d68e7b1b6c36c85188e5f1f7c4d2472d93261f043e585b50e4e0b743ed89a48bc3177c2f08989132a141c1fd82e107191c9e3ec87268e572414525890088e735b42398d6e8e4f1f7416e469793221a5c392c09505b50e861ba83a081eb0ecc07a83b88df7227c45082d48d0f1a1c4c646f980a60cf20fcc1f703f20b4a0a8c98d02a2074c0d646eb83f201da372c77d0f060b5202cc059131d1b56250842f08c51b4e06180c705a51b0621c843705a51afe3f287ef05b91ae6144829313fe1c0235bc82313291aa6283842d09f51a5e11f82450156093e12782da8d27022407c46919ada23746b7468f91fe22b44cb4683921e1dcc4804225844a270c1144681857619f60bd85428b1b0d942c645898a561622334c8110c2a2152333c6930d1e2692332c98f1326171c25d858b067a0714079866381520b6a2b6c8110ad919863b882d48ca3203c328465b9b7e14bc6e046518ee2215a326c81110ad192628c82dd0e661e92320c7731166240231fc9e5039518e646f88e3134900ce01989888c6b22ac45482d48c670d044c94627979a2f8a129cc1704a63062310c87b10bd180e2f586ce823304644c54601904e265212dc25704b61e7a23cc479134517fe4668a3f11a117f6328864a8bf736841808da28bf310b427c45f799fa0f1c67f45e39ada35bc47488eb05b917764c582c30235175e1b284f2822b0d9427a40a19316272408a409f813e02844c545d599b233a22e9cd3505fe34da2e2cdc30b89173e28484f28b9b262c15d81148b971b4c4c845c9885a13c22e3c99309760d022c2c5851b9917162c28dca87270e4c4ca45bd91ae23544d24421910a10844c945ab92be256c4d2459b8eea1e7a2ccc8cf132d165e14589f3050d16564b1865d1191164e36c86d28b23257c38e897c8493263434382490d09163e4cb88cb14b2233a2c6c50709e50e4e1c88a050725162e4c784bb0a6d16260fd84fa8b0f20f44d245859b8e0c0c6e445838ee2203c39987308b031ae435b82d48aff1dd442c457b901a15ea2bec65f132d15ee40582d4839f073c4c7457990f621622bbc201051115d63e887d313490bd617a89968ae7119c50284688ae3264c3e18a430f81) (ReplayFast.packedGroup 6 0x1b6c2f686ce8b43168418b424b8496091c36849b3921e1d0c117c79f045e1e9a4d8c2010a1a13c24d7c4a10b5917c62f885a8896312c424b49ad852a0aac2a1497d8fca058440c40c992fa2642062c0c501920b4a4d5c707133a1c0225ec4bd09761f02121c24313ca09124d4c65d0da125de1068976934f242c48346e7931a06a44ef81ae8aeb265417383c1072904d628c86e70ae904ce09a81331345268620b80bf07ed17fe2ff8996933f0acc149499d8ce219b416a48ad8b460c5a2c8c8ad132d0de61bc80c50b21266e0a58179100526664ca85df12b214d22fec66d0bf914d64ca87430a69164e4c8865d0b25261616e85190e9e202a2dec86110ca16f24c1c89911360b524c0c739104d25fe38386730e0125f62f586db12f7172c51886ce92f31cdc4244973913225ca4bbc0cb124d078e0ee81e30a71236646c88db05b918fe4c7863f0a6d25d63398911121125ce39d8848886310bc218469393120a8c3494971932a24f449a8085072525be01a80c902fa1a224b2c1530359257e380820d0e3226424adc52b09de253e109821105a5253617082d6927b074c0eb85389277057c4014939931a12b40ab8937834a279c0d3493583a6075c16d492f81120e32395c673122a1caa496c4351257141c27d492785660a6c0bd82928b23026c03e8590923b181c2d44869881221a44ca48fb86460c9416948f99312010c433886301f21b8604489948aeb15d4370851891ef1e1c42a46b79a0e34242fb8cf119b6338229ac99510c61ada182c865060a1c4429a48ef931204044e280fa91c7021407e44c39ae2130a46fcd4f1ac1123e6a28d21091d23766808d1091a7337c67748899982334a443cc9d195d121664e8cb28823104424247cb983630b23b3cc1b18611d962fd8c068ec32fc4603475f97e23032240c48117c51d765d28bbe86130c245dc4731974a2ee2397c7230ece3072391c5fb0eca30222fdc5fb0ec22fca2fdc4810ebe2f92245c00113261d4c3e5878d0e611206240848b179d1206184848117750cce17b801309920cca184c44706122e9a018c00f001a0bbc029830d0061082e210888680ef0bdc061807f041601da2e1c7230b8517064b9888886df25cc2e04327864e2cc41b7875d1691111e19384470e5e2cca285c5fb0a151fa62fd87e88f5f1ebc3f448d19ad635f2467cd691af923366b58d7a919735a46bd48c99a96356a462cd4b1ab122fe68c84b2917333e468648b799f6342a458ccf91a15229666c8cea914332e466548939976332a448ccbb1999223e1c48ca6870730dc1c1488d98720e0a442cc15184d220e6098c2690f33054614486d97d62ff2005c00b17b5214e0058bd8864f214c1938b0c90a72c2459044419ba21102248cdcf088112266e88dd488ff373c6ea40c181822f0a1fac0c11781002e060800b17890cd61fa8ba88183214c23f84910912030419a8b7090a70fd45d6485187ea2eaa220cdd3088116166e285848a1736d428547e99b66142a3e3cdb10fd11f166d787e88bf7362c2fd47af9b1217ea396cd870e591e0e6c2872c8987360c26147639b02130a259cd270965125669284948ba7348c2e987631a5d174e2e98d3a871331d41c4448d98e61232243cc71090d12166378484870731141c1445998861162211cc410845104661f84108ecf30143b2cbef0ec32f843afcbcb09172edc240c3091745111e5a3836e86131d74184848b09022da45a2844686130c245ca475d965e1cbe5848b1c83932a740e444c595360722220c4c508821d7c6ef44418882379a262c4c50e5e1d7c6ee472f888237922fdc5fb1b3e1d846ca45fb8bf636a2396c72d1b3a1d846c9472d8bf6369a261c4c31b361d846c844c38bf63692259c4b30ec634ca259c5d31a7d125624a87631a6112562e98d3c891f123c3b18d2c891f174c69c4389891e12541c48c80892b1d9c646448f8eca3262246c48d091e0e2463f448f8ece322a246c765192d121e243848d071231f2246c7671911121e3b28c94890b1214243838918f5121e3b38c86890b1d946494383870612143e38c50890b1e0c62e4459898611643e38c4e88b31e0c62d44238966108c3e38c4c88471e0c62c4411892a10443e38c4a88231e0c62b43f587ea123c0608b6d090d0fd61848b9886df0dbc246848508b22daa1b7c309172d072621181c90eba10441b783f50f5d1096021898888431084212898a8e4f1b5c4c986db0dba1b64396874f05ba16d43e287270e5d051e17c818f02be051a426c29702ae08a2424c0010ef61d4c398474785ee01f403b45e180021d1a1c0c3810bc1211e17b80b9012e01da2fcc5070bf11bae1b285070b1a27ec27c45fd85f217f22c8c2f70dd5160e17b807f06ce01da288c0010b050026004859086ff0dfc288455b8532156a41ec3bd13960eda41cc857145e217241ac28913d20a32419c10b026e119a394c4f913f613ca050c0a1023102de17d80b68da31b444c846cd8d9a2642367c6cf13211b2e3658990800f001c394468b8d1626321c6c38d1329209e0008730904b232c4cb482391a6265a410c8cd132d207e181896e903323244cb481391a2265a3e0c7c113251576182855c81fb03f44c4460585f61812299c8790a650b5e00082d68ba3000c2e8480d85fe224a298c5311325202e3e5899290070be40a3438b8716))) (q (ReplayFast.packedGroup 6 0x185c30a82d49667265417389c493a304444e881129663219c4318390965f0ee450383b6938b26541ca89c5071d2ca638c85b88b8f015c2e34b2790ce215a332c98f0cca264c4c7804f097618cc02f858a8117022c4c44b258d4a252c49f4b238d62258c49f4b21829e088a58fc00305b92c763aa8826963312ec4c94b17875e21cc3adc7810eb5228e4518b0e962b263c0e589bd03992c4e15182228ccb015c3324b11829e118a587c77113012c3648a89089617219c431838c96130b5428e875516071dc441346198c3228bc0804b018c1e262a57fc89712c224fa517c60f145e26223a5c74b0a212bf60ac81aa8e171c1c38581a895f70e6403281108963185c2b6402d896200b407a82da95f31e9c11782a105b917c630485f08963262c08f8093022d126624c84b095ef0d84065841315052bd620f809d076502c611180b1044d2bce091812513452bc609c82da95df263432c89110c752bb63bf8a028b93026c2c1405b8a0e172202cc05b00b2264a575c187034d10261fd84090ed62172223c327088e2a145954ae98c1619c42db88ac9533265454c838a95cf26540448acd0a362a66508838c94d314341c64a0390f6183c42a43e190ce10841f0885c93ff0bf416e49c785d62aa441347df8fbe29a219aca03176a263c4c68ba1149a0cd45de8bd0917f1f7c4e3485193fe22fa247ca9913fe123a261c7df09851d8e3ef87628ba727fc2e9472f94062142208c9f70821121e4fb84868393280c0e4872f186112364fb848c911f27dc44743f594060fd2572ca030669030650180c08ecb280c0e487648e47280c0e4872286130724501830895c70724501872f1859120650181c90901111e50181c9088d0c9e50181c9064d17ee50181c90bf63032436c00b10d91ebe3ef87ae8a171f7c28547e98fbe1fa2396c7df0e591e0e3ef878291932a6446448c59532231224ac9ff092912ce4ff8d1b09652b8654c8d468e8b2a646a442eb8e8a0bac4ca455b856a156a56fc60910222152022c1a7008a06b256ec18d03220b4a4ecc28f13b20a420ccc19903360b4a56dc25318452b664c6829b0312069a07fc0ff136e03f256bc75314312b561e58ad3821e0b6a4f5c1c713d6073a49cc98d00820a8c49c4ad1932a0d84567c53907250f4e60b826718310f2e1e583d313452b364ca80890a360e2a565c29910692b264ca83fb072529864ca8cdd0bee2982563c19305660a3a146c2b5017a0a32562c1c914062ed42404ac3853606241484ac1854603e255fc781157b21cc42f4abb90c6215a55cc5b10b3e0c5a532c51b14c9083e34f86a51322083c1598290956f1f7455accb11936327a559ccc3198a1f7464d888695631f7c6b38a6711a21fa43c18a978b0a1f142e28a96955f1b2c51a85b8955b265c49288190ea62ab252fc7190d5e297a556caa915570cb447f4aa98ed21dbc16a4aa7922a2752552c6db0bd61b32551c0cb0532155c41a4aa18c2623ba54fc42110f60cf254ec4bb09821dd454ac90f120d214e04489888017280c4298a9d17662a6c54a800a953b0fd40054a9b949a2e7a54ccd410b22350a501cb6502b22d9a3efc7df132d07260e4898893ef27dc501899493ff27fc4c44a979bae110254ac3350181285630485ef0b51167605e82bb142909ce2d1859d04e61e82549c98d006a1284024c157034d00ce02480330d112a460ec8a8f8802101c4d14a8d83260654480496583a62592205c40b07ed2a2e43383fb1071270e05e89c29513293c2ba82da950f258c453893e8e9b108443b83bc8e671ccc3a68826950b2d0c0938b4094ef29dc4094a8387f60fda066c0cd0196215a540c6090c1a0b522afc2d50c6a197c2af40e981e203a41c649b5936a2642029c05314f929fe44e893e94fb00d434442218bb208842374a41921e29022cbc1930576165a53dc9170f4129e63d082730f3d023e33385d080f3023c03c4a7784da206253ac52114e713f427d4a71816a0b6a537c99112c626a24fac9f50f4d29b61aa82da94d712644d149db8566276a534cd6711a2271c533cd791aba358a39ac735104d29960448a3a83d32f1c0f48bc88a1f143c29d4a638a2a1572530cce10e7b33c468146039322146439e860294bf17bc2dc432796360c9a52ec0851269131602180f88393131402181c894b7327c6584a55978e1a345e44a53931a05ec525403f81fa00fc07c4a4f932a02141e28392949b2f1c0ed8bc887af33f41eb8cfe9497263416d8935149300ec37349c99392264a521cd511ac5290648a89171442263251fc09f0b7128f65f68bf49477055c1114a378a1213ea517c12113150a2e15d828a944b22cc50c4a23982e1bb460c4a2182ae11a2120c6cf048216e250fc9151201286639b8826942f0c7c18c82d283ff07f40ff82d2942b0a6c0bd828a940731ac1758c6c94030b8416949ff9a3a21a468f49f798d61d146364295853e0a544d149e38dae278a4faca270f4926a64c886d9135127ce2ef82d493e300ec16d413196862d04096813105b527964f2898a93d3079c26649e5857604424f1c6dd1349278667a8d0680f301e43f349dd85ee0b4a4edc193050d275e02a896e93ab10ec48049cd9aaa272e6b28d7693931d5c492880a938f1ebc3c185850f8a11fc2e2849093870a6c34049bf8db60b724ddc2bd134526e648a898c936b) (q (ReplayFast.packedGroup 6 0x1dcc3bc82d498b310b42a98377146d315e50d84f48d431a8435182d48c032654431860098ab17d44184c538326267a628c5571785192e33b864a95d726541748ae693ff263401a8aea90830f4442089fe989f010c02087a491df262409088ee989b108c60f8c2e989713b4273828886c70d8c1694c4995022db21dac3b314220ed2212c4250f49311e53085d293b307d44ec4be5829a118a037c38d00de0e52211cbe5084510465f2841088b32f9422c488d97ca22321c1cbe5070527fe4ff82da822f262c05e8127022d31164538c43924a241a620c0a9014e06b252ec0cb13111f7e6ae8997091a35943ef88d11aa222fc6a686911aed0a1e159828685c70e541c882e314b930fe27f850517c130f6282855c93a715544e948ef931200ec477436986d21ffc4ca4c3b877a01a41d94c39852e267a61bc56d05f22eca618c20706fa02643a34c2d8fb233b251ecc230f861f6c51e457d8a5615f44c84ac79316015c08649db8a36088a4e9cac713a6276a513cbc70d2a2f22475c253183d1c36431876b10b91a2e6b98d750d22353446f46439ada35bc4758642820b32f465f810514d91a163458a270d091c16382870d134930a60b281630c2e2c5a613c00505b908fe4c882b5048a02ac11f4c258f6a203260ec0b308d5306e3c38bf0982b1dd44318838982732f435f8cbe981b262c05e89889813197c3254c078eea2aea602c9170eea24025fec61506592fce34f8a8697e318345df43ab8efe0eaa5f7c99112ba1b743664be5987a0a9c61d40c181822ed45de48e999a2333c1b487ff1329190e6b688e91add13062608993124a265a31ec51f128e0e4211ec63d0c860b7211ac235047a0b521aac7d706aa264a5f1c98d00860a8c0d74b27805606ba47cc7a311f21e9a417c3fb164d062e1fb83ff07f2268a029c18b00a50cce58f83328c17027c17a882f083e0eca303c6070c160b525f0c1d903aa268a5bdcb7316ea2dec05b4a33920e28cc47f4bdb8ab2064c1494bd986862e2c401496992d218c253fc9630d3e252453f4bd78e6e046c4134bd580020d0a5e7c6130ada21524cfc1f5133d2f3615c82b30d9d20ee14c86d30511161e41d8586979702241114bc586d21fec4ca4bc38532032c144459781aa165a5e0c1df03ce14e25dfc80710ee21524fec50909ed275648889d4910b254440f4879910a21e460b8c19181e300c4fe8c0097772e2c283872897730da41b087ee93ef218c3fd885e91931e1c48048c585321d161008292896712cc3a2448789662312211c423090d0fd61fa8bd4818303045eb47458e8a2322246c7451aad0e2624689f7071232a25dbc48d194926162468ca2892b345c24a44c18982263a309c0d70c26262a153c2a71311184606b86111315257e4c289928d4f1a9c339870712bd2da60b58b6897671fdc169843116892ec62ac82990196064c4cf4b938ff62c92560c16b17250f9e1f38996925f265428d892e92cb25944c64aa5954a2642029c0bb00a516964c485a30b4a2b044c64ad78ed22b5a512c773144925de2ab897692f31fe44bc452593120fec2924333801a0cca2afc16d0abd2e0e0288b828be320242f848a3901e228a474c47d11d110be217836305c217824f5c9eb131d2ebe34e85db0bd216a252fca5f13212eb6350864f0cda192a4b9c7f912e51d76397875c97570ae438c85429753262408f852491c7238c4c44b898d3a2e22557caaf13212e9e3c3878505a92e963a1890f0f3d2e8e2aa84f0973b345424a4b9b8b22229c2784b9983222e5e02a8688972b194c3254b9382ce1fcc3aa8b68972325ac4cb4b8f84020a641134b8d8abe0b525c5c433086a0b4a496c92b125a10cc1694b898bbe2d325c3c41b07ed157e0b481650d36157a4dec98b022e26f408c485190a223125c2c04302012e0e05d817d14f92e0601a810096ff1a444cb4b7d96ce2dac4d1405980b2263a5bdc06300ce089a5bcc895124a25d2570cd030ba72b8468985d28f93218c3e441eb978e07ac5e44b779316015c2e64243848626425bac06f00f6089a5b9c06b00e6089a5b8c7190e012dbe010801f026226225b6c77f10f621523bbcb6107d2218c3bb4b6b997a237465f47bd995a1ef46554b698df61cec4134b67997e32f41ac8b658d92264a507ccbd141e32fa1aec35906ba268a46ec7d706ba264a247c8dd091d2d863ff8b6096c7036c5b0c36513292d7e4d184b503b214da5aec78506591dde1b289948cc31ddc3304a1380ae263a27bc4f1142613da59dc98f03262cea5adc6170c2a18d25acc677115623fa5abc76d122e241a1f3c92507cd061e0c1818705a503fe07f89888453088c036822896ab264460087db1816307a5a9c51b011208b2223c9891636111a5a8c6cd14561b424e6c7830e8a2732198c03b03ae06c2127c3310f0a209a126c24d049d2d3e402880905a92d3640485f30b512d2e3078b4694d7127453547c3984a1f0c6008c0a96930d9429586a8851f0a3c4e98286968f201c43b87ee940f264c1978a070c652d16179836312992aee3fd8aba819f033c59f44799ada35bc23984788eb7263414d81a883e71d6c42a41f183e207cc4d14b3f81321f9a58fc0b901760b4a474c47b132e0b6c4748b1e967b1d146aa4b3b89760ce248cc709123218da59cc09f165d1b8643186e116612cde17589c4966b) (ReplayFast.packedGroup 6 0x255a69dc50709922e6a51dc509147534e65c58a969a2b189c3af4d0d90c61dd442e473d90ee2a0442d45c58f06171224ac73d092933164778538835706b44db81aa866b0cd45f34c91998a324263cc90f0cee19e43bc8d14967f263414d818318f11f1e59f8c1e8ec72d0c5a08d0d0261171628587630b0a1f1c24485c5088111ae23589df08c934d64c5809d0e9e01644c983b3005a0bd417e85190995140e25585031a6934de15d82929a6b0ffc154855c9a6710d45c58a1712dd2f7e0bc8bde9a6318d43f54d2f819226a416e4d2d94560c52695c96d12c60ddc2774d2985fa04121f2c3e513152cfe3ed8c028f971f2c208474980fe2cfa23dcd6d1ade178c23e847b0e91349e002823c8b8317041054c9993a2262a3a7cc99131509b64cb874f04da208a108c1790421349616181109a4708342ab84ee93a3027416189d09a4311ec2354ccd9aca23a44688d511a9a1a446664ca7891a3592438c9e310e21c9a61dc2f5187531be5c58c6e8f971d843e54a1b8d36329a233c4671436118268fcd65092a2cf21dac2f5076933ee5d0898d131e2ed45268cfa9a3b263414d8c76882b1b4c20a4d1b8196105268cccb11985345e6438253183d345637d890687ab218c3ba8856879b33f467f83cd07aa268a63bc98d008231da136c2a504d930ce01d81ae97a330cc22c48db97a22f9a280c50109f5175e28685d68bbf177c46d4cc399863242689c0410eb50f9616183e49a23184c6034d0d85fa08f2685c98b1496144c6524d0590c62cd41f44d01873a236267dc7310c4d33e6102820705a533ce033807b165d33be4318838995f010c020879e91b71a7450a455b817a156a0f8ccfd19fe2f741ea83cd03e10d2e1a5830a8db31db4657466b932207dc0af87e48cbb32cc6b746578cba236c32b86d90cd5050e0a1817699d7189c5fb4a7b8faa29ea674ca95120e337e48b84628ec3189c3b04cd98a720ef2420ccfd19fe0f5c4204cd78f8e1712420c845108133566618c9119c122064408c9099a716ac49f434593260bc41a58344990f2fdc6434ccf967a36b46674c8798022d546058c868e4b33846a88cf115c10ef61de83b905e21c92617cc2f084530ee1de8c3b15e1334604e823e999f3594666cd770f061fa2665c5651315330604e854e8b9f164445385ce997f0bcc16b4cbd912a2a5265dcb8b146d32e648b8906939714240ab84ad1716118a45fc8cb167a272c45f47b9852e08043dc4cb388f611f416d4caf912a249454a4ca9971627f21d5cb3507550c0e38187090e1626941818be0994f197c5ca4ca5812626f2303c60705aa16dc18b4ca3914e19cc5864c9d85620e62108c21117bd17862f082d297e7252c5f94031806e00c264cc09d13a1325e439877f10b92c462848b1092af218c3ba885e92a7255c4a989a48fbb1f7464d4889910e22225b6c737163920fe06580bd0c262db44c54711907e207a31bc7110c6d325634d869d05a91d063a088ba992727444c549f98dca27e260cc36d18b520660b28818982f053c4014bff82b218ea586c76d16192fae44a897495632ac44cb47b985761ee25eec3d705b60f4667e83d119fd2ace487876d121122066568993194232c45594631910218c239dc73b0ea6209a136c26d0fbd2b1660b826318312ac64b583e694e70bec16e461f8c3e0b72514c801150d148e2918a7291cf053456c48e191c2239c4d24819932e206416a47df9326132c514880a8bc3135c2f0468b932e35746b1868a8f8b1f142e2465b8cb61f7a474c65b1561035e5ee80d7158922fe32d88be911323a444441c981ae2f740e448a591d222922eac8e90ba91d9606b8bdd0ec91c8e06b8bdd0e450c2606b830895c7035c5ee8ae28903035c5ee8480864f035c193462797ba189a2fdcbdd01ae17ea436cbdd10d9002e5ee800b17d62ffa2c2c65b0b09171632d85c4992323a466a4be997ba2fa25f3cbdd17cd323e4748cd6991b0cb4484461f93261d3c4af8a290995187630e861f0f81206631a865f103127e64c9887f0b6e1f0227cc4f913f213c24dfc6d9137d322e0a68802952f055c28484628fd3196c3f48a969913094c6004c8798422fb43b04c85922219cc4804c838a722652640c917034d31fe4a38089132931f643d877f10b116c643787048b4316c42d04c7b80860c5a3b3c767084531e64c68041131a053463bc4ad034d276e0a789da913b243c44e890098eb126c4c64bc18272034416d4a0f8e321a644bf441d883a0cda3e1ccab141e32b232dc65b132e36fc4b68dc08cb7196c4c845c798221f0a133c5c71325078e0f18bc1020d098e133826305b531ce10089fc98e306044c74bdf829a24ea5eecbdd04062f7a56dc9911806303c56d4c6f8a0e0db42784c5786ee14ac277cc5709dd31b617982d298b314ac62c4c6b967a3592634c77b0f020b522c6c52b0b19319e29c838e81371f2c208407781360d9c03b49cf8776273c1de4c65856a062414d80bd0aaa0a4a510c42d0a122882575c40515d5191e0a981aa8c8b2d0c5a086470c8a269262fc77f18bd2c1e16a8b4f104d2c1629587e4888f053c0a34429888e035e5828b070852035c4c548eb97ee302c47541158a560452631c86318c3046c41c4c5f90f61f3262ec9851969316e283842d00b627e427c4b03900a2c0a4e6cb9d139928862508a208ef3)))) (q (q (ReplayFast.packedGroup 6 0x1f8c1b542cb8c1e23aa0fbc42d04ce0c6c190831d0f1207dc55d87c90ffe124c5d641f783ee099c4c4860f13160c844c386c083ef099c18e860f1316015c4c486170c2a1844188886306360c843c482cb097611b43fd8d8b0842265c28e81f71322222c2848cf90bc2155417c814f16222cd439b8465093a212441389f508a20bd419f8359058e1d3a07bc0f7067d120e04c87f688db099c18e860f1316015c4c486170c220c44431831b06421e2416584bb19f236646c58421132e14244fe85e10906152429e82f9029e2c4459a89830e6e11b4112873b05ea27d40a08359067d366608d82f90bc1365e3b58d4a96272cac1844a6d82ae2c4a079c98b073203cc289435f86be29b260ec8630cc220e2133c2671311106660e846284cf1064085898a81e703cc13346c38a3a3022228c4510282089232ac6550d8510662aa842d083231cc3fd8c1488330ddc1008553053210b40c980cb17b6126415582bd082629d40c54341883214a41a046338c6603ce079833c96f70ae45bd45c382ba170a475c71911d50dd63078a0e86330dd418c41138126044a445c7fb111536562ea88b09b27259c3184d9182ba0b6a6c7c05305a526ee15589ba8fa3015c3e84d8d85861fd26c5c78910c621725d6ccf905d914b632f8bac83ef262c02b82c303ee324c04b87f6888f14b420e4083849a020c16d41f783ee111a0fcc2d303f2111a51fc2b9147d2f660c98559092d07860f082da81e303c405841498292056c5ec4d8981461fda5c4c6151711361e43b860f0fdd0ca60cb8328993b02b405a8b1496f7058419c4265857226a2130c26504c20b6a1acc98b00ae23741ac8c9c9473185c30a8b3502362e9c41343f79316015c16183f68b8707844f5420b8b86082a3a3c6cb0d9a28e44c84207840e1d1a4c1c6170c2a260a165c555059610b4639408381062dea5bcc77f16f1361629389a29a0307ec29584f291ab235446b8d008e9f149c20e446f80b2015c23744a5894a16b219dc71906750b2e165874f1315351628e8b1c9283262c0e28d448e9f2624085c555017a3612077c0ef02160cfa1fbc98b083e1d3a165c2cb0c1e1fec1ea42cb85962622194c18f05a50b2e1bb8a251322218c18e85530ff60bac48a87750196104c1fb83290f4e0b2c4cb45b188260fda165c775122a19cc4538b231212250416589231b0e19cc358860f0e32255c2d883a89b0f262c6c2c193057623126c1c76d191b243c44a8c8c9a63183c63e4c1f915e2b5a374cc1f08b1098e3748c2704c528c61968d308b33208c51885989a8f26444b58d4698b3261462c4d818dbe25ea6bec6ff11fd35ee3fc87fd065a1a3a6bac22905b535c636f809f12f725ec4c84d2993261dac4c886991a5135ae00d8019003a292a6b4ccc71149026e20887650fb6026a6b0c743152d29de4c6829714ed344e689898c9ab71d0c3cf4319863232fa56cc99319561b244444a7782ae06b2409c10505f6304a244c98d0942055c56c404985460122125c81314ee092c16e4441891211026acc775120534f63078d3c9aaf024c08c4d558686321a524c51d1645102e19183f306862f6a1fcc3f90815266e4c68bdd03e229220dcc98d0372266a69bc965149534a643d87190192257a310c60f0c41257e4c9851912be16d429841b9829606e40d64d1f8402321e05e8c869a2f0d944d849d9856627625c3c0bf170d339e5db8cb4908f34a460942138426211a516c2a918790afe15f846e834f32bc0d345cb945a172a4c1c983161e0b52445c9471861170e2e1888a99cb14341b285888f3b1afc3ce4ca386860a6c14946c38d3226fc36145c18b8216ba248c947164511fe23f8490991f327c5aacb55185d08f65a1823d1681321e14d817b1a6d3196193873098b332d4628ccc71761089e2868089044d04ce5a18133168130d668f8d768f7305ec3dc4be799362f9a2f0c9870bc130c644b8b228ebf2fb45fa875f1a2d2fa667b8d0697cf12146618c910d9232b4443441197da1c8c04d8c8908210b8e4ca840505c52f6600b801317b10cce009801506652f5e3b8816d17ad093e0b3816b049d22361008c50871322341c4438387060e22447c88d111d16161c1888e89131614244447f8b0a11fa452cc8f11492f4e6478ce69763323c67243f587ea2fa2060c0c117d1116661a845892db2f4c5f3452f932e25b4297899084db09b44c94b69924a328a39dc8990e752c16582899095d308346324a2583f6316250dc16716d1271e0b5816d138d177e0fa8bb08a7f1ff42ef4211886a0842281c53f0a0502ee44d8a1a806302ec0184987817230c23b7c76f15d11ab64008a248bfb1ab444d865f0bf90fbe02c83ee8b7701644c385ba8847108c6434bc180f62f0211ac2190469353e01d812103ae012c038447788ea11dc2894c81806a05f46404d4b90c62af264ec98b15e632744d14d49865a1de44814d478cbe2ca2111c20700fa088a693cb431682349c09848e191c235ba594c9910bea2ca2176c50909e10b5e17682d69a8b144c1cc4c3982f630e2571c17d02f20b4a208cae308212b06560832c8cbb19746b64d438efe23fa475c6990e011f1e60f876688471f1c47541c98392108a523c86310ee216a3d2c7a5148e1e726a0c509171613c24ecc29713b1272643989c893f3264c3ab89f89a7f141c27b4d3d90ee) (q (ReplayFast.packedGroup 6 0x58c0b2876f0c0e2634021846d034a263a4f6c417074f0e9c64947918f02185c02c8807157e1d5c43983170f2224943e646fd8ce222b22adc6130dfa0a42146c28d13da156a644c98d18e21b9c49e898e990724944c94c5781be038c1c6499d885a155463945ff8a5e15f42ff463b931a267431d4745852e1d1260fc2eb1ac1256e1b6895a88c3043c09c8460939f273c1dd8991013e1c642b74b6d9312144c64482da96331d4c58c48f1932a23c41b2498385462992478c673131e263463884a10bce26544c1853911e223f42838a89138a219c1758caf00912c9e2908d84930719cc4c78019003a260a2f3c98d02a6074c0d545db8bb6179c2d4423d803e00645e287fb19062cba0b9c17502e62a1411e898a9447094c511899095b31424100884c937305b40b589b915ae307417a8dc5132527be2aa86a887eb0fd45e380c115ca2e845cf89ef17910fb64c4804307d927e6593898c936336444c7440b8cc226c2192c3250815108e19684228d87004456c464782ca1b0a240c7fb0c8d072624081c8913305ac6a244918ff61242371c16313f10b4616886e28b2b16544cb45498a92263a391c8990e45237e44c88de8b87170c4c74a2d8fe2365a0a4c00f02910cee19d898a894b0c4425249d7880e28b24ccc7f316d9084e1b982128ddb02144cc437d86fa085c061807889270aa424946b590221ad22e5c9910b961b42315c2b90c550c7e18f89d684c71bb41314bd79002307a029c32100a526e60b38bd6849f203c1274287803a00640f041f58046007c0f041ad83ea0fc462b899703ea263c1f883f30f12229c14381ad0f12265c1f883f31b050a1e1438a8d02f626e26c1c8a7143e263461c898e801321f44918008934f247c4d34cc19982262a669c91712c92ace43087b6864724d40d541f9924a2aca0d6c3250646263c0d6801303f10de64928d82835b23ec1bc898881db14e44e7404588d201140d640a58f6e334a014c0ed005202926a5c7f11a953716504898a926f24dc4c64dc385c224ba041c0831329088611082dc810714340fd899501120e341c880b1021e020a6e0c2eb08d526be21689ae9b7f1a543434a7182fe2632022c04514e136f64ca82e9125d36ee02785369b73263c15d875895e3115c0a98455138a01bc5784db79316106c02b8afa8347010c31d419f8346067c07c48e3823e238a6dac99507f601fc1c64b27926a0b6c593853693f3264c49289f89b670b842324d3d8fe234f26c8c63f039a013c6c84da3914e368a017c1cd005e0ce24f3c60f10f6036a481c92516b6350a0d2c98d0546055c02489e703490dae1b589029b632dec0e3c9e7038d36be1e283909b57058419c40cf80fe033a6d4c42108261fba109c07f0425369e1bb8d229b4b26444f1869912f5287e3398a1e9b4724946d0c77f1465367e0fa818d029e24ea6cec421082e21625e5c2990a1a08045e54a158402143405848df8e722c7235ac6b514290ede17a8757076d130e46f84c2839307246174c6998d2280a6cdc40113452c2632f8b089b33264404e82429b1f03bc16d4d8d807e14e26c5c7fb132a0b9c323466393162c7c16980510219017e02f86629aaf263c16d893501562c523a6c3c105e21d326a9c6170c2a2122692caed0cee19e42b648498a3a0b542b68848994b26240e989350a26322604280fe9613201c58442e3927a0b8a630c7f71b1d29fe2b68a7e982312845f24bf59316047c6ab4b8380fe0b4a199c09906651d2658f8b830e920b4a5d6c56d0fdd2bfe4a4880715fd1a2e4c7817f09761522057c98b1322027416180af005917166ae8d531ac61a2c6bc85c493ef1dac4fb4af5931e12ec02b8d8c941314ac57a48e794120cfa3f0c7430b37243c2cd4493880e124a2b4c56906d7295c48042a5931a1284473425f84be0a94410435986b21f841b54b97974e318233ec29b0cf92c46169830d15b32b745cb4a938eea21644c48085166128f65fa8adb182228f2536c01f0032024c29c83b8871f018c034838e94c7264c439877f0eae1f024f9c07b00da0e3a4d8c2d5150222b24ccc3c50126047c05b4983931a12840ab893502fe06aa372c917122a06b2211c6e50c0d0726214872f177a236c5fb85fb084607224c0cd770fd31e0c3f4495b87f62e1a470c91112011f9632989f28fc7262c08f8ca48f9323846b640979316025c69241ab835626323d9c07d14d91d9e173893483f310c40fc46e38dc604d23afcc9b15b11cee4ca87fd13310d6e1ad84cc8e471d4c4c041e9941e05ec4c641e1978e2f244c781e903c118ae04f862b022102be4c8815d0fc9029e05380af162909ce13982dc8c8f2f141e089c48c4f14e44e245e1877210843e04049809226322a8c98d05462a4a2a4c1d7009e18fa2a3c98d0a7224f432344938956298a241c5470aa2268a236c76d122e128462244518aaa26c2146c29903ea0a32133c3e910ba1dec59a41c988521cbc5de88db0e62189c3af8bed0e460724644876683ef10b41338311063a26243c4886303ee20e442b8d8b0c22114439b89f50f66262c02b842109762ddc0c989e5023e04240e2894106be0bc419f41f784ce0c6c19087ff0ff611b413387fd0ff226740fb89890e0e1144475810b131511b64c8855512b5114630784510c1e262c02b8611166a279417c848288a3107c4c5435993c6) (ReplayFast.packedGroup 6 0x9f43088abb13f90bb6142827d05da2624054878904fa0a1469f8997114e23fc260898f0c222aec211898d06d6244c4858917049621bc43e828104ee09bc53284930d4a120438180a506d2145c3e980e308020c0a176c9951a2227f2125c9970152009c3c48285050209f413b861104de1fbc42c80db06d2219c4ca8989017a030c4c584310f12036c4ca87ef0846092c5d98c3708b619c43c480db132a1fbc1258a0d176630dc46488ad05da2642218cd3f0cd2203c06f832d0a2d037e4c680c3132a009c140827d04de0c6c5d984a108620a9462080df00762b3a28bc36b122e263c44e448191d6264405a445b8e0e214c4ed4423922a20da176c0590fe9051e0548789050a09f43088147017a26220a3c98b169621dc69e814684972d8c06d805b1329051e4ca8b630a2d02a6054898b017a2622054c2ed132a0a1413e80a90a0e13da054c9890152264c30880cb18fa2bb4692877f178a20444078997114e249448489930efe0bb44ca879b0f1e108c3ef82f905ea253436940a985da2654142828104fa09dc308826f1312031c06580c30eea265c4538d4b168a0b4c17c80a9132e229c3ba8611028e18446458d611322283c4cb89630e32058417c86a50012229c3ba89950c22297c36886d7049619e4478856d179e269c5ff8a4884971c64352899712c6058436886d70dba03240a68a0505ce0be400488a70eea232438486bd150e0d942b685a10496263c260891f1ad6056c4fc89a50a7221bc5494147931a287c507898f097626440a3845b092d02a649d808b01be02146c1814d191635840b08991141e258c35a82a50dce141c6748aad0152263c2608a4b036e12041788da9067924ee4c480c3018e0bb44ca80cb168a0b4c17c826f04fa1dd44cb88a71a9618445088d8501c621a44178651102215b41968cdf12762f7c4c74cdf9322283c4c682a50a0e05341718cdf06d536164ca838d0a0d360e4c68a0f132202d26b0cbdf131d2ffe43787b6927719e44c689150e0e24ec2d18bfe942326545e28a11105e141c1c54d4b930602244c689db1766287a4d8c1e3136102d628383650169127e24f84bb092d02d629584fa815b02d405689c09a8b263c0eb8dba86330b8418c4d29932a0d842ba45798ed615e2690c1d30dcd0bb61768988997f08a40224c678112276c5d94c298e2a0ea2176c28504fa032c17649e78efe279a176c611180e0f543ff82ec862f1e1c18b4c1b898224945034bf18a0e32cc5b8857302a60b6a5b8c2e71a412c5e4ca8b058a0e2a224f8c995010a36ba3adc2db126a00ec3ad489d932a141c2ba8a4f1a6d05464c682a302a227c43ad42e38eea22720d4c2e303512bae32c863a853f0a7c149415f9322057c5824981919a2602561ca810cc2216255fc02116d92aae05f861110a9005e0a7801719f214241144aa995d62652551cb8b05a6135c16f8cbe896f05643278c768683046c68242b7856e12dc1a046658cca264a539c8a9133120de3ba8a5c906317b441b88308c3f264c06489a90c06187a361c9911a521c644d44037818e00dc36149c1931e07344e081ce94bb19cc1b54905943210ec482878706d528664548785120d241621d8635120924ee17782d3131e063449d4a15931617d443b87190c1e17624f6ca5514e6078247bc201154523263588b70911b0d0c27d47ed901e20442b6843b11911f4e2a6874e8b3316644cb447788ee2bca2aec29f0ab91e464c6817b1a251e0643986d58fe23432346c21519151a1e4da85188c0f02c463345b3811228522d6c34300b516961fd8b6c8b3f012c086459d82c2192a2c7c60f0aaa18440c4898b05761d122c3c7f70b59158e3ea85308a6736341c8432585760d942aa8417064a2a0a218c2d30862322a0d8c1d302a606c2146c98b0cc60b4c14685128a4b0b8436a44bd8b920b4a1a4c8631ab50a9e63884c10a910a364c7817d058601443f6425594ba1492128c59f0b660c5a124c1f7094a263211dcaa91431086645381d1924a23fa0d9c16702c6067e4538925155504d6492880710e616743c8828d0c0e16944c480bd0f021d5c4b082ef02c6059410c8bf1162e21740e881b310ce219443088630f9a1f044ca87d70f1e04d40c9898e826b263c15d84bd00ae043416881350a6607142898563033e02f420f862a833f20c4366841f05e208ec1a48519063607fc12441358576015c1688989026a26243ab80bd0576015c4b0880716f614dc12a82a70fa6262428c868d0b0e09443438089033d161e4d288e50b1d0a9e4c689c284930a4456182a70491158e10182990ab50b460b08b3a826b264405e89610532159410186d10ac617b409a42558fa6264443985ed0b0e095416882510d9a1a1c101829b0ab5161e2f685871061086640388730b3a086447b4791914e23dc4928790851b16744398807124a22344c485a5051a181a446c8a711ee1e4610c87ea8c0f167460d898a8b3b169440388730c0e1e443c0816702ca217c54082191312262c49288a70ab22c344c6859d131d1e463c088a7124a217c10c88fe8c0f1e043ab88730c0e263c2d2898903262232303cc45114e24943c788ff04121f322d2c7810c2e352c4ca8c2906c21e044038617157e26246a586791a8a262c4ca80890f22219c6148ac9011230a40b3816302ca02fc2d28607131e0aec4f64d4582ce))) (q (q (ReplayFast.packedGroup 6 0x2dc42cc458186a61dfc62284fb0f32354a27dc9250efe2d621a9c353131111961e08b3287cb183c3088a2f009626f451f810c8747265430380b11b1d0d4e085898e81bf0ac416387e6810f263c4ca8365104a27141e183bf06a613ec04380a308c6119424e83a301be0ac41638a6a8747263c64e8b19043d0d4e1cd8527074626f4091851314d6106210fcc9d08fa13042cc41fb8f461e841758b0a82bf057c4c741ad87f606b20afc21f1322027404186110c1e185430b851d131207ec0af835307ca087c0fd89910a560d944f743e5932a1fec4c382d30a9e105c5144353932214ac30b8555002a0004008837b086e160427d851f127e1fec1a9899483f707ec4c842b5813a144c2ee804b0c4d087e4c7821f1326249445389910a56020c30a877f033e1d4c0fd897c843f183c3088991043a263a041c083131108764c5805707c902be4c8898b013a0ad43e9802c810728dc307898b12c6264452c852f03f6261c0418b3500021c344c783f71b3219ac0578993043a087c169898d1902040a386c60f146e2cd44b189910e1a0d944ca8bd713260fdc4c7470d8aaa1c3451b8b3512c626440fd893114b2258429789b90d522652386c6110c1e258c4c881fb12c214bc1bb870f131d020e041898d015e263a261c4c319ad02be3078963132207ec51b83f713262cd44b18991126229643958ad70d822652041ca370c1e18444b1899103f6260c4ca898f12c2258c4c889310a5e0fdc4c98bd701060ddc6824083932207ec151898b015e1c3c210870d0ed60f840414a378c1e258c4c88677149218444b189910c1e24c417c8555085a294451b837709ae28a44c74a3792c626442978a3694a310b42aa8963132233944ca4a499206264c1fb898e94530fdc6608a29132528de0fd8a36945310843864a1d87f62c5a387c98b082e02ba003c70f000d0dfe3fd837e9427064c509489982da15ec44c4627932a0d943134a1599da2982338c6990e0619c211cc2390f81272e4c886990e320322360c555169116263b5880f0e450d4e2aa86c10a1a16221a3c99306a60d1a443ccc319221f0c443449f932a10146de403985a600e458842df802a0b7c4e543dd92d631521ecc3dd07b22f82188c3110326127a2c5c0570b15284e2ac8bc29423156457b463b931a059c0b1891b0b4618ea494c91f1216242238ec0270e391f764c7805716751c762ab8c38838f071c19c4245995a264c44888a10fba261211fc9290e3a364a08ec5091a01040e3bf8c42809b02f44c882b5041a282404e852b083e0bc411f824505b60484026811c810726540418089024200ec081435585d61e7a185c3550615283e0bd85648b2f15642cb4a0d93260bcc50643bb877620f404f852f0b71283618d833c940b28f45e84481931e05ec24044f389ea287427943f382ce058c1f949fd90f62b7a4fcc42110f6324a2edc8110bb527b628f894909ed0da61ea87fd0ff20da24f5c481139f14ac4e74245932202540338244939f0d9466c49678902263a4a6c947145124ee19688fe895f1d54583429d853a15042578c3c91270f8407f40cf86ca0b4c1a180ce9123224444987c3196923ae4378da48e6310a439848c980ae106c64948ad889e115c0d54853823e024c08e48379a8e2d3a412c023003a189c4ca4821977a236a3ffc11b0e191fd621e8d6c8fcf265408389c48fa733444c8479b8b22229c63941ad835a26823b7c71b13c51c4e03f87e68dbb1ffc1bb88388c431dac31046bd932e208452b88248773303c611407b932632ac3648d1880cf019c03d83b88ce31c4c3804431863a10c2334ca2713d903b61b080ec8c63056c0e7423d812a08f22b1c7750b7a2162294c9250efe241a28bc775197912e63ba8c8c89131c0c614448182ba074c4e0445b93261db44af42d98b6a158a168ca1305a108864c585f50e32088211cc22b1015088650a887704720882120c9910e3217d412042d785b20b5a218c789197900be260802e866f14a425f833687e70cb41254369865a09f2055c0ab13810bb602c84c106710a9647f84c106710a0642c8a5110ad09f63ba890f06d502ee33b80ba84ef259c38e89230c6109be6d58b94849724946a141478efe0862013c027086610d4369898881cf26340ab8c7681531dfc05440df931e14e4017804b0972078c4f540a99a4a0862013c0a907e6009a06cc8af0ea6271a013c0a90f1203644c980df06d2009c4c440df94063032013c0d91326184405e898b10f615e443380bd1316030c13e828501be265469f80d91326265c05480270f120a0413780890a362b9c17082d305f2305c0a78bcf045a06cc3b780ab131a122401d8a8881bf02a43c4828504fa184455d89fc81b302a43c4861101be0a9412580d9017a262206cc98b01be10840548789050a0a0413e82770c2209bc69f8abb131219cc33c8677131a263c2b685071ad620bc17680a90f12184433b827d050a051c69f86790ada20bc339826f0502263c6b589970a0e2aec0b080d906ca056c54440d98da6036407380d3139e315c64442ed9916270436981d301ce2a22152c99510c6215c3fc87fd0659037e28b89890862265405482ed063609f413786d308b609f41428431132a02a4176861106ca037c383848081bf0c6c36982a501c6037a28bc98b017a262222dc08913b510c60548789050a) (ReplayFast.packedGroup 6 0x1a365e882448d0b162c56d45a393261fdc37c82d2879b168c1e643e380ae0f8a341c74310c61e9a336c87310122152327cc010ec1192e21084170fdd01ae4ca836115a215d403582da8c932644601825318161ba2193c32712da2ed463243a390da0e8a1c1c00b0b1621e415a83828c8f27ac4c7426f913609ba146c28d131d19066648bb08c7b33245e9462399922292305ccc717a5181e5db88908bb72edc65b45c7930a224222ccc2108b116566108c2e87eb0fd45fd40c181822fe22c5c0c117f5002e060800a81af035c5fb442988521d72193c3270eb9160630389948aff05ec3ad423b82da08ea186c30d154506e645481b88af712846024577863a28422adc7fb17e514962c5898e8a3f23244c5451d8c12176a0d6c361035908f6403823c8a03238c4c444fb92aa2462274c4350d1907e644a81f88627080c2ad4037862600da201c6b30c8d0b7e00882de853b100c14e44df8bde1abc48e4017801e005a258c77314e505960b286e2831b1da43914149831a0522248c877169e217a232cb4f1b0d10663b8880511bd0f963b58abc879b26343838aea877721842bf42e3866a2ed41fa82e3085233ea1dcc41713a10e8e43c83a287072f441c143a3940a0e0a1a9c915067b1dd44804333864e1cba179c19305321554013899e85c72fec5fb85c6856b264460087db07710ac634c81690cda193c32341b1895a06c20f8c31d084507be0fb8a7083db07c40f681ef07990116095804485530a5c2bb4267924a32f212bc5210a01093e342898c844b262443480fc83731df458e417d931e0ae40b08db082bf1494630413b8c2a2cd45d38b1c8223304463040f18ef2287a075c51301d603c2069c98b00ae025a054c2f70a3a1d5c16a857b1332271c6da4015802a003467c87b2805300a4307898a8107245c2f34029805202a44c9841f06a6229c0af8989131e015c04189950c2a185c59a849105f2261c19689930eea108c5188901131a130448b81a5006a0b4c69c82f301a60cf2041c0a913260d4c4c78029083e229c0af86b1010618443078615166a08743f1832d05f2197c32583e502b204440ac88a717262f2a088c2e306ca141c09e82db130e1dd45538901131a245c08885e702fa2e2a09bc98d029a05e45f287670355044648b846305ce0b8448a82db05a6179c01281a48053229c0af86b102da263c0148673131a04dc4a6899506ca04442588b23131206e463f8407127a18f2088c0290ce626344c7811103b206e2088c15f0d6204dc4a6899506ca00a4339898d18e2263c13388f30de61304054899300ae059c0418611131204ec11282eb1132044412741b98c22263c0548993083e020c01486f302be1ac402b82670ce6263463884c10c7e2c540b085b90c46027c4de8137129a26541b2816702da229c4c4813b0fc604842588b2314fe31fc15183a311461384305413b82be05b4453851f09622c8a09bc0290ce62634638898f04ce1304054899300ae057c0dc81370956129c09d8257027600a4339898d026e12b425384ab0106057c0dc8c71131e099c47688f30de61304054899300ae05ac0b6841f114e1ac430888010d5a266439b82f502220cfc274837708d6218c60e8c9d0f4e26243f1835e84af26541b28989044b26544e280df127a14da09dc0290ce6263409b89df094e12ac041815f037231c44c7826711e61bcc26080a91326015c0b3816d083e229c358861105d603bc44c860f0962093c10e8989118e04443f183e506ca13b46ab8995164a0892088c4c11326015c20f82f5118e0cfc50483bb0b7204ec04f86230c1604441588b268373229c28f8507164620044ca4137805219cc4c68c710372263a014c98f0152264c000816b02da0d4c453815f0ef219043418a1f122e04dc17582570e6e2c8c28f899506ca2634308860f1312209415485e708320ad42f3841909d60ccc01442b582f213ac3a442a99312107c2898b76826f0d4c453816b02da1de450f898d0d06190448b898f04ce1304054899300ae000420f815f0d62020c30882a9067e183c127821d1312231c3f183e5056a03bc09b815708cd0ad616d85e702f205f44c382d285530bd412740d181a20892133c16b02da2e9c0b58353114e23fc5198907131a245c6388c7903732634054899300ae000420f88a702be020c4c4826710022c94591851f130e01241518157006a33e45c58d3905a608a402281b901dd099e0548993131226541b285070bce18443078989131a107c3f182a3132a26244c68a4b198a2cca09ec465132902a6054899517ae0d4c45389250c2a1dfc49d40a986a613ec59a83530a0e18443bf8219114e2494519898d18e2263c622891709f60d940af86b101062f5c054813d06a61dfc62284fb0f2e354a09ec3650e1a13941a989250ea6057c453859509be13ac5eb85810efe0864519898d18e2263c62289170de6020c09e80031312179c50e413d8c22105c425877f0d62192409e81ad131104f60ba898d027a027c2f585ed137a03d43358988827b1b3c4c489bf130502a605484b11aa6262406c87930bce209433589c5056a099c3138cc5127a108402583e500760aa41cc816100e2037c09e8b148e1b183c0af8353114e2494308877f188a245c519898d0db21d4c2ee8417043231c44c789890fc6179c1518a4a8cd7179c28945dd8a0e)) (q (ReplayFast.packedGroup 6 0x6041048517124622543ba89a7121e1ddc36c8993153a26544c48059104619245a786a30c2a20bc04882f7132a361c18f8c6e8123262c10d82810fde219443084210926141c12482a70c7e0b0c0e983371926027c04885a905b6022c077836e822b0b1444a8a9d132a183c08a837e858b321c4c541158c7e074c08a82c5088d0dfe4ca899114fe141c69f829b088a112c4b28d6b0c4d0dbe1ec838a849326444b585f313c605f210dc2f7063e31ba0d0c74310c6086a02dc997034212944b9805b0d821cec12441a180b612944c4899307ee183c0fb898d085a238c1bf83d480b7265c0d084a512e6016c39d8249924a12e202dc4a51322265c445836500b5058e4b98925017612e40b18340834312942168743132607dc431821b049206841f685af06de0fba10dc22b0436243c1a4c7750f5109261248775121e0d22252c4a50d822652252c42d094a26444cb89ed09e21624618881106f113c64ca850d09ed12964c88995132e13c4216859b043608ac4ca836513262624252890f0eea06343d082eb10ce212a278c98d0e0e19642fe863b085a27b42dd83650a1a13c239fcb1319d5166e2cd89890e7e0dd44c8473f990e262a2cdc42d131220dc4f6817f132612944ca836513221a644cb89890e3224746188963053620946978d6b01762c5c39f856d10ce06842cd491d9a7e265241bcc87131517b64c886990bda1b6c3ae47158e2a26aa1f2cb4f123908fe11f860f132220dc38c85f512d60f94361886510c224846d2411583ae273c2078da9187e15b408a49618ed619cc33688de8a5b14b4310466d8c2a19b20c6c22b0319255659a8a2c8cab05c40c28654838f016426081c6929b15b442b488592ba22124a3c63119ea341c5ce848d167a174c6b28d0311a233c43f48ce11aee330c5b384789277027c2c943b98772262a149c2b30536009c1068292926326444b1861e924f01640b081ca923b2ebc16a48eb90fa23aa476ccb10e6223b248cc16109d123ae31488ea910f221c670470d977a1c32479c99112d626a2476cceb191d172e4f185ca9047225413e82090c410f9e1068027124d091e4cb8757124a208c12383e6812f084404b82d28d0b15b44a48c308c931a9457f40398efe24940a3868f0b190046108830d002200e21facae500160fd443c8ced0d0a223c45085d51162214446587e91aee359459e8b9d1a0e33d46288c5d0e6233ac32448e3863a154c4d74139827211aa392ccc30e4919964c9831d0cc9237e48786fb120101d603a83928c5718ac0be47938f26236e4ca840500fe228a3f9cce70c8118c664f86308eb319a467541b98fe606e22bacceb1a2901ae4ca83610aea262c20b8759038a01ac16d431988660c6210cc18102fe0862464cc83120d22be3fd8bf28c63176c3e1411383a618c2035c06b022516ee2b68c308417082c2dd47bb924a2d623d8c28110b210843dd8cd913251eae3d587b110b10e564ca82e90a0e0e52452c40f0855228e4ca82e90a0e0e3244dc789061e320c47f4899804e30aa44bc86707f621722b5c9170ad51abe44b86ae91231fec49f488d8aa63062320cc51156e1902129c25318991cbe5f6872e8fb31f646768cf0909702245344825931a12842f34801924a298a3efcaed13151dee30783fb10ce31f23bbc677120113fe29084ff0e511da60138b768d53141c27c462185aa2d3c3aa8b0e86630a8c0ab84a102fe0cc22cbc2d5065a30221f4c98b05762b1a14fc36513dd0a2e2a0829e81d326344ca84a10bce2c1206cc997010f03644c987530ed2021c49287de810f264c4c7808701b2203c10080e90ed21d4c45788270f161882074ca1313110366074842d1326203c06c828b131e264c043898b16d2165a145c98d09422a5a11dcca10909063610d87a281d3264c3a988a2810f15544c780e90326021c159820d051e2622074c0871326263c014816b02da14ac0b3856d0ef621542108c69131615540008bd70eee26544c486a9193201444a7408793260fa44c9816702d605b42b688af0ea608ec4c789911326059c0b5816d10920bac45785550a1206344008989132a0d944c582bb085a064c000828b017a0a3c0748087042e198a400c993124a264c3bd816702d605b4424856d0ea61f7c3c58838831b264c0b681670ada06321f4c16d02d6059c2b68bd710920bac01483e91312219c57347dd89422a5a1b3c50711190d8e1b383628c6f246c4aa88650c6d1f4e4918968851702f4145417d8d9e05f43664105820a2d923e8cd690f32188a3e1cc510c821e663e18cb0865f0cbc505833e8f2f183c5df4793806e0b4a3bec555004e262414c8c53131d1de61738acc8ee30c7425d8bd88067066c0194767841a1b023b0c4210826217224bc555085a125a3aec6cf16f61d1a2cfc98b0242167a02ec4c1038a0172214c42912da2ed439841c7838e263a3a0c2dd11b21d023adc5a71b7d19964c5841b1316264c4c78db70cc90f061e0898e8e9314e41c8472f9a2a31342ca872b84a6193a391c98f00ae0aec0e2470f872200fc569470d91b62a6c193448d891a3332076c413003a0bc407643c1878a0f044d846f990c2217a1a3c99305e20d1a371c17b13b11ace4ca836115111abe4a387fb16450f2649a83c9079e2f82356c98f05761f721e6c98d12360f32150c7d108dd09ee13d82a10f45) (ReplayFast.packedGroup 6 0x132c21083b4836726344c481b3031a25da0d9c9970ff600a41ea418d831a108c4cb41b19aca190c4c0418d9322265c4578995131206cc1fd898d031a0c7c453836500d6141c527813d12e2009c0bd829b0eea294c0d081b1134e054c38c86e506d61ddc48386790dfe248c2b6802713220d945918319029225141a182d30416027c389420b9b4a0afc2b341b3831a26244cb88a7004e1a944c88963115e26541b28507027a26343ba81a10c1e05c40048719134e05ec14d8d6b00d606cc30781710012264438c8775115e26541b28507027a26340bd829b1ad619dc33c856d129a2a2c43282091512369401a8149013e17bc196800117aa160c16941b386d60b2c338857b1226179c4f18da5014a14e454486d1013e17bc4078b2f0802101c2be82d50a4e31ec18141b1931a0a6c0bd8057083e0aec4298935149614dc0a984c10dca241a0d0c98d02f6262c1f48057083e0aec3358485128106364c98997114e24940c6877f146506364c88997132626244c6829b02f622bc4ca83650052263423685070bce35ac54483fb0efe21a43dd81b312990576453814707e619dc2b6409382ae1b92041c29b008206c2035c06b0846265a035c98d02f6020c18789931312082c4cb88a700b2057402c830f01060634105899500d6265c0d0898d132626241fd8361149e141c09e80930412292c2f389170086272c4ca89910d4a141c38c8a6f132a0d841fd813d12e20c7c45383190eea241c2608c1b03961afc0ad825f0f4505764c6829b132a0d841fd8a4f1ad603b43ba898d02ba074c2f38485039503b607682da84bf0b4c1758db4831b082c0d08997114e26444b1806b0e320c3c4c9898901061a94049899506c20fec4c68507027a25c4527878900b2292c10485e70086245c48384c10396249c0ad8a171b6a0bac0c687a304be34ba187c9890106082c4ca83fb06c2265c453892516ae293c141c98d0eda08642f389950a0e04f42bf420b932e22bc4c8898d010626244bb41a9932a263402081a88343020c4cb898d00d606844c4808312ed06864c689890536264445788a706ee26244c6804107fa01641058991115e1a944b183771312263402083fd00b20604141898d0302264438c85b51a5e00140d042839326104c18783450411082e44d80cb041624943f5420b9326104c2d88345050608264c681a192e21b9a049c98d05362622041c0830846265a041c06b0106024c3fd8bc5132e051c4c9898d1312229c307857b0eea1fac19e89a7122606844c687fb132a229c2bd8bc50536183c38c81e90a0e35ac2f38d8b0a720b6c549842111d6273a0d0c99103420574104803b034908264ca852b162e219c3d841858d4a12220b8c86f0775024e4cb808300d6229c004860f0d4a082a041c98d0cee19e42b68209132e136c0358d25132606044c4808300d634944c986770cf215b44c68181114e002430786a50e32258c5438bf3053625144ca8d6b0eea1fbc6d489a70c5221bc47589e3179a191a041c991010626543ba8a8b053635ac159848104fe14e43bc86968107183c603406b932e108c4c5899700d6203c408832d028e264c20f898900b20aec64980930ff626544c688a70a0e1fac6c584c1126a05ec29b406b80d6108c4cb406b810601ac2ab4083931a265c453898b00b2020c0a38993083e2624035817109b6265426a84e702f615ec14d813d14da34da041c989010602f44c540838eea01644cb898902e22654283806b09ce04f40148679131a060442a885708420ab4041417197e62644014849282df05bc0b88c1282eb05d40c28c12859f006400d810480d708244c4805913160ee405f84171322265c4578377132a2a0c3c48423114e01641dc8991115e26541fd85071a52262c05f898d02f60b3c086806b0cd612162608cb8859f0aec4c542098412265c0bd84231319082635282090c1e0b3c4bf862f0fdd0b3e4cb88a7041200244c6860f0eea1fbc4d3883910de18bc31488651b4a009c61c420b8eea1fbc19e89a710de18bc48980a50e060ea2104c2090846265a104c989131a121410484a5132a1dd44cb8029114e0a6c417857b11390826242898b1312082433b8775094a2654283813d132e00a43f7864b129a0ab405e808281c32a6462b80e10dcd020e02c88a7131a262c041820b08da19ac15d810c81072634167829b120e020c68544a5980e00a44cb449399320fdc21089930efe2152242c98d131626242768c86888f1b2462843ef96561d921eccc2703c10e2e4c985f9124a14bc361436f99362f9c242863c865317f43424109931a0dbc6618351156901764c5841f097628343f18b7713ca018408483290672362402e437f90ca13ea1b7cdad142a174c32d4351932a0d942028041095a0e546b58546869f2cd41f2434986ca14e45974337973a36b445f405b8402016a162c9930842239c54f42c196ba2b02153c9c91325071e06284bc83430acc0e388fe812321543bb8b4e80b702443a1899700b61b644c98895121e016443184230eea2a7428b827d0eee082408d81a107de16fc16083ed1ab60d241a7876118360cfc18782f514720f5210dc9950a0e263453f8d3f0536111422589650c4d02464cb805b0122108c4c6411586a20cfa048c99700b61b644c98895121e262402c84230eea09f43bb82090302045402d899704fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec3e38d4d193e18c436c8cf5195a341c6588b9d049503ee1418d0f051a26542fb8ced131a01ac4c4817b05360d4464d8cdd17422b944c88117005a0cd42c582b50fb630045268bb50e6233ac60586e904f209fc1b28507027a009c0568b2b01561f1c3188cf51a0e2e740058883111e171c2ea88b11aba272c6d68d7f10a203ec656877b149e2cf40d840fb851a26542fb8ced19ba2e84572800b13221f6c6008883131a01ac4c4817b05360d4464d8117005a0cd42c582b5111e171c2ea88b10506343c4288d5d06ca09e42a0854d13961c6434c8dad1afe327c3188cb119ea251c68381d501f61b9c4e0837d025200d40b08bbb059a14bc15f422d82de08b2055cba1176a2634526876516de04c449a815301562d4a15fc6df0da102b63ba85071ad6015c20f80ad10a619e416d8cd30ad10a361418117132214fc30787190d321dd443183d501b61fe443e886f065a0b2c33885690e12242c4f18953134a2574368865f172e168469786390e210a0e4c68989005a009c08b89910e321a6403583770aae0c7c03e424b896612346618c46845b05d460988471a5e164c1e2852f1671081e6b5898d07ae0f445ee893502a61b9c372836b195e1cdc196407d85362644100850902ae350403e82071ae208b20d0c44908860c8a092c6b7024a33d20a3cced117222c467a85f719b618c2092c60b0f3218f2091c021003e00644c480bf0b49044e4ca899113e20f1437686df12f60fec3168a92815b1dd420f8057131a214c49a8a4b0dce14dc0a98113015a00d426086e50a2e241c2c886351b66277208bc997131a05ec013898b05761d14035898b005a107c3b4802700ae0aec57d89e50132045c2a08271131226542838365131a05ec0918125027a24d433586e7094e00d45938bba828b0bfc59341179312045c4c5898d0402321a08bc06b005a26344c8898b083e1da402b802713ca027c3ba85410aae15344c4812502460aec0bd869916be051429084fd08ee045c5b0839707aa14ec37b8d80822f13f4290898b0e5216440d082f1079e20f207dcced0c86211c15f40af921e1a0a01cc98d0a120a8c0ab8a41008a2a5a016c06b132603ec4cb802d015e26244c580bd01f6027401686731326265c492806b041a14ac6d3877f0d1e350c4818039132a036c210854f1b3e135c2e740af8ce608342958da713ce00e44ca402d931201ac07d852b1b4e26340bd8993132e2494106829b1ad600b418189e71a622654433858d0a0e2a242c8830e805b01ac07d898d0422009c10682b3051a03ec4c5809d131a05ec14d8d6b004e01ac10682b30a56369c4c989970efe1eec1088925050610844fc854f0fc6045c02c84d7028e00b405783b31a6a054c17a824a851b26541b2858d0a0e172409e843305190c3e5ab85e686070ddc1b289e713290afe4658cc30fd2298461a428381b6185c3ff424b8eda1eec36c89250db6179436386c50bd22ab435e8591115232cc196856b0a1211a207dc997050619cc4c980fb0aae1e6c12542839326265c4c880fb0aae2634492869904021ee469586c3131509766d68b6f0c8623343f48d771aba359211ec871132503ee4cb8423047a264c4cb850706ca26340bd877f124a262414d8d6b01f6272c4f3887b0ef60a0c4af40fb9956264c07d86c9180226443ed8ba115ca002c4418c9b163610a42c582b5111e22844cb86d9131a05ec4c4829b1ad608f40358d5d004e35342fb8a4d1a1e36b46bf8ced13162cb415d8a8501ae302c3748c5d1ad222c442882011a3e055c145854d16a60afc4c48d6d08e619740a0825d17510afe46587e91aee359459e8b9d1a0e33d43058cc31962327c3e38bb50ec90a0e17e8a8884bb09746cd40fb847a264c07d899684bf26340bd829b06a103ee3bf8925131a12b4035829d06ca05ec4c4840505361e4402081d903aa009c283835101f6279c4c58125164e1ca42c88d7b1afa0f5211eccdb195630044c887db17422b940058883132626544f38b2d064e162c15a823d1936223c36488a10baa265c36c80271a9a218c4c582bb131a05ec526877f1a1e01ac6d68d7f19da262458d8a850b3e035c60586e918ba314467a88b910a208043a281570516153412f898d02f60f5c1e881ed108205445f18a7a84bf341c5ce8b3d11d235442e98d0319e233846618cb1193e1f1c5da8764847b24e44c4420b9956264c67384468367243c33c86770efe046c1a087ff0d06227c3d68b0e80d701ac4c68423132d063604a83c5165d061601b8995080a0d94186815d82922c5a076c54909821faa035c99702ba2624035820b031a06141fd836107ee0a6c15981b30846293c0bd8d6b12ce03b20c2c17b00d606344c483f7132e002410581850c1e229c352829b02ba15ec19e842302e2179c489890b014a14ac283823d1b16292a0e3c31f063208444a781c68417060433c86730cee01ac0c6898907ee0574307856d1b520acc14d84811ad6273a0aec18d02ba1c720d9c8a70fd6247c352894b11221fec307818512ae0cf443789130b5505760c6806b02ba26543fd860f07a90576013821c80d7264c4cb8da300d5051e4c983b70bc101ae4c9899700d606344c481b3028e26541b083fb149e26342368282828f26544c98925114e051c3bf815d0a5219dc692852b13160274105878d0f1e354c42b420b8a62) (q (ReplayFast.packedGroup 6 0x3ce210887301e508764c6899106ea262c0048707004e196431d899312c2064c2aa82bb1189073e02b84bb032609ba0e5c1cb0a6e058415c8aae82c721dc053413b8c2e2d3c09d412597120b0207dc5551aa9038630788770cee23f433c8b4f10a9029e4c5860f067501764cb8757124a26444b58ab1048e17742cc81610a320bec4da893517e20ae402581ce80230db43544009801200442164009932e0044004898905e50026008800900ba26544c886af133901760088767132e0494004805d129226440088c31010e20440708009131201740538775024a264c02d892505362644014869906ca258c283888b027a009c00881930d86262c07d88ef05b6209437e8328824b002402e8949132230c4408880f01c2017400489911312009c00880290d320d9444580a70eea10bc0c9805b09420a6c12180bb14fe23c41b3834319461bf418b85210a4e1ae41558d6b01d2010c548870a81c326341e6832880bb0024070898d16f203844c68011014e009c4c48d3f042a085c3ba89910012264c5d9889512ea0dd402a805c81c3038400880271312029c69f8215042e09ac1b284a10b0e264434c81930716262c19282750b3e264c00484050106058c58b40e18022009c4c480a71a7e085410b826b06ca12842c389910d320e2c4c58325132609d40048b79024a0382067c7190c3d029e008855480130044004877c814721ec4fb899504362ee45274081893a1454203855c8013265c10e8029001226441ba8009043a02045b4899281330aec4ca8365162e071464e80a7029201446d980ce8103262c15d8009043a0c1413c801104e61dd44c889890562258c383824b132a009c0c984bb085e2b1c391841f07c6015c16886ad0a4a049c289809f01320014178856f0e8e1bd438d8359137e1a542d385d1010209443df8bac8103168c19f8081014620cc64389170eb509e61258995002226242bb899300122da410e427380221552004c009132d097620f805710a5002610e899112c60974008898d04e61dd40c98989053635ac412858f0942092c4ca86a504f21c6403388f1114e00241b2806b162e0b2c494837d04361c244f189930da224642c342798022064c013898d13121dd414d88250b1e092c4ca80fb00d509ce008855484e301fc1c940fb93161f8c07d850084bb00441258989132a263414d83fb06c204a2125c991043a22bc4cb4243832612ec1908496843b2674008421b90ce0fec2bc41b1931a262c10882130361081e64d899319561b2462c41f9932a141c5458a8883671d645aa407b993e01ea0d8c98b05860382094c98d02fe35ac07440e58946275a070c99506ca262c4c6817f09422094283813d0cd6198c17086271ad6075c2cf80e501c104960d981f8823b30043e541179636026a089c11d16a9042604d811d180103ee4338d9c81eb0f8c4c540118022265a055c915157209ca04ac03706190046211801080fb295451383d8805b2e7c398401180fa00b4159898d090200444ca83650a5606344c4806b931a0a6c4ca83650a0e04f4529406790de218442c404d99da0492008c997015601ac03e852b1b4e279c6568d0f131a05ec106802d004e03d43078a4d174236b46bf877510c60da41ea80ad01b61b746a687fd0ff2019c277832d0a9a1504138836b122e25940828989009a15fc0088d6b13362cac3a68c9b0cba0c9c66d8d5d176a0fd2033c09500ce090a07ac0ab0c1e01f44c6898912ee03d45b083d481eb265c4c680ab0c1e1a640168989053607a429f80f501f602b43c28787174e18d425b859681f703d4016807d131a02ac30781e913120a4c2a68027053600464c68041041a0acc145852b0022020c6b586e706fa0f241de40f597422b9400580ab00fa2634035802d131225dc58d84290b1621e44f38cad1a1e183c14d81e90566009c29f87db0a5629346d68d7f19da326c3ba886307aa0da405680db0ff235345da848110fa21bc1968d6b040e1cc44e783bd059619c42b482e319d6336c38487c91216223c4a989e3134a2574421881f11ca349c40988a10baa22c442880fb0566015c04e885301ea294a07dcb2b0bf61ba462e8c5119ea341c5ce8b3d119a1fa46bb8d5d1ac902b6210841301b502ae016807d004e087203ec997163626444c6898902f60a6c03e80ab1ad602b46a680bb04fa19e4100821a815b01f44ca898d131205ec14d811706ca141c09e80ab1ad602b465689250ef62c5c104814912ca00d45ab82011a7502b603e89950bee33b466e8ba115ca002c4c887db1802220c4c6806b131205ec14d83511936045c01683350b160ad44478a4d176a1cc46758c0b0dd2171c2ea88b10506343c4288d5d0d321c644e58365045a02ac3078d7f18ba314467a8d07173a042459e87c7180226345268ba1132a141c1b289cb13221c6434c8dad1aca23443f48d770c86097408983ee80fb263408b8989050601ac4c8853f0156183c01387190d321dd443183d501b61b743fc887d10de0cb4165867106d61c2448589e3134a2574368865f18c60bbc03e40ab96360a344ca85f719da33745d08ae5001626443ed8c0111062634035898902f60a6c1a88c9b022e00b419a858b056a223c5268bb5004e09e41b28507027a02b45958c6519d6302c37485c70baa22c434c8719139608b46ae827f0506343c6d68d7f0156) (ReplayFast.packedGroup 6 0x243ab877f10e6249440580bf00c226344ca83fb13221a64283817b053623bc07d86f50472179c359405d815205fc250812916b60172094c98d13261dfc3ab8873124a202c10e87ab16c6219c14d81288153264c3ab877f10e62494405821d026a02a2048c9970012264c3bf8925012104d64c9877f0cda24945ac88730cf20cb45a7863509162862054c90306d61e3c3d5407580ea265204ec60f131a0a6c0f48d6a80eb021403a80fe803f007c55f4061932e0184216842280c302740308009100e361c0548135013a01840c98997132a07c430786a50e0e19cc1ba80270aae0db4353899115061ae424c8523056e103414a4135801201844cb809d0d4a26544c98135047e1d9a054c423132d029601b899509921e4a04ec0a9014a0acc4c58057083e027464940a580c2265c0c789911316064c15d802700121dd448a83050d4a201c33988a716d224a448480290cca248c3388279014902a60048061031e201c4c988730ed602a44cb80d90ab226540d6898a81b3215401440a980c226440548029132d02a6030818f0aaa002440389950a0e264c439898b0ed62aac20482bb03260ebc1b680d9132e1d5c09a82b1009602a41f28b17134223ec17e815b0a32073a0c7c423132d018616c8061031e15544ca836518b5063e1ba899081eb2f24334867b14f101864c582bb00c20bb44c5802704b901864ca836513160aec03080270095018616c898b05da015c25d89950a0e0b2c4ca850705b20bb44c580570606002417a82d9050a063c0cb82ed132a2ecc03080f485eb0bd427942cb838a04f416d42bf857e299c3c1827f05961102181c00913160bb402b82d9132a17e417ac98b083e0ec464942ed932a0d9416c82ed132a141c216855509f10bb64ca836505da0b642aa42f395362082176c2d9132a17e4004850705da0b841d289c485db0b644cb89950bf2262c2d6805113261dfc4c88699001221cc3ab83ad0762324c15c80fb124a202a16bc29319e2214415682d685c7265420288a285b3108c4cb42d791962e7466742d1916227844288336859b11044e6827e8597142c164cd5d119d0b166a882be858332ac4c986c9114106ce628864102ea06ca15fcb3d1acd0ab667b8d08852733d445c400b8016220a146c00b10f10a2e4368878850736b43d7427f9b5a1f1213cc855055a215a13ac08b0b5102ae33a80aa8227044c39740ed8d1603b2139c533132909be25782d484db18d42cb41cb8c7e072a135c57f1319020e0bd808284a30b644c9424f90f60b12124c7070ca9090e1b284fe847312842b5420b90962652040c5450101039629e80e480670c8401941a18d5614720c1c18309d100de006803682d305a420141818fe6082a06bc42901ad058e11c826d05b9043603c82d28097262c090804b021904e617381a0824b04e459940cf931602fc4ca811f010a26f40348ac88177016c2f385dd0afd02464c9887f05b2264434c896b019d016e048824312ee016a053c2f704220e04169405b80b6058c4cb89910012049413e405b8eea02ec04889950aae265c004816300b6264434c85f50e3225ec0c08091048621dc30780a708de09220c0c277112a264c492887f120e243439340bb8eea262c05d8163132e1b644c940bb82c6265c44a80090122090c4ca80570492106c05f83fb132202ec4b5890f0db232f448084c1030219e41f886210c6617cc65281ca84930db41fd899101761a6444a8b870862269c260892304fa10641bf8679166a0cb45a7824910d61be2125c5d5116d090e0b1898d0ce609f44cb407b993601ea0b1c091144a058a10ec8011325073e29882ed1015058e048855302c602440e781f711c626320e7c009132e016c4c987570eda249443987c082c726440488009132a073c10e898b00b6058a10ec31d12b5073e004899700b6264c3ab8873124a15c207dc99112d623cc34340f393221a642e54091801203cc4c58d87100a202410e81cf01f6024210ec32d04fa265a07dc55507cd03ce048800901f603cc4cb827d0cee19e423283f681e7264c36c899681a712ec140885d0c22108406987f701e503ee0e78ae90123073c0048991043a090c10e81cf0012015c07d8091132d090e4c588770c1e17d438c80a70542016c2aa899701231dd448789910d320dfc28b827d08322254260891f124619e45fe832d049221ac04840fb843a015c4c88009039e05fc25d8053132e10643ba80bb04862cd41408867004e36e439180fb16da10dc18d837105ad090e3ba890f13221a641bf8009132a1cec4ac87430fe21b5429a860107aa21ac43a8829105620b430b8a1b0eba1bec19687e513c6242416488ba843b00244c9876b0cda265c20c8378839f2634128898d0ce61c1c57787750cb218ec48d837f0012265c44a841917d624a4350892304962634383821d0cb218ec004899708321a841598673004e093c12181f7132a12ec109805715ea1fdc2e181cf08ca2d3c59a80f30fdd092e4c588770c1e361c033828110121e5438a824a84a3108c4cb424b912a158c4d289511175090e4c98b79132d08764c687070cb219cc57787750c760dfc00489910d320dd44c5821d00ae090c25d8997112a02ec20c896b0a5a24a45a78b350be61fbc0c9870110d61dbc3ae42438ce61a64013877511be202430a873b169a20bc04582990989))) (q (q (ReplayFast.packedGroup 6 0x11943508461056605642ce82a480972654008860f0012265c43b8061131a00140208775004216444d3827713221c642fa81e90542007c02589950a0e36d4699404b80ce0a044328da48083183c2c8899302ca1dac3dd852909221e3c1534011932e01840028011131601042198435163e015c5fa8061132e262c008841f008326344ca8123008100460308005086610d44c58b1f131a2654008821317162b8c0288a7d0f120fdc0048997000a2e2c177859113260a9c43989250f7614a45a7848b0f1e2cd442f4011932a0d944ca8507027a265c0048991002201844c5898d132a0014020859100a6007c03486170eea015c4b586990a0e012c33b86f317fa2d3c47989b50e660b7400182db0bce245c2538907098212ac06f81c48097185430b805300c226344cb80050012004402087751316015c4c8896b086610d458f85910af61fac2f3804b098217b2034c9950012141c4e28061000a26343ba8281161601fc5c58035053624f4373405380c205ec4c6404181520022008c991000a00244cb89950a0e1644030898d06da004400f8db517160c7c3ba896b13260a9c3ab87bb0a52091c1f985190f1a2c0c1a7401f82722632008c06102f62632002c061131a26540048011003e183c43b804102fe1dd44718021000a0a0400c886701d100160208061131a05fc008899500b61dd44128009003e21dc30780050a0e008402e868b05b50106004801f10ee183c4ca87750a0e0084020805300c226344bb800480a70f14549404180b601844c689950012265c283801f0c1e21dc3ba802100ba01046c38809100a0cb41b5891700a601840bd898c80a7179c135404180c226344ca8011038e001200fc00507ee0042002c061131a265400889970012264434c896b003e183c43b87190bea090436782a1008205fc41284bb0eea072c0eb80051322007c00480110082265c4b586991652058435640058bb2088400282db010a04b4030898d0c1e0a6c00488e300a501064c8801f0e32002430780110bea0a844cb896b0d321b3c1208d4710ee01844c6899500b61dd428d829b004201740208061131a265402d801f0012146c30788770eea008402e829b00d2021408f812300a501a600f860f132207a44cb80090d3201844c6801112d62ca40b0893505762702020c5d904420104042812d004e01d411283fb050101064cb80090ea201844c6860f053607a404e87750bea21dc4b5893505b6072c37381530982010402186e5143209ec6a4880907b9014e1408027044900861b68b62803f0184008898b131a016c04884a100a6007c4ca8507131a008402e81370991007e02d8061131a0044048899502fe12ec25087750012265c4c8896b1316015c2f680e5104a141c34c851300d2185c30a861316b6012c00c801f00de26340bf84a10eea006400f8401010a109c4498805169e09b417c815902be15cc0d58463011a2f841c38141016d01be08c80bb011a0dc41c2811080d301844c5898d0022024447189950eea002407285070502219c04b8019003e02e41b280688097265c004899112d61a64030898d05b624d4001803b15fa09b440287330096099416e4069932a02144c684a102fe262c02b806f07260b8403483df07b631840a681ab17c2109c1638c92812f26340bf88250536292a048c05b132a141c030898b132e00243ba80a10122185404b80cf003a0b9c31340cf9316002402d8061132e265428380110eea02840488615012e144c309841f16ed02ee5ad8613132225ac1cc81190572027c1c78aaf05d6197c09d40a785d609ba048c0a1012202ec048800900c226344ca805b00221dd414080a11322262c2838057132e25ac34c815303a6179c48b836b0cee19e45a788550842025c2f982750396029c36f836510ce0e34598844f02ee070c1d340bb932a0d940048775050201844c6899510ce141c14d8d6b1511025e2f3891706d619e431a8096814f1d1c4bd816105722702050c06102f62632048c05b00c226344ca850706da01744cb898b00122644008841b017e1dd4048806102f62632048c0910c2e18545ad80970a262dda04bc98d0bce245c4838777098209bc64e8dc08123016c4ca836d0022262c20d80cf00c22634283805d126a025c0308775132e179c48b836b001219dc33c8b4f00c226344ca805b00221dd4283899701220cb431a826f0eaa0bac10f846a812f0a6c525409180c226342f384a702a626541b68503017e0c7c1fd850700ae265c004896b0d320bdc5a685f304ea0e040e58ac901fe0e3416984bf15e6113c0ad814280bb26541738124802300244c98061131a1dfc02e80110f2e25dc0484011932e002402e816513261d5c3bf8873124a202c10e80590122025c307877f132e2494030898d132a0024446801116b20fc4248896f0f1e14a450c86350d42029c2f840979a6219b4054863501c21e3c484405d932e002410e805913261dfc492875710e601844c6899513160174403846d114e086406c812301760ee44c8405d80c2265c00489930eae1dfc43989251016087402c898d132a016c02e80fb1316265428383fb06da140c05f801107e20fac2a587d712de02846a7809705c211ac23b8af1027e118a07dc1b101510176030898b132e00244c987570efe21cc492880b131a265402d89910d3201744c58993132e) (ReplayFast.packedGroup 6 0x35fc2a089fb0096265c4c8855f06ca17dc66e8097008230ac48a87750022145c02c89051a9a0bdc30485ef0d3a2ed418a88210b160e0c15a8bd1005a2654375852f0a0e26441b280410db62a940648bcd02c227040f189c505c20a6460b86d3175500b601e8c9b0b8e17540168019116e21444658283088209fc3c18d7718d62e744f08ced10ee016a00cc9950a0e0d9400c402d9936304c3188c5116aa31746758cad0a3202240fd867f005900f64ca850706ca061420282e9009e0d3401e839503c6072c03884b5025e1f9a053c3a5014d033e66e8005012e30044c887db001630ac2608997124a037c64d8585176a02fc410858b056a2f4412285d5195a31744ca8775122a016452b852f1aba141c687855f06ca17dc020809d005e33b44588851019e31444f08b9d18d6233c141844104fe1e0c6bb80199ada35bc32185e308fa006452785a70c4e219c1aa40cf9322304c696822c817f2f1c5e481e5019d00be260899506ca141c09e899100820bec2f586db154a03245e6816116f62704017805503c60b6c4e2814903be077417082d3151e09c205dc0d90aaa265c4ca804b002219d43ba891513221bac260892501be32b448f8a570aae343c2a0854d13f60104069855f0cb2018431b80c5017601044c889970abe265402580d90aae1dd437584c1124a037c48f80d30c6e03142aa8659002219d448a805914ae14bc2a0854d0bd602fc64a87390d7622ec46b88c10d960ae402b806705320c4a05fc041132217ac17d84c1132a0d94283813d0a5e2a9405f8bcd02c2031c06181cd005e078c16d89c50292280205dc0bb192a1ce435d88bb11ae236446a85a7045e1e8c43085bd0462038205dc4c1132a1bac2978991132e010405d88c116a102ee6768659132e1a440028059012e30044c887db001630ac64d8585176a2654375852f1aba35fc12183650bee337402080bb0bde28ac4ea822d0da2000439c88a102c222ec58d85d512a2024445886450b160ad45e88c5d18a227845ce84b311960a0c220827f0f0635dc6538ae119e233846618cb1193e2d5414c8c170da626b42b280cf0e7d02ee4ca83650a0e04f42978991008200145e6897b0d9a2dec0b0804f00aa27040f189c505d60b8422f88bb1006254416986d300ae0df44d680ba81c3015c00340df932a0d9446d8185080a0e54027834d07360e7c19f40d99a2e2652069c71f10fa1f4a067c99506ca0a1c0fa81eb151e2c5a04ec7750bea0e9404e80a7814e2712062c35913c6019c4308a810e7227d205fc0bf008102ee16d81df0289012e4cb89910abe26541b280411326249406285550aae21ec3bf8a3311521bac2838a81189214bc42c8251122a012c30f8905145608cc18a845b01760f1c37040c59a2e265205fc99101920a645d540bb932217ac36d80c9154a1814461861c8173150428284f4816f33ac58d830881530af420e40a1817a159204ac217042a025204ec60902d62d3c39e82751661025e5728333173e270c595409185e610a2046cd7f0f0502163bf81d080eb155c43b86d480df26443098a811756197c55740698aae346a030c89510ee1dd413e8419154e19bc304805b8fde004433a8b4e80b3064c0ca836a80af1c5c38f89a480a72a043f7405182660c04322404b8d3a1a6c64a843b0b6e102a020c005131602f415d89c3131a265c48a8775008215541b583070532150a020c005131602f415d8560802324543ba856880131b2430540058012001469e80108043353415f40118022001400480210082012c02080090f020012025c99303de07dc412898d0422262c02b82c30fe2218c3ba80d2808300440108009000a265c02081f7043a01641dc4041931a238c10e805907710086008805b0012265c216898b000a1fc44c88699008200844c6817f0942179c02589930976015c25886d507aa2cd45fe84210c262d6c604815900a2144c5bb405181de20cc07b846680970104004878100090086004896b0fe207dc010855f13260a9c10e83ab10e61d5c64b822b037222a439a88311036207412482dc8083265c004899112d600145c480110096263447189930eae249425888190081012e4cb80091322004400281f70abe01044c940118012001469e8009000a265c00883f713261dfc3dd8040802300444c58009000a265c025805700a226444b58b890d321fc43ba84b10daa0f54196842110d621d43098b5b166a0dac47f89290cbe244c26089e30c5603ca028c011132e012c004899112d600145c4869913161dd4258832d06d6244c485805110d621d442789e3057619c428f89530f6a269404f881f17de22f446088fe80a31dd4002800913222e24258832d06d6242c489896b13161fc44ab86171462130449182bb000a218c4c5841b017e015c4c886990012147c1cc809f024e05f436b8359184a278a025c009000a264c3bf87bb008312c44aa40218f0e1e145c48b8c802326342118996800b001421689950012141c008860f10ee01043ba802100962654008860f001221dc030898d0eea00840208005086a10cc1fd80c500e9012e1e28a928083002400888770c1e016c4ca89970a0e00142c88061131a01043ba802100960144030817b1319014600f89c500a22654283831f1b6a2e2a028cd87050220244028b0b065a01fc2bd80ed1716179c177805505b6)) (q (ReplayFast.packedGroup 6 0x326c48a87750b0a2ed41008019000626540028007086a10cc0528775176a025c4c887db1802002c6158c9b0b0a245436983650a0e04f42168d7f1aba00b46568041132e034c2af85910bee3374348843f0896111431b89c5078e0efc1e283c303c220842c582b517a2091462e85d50066155c2a6854100c2269c02c8a9d018a343c0f18ced135a22c44d18b7d06b6314416d89e10e462e7459584b311960a0c220827f0f0635dc6538ae119e233846618cb1193e2d5405b8b4302e6014446a8884806700140018435086608043698aca8033353402b85570a9a150426c801100b2343c33a89ad003200cc2ea804f0b160ad45e8803d116e21444658283088209fc3c18d7718d62e744f08ced169e00bc0258a8b05d6015454c807f1775012e001842d0eea164451984c1132e245402c85410a9a155c4ca85070abe0d940208b910bea00bc02581ca80af001421a84330da62b2a027c70d10422cac0f082bb04b900f609e8cdd132a31746288b6b059e2df43f38107087a09842874033995a2284122817517a219a415a88210b1500be00886750eea21dc02d860904dd00b63bf8997124a000c2c8842d1465006623987f50fcd001e001842d132e264c4928591122a1db44834003800a2654001820d13a614ac4cb86eb114e001c4ca80030a561bac10680b50aae15042a689970982001410689d31b46264c4ca83650a0e229c1598041122a1dd41a980590cea19bc1e0856d0dc220e2003c7751465000e0168995000a013c02089971322034c1b28507027a1a7c4b188a7012e30043ed800b0abe17dc66e8c2b122a1dd41828059176a00644cb8915005a2654027877500b20c14020899101a61a7c4b188a70abe0d94260891f000615542ab854d0a82136c00887ed0cea24fc41c894310c2278c02b897b0da2027c2f785f5118e2cbc16a88270a22078c3c587951a5e249c1ce808e8007265c4c8855f005a229c0278995000a24543ba84c1124a000c48f8059060a010406985070d3e258c1b2803d0aee020447a8007132a0014040842f09821dd402c850713221a7c1b28041042a085c27083430da61fdc05482ef00aa00cc34489ad0932306c2b68070800f29d4495828f0a4e0ae40178087101e1ccc49f88391a5e250c430839d0cce26944f18006810f265c4c8869f12c626a448a877500b20c1402080d30abe0d94540817113c625ec36885ef05aa102c055892703c61b8201ec9971322157c01688a7122a1dd448f83050082034c34f896306a61fb433a893f128600f400288f6807b20e443087b713c6015c4bd86d10bde231c16a85111a5e0e7401e40199212241c33a8555085e15dc040856d14fe0c446878a8b127e20e46a68b1b1936293c4a180910b0a07842c582b517a2171c2ea80190eea15b441c89910d3e258c453887b13fa31240f988490ea61d2c3c587cd0b6a18946974019995a317400c80050aaa0c4425d8995010210bc02c850713221a7c1b28041042a085c27083430da61fdc054805500661a244d6849900e2281a00cca7512560a3c6ae8527013a0ae415d82ab16fa014467680c91656314445889e100320c244288b9d19d6232c6358b551aee327c6588cc319c233c45708d511ac635cc396850b08fe130c24788d31112026c5cf829b082a053451083310dc22f045a9407183f2010c3f382fd038a0bac15c87a301921afa01ec667000d000e4cb8059132a264434f896306ca010404a82e311b6061406f808b000624ac14f86b50a9a15043f68aa7007a1ccc5158d2e809f265c4c98925132200b434f8963114e01046d1887b010e2c3421d85ef03420c5422d404b83c62cda016c02d000a265412180d90a9a02fc1b28507027a357437585571a1e15546bf85410096025c60089910fb6002c4cb855f0bee33740208c2b0982249452b8cad176a037c64d8585104224543ba80110176162c02c86751a9a0ad45e8824518ba1754067869d192a029c67688b110a2013c002804b132a1bac2608997124a037c05d8d4d01b2155c6878cdd012e30044c887db001630ac64d8585176a090c2a680bf1042162c15a8bd1048a17542fb83650abe141c52b87750aaa004433a85411afe033c34e80a719da22c44288a35195a317448a8059027a14bc6ae804105f617ac0b9807111821b2c15c8b1b1a9a2ed404c8bb518a206cc08283090e462caa04cc9e1173a00846358d51119e2b841418cf10882338413f87831aee19741678d4519862e7c476407182e60bec002804b132a1bac2608997124a037c05d8d4d01b2155c6878cdd012e30044c887db001630ac64d8585176a090c2a680bf1042162c15a8bd1048a17542fb83650abe141c52b87750aaa004433a85411afe033c34e80a719da22c44288c95195a317448a80590a5e35746b780711936001461580970b160ad45e88c5d1a9a265c02c8bb5132a0d94283813d1aba17dc66e80410eaa09646768a8b11622c6c42888cb0506110413f87831aee31ac5ce89e118a206cc167830901322caa038c8cb0d7a0a0c0b0844104fe1e0c6bb8c6b173a27846288b6716d604145be89bb03ba2702027c04f132a190c2f18a4f0b4e219c12d8a8a809f232c141844104fe1e0c6bb8c6b173a278462881b316d62df409989ad017a2c6c589402d800a265412180d90a9a02fc375852f1aba141c2ab8d0f0aaa) (ReplayFast.packedGroup 6 0x26344e18b2b064e162c1468c2b0032326c2c2867d05660ad45e885c702f626b400380410066155c43188390dba155403a8ced007a265c68785410a9a29342908b7d003e32b462e8d69009e010c3f08021122e00e42078be114ed00e600280330aae343c00385550032218c02780430fc2010403a8ced0a9a000c4c6817b135a15042908b7d012e2e844e18b2b064e162c1468c2b1936161433e82b3056a2f442e38997003e32b462e8d69149a1b7441c8021007a245c4c6803502f6307c01c8a77084a0df40da81bd03760d740c18c6d067d015e284872880a30d7421540219a9a1fec4318d7f064e32bc40b8815176a336c67f8c6518a222c4675811313c2214464f8b9d19621c94010404f800a00cc2a68003131a05ec4d685410a422df404b8ba113862cac193858b051a30ac00c8c9b0b0a19f415982b517a2171c4cb801f195a31746b48991000e01042ab886310721fec36e855500ea33b414d8d0f1afe293437381d903da04cc4588bb518ca33ac0898c9f1962330c0268b9d09660c9c6328ceb0226327c6588cc31aba2c6c084888919c633c45708ca7119e171424788d319b62a3c349404b804231ac6a888cf15c20a0c678844119c209fc66d8783102e35dc117847a803f148429780410aae1554159899101a60ae4003886310721ff43fc85410a9a000c4c6829b02f621ec63e8ac300de1a6c455865f0c3626a43018103134e1b4448989e305fe20345f08815189e1b9a00cc03d000a000c4c6817b053635ac4cb80330aae15042a6800700822cfc04184ad1a2600dc00f84d705ee030c1be867d14a6131c1e482b3037a06ec17882e5069611d44c8824f003232cc5f0855b01b61ca4207860d067e318c31a85fe807b265c00280330aae15540038003131a01044c9892510f6036c304860d0c2618d433e810305720acc4c8855b01a6269c4318c63122608f436e869b0cbe1b4429785090e5100ce0028041000e31cc3fd88f7182900be4928d6d1ade178c23c847d0faa16d42078c3b18bd00b64c887f1148e12c42fa806e803f2cfc186401988aa3472003c775005a001c06380c31715001e002803d005a134c2a0854d005e000c4c6817b135a001c4ca8365131a0a6c0bd80190fce007c2218032808f0c9c6328ceb195a343c4c88c0116aa060445b885111960a0c220827f0f0635dc6358b9d17d2338408b8880807b00b401e80c3018e2e2a01ec005000626340bd82a8805f00b44cb80031326249401e802f018e030c5c5403d8b2226541b2898d053605ec2aa84d316ae35ac09e85e70c4e0b6c019c44906fa27fc5c5402f800a000c4c6817b055100b6017803309b6135400285570a8215344cb899506ca000c4c6829b02f601046b5825f027a00f4016801902aa0f0c3f382e1008e184c3698b47029205340358b1719e6038c287844f126d011e002802f0a9a1504001898d02f60a6c2aa85570066135412f8997132a0d9409e803d003200b40aa87e705d60f0c45389a709b6010433e820f05720acc4c880d312c6011c304860d00962644584872080972cbc04f806f179a203c36b8a87156620e2023c2b313220bac1e183650006263414d804100ce2d1c597809f179a1b7c4f1850f122621942278457195e24da01ec0050006263414d817b0082264c43d8925007a0944309867d041e0ae41598930807b26340bd846d0146179c1354033805e27ec4ca85d7000a2654121802f0006133c01680051856025c0018ba1131a270c59583270b1614ac15a8bd1070600bc26785571a1e15546bf8d5d132e26541b285f719ba0a6c0bd8a4d0082264c160887b124a175412885171636353402e8d6b04be11ec10388b710a2232c141844104fe1e0c6bb8c6b173a27845f48ced19c20a9c03d87cf176a1d8c0e4402d932a0d944c6829b02f635ac12f8019006626b40ea802d0dce0b84071815d0da500ce4ca8365027a26340bd829b1ad615042a687e7151e041c1708209162e0e4c01a8149170500666b5899506ca263425a84a703b2179c00c86e7162e189c266804310ce0bac46e87a4805f000c0178033018e26541b2898d053605ec283836705c200b2019c00500062634019817b09c20a3c01784d1132a0d944c6829b02f635ac01682e10da605240c18b17036a038c373402d9ad626541b2802d131900ce68b8994805f0014001898d02f60aa2016cc571a42189a00ccd6b115a189a008c6d306ad001e4ca8365131a0a6c0bd829d03520cac25487e680071dd40028007041a274c1598003132e010448a8059051e155c005c00b0cde0042003c003132e26442ad899d132e26442af80030082001c2ab853f174e002e008867518c5001e10080050016031c003400b800a2b2a003cacb018632a2001c005132a0d9400180070566083429580770016139414781911259002e0028003132e001c020899506ca1644159852b041a274c03b800b132602e428384350866348c277813d17162b74369854d00aa26b414880110eea19bc51984c1078214dc19c81c5138a0bac21e8443005e0634597805f05b608dc4f480470a1e0a5454788a4801724946d04007800a265c003800309ca13ac48a877500b210d4219883a800f00b46568995000a001c04b89910fb6300400589970abe000c2c883650bee33740208c2b085a141c21a84331aba35fc09e86d3014a)))) (q (q (ReplayFast.packedGroup 6 0x16cc100850d06da0e445ba8081021e00fc16d40059312000c1008299019600144ca836d0a1a0fec11380890b66095404080730e1d001604a84370872263c2ab898904020ddc052899301460c7406585b107fe0fe4209829911ee064c5ed84bb03ee26ec4c683470936076418f800502a102560528993063a262410082990196155c1bb825708260fe4053898f17b607dc3b88c750129029e47b898e814b263c4c4800311ee155c05289890aae177c4c888f7085a31cc3578996814b00642168c7316d2265a051c42d04ad027e4c4809f0216263a04fc997014614242ab820106ee2e6c06a8775131e0aec04f88c4814723dc4c7409f82f6287c4c640118aea004203fc29900fd027600189888137262400180890a360a6405882008133258c4cb409783fe2c84169409581960aac15e84830315024e14c898d030e039a048c03b03ae00ba047c1ff021902363b589951406183c5e2821b04e500b60fe89da80232fb4374802d002100562848014810f02241b2850d0e91021605980d08107219c54580cd199502064ca83fb041500a60148aba8007000c4c7407f922e24544ff407d8006263a03dcc6500d5014e43b8052801b155414c8451040200341444079931602f41f4407797d21f6415640718ff633ba037c17b00dd019e2fb8ced14b60604033406b8aea094c327859480cf013466a8066808f35342fb8ced008e01c2033cb9d19e212cc570806b00cd01d611d888680cf3534033407199e22b84033c2c505920184220827f00ce357452140578bee015a037c19511c22632035cca7119e0184220827f16fe0192005c775001501a64c783330e19019e6bc808c80cb35dc04640639942176a030cd7f0505017e6b4829280bb1754149405b9ad222c202bc623116d008601086e2805f00bc4c64051865e264a027c55701b5013667685f713c1012e15e874e808f33b42fb849480831db4133403d912a265a01cc5f717d100b61e9802c8043155c0104033894e118c234812b08e20b6a017c29702f606ba016ca2300f9001e48a800706a500860138c38803f0a5c5074019885a26343ee8a21025612840ab85090402062414b8cbe80231ba43958458801b0dc41b981988013336c10340078cde1fb2002c0cb03fe0b4c1d0807880071dd400c80050006263414d817b000e0acc2a180c701862e2a003c0070066218c002809700062e844c689c316560c9c2c5828d1856326c2c282b517a2171c4c880190b220a6c0bd8a4d008235ac2168435086635fc4cb8d5d0da6156c4d6867d1756007c15e800d03b2074c5da8c6519d62d5464f85db0fa200e46878009002226444b5802c802300440a3854109c620e43fc80471a9a21440108ced1a1e326c1938c6519d62d5464f8bdd1afe30044c88579010a2c6c11a80c9005e232c141844104fe1e0c6bb8c6b173a27843e1836f19b6026c1a4893b1a4d00866568cb100960df41e58b8b165e018c0328b80802310d421986d3131a05ec15440098072343c002809700062e844c689c316560c9c2c5828d185600cc64d8585056a2f442e38a4d003210d421986d3001a2ed46328ceb16aa327c2ed87d102f60a6c6b581d317ba01044c88bab132e034c003855b1aba10b46bf8863180216444c9807b10f625e4492800904a211ec0088075134e2a542bc8103010a33b46a68b1b046a244c16b861f19c625743af8645013500460028003131a0a6c020899102f6006421a84330da62eac2168d7f0b22004401080350079012e32e81051196330c141804d0599011e4c6890f0e8632bc023403d808e353201cc00511ed00360028003131a006421a84330da619f415e80071322265c2ad8d5d085a35fc0bd829b1ad601040198863012e2e844e18b2b064e162c1468c2b1936161415a8bd10b8e293401e86e7001a085c1be804306ae01a432e87e10a8201d46878d4d107233b401c8bb518ca33ac5aa8c9f0bb61f440a3885111960a0c220827f0f0635dc6358b9d13c21f0c66d8817012632ba023c44d088a24da01ec98d0dce00d45c54033800624e2010c9931aba265c4c8841505a2080c67680c911e625ac3ab8162803f137426c883480331dd40198557000e010443186dd10721fec0278007000a00cc2ab801910c61554020801f0c2631f4656803d015a20e436e807519da025c0018ba1131a270c59583270b160a346158c9b0b0a05ec14d8d6b132e15042a68a4d099e14842958d5d056a2f442e38c5d0096010c07180dd0fc22c6c5a080d716aa327c3e88021122e179c02381d503b22f840ce846305d62b540288c4e808f245c53b40219a9a03745a08cad18ba1fec4318d0f1afe32bc0108817102a05bc5da8cdb19fe11ec023404b8032326c00380050066155c43185550082007c3098c7d195a30ac04b8003174226344e18b2b064e162c29582b517a2317414685850b8e3574290852f10721b7403a8ced02f60a6c6b589971a1e15042a68a4d0dce07540ed81ed16fa35a4458804b1322218c41c87f912b222544878657174a26cc13e81bf18c6325432f8653154a1d02025cd4d10a2012c48b81a4809735343fd8ced10c6326c6bf8327176a31946758113193e32c4661804d173a012a027c5090e5100e667e8cff1336211440a82fd0bce245c57c401f800e0104019855710c620e43fd86dd00ae001404b80031742) (q (ReplayFast.packedGroup 6 0x2a2c309803e807b02644c689150eea0dac4cb4037931200dc029402d853200b200fc099131a007c3ba803d143d0186687898919ba2654167803f080a219c64d8859050218c43de8ced00ba011a00fc99701320204100898d003e35746158099173e2b944ca808100fa2fb40608055131a2ed44108a3d17a2244444a810300c232b44c7850d13120a6410082271a1e01940458cdd19da17dc1b280911b2a021c5958c6500d6117c24f89f3193604140234053932a022414c802d0992127a00fc98f112a1dd413e8419003e19bc33a898b169e014a04cc05b131226541008982812f0dac4cb40959312245c0d240938842107c580885880931174024409192221dd42b4401f990a007a047c2a303ae30ca046c0910719022e14c80030b6501f603e8988801b000c04b4007800e0032016c0030059020e14c89fe80ff08040038ba280df000c426401980060062033c00315b101960018bca80232fb40084061947a0e8c346404b985601aa01dc8cb0076019402584408007000c4c4405f80062622025c00704fd011e00380668077001c030402b800e011a013c007133900960038ca88043263449a802e803f26240378072800f26240138201000e0094309801f09ce2b2c4c7401f80b6007c4c48299132a16cc0448007004a008445a88b31502262c30982011306263448a87750a122e3c24f803b10ce0f8402589f30056262402d8299003e26542d98509011208043ba8983131a245400380250c26008445a88b31502262c24f803b10ce012c0908580805704040158989003e142409e402b85b600ac2e6898e8097022417582e70f3e03ac5c2403b932a022403f402180b6007c013804b13120a644ca85b30112001c01286130eea08044c1898d0a120d4c4c783071896020c010820a800f016c00f804b131226541008983131a24cc0034025803e265402d89890112009c14c802d0b6608042848775105e00ec36980f9007e03f45b982db0116312c01284c8804f08043ba805b0096262400f8995130626343398353126622cc45a8b35105e0a641b2805b132a022428480b10416009c010403b932a26241bd82e1041500a64c6803b0349007e00287751312017c4c580bd0402265c014808d011e007c4c7408f931a021c4c7408d8096229c4c48353131e270c4c6405f80be1fec04a8c1480e3023c4c6405f8ff6183c00283d48097024c4c5804b132a00143ba807080972624051898f013a1434049898b00be26440508555011202344c984bb0136064c14c8365000a08040138bcb171e2314025899702b20aac05380a502d202a404c8a3b131902664c886b10e320ea43078651013202ac40885ef10b61b3c43e886f0dde09a404f8704815726442058ac305aa198431485a10b721b3c493826904c6079c54740a98142009c1b2829901360224051850d04e5029628680a30112028404d80931316183c14c8365004e029c00280a4814f219c13940a58ca20cb43ba864c811b028404d808901461434049898b05320014013808c8147024c4c580a1131e02744c48201130626340fb8993000a279a050c0931316263c04e85550402262414c8acb018e030c05180a5014221ec6338992814b263c04e898901460d94100850d0aaa2b2c06380c30126262c01980890532319c04b899305c2086c49740a3931e02544ca8555040226246888aca81431fec2aa898f04022624049898b012a00cc3ba8854813f0c04547408b81160e42049c98f02162622048c0b10041017e4c4855500be0a64629898e80bf009c10089d3131d016e00189888013264c3648cab193633b462e805b00be17dc004405580aa263a047c015131a0b7c049408b821e082a03fc0210415015602a8989149a26340fa8287132e022c4ca8aa9011214e448a877506d601fc4c4808b132a146c0fa828705ce189a03fc0f510ce01fa045c997000a0154526898d00b3262414c89150eea108c431836b00b219d4337811b18c603344c582bb0a8501e64c5811f00f1021e339830700e501fe4ca850d06ca0e42039c2990141015603980550ff6267202ac055131101ce4c4800500fe01cc4c98555149a26340fa82870402042c565898b03ee265404485390a1a0d941c88775151501fe30981f5050e1dd41ea8857132a219c04340738aaa001441f820102161f7c5654055850e26540fa851b0c4e2654001808915520a6401682eb05c20b9c36981e105f601cc0cd855100aa29544ca80030532022401682e105ce078417d86d305d62aa43b58519122a23e202ac19b0aa229544c7899309760c8402a8a070d7e0a6403f8915148a23e203fc9930336154452a898f097601545cc8915140e010c3ce40738da60d8c04740338c26183c5654021872200fc5ba8ad2800b00144c487750146263404a80730006080414c809f131614243d981571476265c114808b00fe1fec4c780210122264426f80a513260c7c5c580a70d5e00ca053c9890006080428480a3131a1ecc2ab837713260c7c65d85211716104c065817b118a0aac15e829902ae08a42818b270316285c0a48c171496070c0e082f1022901fe4c480030a12155c100800506ee265c5cd80a3131a055c3d987751952263c18f807f119102965eb819e814702540028423132d02564c488f7131d02064c488f7131d01ce4c4899507f6000c14c80890196) (ReplayFast.packedGroup 5 0x1fa007c07700722652006cbb500d226345d0898f176a293403d40018002265a001c0030532019c0368a3a800300443b988a90002263c04e8989001e0034211898c801f264c4928907122a0254284898d006a26dc0ab801519f208a45718b8b0079003600480110ee61cdc454816b02da263c04e8989054600c4009800f040a05e40a585091716322c00b815b01e200f45258939120e0bc42608925006e32bc3d386e706be06dc19f8051001900de43180088063263c008800113120274018831f002a0b4a018c009002222a44bc816702da046c21188631312263c15184b10ee61cdc000816b006e215c686898b0c26261c57182d3006200d404a8a19045e23e43cf8923055e17041f6402999da2f744f0401180520044002403d931a245c4878a41008a34e2014c98f013a0cb43ba836b122a2624487898d012a00d40ab82a30052245c28480151a722e2c520812b040200f2014c989122e2454014403d810a35d201bc009174e318a015c05d185a092a00ec989131a0a8c0048c1f034d006e3ba80af0011004600486150ffa0f52006c8630eea024a004c9950a0e006c4c98099131a2624100829900ca053c044877f122a263c00484c90022265c1b581030cde19d4454863515020bdc10d8dc30019004604c898d1312262c04380968013262406382ef0036264c00e86c91956326c04c8b9f15ca000c5f680c1051601544c68bb5104228f444788a1132a02240028d0f053208042838cdd0e620044004836513290026046802b0012265c6ae84230096011a015c989003602644c689930efe26544398897101220145a78aa71156265a00ec99513120d9424f401b800a02644c68775122a006c52e89968037265404c898d00be146c687801b18562e7c5728bed01820a2c4c78037193616145da8055104228f45e885c719ba1cc40358631003a2624045829904021dd448a83650c4e2a2409e82eb10d20b6c3cf828116e601e40218aa0803f2fb4562824d023900764ca898900ca022c00f8d4d19ba33b4026862700ba2e742438d5d08ae31ac6b6803a80372ed404c8b9f15ca0a1c4108775131a245402f8bed0e62006c0358c2b14ba265a00dc099173e2b944c6805f17da03045da8287104228f4145873100220e243ba8915131226540448607003630ac44c86731ab2297414c80651abe056403086190de2068a00dc03d01322e7c572898d00be2fb40608bb5050e208451e828b16361cc400883890c0e1dd468782011312006c00e8131059e263c4ca8089003e353466e8673060e19bc33a80730532262c595841100c6314401b8c9b047601d402b803910a200ac5a7887710aa))) (q (q (ReplayFast.packedGroup 3 0x263c4cb88950402006c431800b121e1dd43f0898d151a010c0ab8003003a003e01780490042114c1e482f10615003601380010402263c56580c3018e0092003c00d000e0062006c00717422b94002805b17da0304146898d02ae26242848d4d1a1e00240008c2b1aba0154100807100ca000c0378c9b19b6263c5da833510c61dd42c2817b011e270c51e865d13162cac5e88c65001a171c318802b10a200ec6358b9d001e01d400f883900461fc40144007804e001c4ca8005132e01644c74007800e009c000400780220014003899700b2263a003c989011200b4284842d00fe001c1b886d280231424004842d06ca) (ReplayFast.packedGroup 2 0x155430680070c121bec0088993132e15042a6801b10c6002c48787750fc22634546804302ae000c00781a48023265c0208006801b0034008887b0efe013a008c005004e0a644cb805b0a12001c008844d088a088c5c5800b010500464c98011004e00144c78997001624e2008c005004e00342a0854d000e)) (q (ReplayFast.packedGroup 1 0x22000c989000a000c4c5898f0532042c05e80010d02265c02c898c800700144c7800d040200cc2aa89970006002c49c4003800a00344c782010066) (ReplayFast.packedGroup 0 0x1004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008002000000040001000000000080060008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008002000000040001000000000080060008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008002000000040001000000000080060008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 102, 115, 156, 174, 205, 219, 235, 250] 0x400080008002000000040001000000000080060008000000820000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
