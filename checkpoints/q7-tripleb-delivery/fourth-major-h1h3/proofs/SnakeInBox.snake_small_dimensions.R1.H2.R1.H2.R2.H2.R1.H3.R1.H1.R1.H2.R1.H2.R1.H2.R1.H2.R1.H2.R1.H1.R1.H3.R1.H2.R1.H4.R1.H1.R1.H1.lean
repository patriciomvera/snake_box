import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5348)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e2444788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x102145) (leaf 0x11b806)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023c460881)) (.fork (leaf 0x14e29451883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d5254)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe25bd24e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfcdf225c)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f637c6d89b)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdcdb2362)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc05792f0)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x7506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xf5de4258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe75c7250)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcf597242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc558a7) (leaf 0x150870))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe260)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12581a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbc5712e0)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1a233c668cb)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14585a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe45c1380)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcb58f240)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb824c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x14c868))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e639471863)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x105603262)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf61cc35863)) (.fork (leaf 0x15e29c4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd85a9248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea39452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb956b236)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe35bf37c)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822c4578a9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2844e895) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12689c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd159b244)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5382f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x103e00260)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf3de0258)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5250)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239464869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1422741081d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1308b0)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622b454831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11f88e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5563234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x106e06262)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d81b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124898)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb8569236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe2dbe37a)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc8589310)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12f82e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f636c6589b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdd5b3364)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12d8aa)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x122894)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1035ff260)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbd5732e4)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12c828)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c678cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1288a0)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x121812)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfadee25c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x10ea1b)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd95ab248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xba56d236)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x4e01c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c678c7)) (leaf 0x1e62d459833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe3dc037e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xca58d240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc54831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b724c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1478de))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c336)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x131832)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e638c59873)) (.fork (leaf 0x1422744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbf57723a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x72064)) (.fork (leaf 0x16a2b452825) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf4de2258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0xce595242)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2ec578ab)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12781e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xfbdf03de)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb6565234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62744d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5588f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132834)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5388f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124818)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb7d68236)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x20238460881)) (.fork (leaf 0x1c629451883) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe2dbe24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc7d8830e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf23e2)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c698cb)) (.fork (leaf 0x1ee1dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b324a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x79072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12d82a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x102dfe3fa)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x104139) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12589a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbcd722e2)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf25dd256)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c668cb)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128820)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcbd9031e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdfdb836e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc4581300)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11a804)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x20230440841)) (.fork (leaf 0x1de2c45782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd8daa248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb9d6c236)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x10313d) (leaf 0x1be35c678c7)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe3dc024e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d239c64869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc9d8c240)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xfedf63ea)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdedb624c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625449883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x140850))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd1d9c244)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c45788f) (leaf 0x151872))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x103e003fe)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b124a)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf45e1258)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x10d197) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcdd94242)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec568ab)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe0dba372)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc658523e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfbdf025c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239471865)) (.fork (leaf 0x15a2744680d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762744d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x107607262)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd7da8248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb8d6a236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12b826)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da394668c5)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe35bf24e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x120810)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xfe5f525e)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc56831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2844e895) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12681c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e80c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xf75e725a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe7dc838e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd0d9a244)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff3fc)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbdd742e6)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c8a8)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1b235c6a8d3)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe5dc4250)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x130830)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe05b9370)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x148860))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12a824)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152874))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x106605262)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x101147) (leaf 0xbbd702de)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf15db256)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe45c124e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcad8e240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822c457831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1822844f821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd259d338)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c45782f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc568a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744d81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb224a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c71867)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbfd782ee)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf55e3258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xced96242)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd3f8)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12789e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc758723e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xeddd4254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d88b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4346)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153876))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11dc31185dc82c31fc40b087f6863706a4324858f0b0d0c660a08368861318d431d82b085e71c643f842f1846627c411642ef8ff2293c3fb42ed92aa1e7c3f842eb92c224c4474897685d300244b388f312a225ea173c9a3125e252c16f42e58ce20b6a171c6c30d9226ba170c773149a1dda16fc9a3124e297c49142dd90e621d40ce42db8f061df40d142d1932e10d40eb8173045105460a8819d10ee21d443489a3133a10441ff42cf933211dc3c187648597264c4cb85950cda04ec4ca85dd039e094c0b28228858f14d44c642b7866610841fe42b5908e21344d742b190020ac2159c29d0fae0ac640281a2855f021c0fa42ad8b4e21d42c342ab8c3a28dc30b42a981ee03e40d042a1929224dc202429f865e21c44ce429d93361f4c0bb87d685370b6416b8188853338a471c4217842e321214bc21719050a5610b8c808527085c63f4291842e31f20eec1dd17410a3e0ee8b9e851b07745ce428583ba2e6a140c1dd173107a60f48b9284ff07a45c8427783d22e3a139c1e9171909c60f48b8a83e307c45ba426f83e22dca136c1f116e109ae0f88b6e84d307c45b6426780162d92132c1ff1619098e0ff8b0a84c307fc584425f83fe2c1a12ec08b15d507e60fc8ada849707e456c41fb83f62b32101c1fb1595079655e820303ca2aba124c2031555090e4148a551059089e4cf89550e3a22a2112c7b31096209a111c5a50c35088630f85950bb508762b4856b135d086e4ce86ff1176224210cc0ed131d085e63c800118f5084e5bb859d16f108463ca8797135d082e4c780e9005203ba100c07b00ed07f65718ae503ef131c4c941f196d206a45b541e9970e2e240a1c5a9132a050c4cf41e196ee277c5bc41df97462e940b2c1650b8a26420eecb9503662e5a058c0b1132d038e5aa8b53164e276459440e1967a038459f400b80162d3c59e8b3f0392002c0f581ff169e038c57e8b0d163e002c0ff808b169e038c5a88b35166e2c9c5948b1b1616082c57d41c99622275c58940e3967e2cf457989cd15e9002e10880e303fe2c3c0f58b0103fa2bc40fc8ae103be07740f081e903e207240058e371c6a29c2005c00b14fd07260e48a8c83e307c454b41e983d22a920f0c1e1156907760ee8ac483bf07dc56940e383fe07ac04581f903f62c8c5928b1116262c3457e8aff15e62bd45768adb159a038c0f281df155a2abc5548a9d011a2a6a071cabd156e2ae40718200842307fc0f5808b16722cec5938b29040e2c7c5868aff04172bac57189c915c9081e5948b271622274c589420384062a640d28a9a8407077c54e42018a82263a0ffcb03035e2c120f5c08b03fa2bba045c1ff040207ac0f281df157e2b0455c8aad155e2aa454e808b153508060fd8ace83ff07e456e41fd83fa07ec0fb8ad083fb07e456f41fb958e000c56441f995aa069c56b41f783ba07ac56141dd83c2077455941e183d2078455141e983e207a454a41f183e207dc71a8e3314dd07de0058a7c83e3072454541eb83ba079455841dd83c2077455041e183d2078454941e983d207ac7198e3114d907ae0058a7a83d3072454441e583ba077c54f41dd83c2077454841e183c207947188e2f14d507960058a7883c3072454341df83ba2a3c0ef81e11c5a38ac53341e1801629d20efc1c9150507760ee81df1c5e38b453441df801629da0eeca8503932624540400b930a29ca004c0091422002a0e2c009141e002a0e0c009141a002a0dec0091416002a0dcc00913fe002a003c00913e6002a002c005137e001a0d9c005137a001a0d7c0051376001a001c0051372001a000c001136e000a0d4c001136a000a0d3c0011366000a0d2c0011362000a0d1c98b130e26aa0d0c989130a26a20cec9871316269a0c4c985131226920c3c86100150616399800682fb1cc4003417b8e5e001a0bcc72d000d05de395800682e31ca400341698e4e001a0b0c725000d0566391800682a71c8400341518de2000a0a7c6e900050536373800282971b9400141498dc2002a0a3c5bb000d05162dc8006827716dc00341398b6a001a09bc5b3000d04ce2d88006825b16bc003412b8b5a001a093c5ab000d04862778006823f13b4003411d89d6001a08dc4e9000d03462738006819f139400340cd89c6001a065c4e1000d032626f80068187137400340c1895a000a05ec4a9000502ee25380028173128400340b7893e001a05ac49d000d026e24c80068133125c0034097892a001a04ac493000d024e23380028123118c001408f88c2000a046c45f0005022e22e80028107001c22d800480fb001c22c800480f3001c22b800480eb001c22a800480e7001c229800480e3001c228800480df000c227800080db000c226800080d7000c224800080d3000c223800080cf000c222800080cb0a5c002406384e60002030c2710001017e137800080bb09b4000405984d60002029c2670001013e0a8800480970524002404781320012022c091000900d603a8000806701b4002403180d20012017c067000900b603280048057018c002402980be0012013c02f000100960158000804700a40004021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d00560028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x156416d446b89fa1f04417439f873e2652233c98d023a034429744658456265a1cbc3971359118e2c88586875726841d58a01075d0f864d083cd07c110061d589a08187030c067855087df37840de8de2873f00840118039131a00ec4c883d3002200b401e8025003e0694232899113322634001846710b60e7c1b98184873f0e9c4c8839f0b2a264a1cfc85b030a26444d08463073e1134190899d0b36264a1cfc85b030a26644d0848f073e28141f7840088cf03cc4cb44658076264401c898d07a6008400f802d0022265c07989990072263401e883d07a9039e41e80e688c712fc4c9446193da08aa1cfc1a30e1e0d8416483aa830b0e7c26a818481e7263c12980f286e70dcc4d04185933e0e7c47b871d12aa0b741a888b30b4e16941f887fb019a061222fc739105d11766d88db3119623340d14449931e096c07942ef81e6263a0f6c1a30dfa1f6a018c84f05dd00464ca81ed007626444cc803d0072000c0118025034a11241f389a31326008400f802d006203b424780250046266401d8991034a000c01c803d03da11244d08373133e23ac1d788ff11c626741d6832f131a004425c8457033a1cdc3df87170de6215422e422d932e264411686d107b6264a22ec74f0ef503b64c789cb01d911264c8898d07a626344c983db933220f425f844883db008400f8023007200f401689990076264401883db131a20f40f6899487cf0f9c4d040898112135c4c743d99a1e34920f6c997131a272c0f6898f07b208aa22dcd77037235e21d2ce0307491166381899c8747263c12c80ec85f727f4202415986520ffa073c4f70e7220bc52f83ec806300e44c6803105f6216c0ac84591342135c073885b07460e744cb44599346268421a8996887f10fc70643a5887e382a1cec43b09ee1ecc41642f985f2266a0acc2fb0062135c01d8991133200e44c68023004a00840ac88e311d626844ce83ad07ce0dcc19789a3133e0e7436f8995132e08a40e889930972115c0d283f107490e7601c898d0062135c073839c88af16fc2d3831a82b30bec01880e709ae00ec01c898d007a008c010800302b2268c1ce83658dbe0fd44ca42cb915e267a0acc98d08ae263426b80e707460b2c0ac836488af26441e989930b2a0e9a1efc3df0aa111564cc817902fa1d7a224c4b9075105664c684d7074605640d184bf132505664cc815302b21d7a1d1c5250a520e8c1efca190aa509f613e83de8803111c4cc81a30dfe26741f0c32107550f7e383899c826726442eb81330ba905160a289908597046c16543a38a4a14a42a842cb8596068a095c12b13210e864aa8448873b217c247842e81cb03944c6436789e212ca0a2c1450272174a17dc031007626444cc8039131a00f4072c83d07d20f52018c03b007200f401180250006069401880e51342268c17d8435132d0bee4d18991133226341f3883d07d20e9c4c984b9097e163c2ca81a3033a1bd422342cb93320d9c0bd875e83b71c3c3fc40e58062263c0728089134221644d1803b1322266401c898d007a008c01280210006069420a83e7107a265c11483e903b614c429783a713260b2c27e858f073a06743d887150ff100c601d80230072008401e898f0112039401281a5006226844cc898d05f620f4200899685f721641cf899113322634001837307de111c4cb822d0da2264c1d3858f0b2a12e41b383a3033900c601889a113320f842008996806326844c7808901ca00bc01d8023007200844c6803d132e21644c889990062009400181a5045208b436889930c9a0bec4cc8039107a263217dc52f073e0dcc1d385950b36163c1ce899d07e20d943fb832107be0bbc387871f12ae25344a9844d03460f8c4ca85730ae219a40f7893106d60e841ca42f985f227d417d436782360d9a1f7c83d13310f8601c8999107a26321d0c3dd07c10e7e4cf83a10e3a25541cf83ee88a7188431289ae87bf06f41ef44519b620df46d943df87720dd41e383de889f37dc20c8df8889b23fc1d5444b8ef2286c3bb44498e3a1fc2223c9990ec229443af4445902626ba21fce070382382221ec73d0f7e1bd437943db87b62632217c42f131d04ae093812b0ba50fc63dd83f0886f26643c088df0ec510be2a58a250a990f561ea898c885313f42984415886a265a200c43b07ef1ce41a743f5932e073c11443e186fa0f821edc83d07b50fc63dc819c87df169c4aa871d033a1ee43f843ed89ee215441543e98d8e264a1f3c8e311d6267419483ac87c7047409b81a287c3189448143dd8efe1e044d743db932e2634116821907b31b441eac531144a14ba1e9c6c713250ea64c88999074e163c2ca819d03461cf437a8760874f26442ea8a390ba50e960d2800f12aa0bcc0ce85bf0b1e0ab21d1c71506c90e864cf88f70e3a25541a8839f8f761fc21cec999023e0b6c0d181770ebd0e564a68953135d0d661ab89f506b10dce4758331140a0eb21b3c17703450d963fc8a5d0fe506160c281a2840b308c1028c2486c705041e781aa86c31dc4528876e8663238c475833113390d7e381893311190d76116899685670acc4cd4351933e0b7411342298452265a1a7c7b3109620c21a6c7bf033902260448994846708cc4cb434786520cbc11389a286771bdc3b0433186420ec2192c1a305b61c3c3bb4081810213244cd431d9322)) (q (ReplayFast.packedGroup 6 0xbdc4cd42fd85fa266a18fc1b9063d15260d985bc81a7034c4c640dd81ba263206ac0d51319035e06b898c81b7036c4c64037834a00da151c00505450d6e1ad899c86af0d5c4ce435586aa26721b8c371133d0dbe1b7899e86db0db44cf419f833e26420ccc1991321066e0cd899087670ecc4d043ad875a26821d8c3b113410ebe1d789a08a8f06a42c343b5876a26822a2c891133914fe449899c8a7317644c845378ba6264229ac5db132114ae3af89988a5317544c84527912a2672292c7611331148e3b289988a3b248c4d1451b924e268a28cc91f1345145e33289928a27222c4ce45119252268a286c9251345142649089a281d703ac4c740e981d2263a1ffc3ff134508be1178996846308c44cb42f185e2265a282c551131d12ce0d384b289eb15544c7447f8a96263a1c2c553131d0dfe2a6898e84db153c4c7426186fe0e144d641fb94a61d92021c043133211fc4c840a584da02945ae8b5f16aa2d4c0718261014a2d740718b5316aa2d7c2b0898f167e2d0c59681fb162202c45894261931a03fc4c78b3d16862cb40fd81c99622145458940a589ea098459f8b3d0392098459e850509ea02940fd8b2f162a097c26e81fd0496080c2788249154e270c554450584c22cf427a898d16522cb405281fa83932c9c59681c903f5029658880a51625008669e80211a7d065e0cb89908a070a94153818885db1c7417644ff904e294c416444397ae189c5ec435f86be26721b1c8550e721dda019c32d031100260048433088500ae019802b06c503be077898e88d3069439d848d08d1088e30f822289e313c455d426184c22d1a012c0251bf913ee0128dfa89eb09845a441fd83fa2b9a26ec4dd15ed13ce4cd870310861f4a268c76313310f464d083bf040e0c841d9436b9a7a201c69f4039907a00e4414873f03390b5631881c70346099e00281a084c7317c0f08c5c84bb30cc6088c1884af33ac3c28cec8457255c4aa899f05120dc2103c8f907a2267a0ffc2db09a2068a0f8c931125e26ba0f5c8030ffe26ba0f4c4710ec107864cb8257132907764cb823b08c907664cb823b0456075e0ec81d70311026e4cc809b01721d7a070c307100e266a06fc36b133d02ce0d28468811733ac16a8cec8017078427981dd03d207e45c281f104c60974005808b03d607fc5b28b5316ce2c4410380df16262c445aa8b5315c62b94059851d1319037e5758aff01c22c4c5888b5516a62bcc57a80df0a7a263a070cb0d15f62c2c5908b3501c22d2a12ec25d1636099c0718b3084c7099c0718263166a2d340058b6689e7077c5d741e197862f042798bb103c22eca279c1f9170209fc147826f83be2eb20fcc26f09e609845a681f904c62cda279cb6304c22d1c59e8b3f16c22d544ed8b5284c307e45998b31040e07ee0f28b1683f3079412e8b1c83cb098427984f503f207ec27881e489eb07f457444f389ba2be2278cab709222ae2277cc6b000e31b2276cca5000a329a275ccb30e8a32d2274cd6d10a235aa209c999082626746e788e51b99104e6e6829f1b9d00960128df9094237da012c99d004a37e42098df6804b00944d144e79c32071470d42659c420024711426384ba2c8413284dd03d62bf212ec26309ce07f412e44e789ba2bea0fecae313262b940fe80811319077e0ef899689cb325c38f8c9889c7008c0ce8741104d13864c9893509bf166c33244dd95e6022457a44db96a62d542bd85750345136623985dc89af169430c4169933a05a40a9888a89a31bf43b444cd93321d8c3b4847702a6068a265c9930b36264c49a86cb0cd513263358992898f166c33543919b620e446d944b58f12068a258c785133112be4c780cd023e1532256c4a90ce60f72255c7d1133512a633b867b05b5129e6118c250cfe264a209c41309422672201c4031345128e2eb899082cb05944cb44a1928e264a24fc98f0a9e0f4c24ec55b0345126e38e87fa893314dc4c641f5827e07d2237c37906f60682227c0a7015206221f4c341067e06221f3c3bb078626b21edc7930f32068a1eac99b0e0620dc3d3893307810f4e4c7854f0192152a1e0c7d313350e76208832908110dce446899c869b36c445f8db2853f0f044d0412f825e0d62116c9a1076627e41d6420f9092214c4d7412b853e0eb2079cc23041e3092072c57d0afe26ba01ec63d0c7626ba011c7c10699004601189a30022268421a899680771cf40ce40398f7e1cf4414402d89fa1f0441440259bee37e422789391335008e4d080110072265c21d8999131a20f41fb4021902e20440d1401f907a0e72008c03b1322266401c898d005a00f40018023004a007c01081a5002203cc078812b13460f9c1f480e5131a0f6c4c9412b825626520c2cbdd17e504ae01c803d0042007c016801101e603c4012898d133220f4011803b13220f4c1ea8003034a123c0c28373074e265c11682510dbe11bc30f812b0b2e18544ce88ff07550616010801f005a004407980f10006069442b8184873f1fec51187f481e303c44c740f3802200ec4c8899900722634016803d0046009400f8021073e268c1f383e9074e03cc2ca899281e726544cc899113460f9c4c683e9107a11bc0798996892f268419983cd080112563ed899a892723ec1d544818e3a23dc1b0447b879e1002237c999131a1ce427b87630a66) (q (ReplayFast.packedGroup 6 0x1412340c99b0e0625141e0466b8cd6268233fc4d5096519be4c6884108f2263426286c70a6119b64d0816d080119ae0b683d7080119a64cb8239049a08ba20cc9490832266a175c99b09860baa333c0b9016a14ca068c51701a21322332c98d0ab212fc1634661933a18f432644f39336251427944b5896a19e433e8660896b19d433e867f0cf212d44d746618f1a068a315c98d0082045406b419f882218aa0ccc991033227740cf447b82b611ea08cc207079a1dba08bc119022e26b232fc11f024216aa32dc471016519564cd84bd128a0baa328c0cb023a1412175c99b0e060baa327c1a305b61c443bc464d933a149c29f86ff0b32068a323c53f02f20dca322c86710d20672321c6f90b4507fe0ff89988c831064208850c8247072c091463d917622f40d1463b865e0c84199899d0c6b24d428441f783ee2632315c4190a1100ce1958032894309e413a41b1827a152a0d6c1ad0362068220cc4a108322672189c3131086266a314c86d10de067230ec86d0c371c542d14619907e2662309c70513310bae4cd88370781071641d81c50d920baa305c98d01ba271c06b460380fe0362149cd871ac60a4a2fecd411aa513962728d328bf3346469945cb9a3234b22e0ccf11a0d16f61258cda8b77331c66d44eb998e3382148c29109d516e66148c3c8b6f0fbc60a45b5980230522d9cc0118350a061408bf283bf077c5e7459f976e2f3a277c1df179113b65db8bc889cb13942e08d1a89cb09cc2de8d0884e7098c2778cf284c7092c2768cdc84971394125827304c6323a272c4e51991092e273824b0b763152273c4130b7230fa209c4130b6e30aa209c3ef0b6a305a1f7c3ef0b66300a1f7c2810b3e2fd2140c27105022f7a138c1df04e22f2a100c1a700260a6c10041df84d2077c5dc43318662268216ac62d037e0b521b3c7bb0972069c32584d506cd07960f285ca840707945a1820309ce2d6a134c1e504d2104c5a2402587de0092278c4f10049171e1f785c68bef13c42e345f39b5a36fa2f7cdaf1b7917b66d68dbc8bd736346cf45e99b1a36722f3cd5b052d179669c8d4e8bc734ec6a645e19a7235322eecd0f1a4d176e6738cfc8bb333a467e45d799d233fa2eac28d19a5085e62482168ba7312c10b45d1984230d22e7cbfb1819002e0058bea8b9b002c5f445cb968609a20f2c5cb03ca2c622e5cb15165d09967088264851f383c132427f9c223852137ce0f1c2902960528bd2849302945e8400b814a002c5ea41f984922eea052c5cb04de0a3c13f80a503f22e0a2e5c249177d17261248bbc84cb384c132443f9c0a10fa012cdf50049171e6f9802489f737c427d45c59bde13ea1f7cdcb07dd13c66e483ee89d3371427844dd9b86137214bcd69052d0a566b3829488b7359422d84e91ae1116e22d8d7c8b8334142deccef09df3364276c4e519890a3664a828c850b324c1424277992209da275cc8d04e5139613184eb09da322c2728c9a89db13b465444eb89d632da10bcc5b042d09ae62c826a84bf315c12f429198a6092a131c5bb052213bc628826318c113be2778c6e8b7730ec2dccc270b6f304c2dacbff0b672fc42cfcbdb05032f1c138c1df176909a65ac820283bf139c0ef828104e22dec5ab826883bf077c5d344e79682104e58a8b2a83fb2aa40fe4299954e07f2132c29904ca139c70f426584ca389a14cc2990826139c70e441384ca38921f7c3ef1bbe104c6ea43ef87de37a2278c4f11bba104c6e944f187de379a26ec4dd1bb6104c6e844dd87de379214bc29709d235d214bc45b1b010a5614a84e91ae50a5622d8d7e85270a4c2748d6e8527116c6bd428d851a0a4c2728ca2852713b4658428d89d632fa142c285051a1394650428d89da32ba142c4eb197909de13b828509ca327a142c4ed195909de2758cba84e709cc13b84e5193909de2768caa84e713ac65c4217842e09cc1318c6884e713bc63b426b852e09ac1318c6684d713bc63a425f852a097c1318c6484bf13bc639424b8526092c1318c62849713bc638424984920a340528b7f04ed09260ef8baa8407080c142827304d62df2101c1df175107f612f84dd03fa092c101824909e10ce62cf8992865f0ce44cf832f10d62672211cdd7040e37620b5c4210846126c4cf4123835205ac09e812289b300043a087170de5135e4cb816303b9118e30f84d6864f06a419381290245027e4c8862309b101de0d3809f010e01da22ac1a908c504be4ce837b025d10f6000843c863325544cf8957063226521a3c321068d08861108990856f268c49a886d12410ab60d482ac83f70adc4d1417d82f226640be81fb08a916c631681bf16aa2d4c2b3856105aa043c4c640f1905228b441840ed81da03c2061c0c3131d0d661ac899c88af21d422b409d835e0272202c40513450ff61fe89a2880f101c4d1436986d2267a2d7c669132516b633389928b57001c37145a98bba264217ac2f51335168e00086f28b1706f44814587911e26722c2c8ab133d160e459899e8b0322b44cf41c18382257a2bfc8a9133d155e458899e8883071422040d981b22632298c531131914be297898c8a6714cc4c645558fb2266a2a9c7d513350ba642982e884eb000413a45518fae266a252c003094906e60dc88628a9f1da44cc454d8ece26621a9c3531339152e0d4812285ef) (ReplayFast.packedGroup 6 0x212c3a184e28faf212c240464390da1cf432147d584b62652113c8f7044d126e425849a8da326740ce86290da11f4e0ce82dd0e321cf42d1433990ca2554495419b9322066c098c131067226723e8ccd719ea33dc12b8cc30b7505ee4c780ef01da0214028846e816b153c05a817b03451f3e285867e8f9b268c36f87b30a19071e0e88994808b035402280d6837f2f5c5ec81bf038e068224ec55909391a8e247826c8c2b03ec07e89ac82b3268c20881588bcf10ec21a85088b93038c1348763167913c647887810dd50a6614c86a289bb0a6427844238c2a179a149c4230c2a0a4a22dc29909b90a4630a845a8427084c2e4424b8d420a420fec2130d4207f41258ce084ef1a8413b4413842607f42098c42850b1a8414245d58d421752124c213049107e610981f883bf07f410981de814b084c052426384261a840fe82628b7b07f410986a10b7916de10981fd0b6d09ce0fe82130d4209cc68344ef83fa084c27744e7842607f427347cb83fa084c2098c3c8503084c0fe828084e3084c0fe827084d3084c0fe826881c7084c0fe80e287df084c0fe83ef1835173e00585ce89cb084c35081fd09c917de14c85f6804b0a6401245c78532171a274c29909d117ae21185ea8bd3108c2f442958c2a0a5214bc6151aba0a5a3e3c4231b11184e2118d8a84fb184c13e899a8f4b04fc2a543c1933606743d286f707811f160b9817503111f0e1d889e707691ef612e8bfd1809127e4c780750906127a33cc67d0cf2068a3d7c0db138203623d5c7170ddd154e2a98a450aa11e963d687af03391cb6499872c82df26841eb816f08011d1e41c8746810302044c9456196aa15845a947a390ca18f429f47a1887620b22e6c6290b9a06723ccc99702da094411847958d8e14a23c9cdb10eca36ca3c7c99704a6028c117478d83fa084c138844303091e2e1d68a05075d1e264cb823b02c608ca3bac99503a21cee12882328e43337c6608cca8dcf1cdc39d819c8dc322fc1c6899e8b9b267449986fb06e5002e10985cd0dc22f1436d86e700151b86124800a8db706d45d844239342360c1978d8484272ddc2118b7716f21b6c10989928db704c44c84423933a0ce45bc4299884626820fec99903fa1c844c6847d05311a86350899b0dc2266230acd611abe185436d89988c2b18544c646e783f202922aac5551335196e4cb80a304b21b9a1dbc163079a0eda244c50f0912196a3b8c44317651da61e683688ecf090435d8516809b013400880368ecb236c46c81a28e1b186407846f58dea1c342d1476396aa03fc5a94761931a0dec1bc846f05520044305405580aa21544c7475f933a1664368c6f906e5023605e808d03390bd6285850f033903164cd86d1133102fe06280bf05e91d7602b875c82ef05dc0a987fa8ebb00fc01b46898c3220ba282c505012e11fa2adc98d0ab611d4344855f943a14ca2aec55d0abe26ba344c68913191d1e26283c0853f239414f46cd9322238c2cd83a6853f0a7c4ce46c58d8a1b341ee417189a205c429241378a2e04dc2d7469593261b1c34a4615908a26622b2c61f0b4a18522b1c5650ac626ba39ac9970476058c1ae47339342058c1df83ac8d93266416d86c88e630efc4ce472f93320b6c0d186ff0a9d1cb6432851c8d831b042a7472b840e1dca374c9990f061ba2169c2d303411ca621084088443264430f85950442285c2d44727877226b2359c99704a21aca392c61f034503363f886af0ff603340d147239b7236ec2288da11b4d080e20b844083cb264c2d68a310b5d038e0f280e304051aee11d86bb13251c8614c804303f91c466658cde8c732f5c31c8bd882af26440ab87108e3736c446d8db2836b2f5c0da8bd88e2326440d081ad00820662385c1a50311037e4cf80df13ee0dba09dc9931322090408a8595027614d2384c9910b2a18e429a4707900a134c3fb47059b2a369a380cbd70c622f62379c25906b91bc64c985950d86132208dc49502360f02377c6f70b451bb60e581cd0311093e127835c8dd71dcc52587748dd3266423b88eb0a451b9e4cb823b02ae0d72372cd151a391b8e5eb862d17b11b86643827d19111b7e4aa8427133d1b6e6af83131ac11a86643861319110dde1bb86a08db31fec06687f08daf308c33c8c248da708fc11c89ac8b1316242a346d18dfa153c0bd84948d93068c0ff86fd0d83285c2a646bf891e263a35ec599117a144a35dc59b1321131e11d89910482131c4c941159326090411d84c90b2a2642087cb5516a6043c08a81a0827304e426446b9931e096407446b79a6a352235ac99704b21ace0b682288d630f341da428b851609d2357c70f0ff605ec3bc46ad84a60fd2355c2db03461aa638787788d4f36a46dc46a581c20682351c5f709d210fc2e2826f074a0a3a350c37513591a7e129898e8d3b16fc2e1819c899b301460c444d93321e0c03880730896121c3b989a111fe11341da8163132223ac266452389a22914291469b8e9a112a34cc48f09011a5e26187dc8d2b165428b46938562068c38787fa8ccf26344cc847509a2199c05c8a1d09311a4625c84b28d1f265c11489e3045d1a3627a8a2304d91a2e38180b58a4a02d42a741ed93360acc15884c303d91a2623a855b0931155615881a30dfa1552343c9a102c61a164d083bf04591a0e4c7855909a6)))) (q (q (ReplayFast.packedGroup 6 0x135c4c8869d132e0fdc48a890f1232130c0b3859b026216541a986e90d91059e0b388b1089a2294349898f0c3e1e3a0b3c99b097a1a741508997106e26840b386af0c4611dc18e88830cae263c15685508d5f266c25e869d098607b430f82210cba1abc30f869d08ae16940ce854908e222f44668539053e0d6a357c99f0ed20f340a183710a921d941be899c8aa3213c45241679342059c0b18733133e0eb44ce829f0d5d0f5617a882285a736c46d988cd0fb5022e6758ced01160b4a0b3c9a102ce279424b429d85ae26641f9805f00c60f544ce829d0e66265a14ec99905ae0f54159899b106e0fac1f283fb07e61edc029805d00be018c000899110961ce41fb8907121e154414e8805074622cc09883530dd21d1c34948b3933220dc4258739132e228c28a83f7122a24644c889a111620bd44c7878f02ca1ab44ca478f8f1e2662458c5bf0b12151c22686c8914b0bd40ce873f105d1e3e4c8878f048e14d62d48a170a691e3e3c7899491070c74123878f13291d1e2ca8992855b26841568539133e0a7c0b342b385662632098c1311325155603a807d0aa9151e15688a50a8d1abe432835e85670b5c4cd8999106e0fcc3db805f00c60fdc48389970e8e1edc4cc82d7133620dc45185010002212c39c846b033a265c1fb8915121e246448389a107d60fcc02e805f00c61a742c488830286169c3b48369089a081c35782b291070c6c4c947479322220c3a38992915f20dc45148ad8e0e1a4a312c5a706a10ace159899a856b188431282b4915700140d147e387161f8a260c7250a5e1454123822e8567130415948a9848e145a3b4c769133d22964cf81430ed11f964cf81410fc9228e425845e91430214077489f8c92192c0ce43db99d60f6c676469f8d3e1a3a2bbc50f110d11762b8857708b9184e62782471899029630980a5113a2f32052c0a517c922765eb8bd913d62f123edcdb10fb636ca358c993126a145a2b6c99d0b361c0c2898a6106e5159e2b3856d0345059e19986b08143059c0504587933a161c523853e913712ec2594885932624dc36386491109202e0f082530d7e185a230c99708c20d72356c6ad132d0bce3dc82f2888b202c22247fb8562068c38987fa910f1ecc427882690ef265c23289d5046117462e88c1118391cee4ce893506e51b3e4c9893501a114ce29980cf0a611a860e7878e8bd7265c0b6873a8bd3263c59e81c901c50a5e14b85ea84ef0a5c2f4425f84be09da124c24917c9184e0528be68bd7184c2f5428d8c26366a142c2850d420a3466a46cb850a334230ec285199d0a566ac829489f302c427c898e884f109c4ca4515816214544c742478c3a264c3678247131918764c886cb1325052e0a5861c8b4301cc2d047a38f4626722e6c5cd133904ee11d813a8f9f1e6c25e87ce8f9b2104443475d867e21da21ec8730e2610f235dc4210f9912262e18488848308ec12086bb0a69127e039849e814302843ae47ab8e6e1eaa294c23b04821aec294447b88f62682100c7b90c390036006820091331ed43e746438f7e190a234c47108d11f6e1cd87da905b20b44cb45538aa6266a3e1c7c31341148e29189988b3f084c2cf46038c06263244ac5e71341224e286889188762682447c9550a21223649b850c866f0cd419b81889117268c21a83fe910f1314443488988ea1532443c703128a1f72442c58f0a2d220e399899d10ff1c0c4cc48458e8a2114417472d93461e7c4aa872c90ef268c197833510ed13864c984c50d8e138243bc99f0a0f255416f40ab905e0d7428380ab131921c66ab82948b43267431e85990b0d16262d0858890d7073c3944863815a02bc0c44423884617a2430c6330b15217e1a6899e836b09c41408185036a2f12186c30d06d6266a077c98f01de271417747c79a8a0a463e38d550521216e4688db28e4b26341638a1309310e8e311872480ab216402a884f07450c3669e830d1a7d040e00d801916aa2d4c0878103131a15844c7485388a211744cf42c5858a335a258cceb096233b2428c257133117f667589fb19d90a4e2fe829280771cfc01d477390aa123c3b946a990961aa221cc439132d11fe4c7885508fd1ebe07f85751319106620c89928f2b263c12980ee8b931ebc4c6411386ee0434089846e808f30646164045932211e43ca403f931a2ca42e440358c3221144cd898d008a01fc01f87af008e0be402f80350311212642a898e908f0894514834e908b20dc4cc4843906228a441347478e8e266a079c0f3040a26b2032c36900ca0dba41fc99d0b2e0dca130c7b10f6a067207dc0fb01fa09841544727877a1c9a416c23113a208a20e8c1cf03a21462411c7b3109e13fa1efc3df131d0e5e4c686c7072d207642c87b309fd206e057803688db06242278036816712342e1846d016511a62e18468872f263441e84790a650e466d88db307220e5a2cecc230cf23092098c1310b3a26423edc37d0732267c0d088cb0fb520263098d98900f04fc06f44c18982068a3f2c99f079e0da23f0c99f079e0dba1c5c38b117e267a075c0e9139e03aa2c0c0890fe10bf642587f084fb09f44cc42f793360bf44e382f683ef1f844ce40ed933e160c51b858080a301440764081810207da3f1c765000606823f0c5871466149a3efc9370a2d1f6e00181a28fb31c642d144e3844a) (q (ReplayFast.packedGroup 6 0x220c4d1445981061552223c99900c60efc22c84468d431a844cb480b865e10ec1d945a180f216822c4c251101512b6256899a85970b2c4cf41558b7e162209fc13f02aa1e92125c8c5049501464c780f900a109b6241826c85e32d545a982f1021d229e4538db292830ac40b547cb8f96092a1ccc3991b6105e66088178893f34a46984413931e01d424f425f8826097a49fc4fd0a02067233ac783090e1dea253cc23184a129c33a491f8bc234d42118d4910e236844cf899d1b1e0d3414c48ff85621f320c2c1850b65160e03c85828d1f265c12981cf0d1d23165fe87ca8c5b13541ef459999ee23fa0a3c9930b32144c0a385ac8bd3072c3d2435b8bd200fc32d8b26800b061400288c5037d04165aa810516a50d565aa8b53123e043a0aac1310a7d04a64ce835b13ba0d52084c1550251041e5a98107021116e62dc824a85e300142b341d7932e20b417880a903ad12d661184b5184908266118c25041218b249dc25b01d124e66088c2d053a24e42ce420d984630942ce820d0412099a3c3c28d1b5116e627d85b8853f33ac676829f0f0d24e63808184918323042ae41dd932e113c0ee47d191fe17f43e8492999be2482088c1110225249e622826a871736c41c58db2924b2f8447c415d82ba04fa491c2d517b1248667a88fe923f06cc2b3491d843a18f248dc4ed0309244641b80f087330e646d9490b830a301a27dc1850b690e9627d83a49213333466f49078522332c6a28cdf120b34c4481ccf511fe3472480cbd717b206fc0d7851091e7001426d48e99a621f1a473cc4104bd1a9e0c28c071831042608489ac89cf139c12542998bda2024353829887330e641cd81a091931c0c499811a918736c44798db28953187c2cb8538809312a402445c18b7617022c1c0710562134c0184553900a154a075c0eb131d137e4c9894509bd0f8e61183e3184904b60968582915b215c456439f8e260e7a33ac675135d16a64c8861f0b2a16a2392c99f0b4a233416544739322188c23984a283f707ec4cf46fb89ee1ab44c74617978a13bc30b461b8df6186a256c4c509591b7e21185ec8c5b0f8c0d04617830a1dc405845118c5a18c40d144f58dbe1084288449f893a127c2418a2309e902de6118c2c812f025c05b8616832f1c9424c847d032d00de46189968023004401b48c3846e093411845bd8b7a1702453c8c3119226ba3c3c78703451e363cd884b105d093e4cb8237049d17162e283a4881720e43cd81b0836b268c205841b080906c627b884f105d02e605c81b08163239c05881b48c27239c058878c853323a414c45c1914e17020fec8e70162184c0fe44138162239c20945dd914e17721ecc8a707b1077e05881de8b7b02c447385bc8b6f02c447385b689df02c427744e78162239c27347cb8162239c3e542818162239c1404271816209c2071c0b101c50616473818487df239c05883ee8b9f239c2e7400b91ce002c5fd8c0e89cb229c47380b10c26139221fc8e9087d0e9647483a491ff229c68548fb91ce2fe247cc8e717ed1a064538d0c895b210434042e590ae122c3b74049895a0b941ee4037809200da203c9a3080e27bc1ff48f5933e169445e82ca84e7091c230426391ce229c05882630b8223ac13948f3871606bc3b248ed800e26b22abc5930e7504d63818556824b04d4092854a911b268c3d3888c91d717f466b48e991d2267c6ff895b1c0123a66ff84271c01229e68087b71a05097660f825c81bf050c21388a701bd067e20889a30832067c532850c8273051c09c43e3841a26520d8c51707c616ba094c1290361239e5f681c717dd1ef66088c1d0f790c4e189899891cb20246d448e18e821d0c0ce48df8b72092a46ec99704a6218c34740b38a021d0c05948cb9846082461248c5841a2ff46128c05008d08d612981630476028c21a8234917f071c4cb843b07c922ce058898f167e1d8c13847f38fea296c3f943af80c60eba134c19d04c2168a0e4c0b1131e2cf42b08270807f02c4134803e81632c4458981c90162263a0bccc0718320a720a9c15302f203b20e3c1c7132d22c624788570ef5221630e8ce28957266c42084c50955220e208832902b227bc20347e38f6e0562134c26901c6158459f47db93420ca421a86868aaf266c41b849489131cfc24442cb8596293c2ab4791931a03e4020478f84be30b462047478986068a193c7470a3104fe09f832684bf184c12f424b8c26092a135c61304d5174e30985d2842f184c10b42638c26098a2dec6130b7909ce30982728e8f2904288472b810212cc32589928dc31ce44cc46d7879a1caa364c5af0a2e14bc04b83e28d73264c26288848d5f265c1288228881f103c2204693932e10d41f24041931a010430546798b0e191c0a381a28caf26841908585877e0ec22bfc99900c60efc0b88479132114c64158a5f105d039e42a80e6889b263442084790a610fee4d189370f3e14721f9c98f00b61ae20ffc99905b607fc23b852287170e2c37081a0865f0cbc4d043eb8cf2264a1f2c9970f32274435942b397ae18fc5ec42ad8dae264a14fcceb0f2233b214ecc2f17fa16d20b3c6e10fc502f63a1848d0edd018e14f899880bb267c2bf8a610b09014e3db82d700a6017402f806300020fcc1fd83e507d60acc14e89931332266c41b88a3017a268442587390a2a) (ReplayFast.packedGroup 6 0x1dec3a6875305b611a44d0871d12aa22240938687064204b41a3446988d2264246dc29109e6351a140c281132522d64cb86ed07c9049e4ce88bd116a049c2a24889865e2194343899c90cf219c4c741198e3a1dbc4aa811908d216944c8822700ba0cbc342899c90cf2564269811f0709200e4be899c8807145411943ff93460ffc2014617904e210c41885150c3212da094c99d034211bc09445c988ba229a0b7c9a1054e05ba12dc25b00b606aa267c99d077e04ba25bc98d055217240d044b3896e133c2594613807e185a058c61301622642213c42712b6267a3ecc07d00f21d8c2b3898e8b2f165c46d88968b0302242c04281926a21944bb424984922f5c05281f917662ec44f48bd8807b00f44c84179850205e234dc2810d351af6036894a828f051c4ce453f8a7e2672187c30f1341161643387d88a3722244cc4509879e258a24ac5851341103e188840e87fb1af44ce433d892a266a09ac1351335074e19e81d30f490bee4d182fb07f909164d1851b14ba142203bc2d900ed080e12282028f5b200c4cd47ab8f5a1eaa050c2a70141044e0898d3c806f265c0e78036911f223c4d14691802e00540df4369803a00640df42c78f821a420cbc2c7048e065a030c05900c20da2328c9970dda1aca061c651018615b24c1c4c3133d260647b83d1133d23be4d0840113ca0ed22c6c58d0b0d19864ce8865126a198206ec0dd13310a5614a8d451a8e0dac68a85ca8b1723bc2c5494790ca223a40ac17703451a960d980208c2f185c40a4371928e268a1b6c99f06e227841b6463f8f06129213dc63f094504a613d8128822734fc18686a4822303840df410b82260444085846e8c0726442c7804481ef03dc301497f933a166c49a864692fb24d428e407780f601da4bdc84b12aa1c743d986d88a7f166c49a853e89bf137c4c943ad80c60eb2203c419126a101a48dc8590f66210a1e0c993133624dc4c6866f098a1ae428084fd07810fe619f834107f2077240acbc513222ec4221891a892f140c24b480d901a20544d74807933e1084403455180d6019c03485508fb31be43ec49798912115c0ce455b931a20f42ad4977838e073c16f48b191ee22c2499c36b1a291e764cf88f700b91a6e0bc88e68a4b266c4cc8837133a24cc47181350f3a14922c0c84b07410bbe2c082ee8b471ce442583f70e2a1a6c2d149759a8e0a423efc7df132525ce2cd873a89b30b740ce802309b1172603f85c892e310d44cb47d38f661f4a0c4c50303110ce649a862912550c3e1eb8584827324d43d9833881a3034409c81a284070c4410141ff93321ce40ff40d3931a01fc187810d01a505e601f8213179a24940bc461b8dce186a23dc47b133d25b64d0833508f522263c1888892d730443e548a7914e36c24acc85709a61ff249dc98f010e24ea40ec98f167e1d8c27747d593420c841e783b2835f33040d7465593361ea432a41bf837e110c4c845ad931e016c3ea881d04310f160e386af1329080e1e282028adb264c49a85ac83e307c44ac44bb8ada2672226c98d108211e42974393897611321c7c837007603c2027c38f07261852025c04f009606aa2aec8cf0ab925a61ec85e0835b056c0d681aa831302840c444df897a137a49ec1e90339200e3cd893d100604d22b7cb550ade2d4a4b2c6230a7120fe49b81ec8a4b266438189330a4a02d42388629107d1a2e3458998807b200c01e439f85620e7c0d1456d928a15b21afc8e30b360d7a2b6c99d11c615b23f0c99d11c61644437835e8713267c0a087e0855f096c157438387120e0c4d6403d8ffe0ac423b803c836f06dc4d6496382b6195a0f4c9990e7e07a24afc6270a6925763cd86968b0b056c2c24959838226ba4abc03b0169254603183b4929f018c1d846c18d82266231bc63703d524766e084e8807b00f4251485b90b636c245cc4d50fe122de45b88b91239011e602804711cd252e16e87d892931c7c3f848a1931e03dc45047ab90e61eaa4a3c50d14ca1422491cc2d04d522ce30e8922833700fc0cd4207840e2682454c98d165222ca255ca57095521fe67c85dc8feb095c661419b8b3e24920ccc199033622a2292c87f0a491afe194868487b7028c39a41af99ae095c2e0408b811606bc1ed427f8d7e11fa137c0a304dd099613f82648d331fdc52587f48aa720e437d878c820f041c5aa44c390ae1a6212fcc1104bd0f4e24783d2892b130c2a9411b823602d424a441380e6104a4a1cd450529247e3658ce29093047c1ef41d5813609b203bc1d500ed103e122840e8d2f201434b46ab85b61aac24386ea81cb2d540728b52851f0f64464891e84df1454424882e816f09bc1474005800a02da2b3cb550ace2d4a1ffca0707fd24e607184ec9247338c47dccf9119113ce69485ca822f2d5408b8b5281bb33042e940d781ba035c305808109e51a0669b8d4883872f5c0e18bd88ba713ac12b8920853b20143fc40059822265449c8005053914464918bd6829f2f5c2888bd88297053c3dc814a850b174c1424217842e0a122eac5d30ba910fe10b85d484ff10fc13f426f887e09ba2eec6810bb923e63408d2291931a046904249849223ea052c0a511f509ae623826a918b2f8c47c4197832e2632441c32f045912a625489908f3b23244cd461b8f3a186a37dc5150df508d60e782348aab))) (q (ReplayFast.packedGroup 6 0x30bc47342498492302245dc2491815002e124800a814b02946044875814a302a2d9c0a5001502c605885b28b6b02c42da459f8162301a01fc03f0b3d084e01f821281c7038c2cf47b191c61ec2434c0791179024604889a2806700cc4d041f783ee161a24bc06f11750466037811884bf125c4d0417982f2097a2d3c8750b4d1636434858c8d7f1afc4d048c3928e268a259c50b09650cee19d899881ef03dc4c6440592aa1012049c0931339089e113899e8807071c20143db87b6265a251c06b09450c9e19389a2893312644c646ef909e1bba284c50913410c5e03983169067213c130883287df263c59f876307dd1ec62cd863d0e06251444b45858e7a1ec42c248bd874616542ef4743979a099c49246918ba21a421adc23b1295085e1ad8c390e86302c10b87bd124d228649382168d2323cc10b43e381c6084a133c3e30d220acc13347eb814a1d0e0058c0b0ba114d64cf8321050d06be0d78998862714d44c840d9931a0c4c06c45a78b4e089a177c0c1033903362d287430199086610c885905dd1f464c7805b12751f2e16d86c08edf1c9c1d945ab8d8616aa35ec98f0146094c45046618f8a20b2251c06f07e21af21a9c4a30262018c1a9447b88f6268a30ac8df0f960ab615686148b43267449a88650cc2068c52385a08e871d0c3b746858e721aaa318cbd717b21a4431888c28b771f4449045998a2a08a22c8c9210b3223ac2dd43ff926a0ffa0fbc99d0b2207dc37c819c85c30b6c17088f7090e193a2c6c8bd0b19117e42a845e86b7029412481f904262f141ad8bb0806700cc342455f8c5a263a24cc55f093115163f5854492b7091c1174959884e255417d43eb816e10ec132431781060faa004c253079a0c5c212800888f70ccc37341f5932a10840fa412b82b60cbc09583bf133a219423d494b82c61182494c17f04b523f65e2844311a923ce3de89268c4b267c31284d88f830f1c1e589ac805b20f401644b38f8212ca309c6130b69155e2ab899c91db1c6413446a58d4a044a05ec71d11ee02f231bc6371a790bf638e82fc850f267c143837906d917666088c188baf175c2ec88eb19c51a8e351898e9177215438b88e10edd149e4d083d7075913b601f84ec8a37267437f88bb0a4d001600288e68937146c3c1847509350b96172899691ab2f3449245278a4e267235dc9350d7604e44cf40cb819604741ef48cf864621aa465c24d04aa26b245ccb3f01ce2ca242ec48f10ba23f41b048b18692074a452cc1d1861219e46788d5135d1b7636a86dd135d20a64cb899f1346268421a8333105220ac4ca484999ae095c494482b9346073c373482993362664319c5150f3622ba317cbd717b218bc31989ae851f2664660861d051d14ee41c84c50a750a3e6c78cd704ae338c2ed828e8fe3030c136c98f0c7a22dc13647e9909200c23f1cd3d1a7e0c0c476880c8ea720f4451474381321de2372c36b0dc91bbe3da88b88dcf268c21082fa8d1b34f41818d3e8c23184430482ca8a8b1fa407645278a4e28d42a2467f9056296c414467d8d1a263a147ccf9051d18de4068d3e8c2b232c17842679196099c2ce433b90820cea2d4c20707650116471859b008915de0ac899a8a9b102c41e899b0fc606c2271c1030c7223cc0df41bb837626b2257c7bb0cfd024616e8090870f12e444c4197832e2662184c3090c6d0e06471851281f703ec1c083870c290b565ec8bd7184630941f1867d05a9126e52384d088830f8c220412f825e0a0400d84b683f723dc0fd89a0891b26840b189808917263c24784ae889b263433786c7098a28942264469932211e436644418b3a265400188cb03410aae2418623055510c642b871d0db21fc416d84d50dce22c2202c9a3084e10140e78994875b26842818400868f268c20f89a30862073c20242e5839e265211fc23f08810b36010800302250b2603182070765091612289a28507018c11642458c5224d41224281825e04a2049c8e3012508562688a470a9904ce1df87d4825b215c22540d581020352093c3331346227c31d41198dce1bba027c04f1331024e4b9899c812325544478a410a31023e166812c809f26544d081270f660b244c6804f11ee265c12980a30e861c74425806700d21e244c884710122279c21d823309c620c4123808f01261dec3a9813312f60b6a048c7b30592263409389970146013c1298789132211c44c988f70e861c74425882d045e0594123848d0b521dec4bd82da809f049c4cb82530f661604164898d01461d0c4aa81a500ce01a40e386ed039e0a044c9899d1342024421d842d086615dc271888d011e266c47b82790e3a212c4aa87b30ef61dbc3c280ef12f6126c16d81b305520a0c0274091932e268409382530e861c7442580a307b6264447b82e511ee049c4cb825313420f6c05181a5039a2554140899d00661ecc2c087430e3a212c12382150232091c4c88471132e26840d286ed0f661d0c38e884b054a1de43b78091011e228c3a9813312f60b6a08cc3ab075a0d1c4c88471134204cc049809102310d1e1a3897b05b50d1e3bd87790922122c09642e588c205940b6848d0ef6118c4bd82da809f038402782a2859320f428088a2825b0b2407441278e861c7442589550f6601ac0338069131e15dc17a88a5091625bc43388f7131e122c4cb871d05ca) (q (ReplayFast.packedGroup 6 0x36c46d980b70736185c2e248879a3a21c469885d08d5f265c0e586ae8b730bd4443434186ee0b041b6433f888216e20ecc33f0682265c22781d8816302c43c746db8db600fa3a1cc1110261d0c4524975913e04e2349c9a1132a265c0e7869292bf13dc3a9489b91ca0d3444d48278a16209a182c7c7035e17e217fc2ff060a26b2369cd3d1a7e0c0c18586d2913717b44d547099b22226a2e5cd1513361f1c4ba8d3d1a7e0c342e5830712fa06ba30bc2cd13490a060d08281027b106403240198032006c30b4123824604f4098895f04b509ee384827a8db71b6c46a41bb8c9a09920dbc1bb000606da0efc0e30db6077a44dcd95113514de02185368533178435b8423053126ae42d8db9135602da2f7c5f30bdd0c264c8803d0b2a0c2418949ab89d219324d4c5c5016d226e6c8899d11361c8c274864d016e009601289a78be620242288da0934b1f1c2748d950e4526266ca889a924b335c2ed87f50c3909ee13d81a2836f34f469f811306160c0c0db48ed8d6e239e21188710bda23942f7c5f71b7202dc27485c4851b0a342f748b3851a36aa404c8090bdd226e4048daa90d334dc6a545e59a6a17922e8cd351a9516ce2d985d08017002c2e845f79bd617da2e3cdeb0b8d17166f585c490b737b42fb47b99bda171a326cded0b8901961b880648b4719344ce44e391da06720adc7b90b45020e041886882a31edc0a8413382b604ca24dc49b1331116e07184e28857116c4c942c789fa0b1a13dc27b132104660368118847f10b411f440f8856103a2bcc579131d14d629a898e809b0a9c02647a98f52226a3b4c769133d1e2e3c589a08163167c05845a78b4e267a2c6c58d133912ce32584b28b3f00fc2cf43c98e3e252a1b7c3c906dd186659f8bb101c6264459488a90c310ace159869a83bf077c49248578c7a239c0d1477787b2178a295c999198214aa2e4c0dd1a39117642b8360882f215c3bb43c9884e25241b643bd8b9215cc22e41ad80c60eca014c02903590c461dc83c9076504260e58108847f0ef420b8311047d212600585d117fa09222b1c85b134a08742b146399982266466b8257116507fe4cc883703fd14ae6658848881f0f0c20742b38c720acc295498796aa15ec5a948d790b626944d742ad855a09c2455cc190b3e0da448545bd8fea16f218bcc25062e308a032c99f1346143431d842700c9153e2a789988a5722ac0df40999982037427586ca812b026404a852a8ac736c46d9885b0f26235c2b1429990e237b414c436986d20bc240fcb2909da263427d86148a970ecc2a583ac8c13106c204405d8c12017205ac81f103202d2326c7650c9925be2c3864701a123fe3cd88fe925326445d886391311247e4d1895507f5239e37f8896830b06144c048c98b223472453cbcd12dd152e09e89290a950abe60882ae84d7242c135483f92421b2a24bc99b0f3e125a3d7c3950c811866133859f183109ae6088c190c3209aa26cc91f09b11d0669e830b1a7d099e3c782671301116e608845b13291c5e665871689c7242c271859e837734f469f86a506160c0c0dd42af92160aba39bc90b03091c8618381be8e2f23cc4c3445b97fa133422d461997fa13ea22dc98104ce1e3a147cded132a1ef42aa8927051d0e961d28dc108b516860398079010616822ecc105041916c630c883084031cdc10045798ce614d65e28b3d131a2c9c2b084ef0b6114be5fe8c050bb1117622e88530af2229a296c7b71145136639088c8855f30644c0415f933e0f3429a4013855e2652007c9a10026003c0af8032892f20fc4cd43819996239a113c381133907d627b8822829b020429680d8819b26343d784bf0a5d01be03187d480d733342754023932e01b447b8023131e123c24b4023804625c4000806b029a265421081cf04a626643d586f9133626741ce82d90f8a16040fa886307e901ae035806d00de1362011c71710e601ac03780230e8223dc4aa822710960332379c99701461bca44ec5b509f6040c28843ff88320ffa31ac635134508be4cb823313ce08ba100c6f9040116c64858bd917ae263c59e85b1113926966d888d71b65261643f89850bb9262e01f88fd1765262649c84fa8ce72f14339498791f623244c2c8eb19bd11961238464918b266401d833b033901360ba804c8a6313dc41e8530836320f40d8489d92161dc42cf447d88fa266201fc03f124a231444e84ec93032ff445e8c1109f509ee23b827a92fb237c0df84fa85230a441668d4492e7263c59e856109dd25be49286db01c5258e27d86db0b691da619a82890ed1252e4cf83cd06d90a76269829c928f1bbc322481390ea1ef2407c9a3086a20aa0e0c1c11026203c0d144698d8e11a249dc24708e21b3247cc4ed09f5153e38188370a9d1ff642587b50ff9209e42587b5104d1a16425868491430884170489b89fa226a348c99908f220f4268467b91ee1c743bd41ad879e06b230dc61b0339038e0718925118a227449c467387c62f3446288fd176624e2255c4ab1335066e4c88bb10886066a2e7c59f1216110c5d944ab8e06251425584ac841f173c34841b98b6621d42e887bd11410476339811d024219ec4d7820f0371077e1f181de919333ec46446cb99f623e22eeccfb0bb9175e36585d691e71b2c672461d8c3a175a473c61d19c909ae617826a917b) (ReplayFast.packedGroup 6 0x18a444f84fd058e072444941fb931a26644ce8469008a268c4ca87b3015a1d4a0e4c7ef0f4106564ca804513461ecc4c68999133a11a44cb8183015a1d4a0c1c9a30f6624d4448889500ce0c9c324864b113e00ec32187ed1085053e4d187b3131a20f44ce89350ab60d9c0fa81b10aa226844b089670e8a1cf4341803b113e058c2c982df0b0e25544a6899f079a0ebc2ab86470e92068c2ae8498815b265c27c84f70d3d02663e389330b7501760b88098808b26541f6805d121e245448b89970872264c4cc898d1342053c4c886c708f2060c194883d0852039c4c78253039213e437d82d102ca05d402280ad08220a6c394899f0b4e06520e4c98d107a228a0cac03b132211e44108501033a0d4c3e940ad931a20f40564183932626340a7899908d226720a7c99507da10e44cb89a102c6017448b8999131a20f437d88a2820f074c12f40998a660262056c3c11321026633381a280bb265c1f68439133226344d08995107a026402e815905b20b5c3e286fb0a5901764d0898d133220f44ca8c3919822c9c109805d176200fc43a85b3087e26444c986c707da10e44cd8d13039213143cd866f089a36446e084f90df62cfc35981651aa22f14110844309da34a4485836b08b2097426d89270d361874665871707b2178c35b842310e21c243e38d311a3a174c5fe896a8133264c4c6899900ba11a44ce405d9342265c1f68439133226340b1883d00ba1ce44ca86fb0aa615dc451405d9872330459382131342053c5fe8657087e02944cb816307da10e443b8237047a26344cc883d132626744ca868f0df6354405780ad07d237040e4847b05f6267c6948427083e106c04c899507da10e44cb814f0d1e02bc4d080ad07d226344cc8993133a072417d816308f6267c21386fb107a0b2c3eb852d03f61c7402e4099978a1efc60287bd124e0a3c6608b270426195c21f861d133a267c1a68d291b4237046c78247131a266441e822d05060eec0ca818307ce041c5d98bd70d1a13b40c28ccb11e6261404c829912d61c5c59f8d150ab619943cd89450e060ff41cf428f8e7214b42a9879d09363454010828e85970f5c2a541c993361e6c256414f931a26644d083ed0872263c0a787390a99053e4c98999131e263427b855b0ac22cf44d08c3907da10e46608b27042626746c784ab1a52265423d899f03922f143df853512e621d412e8c110372249c60c861d1b8235440028ccb068623cc4c280991a2a1e6c25d85830f9a20045d9814e839326841f68439133226744c689930956265423d899f131e130c4cc899307da26844c78995087226744c684ab08f6370461c8cc1164e084c59e856103be21d42d9843f132e1e645fe87bd124e18742758d291b1e13dc2ad816307ae3544165880b0e7206542058bb31a2a07240588342859726744d083ed087226644c68993095611ec4cf898f09ee156c41e8799048e199431e884f0c2218fc0d88545085e183c30382ca8687267c1a68da11982332c47989850e2e0a643ce8020832f263442984bf032d0b5646f82d50495065e4c68db1077a0d0c1a281968163061422182d5176602c21f6c999131a0fb441e8739069d01be0b6806e9183237c44dc1af0b751e7647b871d11ea169419789590f390fb64cc898d132e0fb439c884b10861e6c3db899b08222684194888a8aef1edc2bb43ed932626644c6899d08d2265c1f6843513410fb64cc8739131a20f41f6898f132a1a3c27c867e910f11a44ce414f829e092a3a5c999132211e446289ab0c051cee5aa8b53020615d42884683931a20f42598559007612642c9874b0e921cea31fc739133118261a6899c8973127c43843538e321bd413e86d906a51036206860888d311a44c84429931a12e42144045808a26420e0c549038117e62748d8e8b7717e446d449f893e21a22bccd290bc913ae4c6898f0ac22cf45938c0503be15e224ec98f109e1a0a04cc99f069a368466084eb0b7602642f2829908460dac44d8d15110d121624e88c7118212721f8c1331341044e242863e803b0fc4218401b9b22267400e801b022623b24d8c4f71046265c4d888919122265a4d8c9a107ae05b41d58a5f0e8a06c245ec9a107ae05b44d8472381c63014593898d18321e3c45e83170e45223e3cf888e80d301a44d04657814a16ca1a9c3a306a501a61e6865680cf01a40338501007126ce3e289b18a060eaa4d6c50113590d4e1a983128dcb134c1ef42bf8bca239c4c586e50d6d0af615f82bd01d126b627e82dc9357266423c85c313550e4e4c684fd072523e618b88ac8bdf34c42f74475978a11d2392cb2711f226322f7c86910e236444ce8da1131636c447287250bdd23b61cc88ec92e72c9c4b9898c9137267c6d0889a91f3263c59e85610c2511d64c88bb1088623e2080c10106ed111e4cc884108ea126c22387450f15159647b8564935716fc46248b387ce1f041d94105820a261c352430b9a7a34fc181830b0f8116f666b85bd04c5217e40485f3069a368a391c4db0b6913a6228885e804b36444ce8d9511661c8c27485c5004a0faa240c487109612024c5cd290bca34c443488e68f7f084c4c542b793461efc15b49a591761ef245cc0e3117200fa4bec4ed117224e230bc21311720f8a19fc5c507d506fe69e8d3f061a0c1c40881bf067d17be2f985ef0bee))))) (q (q (q (ReplayFast.packedGroup 6 0xfc2da852b11be34740d7849f0b76009204fc011134626644c680e7167e1ce441e8d511a2a30e44cb825719ae264c02281c719822c9c109899f1b460fdc3d9884b12ce25844d08dc10ea611ac280899517fa029432b843f0bb60f64033899d1b22114404f898d134600444d0899f008a071c4c98999107a0fdc4b389610f661d4c4ca899700ce267419084511b22345412b8cd718723304593821317fa195c21f85db07b2029427c8dc11b46039c4c78d511336058c1278133077e11843df83b3047a1ef418589270c7215e44738d290d6d027e4c88bb1033611e436384430f7a3014493863913163474295818509da09c45e28b5516a6261c03785750751019e27c89990e7220f44cb8469040224d40b1893f08c2164c12386b1099214840248214803f212c4cc87390d560b6c2468691013e0594164401b934624d431482de8023006c00884151341004600d89a3112200444c98937131a266400f89910d8e01140e38997043e1e7c4ca8371039607344cf806713420e4c3a58503079a0cc200dc01b008a265c0e78994803726344cc801f132600444c88995110e268c363866f132e1ae41c9893f134200ec37b801b0946267a00fc01f131e00440228997132a073c4d1879f039607344d08503132624dc0e380ad003e263c0088045132e26540e789a30f3e26844c98937039a072c0e38999131a1cb43e6899f02ee10ec4498067048a1f9c3d440ad933a0efc056843b0bce0dc4197811e815b26844d18937132e05dc343899f065e247a00fc045132e26540e789a3132626344d081631332004442081c709ee213c00f80af077e0c9c05640af933201144cb8995039e268c4d0898d109e007c0a740ad9106247c4cf405d9342058c12f4057887602b2008c9a1132e004402281cf132900464cb89a3131a266441e801111220fda008c995002226644c6899108f220f44c986c70852268c0b8801b133e255422b803b10961c7447b804f12f60d44312867505ba16940a981a2803726644c6899108f220f44c986c7085201140e581cd0a060f341908951074e16542c7803b00ba24fc00089b28023268c4c68999107a004444883f68023058c5938213132a01145fe8657014a072c0e6850313461ecc0b88d511a2a264c6608183133e36844aa8889092625dc0e88dc10d0e22f401989351262259c5e287bf187236443de8c05087e249c30e83d9182230640748057015e206c6948461002206040c98bd7176613b427d800519961c5c2bc801b0846082446f80dc81d3345459382130cae330421f80a50f7e1ef4493861d07b230145e2899f1b8236844c68999107a268c4c9898f167a25cc392856109ee156c074828f032e2ecc665871713160b542e44183877e0c841db4171931a266441e89a3132601140e3899d126a265c23481710f6626540e581cd0322267c0bb88910306224c15b806710de091449f81c9058d06464d188650a0d05de2818163079a1e2c1d6875d066e218c02b84610322206a0b8c98d1332264c4ce8469132e263c4c684f7133220f44d187b3109e1e840a7c98d09ee26744cc883d1346264c02281c70f6615441c38629029d03a64c9898d0d8e266441e84790852267c22b803b09ee1224419896701d103264d180c90a31047e4cf83cd0f8504164d2826b1246176427741018d4a1ada01fcc11164e2ecc01f8c05183226544c8878f000a1c8c13880750bb10326531850c808b01144c940ad86421a1a043c2ff054501164c68999008a268c3d98753131a266441e80ad13221b1c23c8429010e1ce421b80451346071442589950f66265c27b8501131e094c08088910b32059404f84bf098215cc2b8811f01920e543fb4101931a266441e8739008a0d3c4d1409f93221b1c110884b0e720b6c342844b14361c54192819d0b1e027a056c04513461ecc4cc898d0ea626644ca8739008a268c4c6883d015a22441a74087810e26344cc804513461ecc3a940e9931a20f436384790852071424482dd12aa26341cb8299087a1c6424280ec810f265402289a30f6626344cc883d132e13e427b850109fa263c12980e913221b1c23c810111222094410822902ca08840438955135a115c271819d02ee0bcc38c80890db203bc1d181a3062615ec26086630415021e61c8b2701d2066c4c684f7167e26445d8898f09f201144d0810111221ad45e284ed132e2654129822902ca05cc6a888250a0213f42218195133e368c2288321079a34a460882af020a25442818087057904165938213033621d44c88bb1131a13b422d825d124e330466588f30b6610fc30e89851b8226642348d9108f21b1c41e874b08e605c468a859d0e2e0412105c6590a390406022898d1332268c41e83f681d326544cb898d09ee263c12984fd0a0213e402289a30f6606544cc80ad059602444cf815d13420efc117842d08660c841e68739046e246c3e18503010e1e54074820b0572252c080846e864f268419087390d0e224433f428f964e0a3c4c642cb932e2244343800f13420cac46e42bf90a223ea14cc98d107a1b1c23c842912f100964388024851f02c439d818483f7167c60c4111855e1c4206ec0dd1a3a17ba082c5e5164e263415f88e701ba1adc46f8d3d1a7e0c3408281110b6d06564cb8045134626644c6899d126a20f43d9819510da26840fd889100ce) (ReplayFast.packedGroup 6 0x26742cd86cd11c611dc4b7403d814609644d0816d0d26268c3d3893707b2264404f845702de10ec1b8864b0eea265412381e507ae016c4aa814701220cbc2e18999106e071439f838f044220c442c884d01d61f4404481230a06253c3b6803d0fe5079634989a3013e1e9c49b89a102de10ec1b8864b03c9048e1eb899102da048a0f2c0bd012105be1ec89a102da028c34989a3013e1e9c49b83c506e2259c4b08991123e0cbc43981e50cd605bc1528651132907963708457126e02f438e884b11ee06743bc84bd03ca01244cc40b985ea117a04fc3d913221a4c4d189a1133e090c05c843b0d72027a121c3d907fa26844cf83cf0d26028c12c816d105a0f1412183ef07f60cbc336816f054a1bb44ca424398722ec40fc8b29033621d44d0816d0f7a249c0518bfd0de61a4c4d183c506d6267c1e78da3132224dc3d3876319ae033412189a102da1bcc12380a304b21a4c4d183c5105a0f3c4ca81cd06760cbc1908337133a069426f89990fc2186a19dc6931346254c4258937134205b433683b306321d144cc86e90e3e112c0e280490efa04543a381e484870fec446832f101625844b3866d00c61d144cc8cc107da1ba412b8885132a30444ce8d91099a11446a88d290332108c11b88710d6e20fc388878f11f2186204fc24309fa027a05cc6c71072131434989a3126e028c4d0816d078a138435c899d0faa1b844cc80630afe11e419d8523127e02e429d43fd8d26268421d89a3078226621f7c05b134205b4379824704b220b44cf83cf1322109c4ca81cb039a050445e850304b61da44ce83af08da189c2cd853687db266426380490a9d0f6634989a10cb6268c21d8999078320dc1fb4289851206221becd3106f90ef603583a885970b2c1d4438792860e1a1dbc8710b760d421d4c1d10846240c25c8236872f268c32587bb0a390cf64b4871706790e4e151806b07250cfe66b82670e220cfa1c9c49f03a209a2072c0e5046d09c6105827107d50a6646f8298870f09dc11bc8e5101208da121c8390f4e090a1bec7c712860d0e4c48342867f21444814237843e08dc19f434386620d0c6d084510c110d1643888e9066108f65fe8c11099a335c4c980050e220d120efc7870be6077c11e826486a721c469887c706a30a5c198434590a2240a1a1c28d06850cc63c385f303be02dc11ec5c5043e08f419887048687077c10f89a8837734c44348871052e1f1c146878703750cf635b8268866317e46c8400b84ba002a193c24f00150c8e124800a862722ec005425d84ba22ea127c24f11750c4627682958e6e2602142c6b7093e0dac14240e581ca127c6988294861b2ff432b42ff8db2205205ec84b01790a3e66b8909051d0b9e2c289748597011c38842c989620662163c3230dcd0ae60e489690e2e34f469f830d0e420aba00ec9550b4e0072159c98f0ab21b92151c06b1191064e1b581928543250415042938f1e241a114c677118e1522111c4631432088a10ac5bb0f0e087c0ec83eb074a36d410a84f3052506ee10f822903750a6603588c91a610a3e41f87f503010a1668a890284d321c414b85ed041609a41f542718c9a1c1411e41d19a5207420c2c213008a21d42d981850baa249c30e8969039234f469f830d0e2e205c159426991ca097e10f864c83fb05e44b58ccd03f9097610986db0f7d093e33983e3114d08f66dd891c846f36e42e342299b721ee210fcdb9123908566cb8da68417370442d41df9b8217da0eccdc109b907462ee85e483930f642f2419990fe17820cbc5dd0bc1065643f85e2832717742f141858b3e09720c1c90b04b906062c886ca82ef164468f40e59242347a01fc687007d02c607280b082e322cc4d0415d8f3a267a00cc9b31341005600a801882a71d043f1406780ce267a0a7ca0903b1051e44789a2826f1d0c4ca41338622268208fc9630c2504761f7898f167e1d8c2cf410183960572074c64b058d039602285ce81bb0a1449240cd924e083c49240b3925a253449540af820221c2056c89f02a902ae0e685ea813f2384423404583be1efa008c045132e00440e7899480cf013c1a8403f93420efc0b183b3040e1a12012c6b9127d00464cc898d13460044448801f907a0fda008c9a11332011401289a3132626340e3803f132219bc00889ad123d00464cc8997008a00fc012898d1082264c26289a3126e264423c86c7038e07942338469133a1a544cf832113262634363801113320e4c059801e807f011401289a30f3e264c0e38999131a027c4cb8163008a26544f6802513461e7c4c98937131a13144cc88410022071c39c884b007e21141fb80ab12ce25841238067026e16bc3ef899d009204c424683bf06421aa437586850d921a5c19e811d08fa11e43ad835903320df4430403f807e268c49b84c513321c0c223878b11fe018c1df8146813f267c48f89ad115d00fe398878a804b268c4cb8011132601140e38999131a34546a880e7107a1ce44c78b3f013e0fdc3d9884b12aa1c74027896712c226846e0875308d60b7400d84f905ce23dc3eb844b09221dfc3be87810d8a12d402483dd01ca26544f6821917fa15f4012847908ae114c06682690b561a143a785fb010500966c889990022095c66b8c3919822c9c1098657087e176c1ec80a51822229449386390af2108c4cb89931766)) (q (ReplayFast.packedGroup 6 0x38c2668cc1133a11444d0823f1b22109420e81e30da6045c61182c90b6a1e3c46f84230e2206bc14780e4804f01843f286ed0e3e009c1b1845d03561df430080e104f60a7468a410988c218cc2278d1500c218e40f18c23028d03de4ce89990d26268c009898f13622ca44d08995017610ec032815f1a522ff461c8b3d07c62ec407188750f7a249c0dc8cc10c3a267c2288d91182235446d185fd0782345408481c9084608dc43886b71a7a34fc408844101ed04265fe8b3d07c62ec407188750f7a249c4c88c11131e1c5c09182ad085503fe1288735015222d2055c0a7015503de07184cd0f1e0e046a889a11346048c0e483a9084601ac11b88df10e216d435b8355060e34f2048cb3d176224e4494808080cb26644ca809100ca267207ac32d0211036e3d389108123024400984c3131d02464d08013132a263c34980bb0876268c411850f13461ecc411850b012102ee4d083d702da0f941d580a1839607342814085967a038c455898e81032cf44c784fb06d2047a036c99904ae345448285ca80cb1a4c4d189350f66268402a88bf1185016e31c80da80ab01544d1404b9332095c6608cd703f22354266878f0e22240c4d18d5112fa21c427d88c1068500e64be88b90855004e4d086930026012c4c8865b087601344cc402d927e00b401c404b8026028c34989a30f66265402580bd00b6012c0098693134625ec4d0816d08761bcc32d82471332212c47b87d709021ce432785ff0441016e048864b06e2266434989a3125e24c43d985810e3a212c3eb84c30e72124430685f10892112c17480ff009216ac1ee4055926a0642025c9950d26268c3d9801312aa012c4cc804d93461ecc425804f074213fc0608090809709644d0816d0876012c0e6882c8097028c4d0816d0d26268c21d88bf0d5e055c45e832f100500f63d9884b0742022415e402f81461e240e581888057095c66b89a31aa222e443884cd05260d0a009c0a304b226840b686931346267c0408013132208ec32d878901421dd421d87b30c7600bc4ce80c9132a109c0a0802a805f268405083cf092a265415286ec80571da437640138d26268c3d98081133e028c4d0899900560cbc1908093133a1be449a8995002606940508127113e10ec1f7851c8057266434989a30f66020402d89a1133e0f3c051825902da00ac49a8995001205040ab843b085a00bc4d0816d0102267c1e7802b132a050412d862702ae10b421d80091332238c34989a3126a166c05182470476090436685c30b7e00f44d089990102055c21d86930476268c3d982010e72089444f80ba807b1b44036864b0a2e1aec0468389104603ec2d6402f8eea08bc2f382b70d76019443783890ed203ec02586ed009a01540d084ff05ea1af2015c0811aa233044cc84431342267c1e78da3007a3454051825902da1a4c4d18c39133a364411f8451132a00240a08bfd1a52096c0ab843b005e330411d8bb103f21a4c4d180811332267409e8875134226545fe8c39041e1ef4493861d0472055c21d899f079e0a1c004823f1b221ecc02d803d1a2a028c4258739044a16c40b78c11005602242a183f2805708ec5d882391a5226845fe899f0282114411f8d51198226641e78da3014609640b68693134630e41b7837501f60ddc36980f512d20214211846f046e00ac438831f0d6e0c0c09181db088100be11781cb039a140c18787c3176204f41dc81f910ea1ef410781b7124e18744b48423046e21c435b8717052a1ecc4cf884b0e72007c11285b1115203dc2a1836f01f611bc017860a82df267c18a834082af028c12c89a102da20b435781cd0a4d05364d0888509b21c4442883a8827b2ec40cd80e3165226c459f41238e2e048c3c74081807a3454040899f134205b405186931346264411d87750f66196c21d863b176607e412c87891096335c1e78da31872266466087391172007c2d8887501ee1e444ca8c110f7a05044938bfd0c72221409e893502de0e2c0328d8f0412051a09ec9a10d26268c31d899104760f3c4ce84cf025204f40ab40db8e2222141d4401382820cbc19a83370dda1944009843b09e902ee4d18935048e1d9c31a82b710de21f404683a68103212c34989a30f6626844cf83cf007a3454051816d1332071439c899517fa34a40a689a1132a266439c884b0d26268c3d982470476079411d8bb11a522ff4349803d1a2a089c4d0899f064208ec123899513321ce4425869313461ecc051816d126a080423486cd008611c444f8767010202ec1bd837906960aa43ea80db087616c2113cd9101c107964ce859b126a080447186cd08ee11c444f87670d9e25bc197886f017602343b282270eb220ba0a6c6f30eea10ec219842d0c7616c41fb814d13461ecc42589990e72210c07b899f134205b43ba863b04b208bc0a083cf02de36440708bb1099e1e44094813d096d05364ce859b01921aec4a9831907121c7c07d844b029a01242b6416f934205b43ba899f02820f3c35d838906961d841d880610dd902ee4cf8141079e0e241b784270176006a070c99904ae335c6608c3903f2195c21f85db014a268c45c87bd124e18e40e488851aa2267c22889a11b46108c11b88710d6e34f469f881101c2110460881479332095c66b8cc103f2195c21f85db1342268c6a888b90595048e45c84cc813f) (q (ReplayFast.packedGroup 6 0x3bc00d80f9015d01be4ce898f04a6028c41681cd0396140c2c0808f0755019e4d1855506521f6c16b82d913222ec43e2844303f208b447e83b9006b26744d18329039e06d44cd823f08220d1c08b81f90fd621d44158da1133e155416b82d90f8a34a468a8d911aa230e4416843f03c2094c032898f167a30443de884f1272249c157861d0e2e0e0401a89690d6e092c1348b2909ee0acc209885280cb1a343a088ca803b267c4aa88f70e3a007437785a500cd00f66608c39133a10ec4ca800f176207e4009899111fa1fac21f88750f7a249c30e8c110886297c68a899b1b2235445e284511a5202444ce899b0876265469483cd0642330461c800f176207e4009899111fa1fac21f88750f7a249c30e8c110886297c11f8d151b2226646a88bc5007a004c4ce843b132a003c4c8845712aa297c4cc806502ca01ba032c99d0876265400789911332004c22b895514be01140f08065086100f64c78b3f01460024129893917fa011415782b909f605d40b987170846016439c884b11ee1c7401e85810cea0ed407783b901fa03e407986a511be1adc151837c8123368c05d899d1b46266c69483cd08a20c846608c39001e2ec40fc8013132223f43f5843f10ea1ef4493861d088634546c889991aa22f14427809102ca05d40b980590156053415784ed165206c4052874512a2180a048cda3133a266c69484510642330461c800f176207e43f5843f10ea1ef4493861d182234546c889991aa20f84022822d0e8a0a9c1298531167a2ca45fe89390122185415782b905461c5c24f88710036016445888068177263c59f825312722ff402282af057205d40b987170846016411b88710d6e127c0df82a28157330461c81f90fd610fc43a87bd124e18746088d15133626646a88013178a23ac4be82af05721c5c1c0801b075221c403586b717fa06fa052c1b106ce00ea050c851120501be47b8223086101962478564801f08ec0b18687001e1184195844e80b3104414d88ce808b0f84050882c80832ca40d88b3e806b36446948d150392108c4ce82a30726127c6988db11b6621c41cd88cd11ca0b342f987c704e100ae5e289911762110c4be84fa805319cc5e289911762110c49c86a6804f1adc438801b9342108c11b40138026266c4cc86931346268400d843b0781006e013899f13321a4c4d1801313361e9c4ca89a107ca071c42588af123e0bb4060801a804f004c4cd89990d26268c4d0802b0e0619540138999134200a421d803480532684190802b079e004c4cd8999106e1a4c4d187a7132a094449b816d07ca1ce40d683f1038e26441378035038a0d744b383ec804f009c4c8802908760f02014c9a1079e004c4cd88370d26268c3d3899504a205b439a802904dd00ae4cc89a1005610ec01ac01313361a4c1e089a28057267422889a1064236441e780131336266441b8cc10d26268c3d38d51132a304449b8d1302da30e405d873907660fc466b806313222ec45fe861704ae031437488b9014a195c3de84cd0b3a249c06e878f110a18e438881931206108c694836b1a621adc0158da3134217441c3402993421d1401d83af0256155a013c99913361e9c3f0803b0a49006e02782dc802f266442586e90e3a16a416d822d0ef1004e00b899504a2004c4c789a102da1a4c4d18027047600a44d08995004e08ec055869313461ecc00b893500262cf41f1830d182201944cf8141079e368c4c7816d187210ec45f801b07ca266407f8d8f17fa072c3ae896d014a149c1d9873900c2330466b83c3077606c4212841d03c610fc12b81171652308c2ed8045114a13344938885008100a60148823133100a6287850b08060912013cc3900262cf41f18bb101c621d43de89270372005c4c8859b0d26268c49a8c11132a2684032899f1b46263c0b689991982238c0e2861d17fa13340138d8f006a10ec4b388bf00520f9466b81cb0e7222140208059065e0cd42278461048e027a02cc013131e26840b68065133e123c1f281cb02820f3c34989a30cda01843f2844f0e3e118420b80490995010612b89a304021ecc6a889a1084e078c4bb8d29184621bc3c782f50e2222bc41f82851a2a07241d4887104ee240c6d88db30e360cc4698838d052100d64d189351046143c28582450c921b42014c991134205b421d88bf07ca072c0e68527065e0cd42278273013d009e00b8013131e1a4c4d182010e72006c41188270b72143c324824480372684032899f0642004c4c7884f0d26268c3d98017132a05041e7816d087622fc1f283b30cda072c0e6834b07120db41b7842700b21354385801a802f26844ca899d004e03d411d8065133e1424009898f0d26268c4cc80e707e210ec3a283bf0642133c0a08251079e05b43d98823069e14542018789006a0a0400b80290081009e34989a3176201944ce8d91134226645fe8d2901ee009c21d83c11a2a0382013ccc11872004c59e83e31762038c43a87bd124e03dc66b88850d2626840b6899513322ff4032899f133a11441908d91182205041e78da307ca19b40e58109134205b44ce8065133e0c8409983cf0cda2664037899507ca004c4c7869313461ecc07b895f1652330461c8b3d07c62ec407188750f7a249c66b888504a2123c6948bfd037218744278d91182205046a88da3048e009c4cc825719ae) (ReplayFast.packedGroup 6 0x214c37183171aa203144d0806f0049031612b897d0306249c30e8c11055e34a41c08199003621c435b883f00d6237c5fe802a817f263c59f804912722ff40c18295124e0e0430e8257017e01ac0c08195003621c469486b68183264400b89a0817f30e418b88df182200aa04ec999106e115c39c884b0f1a013c3d5819d01820bb2037ccc11122000c4cc8013133a001c4ca89a1002e30e45e28bb103f223f4189843f11760dac039807910a61b8c6c88d511346073c024898f167a01bc4d180070f3622440018999106e004c39c826f091e23dc2b2846302ca0d92037c939133e368c0c1847b124e344c5fe82951a520072024c0a3004f094c0e786ad12b60594110402594be266400388370e7209bc49b896712c22244001861f132a245448c81cf02aa02e437b81190d8201243b5811508c208bc0b285888007001c4ca8999004a000c4d040259322268400bc63306b5000e0098443000e0dac3cd8995133220dc6c8899d198235445e28c39002e25844b389370e7209bc425878d0c2e01041ad87eb11762ec421f897d0306249c30e809d133e368c1908451017e09f40018007133220dc3cd8995002e24dc39c80bf0dee2674009878d013a267c2288da3198230e402086170fd610fc2218bc5117609bc1ad8bb112fa060c493861d1b2235440128007133220dc3cd8995002e24dc39c80bf0f921bf44ce80130f1a02744cf84511b46330461c80410c2e1fac21f8443178a22ec137835b176225f40c189270c3a212c12b836b1b2235440628cd7110a34a40cc82af08461c4441f86b710e208dc48787070d3222b41d1853d019900964c78b3f0ec6094c5fe829507020094594896b00d606040e8842300de267c2288da306d6354400c802680df06bc0bb849f10e201bc11b40039a26125c00184870f0611dc31186e9094a1b5c21b83b30a3e059459480dd090e188c4cc84770f0612942b4856b0a7a0e540f5869881bb263c59f876304a61a6c5fe871712d61ddc03588c908461a042f68871046e23940e7821f12b6076418e83eb02620e941ab8db508de1c1435e8304804f34a401340cd88ee044a062c999133e11446d18cc11872004c3cd87390082185c3f5843f08862f1445d883704de0d6c5d8897d0306249c30e825706d635440af80191a52110460882af0702066400d88710d6e20fc03588df17fa00aa05fc9990d2e1f2a05dc711030206bc0e88177015f12e400d409d90961ce438e88f70f56115c4aa804f0cea067415880c10ff900664cf83cd0642073c20884210812014c16c87c50032074c1168349100d0246428883e811f214441f40179872004c221836b0f36266441b8d91133a33046a88bc513460ca40e7873904de212c3c6804106b634a445d8313176210fc0fc8137124e023c42589990e72268c0e783290f36155417d82c705b20b5c0b5899f0f8a201400b82b0811f344c04784870f0611dc311867b094a267c6d1851f08a22ca45fe83110039023e15081ec810f043404e404b933220dc39e86f7023501063df80410ce500f65e28bb103f2264422188d50d4e00a42768b3f12be2ca200ec61d0679001e4d08013133a266c4ca801d0876012c4ce899b132a007421d8999011e26640098995003a10ec6a88bc512c2259c0738b290f7e00f44cf8da300ce266439c848f09e226744cf83211b46039c59487bf10aa266c11f8bc51a52021c69489990e72123c278899d08a2095c66b8cc118722f140738b29001610fc2ed825d0f7e34546c88d510886001c0b18bb109da060c493814d17fa0a52043c9910476058c08083bf07a2118400383b30ee60d8422781c3078e0f2c3be87850e3e09e44808379010d023e4d183291056260a025c98f167e028c1298bfd07b602446a8843b1332095c61c8bc5049e19cc3de80cd1a2a249c31c8cd7198222144c88443176224e414a8711011e25844b382531872266439c8d910096073c356895b12f6059442588a08123268c2aa86ad05a205d414d408f84a634544cd8d91133a267c6d18451075201be35682d102ea0162025cd511a2a2f1412786730f7a249c31c899904ae330466b899108862ec449c82950e22240c24f80cd110a074421189911332110c5d887391a2a2f14425871d08961df425a8c110095019e4ce84511332095c66b8cc11872002c21f85db04ba266c11f8d151b2210440e788cf1a520b5c16c87c5105a09541268bfd0f7a249c31c81c9084617b403386b710e2239410f81d907d60e946da87050f8e34c4481871100de26445d88443062101be08081dc80cf0c84346874106161dba003c99d08a20c844cc825719ae330461c800b087e176c12e899b047e34546c88d510f7a249c31c814d03920abc00d84ed10e22ec435b83bf0d1a1d0431b83b3000e1f0201ec999091e1f5a00ec9951336267421d8cc100262f1403389950876266c4ce8cc100262f1452f8c39001e26445d8844303f223f443a87eb087e1ef4493861d007a267c6d0895500de267421d8995001e264401e899909120072037c98f167e028c129893900de05d40b9808f08220ca40e7829b00ee1a843348409081a1f14281841f04f2128414582f7017e03bc10c808905861fcc1da83030e4d023e68a8cc1133634a415c82af0e2e263c12980a30d7a36444ce89991aa21ce4425897b11ee1c742c0867505a6)))) (q (q (ReplayFast.packedGroup 6 0x12e0128c3912ce25844ca89a10026110c0018891198226646a88bc5053e012c6c78095133e368c04d8075109210fc05f823b02c60d6c05180a70a2a02a44c78b3d066e213c24485670ce6093c3de89270c3a0274009889113420d6c051898f0906267c05380a9066e058c49a88e30b3624540e78421012620b437c81e10cfa141426a86d10d3a06a418d8097089e050c103806111dd027604e8d1501820d9c26a855f165214142b184ef03c20abc11883810e2e072c1d48711016a335a060c0a3131e120c244862308ee24d4471859b0da218a40d486490b7e0c6c22782df0bbe050c213894d0d861da41088685094a23c410e40bf9982009461c8013178a2664448800313422654025896112ce025404d8849087e3044311847700ea368c6c7829f126a238c2cd84431aa22ec423486cd0a7207e4594824702ca170c2df88fd04ba13b423086d10f7a09ac15780a30a2a192c30e8381131e2cf4427856709aa1f3c1ef8505049634542b181e100d6060411881cf075102d61e683ac813b238c2cd835f0fc2173425e8913095d026e4cc8891000626844ca802512c2259c02580951b46363c14f8c39126a297c471859b0026110c6608d51178a068c3c986ff12fe05a42898915121a21b4437817d018211e42388d1516521b443df825d001610fc05a84d50f7a263c59f881d124e1d8c05182af0c3a0d6c5fe83810e2e2ec44b583bc812b24d4471859b10ca25542c287a30a7e25dc23b8623013a028c28a898f109e25e445b862c8097000c012893512ce258452f8995134226644718891017e267c190803f0096009461c8013088622444cc89a10006265405f899f064200fc5d881f911fa2f142348b2904ba13b40c189271b460a7c4b3896111c6166c6608d51047e34a40628d1501c6025403a84770c461b3429c82470d86059423080a3131e2cf42b3869b030a304438b824b00d60a8c1428d3110e20a5c19887c7013218dc0d781bd00ca011204ac013133222440018995004a02fc07180c51a2a34a46608c39178a26844cf8321007e11a4594800b087e110c5d881f911fa09742768183124e18746d1896712c2238c6a881a3004225a4072884f18220abc38b86b710e20a5c19887c71a620a8c39c82db0e5e1c3c247877b106a23c425388df17fa13ea025c99b0caa1eb40258135106e1c0c34e87ff0562025404d830905c6114c23b87970949039661c800b087e18744b484ed131e2cfc08e876304ce2ff438b896b0d6e0a8c1a940e39342267c19084110032233c342805305b21ce442582db040e1f1422583b30e3e0d2c1b640c59332238c0ff40bf926a26844cc88e30b36224443289550b0a215c4bb84770c46027405f80a30a2a003c4c78539109e25e40b284d5105a07842824025932a031403880e3018a26544cc80031122268c0e789a1000e266c0ac82d905ae1f140728999000622444d181cf13420ca4003899b02b20b6416b87c508f6267c11f8d151a5213a43ec8013088633046a88bc509861a1c1168bb108d20ee40fc8b2911fa0092072c98f0146094c1fa40e39b1e00840098bc5109235440018999000e266c68a88911342268c0e7847b133e34a41a68da10fb2110c6608c39087e038c0b1823506b620b459e851503c219cc127849d0f7a2ca449384ef01c1038e6608bc5109210fc4d0844313322ec423481f9165223f412e84ed0f7a09ac070c2af003903164cc800311c6039c0628d8f1122000c4ca8d2900262f144248c111346073c4d0899911c6166c2218cc11aa211ec4cf8da1069a12ec68a80e100ea1c4c10d8021065e2564071898f167e1d8c11a8673049e2ec4234802917fa1ef4594810502f20392070c0c51332265444889a11346073c23d899f097634540018585069a36846c78013178a21246088cc11aa2068c1d18477013a30e40518515087e263c59e884f0ace19cc12787bd124e187406e8163105a078428280e10555039e0ff899a81cb175400e40e38912251a070c4d50d3903764d08443198226645e28bb108d200a449c8b2904ce092c1c08717072503164488003134626844cc88e30b360ca401f80c5112226544d089a3039e056416b82d90f8a03744d18995039e22444d0815905b20b5c3e2847b133e000c1948411080a0d1c3db823f0026266401f8bb103f223f42348b29036a13a46948443198235445e284c3045a0ee408b80e1109e26642c288e30b36224441b8703073e11dc311868b0136027429c88250146157c34e40e19a2a009206ec98f0146094c1fa40c59336251441b879b018a07b42df80cd88ee259205ac161016a1fca012c9a11346073c23d8da1109209743de85d509da09ac30e8c11187220b415782b904a6019438b8b3d0d6e092c43882a3052e0092060c999106e0ac4060893c818b26644cd8655026a20dc3818956818320dc25e87dc817f266439c82db05c22064268409d91c6166c26b86cd0a720594232406f8f1e0b9426b8028804b17b4698820b0f8e02dc3c3825e800f251441b870312b9000e4488999000e2654060800706d62674448800300e601e442980130dc626546c88cc1133235445e289a1002e2ec40fc8c3911fa22ec189843f00de02746d180bf112226746c88007132a000c4cc89a1002e01bc04e8da31982004c61c8bc5176207e447e8313087e22ec1b5807300f2) (q (ReplayFast.packedGroup 6 0x2ff410b8bb108d21ef449c8b29124e0a544b5861d070201ac04881d1003621c46948284807b30e4005843f04ba1ef4493861d182213b415783810e2e00e446f8bfd09f500e603582a303a202ba018c9a1079a058c11683ad031e17a2015c0291872297c4ca8025062e268400984430006224466089991aa22f140188da30096010c66b82570e72010445d8313087e176c03880030052266402182010e7200944ca8031009624d44b08a5f0912123c44f84f100fa00a40018999008608040098489113e335c12b8cc118722f1452f873900820c4c21f85db1176212c01289950062012c6d1899f12ce258418b89a111223544486886f10f618a417a80b909aa1f3c395868918221ef468a89270c72221402f80a306b62ff45d8803d005625f401c88df067e1c440d7849f03a20eda02fc8350e72123c278884b13420c8449a861f00e6238c2cd83df04fe052436e867703e2070440685f50c0a0be43b9875509520d6c399810100be113a03ec2df02aa02e441a83950ce21bc2038c98f167e1d8c051835b17fa2ec423487bd12fa2ca4493829512d6221438881af051e05dc60884e510d221c4038404591c60114030407183a202641a840458d3a11c42544043800600944ca80290062267c52f861f036626844cc88e31122003c0af84690086004c01489a1112226540078bb103f223f4001899908d22ca401280310096267c1908c39126a297c18b88e308862f142448045133e26841e683211122243431481a70dde1c7c4a5834b045a1f0c15287c4808b3044038889f00c205543e78d1517fa11d446f8655134234a40078bb1165213b461c82af19820a8c698825d0306249c38b850b09aa3044005843f0c3a06cc0af810f1b46267c18b89991aa21cac15c849f10e20a5c198809904c62cf40518253055202e406c804502ca04ea021c98f0146094c154804502ca12a4120804301ad01c647186430df21c7c2cb894a80c302b40ce404b933e268444889151232073c024842102aa263c2448201091e0bd40ce81a70caa13541ce847f00a607843304031926a297c30f807900e62664471859b10ca16944aa85850c7a1524030861f0b3601e4039863d0b4a152433889351332238c43288970452161422b896712c2297c4d08891123201244c7884f098625e417a800f09aa22642af80310cba061c366804b135d018628e8397113e194c34e84710105012e3a8858a8053265400180250e3626844cc88911aa2268c0148d8f00922cf40258995134600a44cc84bb133622440e78003004a268423d815c809726844d181cf133e11ec4cd836b1a26368c0098bc5064e093c3398443198230e4414843f06b62ec449c8183124e34a400e8bfd0529012611a8048805326544d181cf0006009438d89a11332004c2218891198235445e28d290052267c6d182c71336344c2558bfd06d6005c5948249176201243df84ed030630e44c78b3d041e0a54493861d0e2e25a435b8871052e17b410580b70c9a087c3c387c71a620a8c608881e805301e4039899911c600a44d089a30652073c373815c8053266c32a88370e061ec40f48644804b268400984430006224466089991aa22f144ca80251872012c0388007004234540308da3012a363c01480a304a60d6c0498bfd176211a4124832303f22ca421f88fd09da1ef414a89270bae1c5c3bb8423012e330461c8bc517fa09245d881f911fa1ef44938443133211a459484ed052a1c5c6d1807d00e2167449a89a111c6166c6a8848909661b443148c110c9216fc18d84750d9e0b7c0a188df048e256c21382a308c2073424f87c510e21da444d8330812f34a40724029812a266400189a1132a0094025893511c6166c448898f109e122426984b30da21924014835b0a2a032c1ef80cf0ad900a666080251872004c59e867307c626640018095009606e45e2824f0f7a249c30e8c111b1e26844ca80611b46001c68a8071004201f42ce87d9088622446a88bb108d200a4594878f04961c5c1518777093e108c4388097000602546c78d51009601c40108999000e345466080251872004c59e867307c6166c49a898f03722f1412787bd124e187403e859d182200a43c787170eee108c52f8bb10fb2110c4ca84691652092c151849f10e226840308da311ca217c471848909661b442df86290c92134c427899f12ce25844878333084202744a48546813b06bc24782150ac60dfc1c281e10a2a024a04bc3310f8e34a469840959332000c4d08995004a012c03080071a2a01c4010807d0b3a30e40098443112233046a88bc5012a028c129835b01262ff45d8846904920c8c0fc8b29087e23f427687bd052a249c2eb87170eee026c46f8c1109f502564d0899900062654012804b00c2001c68a80710042297c49a82eb0fb230e42cd8013088622446a8898f167a213c24484d3012a26844cf83211122246448784110fee21ac090848b00a60b6426381e10f8a075a04acc11012a0d6c28a80cb07be08040678096812b33045e28327087e093c3398da313322ec423489391652060c34d89270bae1c5c3bb824b0129026e6d18cc10129025e44f856c812b0a8c24f8871052e0cc43e38d291a61018649a889110ca25542c2897700c2263c051825306b6024c4ad80550d9a11c444f40938b36224448c81cf12b61b3a030c4b312f1) (ReplayFast.packedGroup 6 0x11a4594803f1872002c21f81f911aa09742768183124e18742cd80251b420e0438b8393008600946d089a3039e10d4660899904a6009c356895b02ca0c74010804080872cf4694801d1a7a34fc408830706aa304412540419a52007201fcc39001610fc0fc88d504ba13b40c189270c3a00946d0898f167e1d8c34d8bfd07021c5c4b58392807b267c4ca8025134100de4258739106e1e6c418400f978a003c16a4033805a2ca2018c8e30912170c238898f0a521a82012c9a30666203a00dc99d1b22114400d401783f61dc4353400f978a24e430987d91139001e38281d91b6a0e941324003932a00944c88891133226840198013178a00945d981f9000e1b8c46a83131176000c38d8317132226840b18995112233044cc8d51002e297c4b0896718720d6c21f80a3014e02a44c78b3d1272060c493861d001e33040098bc5004a2ecc0fc80070dc623541898017187210fc45d8995134222444c8835b01462cf449c8183124e18744c78515014e000c52f871b062e058c11d89991aa2073c207891512320fe401b882d03c2095401885a10fb6130a018c99f1b462ff4027829519ae0e0438882570c66257c41f81d11a2a304411e881f093e34a40d7887100da0a5c14682150d1a1d040b8400f806226841ad80a3131e168400784c28063267c6d18337007a2684448835b0152029c4cf83371b46028c4c7884f0a2a30e452f8163198226646a88057045a0f340208d291b1e0eec1e1840103961d144168bfd105e019414a88371a2a1c5c4b48c11006100f666b82570e7218cc4af848f110a13c468a8c11055e0afc38881d10752363c10183bf07660f1c1e5815317fa207c04d4033933618cc1ad4017800e000c4d089951122268c02181cf02b9001e4d08995004a26444488999000e005c4cd4007934226540128bb31322224466089991aa2004c5e2800714be25844b38c3906b6028c28a898f167a19cc1278939062610fc0258da3007a00fc01e8995134222440128991000e0d6c05480a70096267c19b8da3198230e40098bc501462cf43398313087e2ecc49c824f131e213c28a8a5f02c626646a88033079a08b40208d291b1e10040d481cb024a1e943a280a517fa0b34178808b02fe20bc59487bd01622f5c41b8927070225ac68a861d11f6066403582a3050a108c1a2403f99ae095c39c863312be123c45185db09e2345460887bd165220d42538085124e001444286390e22240c0e8849f10e20a5c19885bb035e237c5fe8080807b26544d08891004a2644003835b0152029c025899f066e368c6608c3900262f140518b3d0ce60c4c21f8bb31272093c4c7884f0a2a259c4b08a5f02c608ec00189991aa2073c2078915123200dc4168bfd03c209543de89270c3a013c66b82570e7218cc4af848f114600f4351888509e23454608823d16520c9441a803f0ac623ec24f80750e0215a42538d8f10e2159c2de8637042a1ddc36f404f933e263c4278935050608b402081070352201c09f8131031602941c180c301a6059a025c007000626642c2804f112200944c889a102c6001c0018935132a21944aa8977105a07841ad80a70146263c4cc84c3109e14544b3896114be24641fc82830096041c02e81310fe204fa025c98f109e012c4c7886512aa213c136871d01d9013e02a804f113d012e26987e8800f26644488003004a26444ca89a11a52268c0b180130086267c11a898f09861afc6c78bc5167a19cc1898bb31272093c1a68da1081e073c6608d5118720d6c01b882d087e145405481e104aa053c17d8959050608b420d81f303ce0eec1f38c110f7a0194493805f0096001c24e8d15165200740428004809734a41a689a11982354402585111a2a038202fc07f0602021a025c98f109e266441b87030f3607543fd40439346073c23d4041816a268201ec98f10aa0f4a018c4230d6e21c400d83310c621f1c27d82988057237c01c4029987201ba012c9990006238c2cd8013088622446608d51178a2684012807300f20c5c38d89950052297c4b08967126a00ac6c785a11b461ce4020803d133200c412b8cd7198200a461c8013178a297c39c8041062610fc2ed88bb004a00ac2d08da30006363c4ca871b1342110c4488d51122a010c001802910de24544cc803104ae335c6608c3900262f1452f873900820c4c21f85db11760804012802b0b42368c6c7871b062e26846a880b9106e345460887bd124e18e444283a90e221e3c5fe84cc8087263c59f876301460d6c5fe8bb108d21ef44548b29124e0a544b58885017500f633c853f06be345401e8201126a122444f8155017220d43788866807b263c051804906b62ec42348b29007900c60128999005200ac2d08da30006363c61c89950e3626840098443112233046a88bc5008600944cc8029005616846d1899f0006363c49a89950e360c5c03c80731342238c0098443112233046a88bc50912012c4cc801309120094014802b0b42368c4cf80031b1e30e452f89950e3626842218891198235445e2832f122a244c4378629014a069c3e78b291a2a1efc12e800b087e34a43de89270c3a00c45d884ed055e02ac0a6404b8b460d7c3af80611a2a069c1b38b290f7e012c2d0899f121e0ccc1e486ee809700f45d8835b006202a419b4043931e2cfc3b180a3009219cc127885106b6))) (q (ReplayFast.packedGroup 6 0x7d428a850f16520d6c10987bf001625c4219842d087e006422881010e7203c406d883b1a2a095c00d8cd70bb6001444f881304021c544938d91025a217431c88850efa12d41d487110a5e1e3a002c0131332000c00e800f133e00240b18c39132a208c28a835b00320c8439c823b12e210cc21681010f6603c4386801b19822f140fa8b29001610fc12b8cd70bb6123c27880db1a2a20ec41a84510f7e084c285850f1b4635441228d91099e00145aa81030ade18ac3d78128800b001400e8009132a2664001800f104614541ad89710a16143c1228d910026267c0b18c3900320c841df8739047610cc21681010f6603c4386801b19822f140fa8b29001610fc12b8cd70bb6123c27880db1a2a20ec41a845104ba1efc4278da31aa21e440978017077e0c843c88015025e11bc20c864106b225344a98131031a0b8c06a8516802f2ff43208bb30f7a30444a6895309da249c31784a7055e13ec31c88850055001659e84ef1822204c00b8927000a016a00dc99f0642208c28a81f500d2140c15d807b1296042c06c4019803a000c4cc89711046142c287899d048a080444f400f8012058c11d89951b46267c61c801d0f66000c66089991aa2004c5e2898f167e1d8c0518253046a19cc127835b04662ff4219842d038e07340e587bd041e18ec493861d00321ce4007898f04a6028c11d899f0d7a0a244a5810b08de05ec48d8790801f335c12b83c1003e221468a8b290f2223ec40e80b1047a3044388849f023e074443882970036077c31a85bb10fa22040d7800f11be2ecc167820c803333040098bc5167e093c3398c39132a263c5fe820f0f7a249c30e899f003a1ecc00180090476094c0b180a30466071c31d82351b4626646a8899d1b1e1aec064894d12a6006411d898f04a6058c0518233039a0d6c2168433133e0f34017822b0ed203ec0f780ee8033335c12b873910960f041fb801f110a005468a883510762ca43c888fb0c5e20741c58111075100264cc8003003a0f0468a8013198230e45e28bb103f2264422188d5001207d459484ed1176060c4938313087e187400c899f091200844ce84511b22368c6a88d29055e02ac0a640219046142c122889f0296190a00cc01d0006266400481f51652004c5e28bb103f2264422188d5132a368c4cf8d51086a10840108027086a00744cc8003104614544c881cf133e10840108411119e014c16c87c508ca142c244884f0b3618a4366847700321ce40ad848f113e01143678324804f006439c80db00cd0086411850b1322122442781c50f66267449a859b11c618a40fb86d10c8e0dcc32485bf02aa0ce4059802112a6068c013873907ee123c41a875909e20b8c366402789a6254c32485bf08aa166c4cf83330a8e037c38f88d10ff2111436186210daa197a004ccc11872004c5e28bb11322110c4ca8da3133e00740018999131e2cfc3b18bfd004a009c2288029004e267c4ca898f004a30e45fe8013178a2ec40fc89910886235459f8939052a33044c78763133211a4594896b00d622ec0c1892707020c4c21f861d030207440018c11133e0c8411f80a31b4600746a883c11a2a028424f8871052e00240ef40299b2207e446a8313087e22ec49c8183124e187414a83811aa20f0400f8d1516521c5c4b58038804f267c4ca898f004a330461c8013178a2ec40fc899108862354189843f11762cfc49c8183124e18745fe82950702094c0518763003a26644ce893508d2166c4718b2912d6009c0e386490c9608bc49d86d0804f3304035818113322674471859b003a24d46c781c51b461ecc0018d51019218d44a9873907820fdc68a88350072235c6d88db30d86236443c82cf01a1009612980a3003a26644c881c50f66000c21a81cf00ee012416886a10d5a256c0b281750f8a016414d8001133a0ffc2cd88e3006209042948021113e1d9c367809f034621bc37f808d0a2613fc46982b4801316ec0d782630012057c1e68205041205bc0284021819a2642003c2850b8221c40bb88e51a62087c04c8006803b268c0018cc1133235440098bc5187200742088021132a073c4d0823f086a0ca4012888b1a520d1c0da82fb1b421edc16b82d9182221243e2843f105a094c12681f303ce263c59e8c23109e130c1f1867309fe1f6c11688130a2a13dc4c88bb107721c9c49380291652110c08b806500be18745fe838103fa139c0cb8263011e05dc0dd834d05a6160c01a4021933e265401289a0803b30e44d1800313323544009899d1b1e00f41a689a1086a007466b84c304ae00dc4c78b3f1a2a1d8c1f18673042e176c4ca8025046a36844c88c111026249c06e401d9346004c4cc8003133a00f44d08435069a363c61c8cc11aa226540e780251b4200841ad8163081e08d428a80a9105a053c1168d29131e2cf417d83bb109e0f8c33981e700ca13fc60888130372308c3cd89271a2a2ff4023801c8043004c4cc8003133a00f44d189a1086a26540e780251b420d346c78c39198235445e28991176211a422188e3097600c40fc8b2911aa345412e800b09da10fc0c189270c3a00fc42780210146029c28a80a9167a13fc1f487b50f6e09840a884070b1a146c2b38c1101b900865d88013178a26642348b2909da07e44c8844311aa30e40108bfd052900860098bc519822ec44c884431332) (q (ReplayFast.packedGroup 4 0x192c01d8003086a2654006899d0822073c3d98025119e263c02982d91046122407887c50a2a1f4c3ab875908ca003c08340019b4200244c78b3f014601dc356893908561f1400380010065005e05e80230e72089417782fc802b0d6c11a85151046263a007c131074d003601882e68017004c5e28bb103f2264422188d5000a007422b8999132a073c21a8c390f66000c6608139133a3644608800b000a00740018139133a0ca43d9819f1322115c4cc8995039e10d401288cf131e014c16c8823109e12241ea87c5020e145428587d30e7a08b423281311062018c3ac83a680173684004898f167e028c12980770d421ab449c842b0f8a001c0008b29005a031c01d80ef011203a2004c01d1322115c21a89550f66000c4cc8823109e12241ea85150a160bcc3e980010e7a21cc38c86f50112134c29e854101e203b41d1800d0eae1d643a687c5094a11940a282fe800f30e40fc88d5117613b40c1892707020c4c21f861d039e34a4194823f086a1ecc6a8898f167e1af43b180a304a601dc12586ad0cd20b44035818102ea1f1428181d1053609e413a8423073a107c258828510e223944d38007058a160416080ea800f001c1cc8391062a0142002c9a11b46267c61c801d0f66000c66089991aa2004c5e28995001208ec0b1800f1046) (ReplayFast.packedGroup 2 0x4cb8993002200044cd8003006e2662000c0050002000c02689988003268400e8003133210d44ca8015003a00144aa87b3000626644c88457002e26540e78999000600740028435132200344ce8d9100262f145d881f90886235422b8c390f663304005864b182200ec0008005003a264422b89990016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008808000044080000000000000000000044010000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008808000044080000000000000000000044010000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008808000044080000000000000000000044010000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 76, 86, 90, 175, 182, 186, 207, 215, 219, 234] 0x40008808000044080000000000000000000044010000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
